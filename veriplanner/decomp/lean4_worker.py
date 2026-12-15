"""Serialized JSON-lines transport to a persistent, content-addressed Lean worker."""

from __future__ import annotations

import atexit
import json
import os
import queue
import re
import subprocess
import tempfile
import threading
import time
import uuid
from pathlib import Path

from veriplanner.runtime.docker_runner import default_config_path, load_dotenv

from .musl_prep import tools_config

MODES = {"lean4": "real", **{f"lean4-{m}": m for m in ("real", "asymptotic", "scaling", "bv")}}
SCOPE = "target-theorem-with-pinned-imports"


class WorkerExited(RuntimeError):
    """The attached worker ended before replying."""


def default_lock_path() -> Path:
    load_dotenv()
    if override := os.environ.get("VERIPLANNER_LEAN_LOCK", "").strip():
        return Path(override)
    checkout = Path(__file__).resolve().parents[2] / "docker/lean4-mathlib.lock.json"
    if checkout.is_file():
        return checkout
    return default_config_path().parents[1] / "docker/lean4-mathlib.lock.json"


def binding():
    spec = tools_config()["tools"]["lean4"]
    lock = json.loads(default_lock_path().read_bytes())
    if spec["image"] != lock["tag"] or not re.fullmatch(
        r"sha256:[0-9a-f]{64}", lock.get("image_id", "")
    ):
        raise ValueError("missing or mismatched Lean image pin")
    return spec, lock


def trust_profile(spec, mode, verified_lrat):
    """The native evaluator is part of the trusted base only if rechecks were used."""
    if verified_lrat:
        tags = spec.get("trust_by_mode", {}).get(mode)
        if (
            mode != "bv"
            or not isinstance(tags, list)
            or set(tags) != {"lean4-kernel", "lean4-native-lrat", "lean4-compiler"}
        ):
            raise ValueError("missing Lean native reflection trust labels")
        return tags
    return ["lean4-kernel"]


def command(docker, name, spec, ident):
    return [
        docker,
        "run",
        "--rm",
        "--init",
        "-i",
        "--network",
        "none",
        "--user",
        "10001:10001",
        "--cap-drop",
        "ALL",
        "--security-opt",
        "no-new-privileges",
        "--cpus",
        str(spec["cpu_slots"]),
        "--memory",
        f"{spec['mem_mb']}m",
        "--name",
        name,
        "--entrypoint",
        spec["bin"],
        ident,
    ]


def _remaining(deadline, cancel, stage):
    if cancel is not None and cancel.is_set():
        raise TimeoutError(f"Lean request cancelled {stage}")
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        raise TimeoutError(f"Lean request timed out {stage}")
    return remaining


def _close_io(proc, errors):
    for stream in (proc.stdin, proc.stdout, errors):
        if stream is not None:
            try:
                stream.close()
            except (OSError, ValueError):
                pass


def _close_after_exchange(thread, proc, errors):
    # Never contend with a blocked I/O thread for BufferedReader's lock.
    thread.join()
    _close_io(proc, errors)


class Lean4WorkerPool:
    """One worker per pool. Waiters have deadlines but reserve no CPU or memory."""

    def __init__(self, docker=None):
        load_dotenv()
        self.docker = docker or os.environ.get("VERIPLANNER_DOCKER_BIN", "").strip() or "docker"
        self._lock = threading.Lock()
        self._process = self._name = self._errors = self._exchange = None
        self._poisoned = None
        self._responded = False

    def _start(self, spec, lock, timeout):
        actual = subprocess.check_output(
            [self.docker, "image", "inspect", "--format", "{{.Id}}", spec["image"]],
            text=True,
            timeout=min(5.0, timeout),
        ).strip()
        if actual != lock["image_id"]:
            raise ValueError("local Lean image differs from the pinned image")
        self._responded = False
        self._name = "veriplanner-lean4-" + uuid.uuid4().hex
        self._errors = tempfile.TemporaryFile()
        argv = command(self.docker, self._name, spec, actual)
        try:
            self._process = subprocess.Popen(
                argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self._errors
            )
        except BaseException:
            self._errors.close()
            self._errors = self._name = None
            raise
        atexit.register(self.close)

    def _stop(self):
        proc, name, errors, exchange = self._process, self._name, self._errors, self._exchange
        self._process = self._name = self._errors = self._exchange = None
        atexit.unregister(self.close)
        if proc is None:
            if errors is not None:
                errors.close()
            return
        problems = []
        try:
            try:
                proc.kill()
            except OSError as exc:
                if proc.poll() is None:
                    problems.append(str(exc))
            try:
                proc.wait(timeout=3)
            except (OSError, subprocess.SubprocessError) as exc:
                problems.append(str(exc))
            try:
                # A cancellation can kill the CLI while the daemon is still
                # creating this exact UUID. A first "not found" is then racy.
                for delay in ((0,) if self._responded else (0, 0.1, 0.3, 0.6)):
                    if delay:
                        time.sleep(delay)
                    removed = subprocess.run(
                        [self.docker, "rm", "-f", name], capture_output=True, text=True, timeout=5
                    )
                    if not removed.returncode:
                        break
                    if "no such container" not in removed.stderr.lower():
                        problems.append(removed.stderr or "termination unconfirmed")
                        break
            except (OSError, subprocess.SubprocessError) as exc:
                problems.append(str(exc))
        finally:
            if exchange and exchange.is_alive():
                exchange.join(timeout=1)
            if exchange and exchange.is_alive():
                problems.append("worker I/O did not stop")
                threading.Thread(
                    target=_close_after_exchange,
                    args=(exchange, proc, errors),
                    name="lean-drain",
                    daemon=True,
                ).start()
            else:
                _close_io(proc, errors)
        if problems:
            self._poisoned = f"unconfirmed Lean shutdown for {name}: " + ", ".join(problems)
            raise RuntimeError(self._poisoned)

    def close(self):
        with self._lock:
            self._stop()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def query(self, mode, body, timeout_ms=15000, *, cancel_event=None):
        if mode not in MODES.values() or type(timeout_ms) is not int or timeout_ms <= 0:
            raise ValueError("invalid Lean mode or timeout")
        budget = getattr(self, "budget", None)
        deadline = min(time.monotonic() + timeout_ms / 1000, getattr(budget, "deadline", float("inf")))
        while not self._lock.acquire(
            timeout=min(0.05, _remaining(deadline, cancel_event, "waiting for worker"))
        ):
            pass
        try:
            if self._poisoned:
                raise RuntimeError(self._poisoned)
            spec, lock = binding()
            seconds = _remaining(deadline, cancel_event, "before admission")
            if budget is None:
                return self._query_retry(mode, body, deadline, cancel_event, spec, lock)
            with budget.admit(
                "lean4-" + mode, spec["cpu_slots"], spec["mem_mb"], seconds, cancel_event
            ) as left:
                return self._query_retry(
                    mode, body, min(deadline, time.monotonic() + left), cancel_event, spec, lock
                )
        finally:
            self._lock.release()

    def _query_retry(self, *args):
        try:
            return self._query_once(*args)
        except (WorkerExited, BrokenPipeError):
            # The retry spends only this request's remaining absolute deadline.
            return self._query_once(*args)

    def _query_once(self, mode, body, deadline, cancel, spec, lock):
        start = time.monotonic()
        _remaining(deadline, cancel, "before execution")
        evidence = dict(image_tag=spec["image"], image=lock["image_id"])
        try:
            if self._process and (
                self._process.poll() is not None
                or self._process.args != command(self.docker, self._name, spec, lock["image_id"])
            ):
                self._stop()
            if self._process is None:
                self._start(spec, lock, _remaining(deadline, cancel, "during startup"))
            proc, errors = self._process, self._errors
            evidence["command"] = proc.args
            timeout_ms = max(1, int(1000 * _remaining(deadline, cancel, "after startup")))
            request = dict(id=uuid.uuid4().hex, mode=mode, body=body, timeout_ms=timeout_ms)
            result = queue.Queue(maxsize=1)

            def exchange():
                try:
                    proc.stdin.write((json.dumps(request) + "\n").encode())
                    proc.stdin.flush()
                    line = proc.stdout.readline()
                    if not line:
                        errors.seek(0)
                        raise WorkerExited(
                            "Lean worker exited: " + errors.read().decode(errors="replace")[-2000:]
                        )
                    result.put(json.loads(line))
                except Exception as exc:
                    result.put(exc)

            thread = threading.Thread(target=exchange, daemon=True, name="lean-request")
            thread.start()
            self._exchange = thread
            while True:
                seconds = _remaining(deadline, cancel, "in worker")
                try:
                    response = result.get(timeout=min(0.025, seconds))
                    break
                except queue.Empty:
                    continue
            if isinstance(response, Exception):
                raise response
            if (
                not isinstance(response, dict)
                or response.get("id") != request["id"]
                or response.get("verdict") not in ("PROVED", "UNCLOSED", "ERROR")
                or type(response.get("wall_ms")) is not int
                or response["wall_ms"] < 0
                or not isinstance(response.get("axioms"), list)
                or not all(isinstance(a, str) for a in response["axioms"])
                or not isinstance(response.get("verified_lrat"), list)
                or not all(isinstance(a, str) for a in response["verified_lrat"])
                or not isinstance(response.get("diagnostic"), str)
            ):
                raise ValueError("invalid Lean worker response")
            self._responded = True
            if response["diagnostic"] == "timeout":
                raise TimeoutError("Lean elaboration timed out")
            if (
                response.get("worker_version")
                != "VeriPlannerLeanWorker " + lock["toolchain"].split(":v")[1]
            ):
                raise ValueError("unexpected Lean worker version")
            evidence["trust_base"] = trust_profile(spec, mode, response["verified_lrat"])
            return response | evidence
        except BaseException as exc:
            exc.lean_execution = evidence | {"wall_ms": round((time.monotonic() - start) * 1000)}
            self._stop()
            raise


default_pool = Lean4WorkerPool()
