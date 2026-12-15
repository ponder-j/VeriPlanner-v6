"""Run the configured binaries in isolated, individually cancellable containers."""

from __future__ import annotations

import csv
import io
import math
import os
import re
import subprocess
import sysconfig
import time
import uuid
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path, PurePosixPath
from threading import Event

import yaml

_DOTENV_LOADED = False
_ENV_VAR_RE = re.compile(r"\$\{([A-Za-z_][A-Za-z0-9_]*)(?::-(.*?))?\}")


def load_dotenv(env_path: str | Path | None = None, *, force: bool = False) -> dict[str, str]:
    """Load key=value defaults from `.env` once; process env vars always take precedence."""
    global _DOTENV_LOADED
    if env_path is None and _DOTENV_LOADED and not force:
        return {}
    target = Path(env_path) if env_path is not None else Path(__file__).resolve().parents[2] / ".env"
    if env_path is None:
        _DOTENV_LOADED = True
    if not target.is_file():
        return {}
    loaded: dict[str, str] = {}
    for raw in target.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export "):
            line = line[7:].strip()
        if "=" not in line:
            continue
        key, val = line.split("=", 1)
        key, val = key.strip(), val.strip()
        if not key:
            continue
        if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
            val = val[1:-1]
        loaded[key] = val
        os.environ.setdefault(key, val)
    return loaded


def expand_env_vars(value):
    """Recursively expand `${VAR}` and `${VAR:-default}` inside YAML config values."""
    if isinstance(value, str):
        return _ENV_VAR_RE.sub(
            lambda m: (os.environ.get(m.group(1)) or m.group(2))
            if m.group(2) is not None
            else os.environ.get(m.group(1), ""),
            value,
        )
    if isinstance(value, list):
        return [expand_env_vars(item) for item in value]
    if isinstance(value, dict):
        return {k: expand_env_vars(v) for k, v in value.items()}
    return value


def default_config_path() -> Path:
    load_dotenv()
    if override := os.environ.get("VERIPLANNER_TOOLS_CONFIG", "").strip():
        return Path(override)
    checkout = Path(__file__).resolve().parents[2] / "configs/tools.yaml"
    if checkout.is_file():
        return checkout
    return Path(sysconfig.get_path("data")) / "share/veriplanner/configs/tools.yaml"


@lru_cache(maxsize=4)
def _parse_tools_yaml(text: str) -> dict:
    # The key is the current file content. Only cache parsing, before environment
    # expansion, so copied runners and local overrides never mutate one another.
    return yaml.safe_load(text)


def load_tools_config(tools_config_path: str | Path | None = None) -> dict:
    """Load tools.yaml with `.env` defaults and environment variable expansion."""
    load_dotenv()
    path = Path(tools_config_path) if tools_config_path else default_config_path()
    config = expand_env_vars(_parse_tools_yaml(path.read_text(encoding="utf-8")))
    docker_bin = os.environ.get("VERIPLANNER_DOCKER_BIN", "").strip()
    if docker_bin and isinstance(config, dict):
        cmd = config.get("docker", {}).get("command")
        if isinstance(cmd, list) and cmd and cmd[0] == "docker":
            cmd[0] = docker_bin
    return config


def normalize_host_path(path: str | Path) -> str:
    """Docker Desktop accepts absolute drive and UNC paths with forward slashes."""
    resolved = Path(path).resolve(strict=True).as_posix()
    if os.name == "nt":
        if resolved.lower().startswith("//?/unc/"):
            return "//" + resolved[8:]
        if re.match(r"^//\?/[a-zA-Z]:/", resolved):
            return resolved[4:]
    return resolved


@dataclass(frozen=True, slots=True)
class MountSpec:
    host_path: str | Path
    container_path: str
    read_only: bool = True


@dataclass(frozen=True, slots=True)
class DockerRunResult:
    command: tuple[str, ...]
    container_name: str
    returncode: int
    stdout: str
    stderr: str
    wall_s: float
    timed_out: bool
    cancelled: bool
    termination_confirmed: bool


_ALIASES = {"frama-c": "framac-wp", "esbmc": "esbmc-z3"}
_ALIASES.update({f"lean4-{mode}": "lean4" for mode in ("real", "asymptotic", "scaling", "bv")})
_ASSETS = ("musl", "string_specs", "musl_specs")
_VERSION_PREFIX = {
    "veriplanner-lean-worker": r"VeriPlannerLeanWorker\s+",
    "frama-c": r"(?:Frama-C\s+)?", "cbmc": r"(?:CBMC version\s+)?",
    "coqc": r"The Coq Proof Assistant, version\s+", "coqchk": r"The Coq Proof Checker, version\s+",
    "esbmc": r"ESBMC version\s+", "gappa": r"Gappa\s+",
}
_TEXT = dict(text=True, encoding="utf-8", errors="replace")


class DockerRunner:
    def __init__(self, tools_config_path: str | Path | None = None):
        config = load_tools_config(tools_config_path)
        self.tools = config["tools"]
        self.assets = config["assets"]
        self.docker = config["docker"]["command"][0]
        self._poisoned = Event()  # shallow copies share the failure latch

    def _mount_arg(self, mount: MountSpec) -> str:
        source = normalize_host_path(mount.host_path)
        dest = PurePosixPath(mount.container_path)
        if not dest.is_absolute() or ".." in dest.parts:
            raise ValueError("container_path must be an absolute Linux path")
        if type(mount.read_only) is not bool:
            raise ValueError("read_only must be a boolean")
        fields = ["type=bind", f"source={source}", f"target={dest}"]
        if mount.read_only:
            fields.append("readonly")
        else:
            host = Path(source)
            for asset in self.assets.values():
                raw = str(asset.get("path", "")).strip()
                if not raw:
                    continue
                protected = Path(raw).resolve()
                if protected.exists():
                    protected = Path(normalize_host_path(protected))
                if host.is_relative_to(protected) or protected.is_relative_to(host):
                    raise ValueError(f"writable mount overlaps protected asset {protected}")
        line = io.StringIO()
        csv.writer(line).writerow(fields)
        return line.getvalue().rstrip("\r\n")

    def reservation(self, tool_name):
        entry = self.tools.get(_ALIASES.get(tool_name, tool_name))
        if entry is not None:
            return entry["cpu_slots"], entry["mem_mb"]
        return None

    def run(self, tool_name: str, args: Sequence[str] = (), *, mounts: Sequence[MountSpec] = (),
            cpu_slots: int | None = None, mem_mb: int | None = None, timeout_s: float | None = None,
            cancel_event: Event | None = None, version_probe: bool = False,
            fallback: bool = False) -> DockerRunResult:
        if self._poisoned.is_set():
            raise RuntimeError("Docker runner disabled after unconfirmed container termination")
        entry = self.tools[_ALIASES.get(tool_name, tool_name)]
        binding = entry["fallback"] if fallback else entry
        cpus = entry["cpu_slots"] if cpu_slots is None else cpu_slots
        memory = entry["mem_mb"] if mem_mb is None else mem_mb
        timeout = entry["timeout_s"] if timeout_s is None else timeout_s
        if type(cpus) is not int or cpus < 1 or type(memory) is not int or memory < 1:
            raise ValueError("cpu_slots and mem_mb must be positive integers")
        if not math.isfinite(timeout) or timeout < 0:
            raise ValueError("timeout_s must be finite and non-negative")
        budget = getattr(self, "budget", None)
        if budget is not None:
            with budget.admit(tool_name, cpus, memory, timeout, cancel_event) as remaining:
                return self._launch(entry, binding, cpus, memory, remaining, version_probe,
                                    args, mounts, cancel_event)
        return self._launch(entry, binding, cpus, memory, timeout, version_probe, args, mounts, cancel_event)

    def _launch(self, entry, binding, cpus, memory, timeout, version_probe, args, mounts, cancel_event):
        name = "veriplanner-" + uuid.uuid4().hex
        command = [self.docker, "run", "--rm", "--network", "none", "--name", name,
                   "--cpus", str(cpus), "--memory", f"{memory}m", "--entrypoint", binding["bin"]]
        for mount in mounts:
            command.extend(("--mount", self._mount_arg(mount)))
        from veriplanner.kernel.docker import pinned_image
        if self._poisoned.is_set():
            raise RuntimeError("unconfirmed container termination")
        image = binding["image"] if version_probe else pinned_image(binding["image"])
        command.extend((image, *entry["version_args" if version_probe else "default_args"], *args))

        start = time.monotonic()
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **_TEXT)
        output = None
        while True:
            remaining = start + timeout - time.monotonic()
            cancelled = cancel_event is not None and cancel_event.is_set()
            timed_out = remaining <= 0 and not cancelled
            if timed_out or cancelled:
                output = self._remove_and_reap(name, proc, output)
                break
            if output is not None:
                break
            try:
                output = proc.communicate(timeout=min(0.1, remaining))
            except subprocess.TimeoutExpired:
                continue
        stdout, stderr = output
        return DockerRunResult(tuple(command), name, proc.returncode, stdout, stderr,
                               time.monotonic() - start, timed_out, cancelled, True)

    def _remove_and_reap(self, name: str, proc: subprocess.Popen,
                         output: tuple[str, str] | None = None) -> tuple[str, str]:
        # Do not infer termination from an early "not found": docker run
        # can still be submitting the create request. Confirm after client exit.
        for i in range(3):
            try:
                removal = subprocess.run([self.docker, "rm", "-f", name], capture_output=True,
                                         timeout=2, **_TEXT)
                if output is None:
                    output = proc.communicate(timeout=0.3)
                if removal.returncode == 0 and removal.stdout.strip() == name:
                    return output
                listing = subprocess.run([self.docker, "ps", "-a", "--filter", f"name=^/{name}$",
                                          "--format", "{{.Names}}"], capture_output=True, timeout=2, **_TEXT)
                if listing.returncode == 0 and not listing.stdout.strip():
                    return output
            except (OSError, subprocess.TimeoutExpired):
                pass
            time.sleep(.05 * (i + 1))
        self._poisoned.set()
        try:
            proc.kill()
            proc.communicate(timeout=1)
        except (OSError, subprocess.TimeoutExpired):
            pass
        raise RuntimeError(f"unconfirmed container termination: {name}; runner disabled")

    def probe_tool(self, tool_name: str) -> dict:
        from veriplanner.kernel.docker import pinned_image
        entry = self.tools.get(_ALIASES.get(tool_name, tool_name))
        if entry is None:
            return {"ok": False, "error": f"missing tool binding for {tool_name}"}
        binding = entry
        try:
            expected = pinned_image(entry["image"])
            inspected = subprocess.run([self.docker,"image","inspect","--format","{{.Id}}",entry["image"]],
                                       timeout=8,capture_output=True, **_TEXT)
            if inspected.returncode or inspected.stdout.strip() != expected:
                return {"ok":False, "image":entry["image"],"expected_id":expected,
                        "error":"configured tag is absent or not bound to the reviewed image"}
            result = self.run(tool_name, version_probe=True, timeout_s=12)
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
            return {"ok": False, "image": binding["image"], "error": str(exc)}
        output = "\n".join((result.stdout, result.stderr))
        binary = PurePosixPath(binding["bin"]).name
        prefix = _VERSION_PREFIX.get(binary, re.escape(binary) + r"\s+")
        match = re.search(r"^" + prefix + r"(\d+(?:\.\d+)+)\b", output, re.M | re.I)
        version = match[1] if match else ""
        if tool_name == "exhaustive-oracle":
            version = result.stdout.strip() if re.fullmatch(r"\d+(?:\.\d+)+", result.stdout.strip()) else ""
        ok = result.returncode == 0 and not result.timed_out and bool(version)
        return {"ok": ok, "version": version, "image_id": expected, "image": binding["image"], "bin": binding["bin"],
                "command": result.command, "returncode": result.returncode, "stdout": result.stdout,
                "stderr": result.stderr, "wall_s": result.wall_s, "timed_out": result.timed_out}

    def doctor(self) -> dict:
        import z3
        tools = {name: self.probe_tool(name) for name in self.tools}
        tools["z3"] = {"ok": True, "version": z3.get_version_string(), "binding":"in-process"}
        assets = {}
        for name in dict.fromkeys((*_ASSETS, *self.assets)):
            asset = self.assets.get(name)
            if not asset:
                assets[name] = {"ok": False, "exists": False, "error": "missing asset binding"}
                continue
            raw_path = str(asset.get("path", "")).strip()
            read_only = asset.get("read_only") is True
            if not raw_path:
                assets[name] = {"ok": False, "path": "", "exists": False,
                                "read_only": read_only, "error": "asset path env var is not set"}
                continue
            exists = Path(raw_path).is_dir()
            assets[name] = {"ok": exists and read_only, "path": raw_path,
                            "exists": exists, "read_only": read_only}
        return {"ok": all(item["ok"] for item in tools.values()),
                "tools": tools, "optional_assets": assets}


NativeDockerRunner = DockerRunner
