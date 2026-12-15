"""Run and audit finite-domain harnesses using the pinned oracle runtime."""

from __future__ import annotations

import json
import shlex
from dataclasses import asdict
from pathlib import Path

from veriplanner.extensions import Result
from veriplanner.ir import sha256_file
from veriplanner.runtime.docker_runner import MountSpec
from veriplanner.support._c_source import digest as _digest
from veriplanner.translators.domains import _MAX_WORKERS, ABI, FLAGS, TOOL, ExhaustiveConfig
from veriplanner.translators.oracle import _lower_oracle

_HEADERS = ("oracle_runtime.h", "oracle_loop.h")
_HEADER_DIR = Path(__file__).resolve().parents[1] / "decomp" / "oracle"
# The two published pre-worker runtimes share the same point checker and loop.
# Match their actual bytes and regenerate the old harness when replaying them.
_LEGACY_RUNTIMES = {
    (
        "477c0727e98e1764d7348b66748b301affb982b7e37c778726d66c3804b70b8f",
        "d7b817a1d0e18692a773e9e63fa45824bf1a8484efe7d536b3e27dedfed6c238",
    ),
    (
        "a2762181ca721fcb2e9c91362a10f9d5d69a5cd90443837f3ba7a0cb0976acc2",
        "d7b817a1d0e18692a773e9e63fa45824bf1a8484efe7d536b3e27dedfed6c238",
    ),
}
# These published fork harnesses implemented only one- and two-worker profiles.
_TWO_WORKER_RUNTIMES = {
    (
        "a81c89e62ed73e5ac5b874ec64abfeeaf5859042e2f16ec7762db09dd7324a98",
        "30156a940b294ebac21b379f5423607c941518e0c309f889d0f5565800747741",
    ),
    (
        "13d112cf3a509f3ac59d9addd81ab5b11c0015871a258263f33a6364f5783947",
        "d29ba44f1dbc4686a4289990154f99c4bdb87328e1fa917d84bd15e8c2c666c2",
    ),
}


def _command(task):
    # The image ID pins the ABI and versions of the runtime libraries.
    cc = shlex.join(
        (
            "/usr/bin/gcc",
            *task.config.compiler_flags,
            "-I/work",
            "/work/harness.c",
            "-Wl,-l:libmpfr.so.6",
            "-Wl,-l:libgmp.so.10",
            "-lm",
            "-o",
            "/work/oracle",
        )
    )
    original = ""
    if task.original_code is not None:
        original = (
            shlex.join(
                ("/usr/bin/gcc", *task.config.compiler_flags, "-fsyntax-only", "/work/input_full.c")
            )
            + "\n"
        )
    return [
        "/bin/sh",
        "-ec",
        f"/usr/bin/gcc -dumpfullversion > /work/compiler.txt\n{original}{cc}\nexec /work/oracle",
    ]


def _verdict(log, cardinality):
    fields = [log.get(k) for k in ("checked_count", "violations", "undecided")]
    if any(type(x) is not int or x < 0 for x in fields):
        return "ERROR"
    checked, violations, undecided = fields
    if not 0 < checked <= cardinality or violations + undecided > checked:
        return "ERROR"
    if violations:
        return "DISPROVED" if isinstance(log.get("counterexample"), dict) else "ERROR"
    if "counterexample" not in log or log["counterexample"] is not None:
        return "ERROR"
    return "PROVED" if checked == cardinality and not undecided else "UNKNOWN"


def execute_oracle(task, directory, runner, timeout):
    directory.mkdir()
    (directory / "input.c").write_bytes(task.code.encode())
    if task.original_code is not None:
        (directory / "input_full.c").write_bytes(task.original_code.encode())
    (directory / "harness.c").write_bytes(task.harness.encode())
    for header in _HEADERS:
        (directory / header).write_bytes((_HEADER_DIR / header).read_bytes())
    cmd = _command(task)
    run = runner.run(
        TOOL,
        cmd[1:],
        mounts=[MountSpec(directory, "/work", False)],
        cpu_slots=min(task.config.workers, _MAX_WORKERS),
        timeout_s=timeout,
    )
    for stream in ("stdout", "stderr"):
        (directory / f"oracle.{stream}.log").write_bytes(getattr(run, stream).encode())
    try:
        result = json.loads(run.stdout)
    except ValueError:
        result = {}
    verdict = (
        "TIMEOUT"
        if run.timed_out or run.cancelled
        else "ERROR"
        if run.returncode or not run.termination_confirmed or not isinstance(result, dict)
        else _verdict(result, task.domain["total_cardinality"])
    )
    compiler = directory / "compiler.txt"
    binary = directory / "oracle"
    log = dict(
        tool=TOOL,
        verdict=verdict,
        domain=task.domain,
        oracle_kind=task.oracle_kind,
        source_sha256=_digest(task.code),
        harness_c_sha256=_digest(task.harness),
        compiled_bin_sha256=sha256_file(binary) if binary.is_file() else None,
        runtime_sha256={name: sha256_file(directory / name) for name in _HEADERS},
        compiler_version=compiler.read_text().strip() if compiler.is_file() else None,
        compiler_flags=list(task.config.compiler_flags),
        rounding_mode=task.config.rounding_mode,
        target_abi=ABI,
        config=asdict(task.config),
        command=list(run.command),
        returncode=run.returncode,
        timed_out=run.timed_out,
        cancelled=run.cancelled,
        termination_confirmed=run.termination_confirmed,
    )
    if isinstance(result, dict):
        log.update(
            {
                k: result[k]
                for k in (
                    "checked_count",
                    "violations",
                    "undecided",
                    "max_error_envelope",
                    "counterexample",
                )
                if k in result
            }
        )
    (directory / "execution.json").write_text(json.dumps(log, indent=2), encoding="utf-8")
    return verdict, json.dumps(result.get("counterexample")) if verdict == "DISPROVED" else run.stderr[
        -3000:
    ]


def audit_oracle(goal, folder, log):
    cfg = dict(log["config"])
    cfg["compiler_flags"] = tuple(cfg["compiler_flags"])
    runtime = {h: sha256_file(folder / h) for h in _HEADERS}
    if log.get("runtime_sha256") != runtime:
        raise ValueError("oracle arithmetic runtime digest mismatch")
    runtime_pair = tuple(runtime[h] for h in _HEADERS)
    legacy = "workers" not in cfg
    if legacy:
        if runtime_pair not in _LEGACY_RUNTIMES:
            raise ValueError("unrecognized historical oracle runtime")
        cfg["workers"] = 1
    task = _lower_oracle(goal, ExhaustiveConfig(**cfg), legacy=legacy)
    if runtime_pair in _TWO_WORKER_RUNTIMES and task.config.workers > 2:
        raise ValueError("worker count exceeds historical oracle runtime capacity")
    from veriplanner.kernel.docker import check_invocation

    cmd = _command(task)
    check_invocation(log.get("command"), folder, tool=TOOL, args=cmd[1:], cpus=task.config.workers)
    checks = dict(
        tool=TOOL,
        verdict="PROVED",
        domain=task.domain,
        oracle_kind=task.oracle_kind,
        source_sha256=_digest(task.code),
        harness_c_sha256=_digest(task.harness),
        compiled_bin_sha256=sha256_file(folder / "oracle"),
        compiler_version=(folder / "compiler.txt").read_text().strip(),
        compiler_flags=list(FLAGS),
        rounding_mode=task.config.rounding_mode,
        target_abi=ABI,
        returncode=0,
        timed_out=False,
        cancelled=False,
        termination_confirmed=True,
    )
    if any(log.get(k) != v for k, v in checks.items()) or not checks["compiler_version"]:
        raise ValueError("oracle evidence configuration mismatch")
    sources = {"input.c": task.code.encode(), "harness.c": task.harness.encode()}
    if task.original_code is not None:
        sources["input_full.c"] = task.original_code.encode()
    if not legacy and runtime_pair not in _TWO_WORKER_RUNTIMES:
        sources.update({h: (_HEADER_DIR / h).read_bytes() for h in _HEADERS})
    for name, expected in sources.items():
        if (folder / name).read_bytes() != expected:
            raise ValueError(f"oracle generated source mismatch: {name}")
    result = json.loads((folder / "oracle.stdout.log").read_bytes())
    if _verdict(result, task.domain["total_cardinality"]) != "PROVED" or any(
        result.get(name) != log.get(name)
        for name in ("checked_count", "violations", "undecided", "max_error_envelope", "counterexample")
    ):
        raise ValueError("oracle evidence is incomplete or has unresolved points")


def run(task, call):
    verdict, diagnostic = execute_oracle(task, call.directory, call.runner, call.timeout_s)
    return Result(verdict, diagnostic)


def check(evidence):
    audit_oracle(evidence.goal, evidence.folder, evidence.log)
    return True
