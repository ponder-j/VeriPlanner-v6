"""Manage the lifetime of shared Lean processes; no workers start during planning."""

from __future__ import annotations

from contextlib import contextmanager
from threading import Lock

_LEAN_POOLS = {}
_LEAN_POOL_LOCK = Lock()


def _docker_lean_pool(docker):
    from veriplanner.decomp.lean4_worker import Lean4WorkerPool, default_pool

    if docker == default_pool.docker:
        return default_pool
    with _LEAN_POOL_LOCK:
        if docker not in _LEAN_POOLS:
            _LEAN_POOLS[docker] = Lean4WorkerPool(docker)
        return _LEAN_POOLS[docker]


def _lean_pool(runner):
    from veriplanner.decomp.lean4_worker import default_pool

    while runner is not None:
        if (pool := getattr(runner, "lean4_pool", None)) is not None:
            return pool
        if callable(getattr(runner, "query", None)):
            return runner
        if not hasattr(runner, "runner"):
            return _docker_lean_pool(runner.docker) if hasattr(runner, "docker") else None
        runner = runner.runner
    return default_pool


@contextmanager
def session(runner):
    from veriplanner.decomp.lean4_worker import Lean4WorkerPool

    with Lean4WorkerPool(runner.docker) as pool:
        runner.lean4_pool = pool
        pool.budget = runner.budget
        yield


def render(goal, statement, recipe, options):
    from veriplanner.decomp.lean4_backend import HEADER, MODES, LeanTask
    from veriplanner.tactics.lean import render_lean

    mode = MODES[options.tool]
    return LeanTask(mode, HEADER + render_lean(statement, goal, mode, recipe), recipe)


def run(task, call):
    from veriplanner.decomp.lean4_backend import execute_lean4
    from veriplanner.extensions import Result, Unsupported

    pool = _lean_pool(call.runner)
    if pool is None:
        raise Unsupported("Lean requires a worker pool or Docker runner")
    verdict, diagnostic = execute_lean4(
        task, call.directory, pool, call.timeout_s, cancel_event=call.cancel
    )
    return Result(verdict, diagnostic)


def check(evidence):
    import shutil
    from pathlib import Path

    from veriplanner.decomp.musl_prep import tools_config

    node, folder, log, r = evidence.node, evidence.folder, evidence.log, evidence.receipt
    from veriplanner.decomp.lean4_backend import audit_lean4

    argv = log.get("command")
    if isinstance(argv, list) and argv and isinstance(argv[0], str) and argv[0] != "docker":
        configured = tools_config()["docker"]["command"][0]
        resolved = shutil.which(argv[0])
        if argv[0] == configured or (
            resolved and shutil.which("docker") and Path(resolved).samefile(shutil.which("docker"))
        ):
            log = log | {"command": ["docker", *argv[1:]]}
    audit_lean4(node.goal, folder, log, r.tool)
    return True
