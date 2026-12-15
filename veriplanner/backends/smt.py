"""Execute and independently recheck a solver query."""

from __future__ import annotations

import json
from time import perf_counter

import z3

from veriplanner.extensions import Result


def _solve(query, timeout_s):
    solver = z3.Solver(ctx=z3.Context())
    solver.from_string(query)
    solver.set(timeout=max(1, int(timeout_s * 1000)))
    result = solver.check()
    diagnostic = (
        str(solver.model())
        if result == z3.sat
        else solver.reason_unknown()
        if result == z3.unknown
        else ""
    )
    return result, diagnostic


def run_smt(task, invocation):
    runner, directory, timeout_s = invocation.runner, invocation.directory, invocation.timeout_s
    tool = invocation.tool
    started = perf_counter()
    directory.mkdir()
    (directory / "input.smt2").write_bytes(task.encode())
    budget = getattr(runner, "budget", None)
    if budget is None:
        result, diagnostic = _solve(task, timeout_s)
    else:

        def solve(remaining):
            with budget.admit("z3", 1, 0, remaining) as seconds:
                return _solve(task, seconds)

        result, diagnostic = budget.shared(
            "z3", (z3.get_version_string(), task), timeout_s, solve, lambda value: value[0] == z3.unsat
        )
    abstract = "(declare-fun vp_memory_" in task
    verdict = (
        "PROVED"
        if result == z3.unsat
        else "DISPROVED"
        if result == z3.sat and not abstract
        else "UNKNOWN"
    )
    log = dict(
        tool=tool,
        version=z3.get_version_string(),
        result=str(result),
        diagnostic=diagnostic,
        wall_s=perf_counter() - started,
    )
    (directory / "execution.json").write_bytes(json.dumps(log).encode())

    return Result(verdict, diagnostic)


def check(evidence):
    """Rebuild the canonical query from the original goal, independently of the producer."""
    from veriplanner.translators.smtlib import lower_smtlib

    task = lower_smtlib(evidence.goal)
    log, folder, replayed_smt = evidence.log, evidence.folder, evidence.replayed_smt
    recorded = (folder / "input.smt2").read_bytes()
    if (
        log.get("tool") != evidence.receipt.tool
        or log.get("result") != "unsat"
        or recorded != task.encode()
    ):
        raise ValueError("Z3 evidence does not match the implication")
    # Always check the goal, bytes and receipt, even for repeated obligations.
    # Within one independent replay only the solver call is shared.
    if replayed_smt is None or task not in replayed_smt:
        if _solve(task, 60)[0] != z3.unsat:
            raise ValueError("Z3 implication failed replay")
        if replayed_smt is not None:
            replayed_smt.add(task)
    return True
