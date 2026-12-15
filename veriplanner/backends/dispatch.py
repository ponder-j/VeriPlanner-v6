"""Backend-neutral probe, execution and evidence capture for one leaf."""

from __future__ import annotations

import json
import math
import tempfile
from dataclasses import replace
from pathlib import Path
from time import perf_counter
from uuid import uuid4

from veriplanner.extensions import Invocation, Options, Result, current_catalog, default_catalog
from veriplanner.ir import sha256_file
from veriplanner.kernel.goals import _has_loop_annotations
from veriplanner.kernel.proof import ProofNode, Receipt, _goal_digest
from veriplanner.support._c_source import Unsupported, output_path
from veriplanner.tactics import recipe_for, use_tactic


def _prepare(goal, options):
    catalog = current_catalog()
    backend = catalog.backend(options.tool)
    if _has_loop_annotations(goal) and options.tool != "framac-wp":
        raise Unsupported("source loop annotations require full WP checks")
    if options.oracle_config is not None and "oracle-config" not in backend.capabilities:
        raise ValueError("oracle_config is limited to the exhaustive backend")
    wp = options.wp_goal_timeout
    if wp is not None and ("wp-timeout" not in backend.capabilities or type(wp) is not int or wp < 1):
        raise ValueError("a per-goal timeout requires Frama-C WP and positive whole seconds")
    statement = catalog.translators[backend.translator].lower(goal, options)
    recipe = recipe_for(options.tool, goal, statement=statement)
    args = {"recipe": recipe.manifest()} if recipe else {}
    if options.tool not in default_catalog().backends:
        args["adapter"] = catalog.manifest(options.tool)
    if not options.planning and backend.render:
        statement = backend.render(goal, statement, recipe, options)
    return backend, statement, args


def probe(goal, tool, tactic="default"):
    """Return serializable route metadata. No runner or receipt is available here."""
    with use_tactic(tool, tactic):
        return _prepare(goal, Options(tool, planning=True))[2]


def tool_preconditions(goal, tool):
    _prepare(goal, Options(tool))
    return True


def lower_goal_to_task(goal, tool):
    """Compatibility view: native C task, prover script, SMT query or oracle task."""
    from veriplanner.translators.native import NativeInput

    _, task, _ = _prepare(goal, Options(tool))
    return task.source if isinstance(task, NativeInput) else task


def _external_result(result, folder, adapter):
    if result.verdict not in {"PROVED", "UNCLOSED", "UNKNOWN", "TIMEOUT", "ERROR", "UNSUPPORTED"}:
        # A refutation also needs a checked witness. A new producer cannot
        # short-circuit competitors by claiming an unchecked counterexample.
        raise ValueError("unsupported extension verdict")
    if type(result.evidence) is not dict:
        raise ValueError("external backends must supply a JSON evidence object")
    if result.evidence.keys() & {"adapter", "tool", "verdict"}:
        raise ValueError("evidence contains reserved fields")
    log = dict(result.evidence, adapter=adapter, tool=adapter["backend"], verdict=result.verdict)
    (folder / "execution.json").write_text(
        json.dumps(log, allow_nan=False, sort_keys=True), encoding="utf-8"
    )


def verify_goal(
    goal,
    tool,
    *,
    log_dir=None,
    runner=None,
    timeout_s=60,
    oracle_config=None,
    wp_goal_timeout=None,
    limits=None,
    expected=None,
):
    if not math.isfinite(timeout_s) or timeout_s <= 0:
        raise ValueError("expected a positive finite budget")
    options = Options(
        tool,
        executing=True,
        oracle_config=oracle_config,
        wp_goal_timeout=wp_goal_timeout,
        max_points=getattr(limits, "max_points", None),
        workers=getattr(limits, "max_slots", 1),
    )
    backend, task, args = _prepare(goal, options)
    if expected is not None and args != expected:
        raise ValueError("strategy or backend binding changed since planning")
    if runner is None:
        from veriplanner.runtime.docker_runner import NativeDockerRunner

        runner = NativeDockerRunner()
    timeout_s = min(timeout_s, getattr(runner, "deadline", math.inf) - perf_counter())
    if timeout_s <= 0:
        raise TimeoutError(f"global wall-clock budget exhausted before {tool}")
    root = output_path(log_dir or Path(tempfile.gettempdir()) / "veriplanner-leaves")
    root.mkdir(parents=True, exist_ok=True)
    directory = root / uuid4().hex
    if progress := getattr(runner, "progress", None):
        progress.tool(root, tool)
    binding = {"tool": tool}
    if "adapter" in args:
        directory.mkdir()
        binding["adapter"] = args["adapter"]
    invocation = Invocation(tool, directory, runner, timeout_s, wp_goal_timeout)
    budget = getattr(runner, "budget", None)
    if backend.reservation is not None and budget:
        with budget.admit(tool, *backend.reservation, timeout_s, invocation.cancel) as seconds:
            result = backend.run(task, replace(invocation, timeout_s=seconds))
    else:
        result = backend.run(task, invocation)
    if not isinstance(result, Result) or not isinstance(result.diagnostic, str):
        raise TypeError("backend must return Result with a diagnostic string")
    if "adapter" in args:
        _external_result(result, directory, args["adapter"])
    files = {p.name: sha256_file(p) for p in directory.iterdir() if p.is_file()}
    receipt = Receipt(
        tool,
        result.verdict,
        _goal_digest(goal),
        timeout_s,
        str(directory),
        files,
        result.diagnostic,
        wp_goal_timeout,
    )
    return ProofNode(goal, "verify", arguments=binding, receipt=receipt)
