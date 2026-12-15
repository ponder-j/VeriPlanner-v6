"""All user-facing interfaces enter this module. No adapter chooses a solver."""

from dataclasses import asdict
from pathlib import Path
from tempfile import mkdtemp
from time import perf_counter

from veriplanner.evidence.replay import replay, save_proofs
from veriplanner.frontend.problem import prepare, problem
from veriplanner.ir.proof import ProofPlan, read_json, write_json
from veriplanner.planner.build import build, restore, validate
from veriplanner.planner.calibration import policy_for
from veriplanner.runtime.capacity import resolve
from veriplanner.support._c_source import output_path

from .session import Limits, create_runner, search


def _folder(out):
    location = output_path(out or ".tmp/runs")
    location.mkdir(parents=True, exist_ok=True)
    return Path(mkdtemp(prefix="v6-", dir=location)).resolve()


def plan(source, *, out=None, budget_s=60, max_slots=None, max_mem_mb=None, **kwargs):
    spec = problem(source, **kwargs)
    validate(spec)
    limits = Limits(budget_s, *resolve(max_slots, max_mem_mb))
    runner = create_runner(limits, perf_counter())
    records = prepare(spec, _folder(out) if spec.frontend != "source" else None, runner, budget_s)
    return build(spec, records)


def run(
    candidate,
    *,
    out=None,
    scheduler=None,
    cost_profile=None,
    family=None,
    speculate=False,
    z3_first=True,
    budget_s=60,
    max_slots=None,
    max_mem_mb=None,
    max_points=1 << 25,
):
    limits = Limits(budget_s, *resolve(max_slots, max_mem_mb), max_points)
    start = perf_counter()
    runner = create_runner(limits, start)
    document = candidate.to_dict() if isinstance(candidate, ProofPlan) else read_json(candidate)
    graph = restore(document)
    return _execute(
        graph, _folder(out), scheduler, runner, limits, start, cost_profile, family, speculate, z3_first
    )


def _execute(graph, folder, scheduler, runner, limits, start, cost_profile, family, speculate, z3_first):
    if scheduler is None:
        scheduler = "adaptive" if cost_profile or speculate else "auto"
    policy, settings = policy_for(
        scheduler,
        graph.problem,
        cost_profile=cost_profile,
        family=family,
        speculate=speculate,
        z3_first=z3_first,
    )
    planned = perf_counter()
    graph.save(folder / "plan.json")
    state, verdict = search(graph, policy, runner, limits, folder)
    search_s = perf_counter() - planned
    write_json(folder / "schedule.json", state.events)
    audited = False
    error = None
    if verdict == "PROVED":
        try:
            save_proofs(graph, state, folder)
            audited = replay(folder, source=graph.problem.source)
        except (OSError, RuntimeError, KeyError, ValueError, TypeError) as exc:
            verdict = "ERROR"
            error = str(exc)
    result = dict(
        version=6,
        directory=str(folder),
        verdict=verdict,
        audit_ok=audited,
        plan_id=graph.fingerprint(),
        scheduler=scheduler if isinstance(scheduler, str) else type(scheduler).__name__,
        policy_options=settings,
        limits=asdict(limits),
        attempts=len(state.events),
        selection_s=state.selection_s,
        selections=state.selections,
        goals=len(graph.goals),
        routes=len(graph.routes),
        execution=runner.budget.snapshot(),
        roots={
            name: state.proofs[k].tactic if k in state.proofs else None
            for name, k in graph.roots.items()
        },
        plan_s=planned - start,
        search_s=search_s,
        replay_s=perf_counter() - planned - search_s,
        wall_s=perf_counter() - start,
    )
    if error is not None:
        result["diagnostic"] = error
    write_json(folder / "verification.json", result)
    return result


def verify(
    source,
    *,
    out=None,
    scheduler=None,
    cost_profile=None,
    family=None,
    speculate=False,
    z3_first=True,
    budget_s=60,
    max_slots=None,
    max_mem_mb=None,
    max_points=1 << 25,
    **kwargs,
):
    limits = Limits(budget_s, *resolve(max_slots, max_mem_mb), max_points)
    start = perf_counter()
    spec = problem(source, **kwargs)
    validate(spec)
    runner = create_runner(limits, start)
    folder = _folder(out)
    records = prepare(spec, folder / "frontend", runner, budget_s)
    graph = build(spec, records)
    return _execute(
        graph, folder, scheduler, runner, limits, start, cost_profile, family, speculate, z3_first
    )
