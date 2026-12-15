"""Scheduling checks with exact event streams, no solver processes."""

import pytest

from veriplanner.ir import ExecutionState, ProofPlan, ProofRoute, VerificationProblem
from veriplanner.planner.survival_cost import (
    KaplanMeierEstimator,
    SurvivalCostModel,
    SurvivalObservation,
    observations_from_events,
)
from veriplanner.scheduler.policy import ALL_POLICIES, POLICIES, Policy

SMT = "esbmc-bitwuzla"
LEAN = "lean4-bv"
WP = "framac-wp"


def leaf(target, tool=SMT, tactic="default"):
    return ProofRoute(target, "verify", tool=tool, tactic=tactic)


def graph(*routes, roots=("entry",), gates=None):
    spec = VerificationProblem("file.c", {}, (), {})
    return ProofPlan(spec, {k: k for k in roots}, {}, list(routes), {}, gates or {}, [])


def event(verdict, time=4.0, tool=SMT, **extra):
    return {
        "action": "verify",
        "tool": tool,
        "tactic": "default",
        "verdict": verdict,
        "wall_s": time,
        **extra,
    }


def test_policy_registry_keeps_old_protocol_and_requires_explicit_speculation():
    assert POLICIES == ("sequential", "parallel", "adaptive")
    assert ALL_POLICIES == (*POLICIES, "static")
    with pytest.raises(ValueError):
        Policy("static", speculate=True)
    with pytest.raises(ValueError):
        Policy("sequential", model=SurvivalCostModel(), family_id="fresh")


def test_censoring_has_only_genuine_exposure_and_endpoints():
    events = [
        event("PROVED", 1),
        event("TIMEOUT", 4, timeout_s=2),
        event("DISPROVED"),
        event("UNCLOSED"),
        event("UNKNOWN"),
        event("REJECTED"),
        event("ERROR"),
        event("UNSUPPORTED"),
        event("CANCELLED"),
        event("PROVED", action="error_decomp"),
        event("PROVED", action="partition_join"),
    ]
    assert list(observations_from_events(events, "held-out")) == [
        SurvivalObservation(SMT, "default", "held-out", 1, True),
        SurvivalObservation(SMT, "default", "held-out", 2, False),
    ]


def test_heldout_curve_is_reproducible_and_not_modified_by_sessions(tmp_path):
    profile = SurvivalCostModel().fit(
        observations_from_events([event("PROVED", 2), event("TIMEOUT", 2)], "training"),
        exclude_families=["validation"],
    )
    path = tmp_path / "profile.json"
    profile.save_profile(path)
    model = SurvivalCostModel.load_profile(path)
    with pytest.raises(ValueError, match="held out"):
        model.estimator(SMT, "default", family_id="training")
    curve = model.estimator(SMT, "default", family_id="validation")
    assert curve.completion_probability(2) == 0.5
    assert curve.restricted_mean(3) == 2.5
    # Both observations at t=2 are still at risk before their tied exits.
    adjusted = curve.updated(observations_from_events([event("PROVED", 1)], "validation"))
    assert adjusted.completion_probability(2) == pytest.approx(2 / 3)
    assert curve.completion_probability(2) == 0.5
    policy = Policy("adaptive", model=model, family_id="validation")
    p = graph(leaf("entry"))
    (a,) = policy.select(p, ExecutionState(), 3, 1)
    (b,) = policy.select(p, ExecutionState(events=[event("PROVED", 1)]), 3, 1)
    assert b.estimate_s < a.estimate_s
    assert policy.select(p, ExecutionState(), 3, 1) == [a]


def test_censor_only_curve_does_not_manufacture_a_success():
    km = KaplanMeierEstimator(observations_from_events([event("TIMEOUT", 3)], "online"))
    assert km.completion_probability(15) == 0
    assert km.restricted_mean(15) == 15
    assert km.cost_per_completion(15, 1) == 4
    assert km.cost_per_completion(2, 1) == 3


@pytest.mark.parametrize(
    "verdict", ["TIMEOUT", "UNCLOSED", "ERROR", "REJECTED", "UNSUPPORTED", "UNKNOWN"]
)
def test_static_keeps_prior_while_failed_attempts_change_adaptive_ranking(verdict):
    p = graph(leaf("entry"), leaf("entry", LEAN))
    previous = ExecutionState(events=[event(verdict)])
    (a,) = Policy("adaptive").select(p, previous, 30, 2)
    (b,) = Policy("static").select(p, previous, 30, 2)
    assert a.route.tool == LEAN and b.route.tool == SMT
    assert b.estimate_s == Policy.priors[SMT]
    assert Policy("adaptive").select(p, ExecutionState(), 30, 2) == [b]


@pytest.mark.parametrize("verdict", ["CANCELLED", "DISPROVED"])
def test_cancellation_and_counterexamples_are_not_timing_failures(verdict):
    p = graph(leaf("entry"), leaf("entry", LEAN))
    previous = ExecutionState(events=[event(verdict)])
    (a,) = Policy("adaptive").select(p, previous, 30, 2)
    assert a.route.tool == SMT and a.estimate_s == Policy.priors[SMT]


@pytest.mark.parametrize("name", ["adaptive", "static"])
@pytest.mark.parametrize("rule", ["seq", "while", "consequence"])
def test_z3_gate_withholds_otherwise_ready_jobs_even_during_check(name, rule):
    gate = leaf("logic", "z3")
    slow = leaf("slow")
    parent = ProofRoute("entry", rule, ("logic", "slow"))
    p = graph(parent, slow, gate)
    state = ExecutionState()
    policy = Policy(name)
    assert [d.route for d in policy.select(p, state, 30, 3)] == [gate]
    assert len(Policy(name, z3_first=False).select(p, state, 30, 3)) == 2
    state.running[gate.id] = gate
    state.attempted.add(gate.id)
    assert policy.select(p, state, 30, 2) == []
    state.running.clear()
    state.refuted.add(gate.target)
    assert policy.select(p, state, 30, 3) == []
    state.refuted.clear()
    state.proofs[gate.target] = object()
    assert [d.route for d in policy.select(p, state, 30, 3)] == [slow]


def test_nested_loop_gate_prevents_speculative_suffix():
    p = graph(
        ProofRoute("entry", "seq", ("loop", "suffix")),
        ProofRoute("loop", "while", ("init", "step", "exit")),
        leaf("init", "z3"),
        leaf("step"),
        leaf("exit", "z3"),
        leaf("suffix"),
    )
    batch = Policy("adaptive", speculate=True).select(p, ExecutionState(), 30, 4)
    assert {d.route.target for d in batch} == {"init", "exit"}


def test_coverage_cost_is_charged_once_not_on_every_cell():
    # The partition takes 1 second of cover plus 1.35 seconds of cell work.
    # Counting the same cover on each cell too would select WP (2.4s).
    p = graph(
        ProofRoute("entry", "partition_join", ("cover", "left", "right"), {"logic_count": 1}),
        leaf("cover"),
        leaf("left"),
        leaf("right"),
        leaf("entry", WP),
        gates={"left": ("cover",), "right": ("cover",)},
    )
    (first,) = Policy("adaptive").select(p, ExecutionState(), 30, 3)
    assert first.route.target == "cover"
    p.routes[-1] = leaf("entry", LEAN)  # 1.8 seconds beats 1 + 1.35.
    (first,) = Policy("static").select(p, ExecutionState(), 30, 3)
    assert first.route.target == "entry" and first.route.tool == LEAN


def test_optional_race_uses_only_spare_capacity_and_caps_its_slice():
    main, backup, expensive = leaf("entry"), leaf("entry", LEAN), leaf("entry", WP)
    p = graph(main, backup, expensive)
    policy = Policy("adaptive", speculate=True)
    state = ExecutionState()
    selected = policy.select(p, state, 30, 3)
    assert [r.route for r in selected] == [main, backup]
    assert selected[-1].seconds == 3
    assert len(policy.select(p, state, 30, 1)) == 1
    assert len(policy.select(p, state, 3, 3)) == 1
    assert len(policy.select(graph(main, expensive), state, 30, 3)) == 1
    state.running = {main.id: main}
    state.attempted = {main.id}
    assert policy.select(p, state, 8, 1)[0].seconds == 2
    state.events = [event("ERROR")]
    assert Policy("adaptive").select(p, state, 30, 2) == []
    state.running[backup.id] = backup
    state.attempted.add(backup.id)
    assert policy.select(p, state, 30, 1) == []


def test_never_race_lean_modes_on_one_worker():
    p = graph(leaf("entry", LEAN), leaf("entry", LEAN, "bv_decide"), leaf("entry", "lean4-real"))
    assert len(Policy("adaptive", speculate=True).select(p, ExecutionState(), 30, 4)) == 1
