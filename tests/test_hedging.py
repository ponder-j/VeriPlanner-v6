"""Resource, feedback, and event-loop invariants. No live tools or wall-time sleeps."""

from contextlib import nullcontext
from types import SimpleNamespace

import pytest

from veriplanner.backends.execute import Outcome
from veriplanner.engine import session
from veriplanner.ir import ExecutionState, ProofPlan, ProofRoute, VerificationProblem
from veriplanner.planner.context import ContextModel, features, similarity
from veriplanner.planner.survival_cost import (
    KaplanMeierEstimator,
    SurvivalCostModel,
    SurvivalObservation,
    observations_from_events,
)
from veriplanner.scheduler.hedging import review_delay
from veriplanner.scheduler.policy import Policy

FIRST = "esbmc-bitwuzla"
SECOND = "framac-wp"


def graph(tools=(FIRST, SECOND), roots=("root",)):
    problem = VerificationProblem("sample.c", {}, (), {})
    routes = [ProofRoute(k, "verify", tool=t) for k in roots for t in tools]
    return ProofPlan(problem, {k: k for k in roots}, dict.fromkeys(roots), routes, {}, {}, [])


def state(slots=2, memory=4096):
    return ExecutionState(
        resource_limits=(slots, memory), reservations={FIRST: (1, 2048), SECOND: (1, 2048)}
    )


@pytest.mark.parametrize("slots,memory,timed", [(1, 4096, False), (2, 2048, False), (2, 4096, True)])
def test_timer_requires_a_feasible_pair(slots, memory, timed):
    p = graph()
    s = state(slots, memory)
    (primary,) = Policy("adaptive").select(p, s, 6, slots)
    assert primary.route == p.routes[0]
    assert primary.review_after_s == (1.0 if timed else None)
    assert Policy("static").select(p, s, 6, slots)[0].review_after_s is None
    s.reservations.clear()
    assert Policy("adaptive").select(p, s, 6, slots)[0].review_after_s is None


def test_timer_never_competes_for_one_shared_worker_or_cheap_gate():
    for tools in [("lean4-bv", "lean4-real"), ("z3", FIRST)]:
        p = graph(tools)
        s = state()
        s.reservations = {tool: (1, 100) for tool in tools}
        (primary,) = Policy("adaptive").select(p, s, 6, 2)
        assert primary.review_after_s is None


def test_other_work_has_priority_and_only_one_extra_attempt_can_run():
    p = graph(roots=("a", "b"))
    s = state(4, 8192)
    first, backup, next_primary, _ = p.routes
    policy = Policy("adaptive")
    s.attempted.add(first.id)
    s.running[first.id] = first
    s.review_due[first.id] = 1.0
    assert policy.select(p, s, 5, 1)[0].route == next_primary
    s.attempted.add(next_primary.id)
    s.running[next_primary.id] = next_primary
    s.review_due[next_primary.id] = 1.0
    (extra,) = policy.select(p, s, 5, 2)
    assert extra.route == backup and extra.backup_for == first.id
    s.running[backup.id] = backup
    s.attempted.add(backup.id)
    assert not policy.select(p, s, 5, 1)


def test_observed_tail_only_and_censored_tail_falls_back_to_prior():
    sample = SurvivalObservation(FIRST, "default", "train", 0.4, True)
    censor = SurvivalObservation(FIRST, "default", "train", 1.0, False)
    a = KaplanMeierEstimator([sample])
    b = KaplanMeierEstimator([sample, censor])
    assert a.completion_quantile(0.9) == 0.4
    assert b.completion_quantile(0.9) is None
    assert b.completion_quantile(0.5) == 0.4
    assert review_delay(a, 1, 3, 6) == pytest.approx(0.46)
    assert review_delay(b, 1, 3, 6) == 1
    assert review_delay(b, 1, 1, 1.8) == pytest.approx(0.6)
    assert review_delay(b, 1, 0.02, 0.02) is None
    with pytest.raises(ValueError):
        a.completion_quantile(1.01)


def test_context_ignores_names_and_literals_and_has_no_global_fallback():
    key = features("return x * 5;", "", "x <= 42")
    assert key == features("/* & */ return y * 2;", "", "z <= 30")
    other = features("return u & 5;", "", "v > 2")
    assert similarity(key, other) == 0
    sample = SurvivalObservation(FIRST, "default", "train", 0.4, True)
    model = ContextModel(
        SurvivalCostModel().fit([sample]),
        [
            dict(
                features=dict(key),
                tool=FIRST,
                cluster_key="default",
                family_id="train",
                elapsed_s=0.4,
                event_observed=True,
            )
        ],
    )
    assert model.estimator(FIRST, "default", family_id="new", context=key).has_observations
    assert not model.estimator(FIRST, "default", family_id="new", context=other).has_observations
    with pytest.raises(ValueError, match="held out"):
        model.estimator(FIRST, "default", family_id="train", context=other)


def test_unrelated_failure_does_not_demote_an_entire_backend():
    p = graph()
    s = state()
    p.goals = {
        "root": SimpleNamespace(body="return x*y;", normal_post="", return_post=""),
        "bad": SimpleNamespace(body="return x+y;", normal_post="", return_post=""),
    }
    s.events.append(
        dict(action="verify", tool=FIRST, tactic="default", target="bad", verdict="TIMEOUT", wall_s=5)
    )
    assert Policy("adaptive").select(p, s, 10, 2)[0].route.tool == FIRST
    p.goals["bad"] = p.goals["root"]
    assert Policy("adaptive").select(p, s, 10, 2)[0].route.tool == SECOND


def test_frozen_and_live_use_same_model_only_live_reacts():
    model = SurvivalCostModel().fit([SurvivalObservation(FIRST, "default", "train", 0.55, True)])
    fixed = Policy("adaptive", model=model, family_id="test", frozen=True)
    live = Policy("adaptive", model=model, family_id="test")
    p, s = graph(), state()
    first = fixed.select(p, s, 8, 2)[0]
    assert first.review_after_s is None
    assert live.select(p, s, 8, 2)[0].estimate_s == first.estimate_s
    s.events.append(dict(action="verify", tool=FIRST, tactic="default", verdict="TIMEOUT", wall_s=3))
    assert fixed.select(p, s, 8, 2)[0] == first
    assert live.select(p, s, 8, 2)[0].route.tool == SECOND


def simulated(monkeypatch, tmp_path, durations, policy="adaptive"):
    """Advance a deterministic clock to each actual wait deadline or completion."""
    now = [0.0]

    def submit(ctx, fn, route, *_):
        start = now[0]
        end = start + durations[route.tool]

        class Future:
            def result(self):
                return Outcome("PROVED", object()), start, min(end, now[0])

        future = Future()
        future.end = end
        return future

    def wait(jobs, *, timeout, return_when):
        assert timeout > 0, "scheduler busy loop"
        now[0] = min(now[0] + timeout, min(f.end for f in jobs))
        return {f for f in jobs if now[0] >= f.end}, set()

    monkeypatch.setattr(
        session, "ThreadPoolExecutor", lambda **kw: nullcontext(SimpleNamespace(submit=submit))
    )
    monkeypatch.setattr(session, "wait", wait)
    monkeypatch.setattr(session, "perf_counter", lambda: now[0])
    monkeypatch.setattr(session, "check", lambda *a: None)
    p = graph(tuple(durations))
    runner = SimpleNamespace(deadline=6.0, reservation=lambda tool: (1, 2048))
    return session.search(p, policy, runner, session.Limits(6, 2, 4096), tmp_path)


def test_timer_fires_without_completion_and_loser_is_not_a_timeout(monkeypatch, tmp_path):
    s, verdict = simulated(monkeypatch, tmp_path, {FIRST: 2.9, SECOND: 1.1})
    assert verdict == "PROVED" and s.selections == 2
    backup, cancelled = s.events
    assert backup["tool"] == SECOND and backup["backup_for"] == cancelled["route"]
    assert backup["started_s"] == cancelled["review_after_s"] == 1
    assert cancelled["verdict"] == "CANCELLED"
    assert [o.tool for o in observations_from_events(s.events, "test")] == [SECOND]


@pytest.mark.parametrize("policy,wall", [("adaptive", 0.4), ("static", 2.9)])
def test_no_redundant_dispatch(monkeypatch, tmp_path, policy, wall):
    s, verdict = simulated(monkeypatch, tmp_path, {FIRST: wall, SECOND: 1.1}, policy)
    assert verdict == "PROVED" and s.selections == 1
    assert len(s.events) == 1 and s.events[0]["wall_s"] == wall


def test_global_deadline_is_censored_even_when_worker_is_stopped(monkeypatch, tmp_path):
    s, verdict = simulated(monkeypatch, tmp_path, {FIRST: 10})
    assert verdict == "TIMEOUT" and s.events[0]["verdict"] == "TIMEOUT"
    (sample,) = observations_from_events(s.events, "test")
    assert not sample.event_observed and sample.elapsed_s == 6


def test_selective_uses_observed_completion_time_before_starting_a_backup():
    from veriplanner.scheduler.hedging import calibrated_window

    sample = SurvivalObservation(FIRST, "default", "train", 1.0, True)
    censor = SurvivalObservation(FIRST, "default", "train", 1.5, False)
    # One event or no observed 90th percentile is insufficient.
    for samples in ([sample], [sample, sample, censor]):
        curve = KaplanMeierEstimator(samples)
        assert calibrated_window(curve, 1, 1.1, 2.2) == (1.1, 2.2 / 3)
    curve = KaplanMeierEstimator([sample, sample])
    assert calibrated_window(curve, 1, 1.1, 2.2) == pytest.approx((1.4, 1.15))
    assert calibrated_window(curve, 1, 1, 1) == (1, None)
    assert calibrated_window(curve, 1, 3, 6) == (3, 1.15)
