"""Pure scheduling decisions. Only nodes still reachable from an open root compete."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from typing import Protocol

from veriplanner.extensions import current_catalog
from veriplanner.ir.proof import ExecutionState, ProofPlan, ProofRoute

from .frontier import Frontier
from .hedging import fits, primary_window
from .ranking import ranker
from .shared import serial_admission, shared_choices

POLICIES = ("sequential", "parallel", "adaptive")
ALL_POLICIES = (*POLICIES, "static")
_GATE_RULES = frozenset(("seq", "while", "consequence"))


@dataclass(frozen=True)
class Dispatch:
    route: ProofRoute
    seconds: float
    estimate_s: float | None = None
    consumers: int = 0
    review_after_s: float | None = None
    backup_for: str | None = None
    decision: dict | None = None


class SchedulingPolicy(Protocol):
    def select(
        self, plan: ProofPlan, state: ExecutionState, remaining: float, capacity: int
    ) -> list[Dispatch]: ...


def _admissible(jobs, state, capacity):
    """Pack known reservations before dispatch. The runner still enforces limits."""
    slots, memory = state.resource_limits
    for r in state.running.values():
        cpu, ram = state.reservations.get(r.tool, (0, 0))
        slots, memory = slots - cpu, memory - ram
    pending = []
    for r, count in jobs:
        cpu, ram = state.reservations.get(r.tool, (0, 0))
        if r.action == "verify" and (cpu > slots or ram > memory):
            continue
        pending.append((r, count))
        slots, memory = slots - cpu, memory - ram
        if len(pending) == capacity:
            break
    return pending


def _recover(jobs, state, choices, trace, capacity, backends):
    """Spend otherwise idle slots after a timeout on the last unresolved leaf.

    Do not race several scripts on one backend, occupy a shared worker twice,
    or start extra attempts while another independent subgoal needs service.
    """
    if (
        not state.resource_limits
        or capacity < 2
        or state.running
        or len(jobs) != 1
        or trace.get("leaves") != 1
    ):
        return ()
    primary = jobs[0][0]
    if primary.tool not in state.reservations:
        return ()
    if primary.action != "verify" or not any(
        e["target"] == primary.target and e["verdict"] == "TIMEOUT" for e in state.events
    ):
        return ()
    options = choices(primary.target)
    if any(r.action != "verify" for _, r in options):
        return ()
    unique = {}
    for _, r in options:
        if r.tool in state.reservations:
            unique.setdefault(r.tool, (r, len(options)))
    batch = serial_admission(unique.values(), (), backends)
    return _admissible(batch, state, capacity)


def _unseen(prediction):
    return not prediction.historical and not prediction.feedback


def _describe(trace, candidates, price, remaining):
    options = []
    for route in candidates:
        if route.action != "verify":
            continue
        estimate = price(route)
        options.append(
            {
                "route": route.id,
                "effort": round(estimate.score, 6),
                "historical": estimate.historical,
                "completed": estimate.completed,
                "feedback": estimate.feedback,
                "recent_failures": estimate.recent_failures,
            }
        )
    return {**trace, "remaining_s": round(remaining, 6), "comparisons": options}


class Policy:
    """Fixed baselines and a paired static/online critical-path heuristic.

    Costs are ranking priors in seconds, NOT measured runtimes. In the adaptive
    policy a closed premise costs zero. Sibling estimates overlap, with a
    penalty for the additional work. Failures discard only this attempt.
    """

    class _Priors:
        def __get__(self, obj, owner):
            return {name: b.prior_s for name, b in current_catalog().backends.items()}

    priors = _Priors()

    def __init__(
        self,
        name,
        *,
        model=None,
        family_id=None,
        speculate=False,
        z3_first=True,
        frozen=False,
        timing=primary_window,
        shared=False,
        experience=None,
    ):
        if name not in ALL_POLICIES:
            raise ValueError(f"unknown scheduler {name}")
        if name != "adaptive" and (model is not None or speculate):
            raise ValueError("only adaptive accepts a cost model or speculative attempts")
        if model is not None and not family_id:
            raise ValueError("a cost profile requires an explicit held-out family")
        if frozen and (model is None or speculate):
            raise ValueError("a frozen control requires only a fitted cost model")
        if shared and (name != "adaptive" or speculate):
            raise ValueError("joint ranking requires adaptive costs without races")
        if experience is not None and (not shared or model is not None):
            raise ValueError("portfolio observations require joint search without an external profile")
        self.experience = experience
        self.shared = shared
        self.timing = timing
        self.frozen = frozen
        self.model = model
        self.family_id = family_id
        self.name = name
        self.speculate = speculate
        self.z3_first = z3_first

    def select(self, plan, state, remaining, capacity):
        if remaining <= 0 or capacity <= 0:
            return []
        backends = current_catalog().backends
        priors = self.priors

        def cheap_tool(tool):
            return tool in backends and backends[tool].logical_gate

        def shares_serial_worker(first, second):
            a, b = backends.get(first), backends.get(second)
            return bool(a and b and a.session and a.session is b.session)

        adaptive = self.name == "adaptive"
        ranked = self.name in ("static", "adaptive")
        if self.name == "sequential":
            if state.running:
                return []
            capacity = 1
        excluded = set()
        if self.experience is not None and state.resource_limits:
            slots, memory = state.resource_limits
            excluded = {
                tool for tool, (cpu, ram) in state.reservations.items() if cpu > slots or ram > memory
            }
        frontier = Frontier(plan, state, excluded=excluded)
        price = None
        if self.experience is not None:
            price = self.experience.predictor(plan, state.events, priors)
        elif adaptive:
            predict = ranker(
                plan,
                state.events,
                remaining,
                priors,
                self.model,
                self.family_id,
                frozen=self.frozen,
                peers=self.shared,
            )
        timed = adaptive and not self.shared and not self.frozen and not self.speculate

        def independent(primary, other):
            return (
                other.action == "verify"
                and other.tool != primary.tool
                and other.id not in state.running
                and not shares_serial_worker(primary.tool, other.tool)
            )

        def worthwhile(primary, other):
            # An idle slot can explore a new recipe or race an established
            # supplier in the same cost band. Neither bypasses resource checks.
            estimate = price(other)
            return _unseen(estimate) or (
                estimate.completed > 0 and estimate.score <= 2 * price(primary).score
            )

        def cost(r):
            if not r.tool:
                return 0.001
            if adaptive and r.action == "verify":
                return price(r).score if price is not None else predict(r)[0]
            return priors.get(r.tool, 3.0)

        trace = {} if price is not None else None
        preferred = shared_choices(plan, frontier, state, cost, trace=trace) if self.shared else {}

        def parallel_duration(times):
            worst = max(times, default=0.0)
            return worst + 0.35 * (sum(times) - worst)

        @lru_cache(None)
        def choices(key):
            viable = []
            for r in frontier.routes.get(key, ()):
                # A partition has one coverage phase. Its cells all depend on
                # the same gates, so remove those prepaid costs from each cell.
                count = r.arguments.get("logic_count", 1) if r.is_join else 0
                gates = tuple(dict.fromkeys(r.premises[:count]))
                children = tuple(dict.fromkeys(r.premises[count:]))
                barrier = parallel_duration([estimate(k) for k in gates])
                work = parallel_duration([estimate(k, gates) for k in children])
                viable.append((cost(r) + barrier + work, r))
            if ranked:
                viable.sort(key=lambda pair: (pair[1] is not preferred.get(key), pair[0]))
            else:
                # Prefer direct attempts in the declared order, then decomposition.
                viable.sort(key=lambda pair: pair[1].action != "verify")
            return viable

        @lru_cache(None)
        def estimate(key, prepaid=()):
            if key in state.proofs:
                return 0.0
            options = choices(key)
            if not options:
                return float("inf")
            # All alternatives of this target pay its prerequisites once.
            deps = dict.fromkeys(plan.dependencies.get(key, ()))
            return options[0][0] + sum(estimate(d) for d in deps if d not in prepaid)

        @lru_cache(None)
        def cheap_check(key):
            if key in state.proofs or not choices(key):
                return False
            deps = [d for d in plan.dependencies.get(key, ()) if d not in state.proofs]
            if deps:
                return any(cheap_check(k) for k in deps)
            route = choices(key)[0][1]
            if route.action == "verify":
                return cheap_tool(route.tool) and cost(route) < 0.25
            return route.action in _GATE_RULES and any(
                cheap_check(k) for k in route.pending(state.proofs)
            )

        ready = {}
        backups = []
        reached = set()

        def walk(key):
            if key in state.proofs or key in reached:
                return
            reached.add(key)
            options = choices(key)
            if not options:
                return
            # A modular caller waits for every declared contract.
            deps = [d for d in plan.dependencies.get(key, ()) if d not in state.proofs]
            if deps:
                for dep in deps:
                    walk(dep)
                return
            # A cost update from an unrelated goal must not launch an
            # uncontrolled competitor to a still-running primary attempt.
            running = next((r for _, r in options if r.id in state.running), None)
            primary = running or options[0][1]
            if primary.action == "verify" and (
                self.speculate or (timed or price is not None) and primary.id in state.review_due
            ):
                backups.append((primary, options))
            if running is not None and ranked:
                return
            shortlist = options if self.name == "parallel" else options[:1]
            for _, r in shortlist:
                if r.id in state.running:
                    continue
                need = r.pending(state.proofs)
                if ranked and self.z3_first and r.action in _GATE_RULES:
                    # Including a currently running Z3 job keeps expensive siblings
                    # asleep until its result is committed and the frontier rebuilt.
                    need = tuple(k for k in need if cheap_check(k)) or need
                if not need:
                    ready[r.id] = (r, len(options))
                else:
                    for k in need:
                        walk(k)

        for key in plan.roots.values():
            walk(key)
        jobs = list(ready.values())
        if ranked:
            jobs.sort(
                key=lambda pair: (
                    bool(pair[0].tool),
                    not cheap_tool(pair[0].tool),
                    -frontier.consumers[pair[0].target],
                    -cost(pair[0]),
                )
            )
        if self.shared:
            jobs = list(serial_admission(jobs, state.running.values(), backends))
        if price is not None and state.resource_limits:
            jobs = _admissible(jobs, state, capacity)
        recovery = _recover(jobs, state, choices, trace, capacity, backends) if price else ()
        racing = len(recovery) > 1
        if racing:
            jobs = recovery
        result = []
        for r, alternatives in jobs[:capacity]:
            seconds = remaining
            if alternatives > 1 and r.action == "verify":
                seconds = min(remaining, max(1.0, min(15.0, remaining * 0.5)))
            delay = None
            if (
                timed
                and alternatives > 1
                and r.action == "verify"
                and not cheap_tool(r.tool)
                and any(independent(r, o) and fits(state, [r, o]) for _, o in choices(r.target))
            ):
                seconds, delay = self.timing(predict(r)[1], priors.get(r.tool, 3.0), seconds, remaining)
            decision = None
            if price is not None and r.action == "verify":
                candidates = [option for _, option in choices(r.target)]
                seconds = price(r).window(remaining, alternatives, any(x.premises for x in candidates))
                if (
                    seconds >= 0.5
                    and not cheap_tool(r.tool)
                    and any(
                        independent(r, x) and worthwhile(r, x) and fits(state, [r, x])
                        for x in candidates
                    )
                ):
                    # One review only, after a measured overrun or 75% of the slice.
                    delay = min(0.75 * seconds, price(r).tail)
                decision = _describe(trace, candidates, price, remaining)
                if racing:
                    # Reclaim the long tail without losing the opportunity to
                    # try a second recipe on the same serial worker.
                    delay = None
                    serial = sum(
                        x.tool == r.tool or shares_serial_worker(x.tool, r.tool) for x in candidates
                    )
                    seconds = remaining / serial
                    decision["recovery"] = True
            result.append(
                Dispatch(
                    r,
                    seconds,
                    cost(r) if ranked else None,
                    frontier.consumers[r.target],
                    delay,
                    decision=decision,
                )
            )
        if backups and len(result) < capacity:
            occupied = Counter(r.target for r in state.running.values())
            occupied.update(job.route.target for job in result)
            if max(occupied.values(), default=0) <= 1:
                # At most one optional competitor across this request, subject
                # to the same resource admission as ordinary work. Lean modes
                # share one worker, so never race them against one another.
                active = [*state.running.values(), *(job.route for job in result)]
                for primary, others in backups:
                    if not occupied[primary.target]:
                        continue
                    challengers = [other for _, other in others if independent(primary, other)]
                    if price is not None:
                        # Decisions already rank by score within each group.
                        challengers.sort(key=lambda o: not _unseen(price(o)))
                    for other in challengers:
                        if price is not None and not worthwhile(primary, other):
                            continue
                        decision = None
                        if timed or price is not None:
                            if not fits(state, [*active, other]) or any(
                                shares_serial_worker(r.tool, other.tool) for r in active
                            ):
                                continue
                            # A backup also consumes its one allowed attempt. Give it
                            # the same slice as after a normal failed primary.
                            unused = sum(r.id not in state.attempted for _, r in others)
                            allowance = (
                                remaining
                                if unused == 1
                                else min(remaining, max(1.0, min(15.0, remaining / 2)))
                            )
                            if price is not None:
                                allowance = price(other).window(remaining, unused, False)
                                decision = _describe(trace, [o for _, o in others], price, remaining)
                            if allowance < 0.5 * cost(other):
                                continue
                        else:
                            allowance = min(3.0, remaining / 4)
                            if cost(other) > min(2 * cost(primary), allowance):
                                continue
                        result.append(
                            Dispatch(
                                other,
                                allowance,
                                cost(other),
                                frontier.consumers[other.target],
                                backup_for=primary.id,
                                decision=decision,
                            )
                        )
                        return result
        return result
