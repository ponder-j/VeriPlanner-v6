"""One event loop owns the state. Worker threads only return candidate evidence."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import ExitStack
from contextvars import ContextVar, copy_context
from dataclasses import dataclass
from math import isfinite
from threading import Event
from time import perf_counter

from veriplanner.backends.execute import Outcome, Runner, execute
from veriplanner.evidence.checker import check
from veriplanner.extensions import current_catalog
from veriplanner.ir.proof import ExecutionState, ProofPlan, ProofRoute
from veriplanner.kernel.audit import internal_replay_scope
from veriplanner.runtime.budget import ResourceBudget
from veriplanner.scheduler.frontier import Frontier
from veriplanner.scheduler.policy import Dispatch, Policy

# Optional request-local observation. Subscribers only receive copied event
# fields, never the proof state or an opportunity to approve an action.
search_listener = ContextVar("search_listener", default=None)


@dataclass(frozen=True)
class Limits:
    budget_s: float = 60
    max_slots: int = 4
    max_mem_mb: int = 8192
    max_points: int = 1 << 25

    def __post_init__(self):
        if not isfinite(self.budget_s) or self.budget_s <= 0:
            raise ValueError("budget must be finite and positive")
        if any(type(n) is not int or n < 1 for n in (self.max_slots, self.max_mem_mb, self.max_points)):
            raise ValueError("slot, memory and enumeration limits must be positive integers")


def create_runner(limits, start):
    runner = Runner()
    runner.deadline = start + limits.budget_s
    runner.budget = ResourceBudget(limits.max_slots, limits.max_mem_mb, deadline=runner.deadline)
    return runner


@dataclass
class _Job:
    dispatch: Dispatch
    children: tuple
    cancel: Event
    started: float
    order: int
    reason: str = ""

    def stop(self, reason):
        if not self.cancel.is_set():
            self.reason = reason
            self.cancel.set()

    def _event_fields(self):
        route = self.dispatch.route
        return dict(
            order=self.order,
            route=route.id,
            target=route.target,
            action=route.action,
            tool=route.tool,
            tactic=route.tactic,
            **({"decision": self.dispatch.decision} if self.dispatch.decision is not None else {}),
        )

    def started_event(self, epoch):
        return self._event_fields() | dict(
            started_s=self.started - epoch,
            timeout_s=self.dispatch.seconds,
            backup_for=self.dispatch.backup_for,
            estimate_s=self.dispatch.estimate_s,
            consumers=self.dispatch.consumers,
        )

    def finished_event(self, outcome, *, epoch, deadline, worker_start, worker_end, check_start):
        # Measure worker time from execution and wall time from submission.
        return self._event_fields() | dict(
            verdict=outcome.verdict,
            diagnostic=outcome.diagnostic,
            timeout_s=min(self.dispatch.seconds, max(0.0, deadline - self.started)),
            review_after_s=self.dispatch.review_after_s,
            backup_for=self.dispatch.backup_for,
            estimate_s=self.dispatch.estimate_s,
            consumers=self.dispatch.consumers,
            started_s=worker_start - epoch,
            worker_s=worker_end - worker_start,
            checker_s=perf_counter() - check_start,
            wall_s=perf_counter() - self.started,
        )


def _timed_execute(*args):
    start = perf_counter()
    with internal_replay_scope():
        result = execute(*args)
    return result, start, perf_counter()


def search(plan, scheduler, runner, limits, directory):
    """Dispatch ready routes, commit completed attempts and retire unneeded work.

    Only the event loop writes proof state. The caller replays a successful search.
    """
    policy = Policy(scheduler) if isinstance(scheduler, str) else scheduler
    roots = set(plan.roots.values())
    state = ExecutionState()
    jobs = {}
    epoch = perf_counter()
    index = plan.route_index()
    routes_by_id = {rid: route for choices in index.values() for rid, route in choices}
    seq = 0
    notify = search_listener.get()

    def commit(future):
        job = jobs.pop(future)
        route = job.dispatch.route
        state.running.pop(route.id)
        outcome, worker_start, worker_end = future.result()
        if job.cancel.is_set():
            # Deadline exhaustion is a censored observation even when shutting
            # down a still-running process. Losing a race is not censoring.
            status = "TIMEOUT" if job.reason == "search deadline" else "CANCELLED"
            outcome = Outcome(status, diagnostic=job.reason)
        elif worker_end > runner.deadline:
            outcome = Outcome("TIMEOUT", diagnostic="finished after the search deadline")
        check_start = perf_counter()
        try:
            check(route, plan.goals[route.target], job.children, outcome)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
            outcome = Outcome("REJECTED", diagnostic=str(exc))
        _record_outcome(state, route, outcome)
        event = job.finished_event(
            outcome,
            epoch=epoch,
            deadline=runner.deadline,
            worker_start=worker_start,
            worker_end=worker_end,
            check_start=check_start,
        )
        state.events.append(event)
        if notify:
            notify("finished", dict(event))

    with (
        internal_replay_scope(),
        ExitStack() as resources,
        ThreadPoolExecutor(max_workers=limits.max_slots) as pool,
    ):
        # Only initialize resources actually requested by the selected actions.
        opened = set()
        catalog = current_catalog()
        state.resource_limits = limits.max_slots, limits.max_mem_mb
        for name in {r.tool for r in plan.routes if r.action == "verify"}:
            envelope = catalog.backend(name).reservation or runner.reservation(name)
            if envelope is not None:
                state.reservations[name] = envelope
        while True:
            remaining = runner.deadline - perf_counter()
            if roots <= state.proofs.keys() or roots & state.refuted or remaining <= 0:
                break

            capacity = limits.max_slots - len(jobs)
            now = perf_counter()
            state.review_due = {
                job.dispatch.route.id: now - job.started
                for job in jobs.values()
                if not job.cancel.is_set()
                and job.dispatch.review_after_s is not None
                and now - job.started >= job.dispatch.review_after_s
            }
            state.selections += 1
            batch = policy.select(plan, state, remaining, capacity)
            state.selection_s += perf_counter() - now
            if len(batch) > capacity:
                raise ValueError("policy exceeded available workers")

            # Readiness is a snapshot. Recheck each dispatch as earlier jobs update attempted.
            ready_ids = plan.dispatchable(state, index=index) if batch else set()
            for dispatch in batch:
                route = _validated_route(dispatch, remaining, plan, state, routes_by_id, ready_ids)
                if route.action == "verify":
                    open_session = catalog.backend(route.tool).session
                    if open_session is not None and open_session not in opened:
                        resources.enter_context(open_session(runner))
                        opened.add(open_session)
                children = tuple(state.proofs[k] for k in route.premises)
                seq += 1
                state.attempted.add(route.id)
                state.running[route.id] = route
                cancel, start = Event(), perf_counter()
                future = pool.submit(
                    copy_context().run,
                    _timed_execute,
                    route,
                    plan.goals[route.target],
                    children,
                    runner,
                    directory / f"a{seq}",
                    dispatch.seconds,
                    cancel,
                    limits,
                )
                job = _Job(dispatch, children, cancel, start, seq)
                jobs[future] = job
                if notify:
                    notify("started", job.started_event(epoch))

            if not jobs:
                break
            wake = _next_wakeup(jobs, state.review_due, limits.max_slots, runner.deadline)
            done, _ = wait(jobs, timeout=max(0, wake - perf_counter()), return_when=FIRST_COMPLETED)
            if not done:
                continue
            for f in sorted(done, key=lambda f: jobs[f].order):
                commit(f)
            if jobs:
                # Never cancel a shared cell until its last live consumer is gone.
                demand = Frontier(plan, state)
                for job in jobs.values():
                    if not demand.demands(job.dispatch.route):
                        job.stop("no remaining route requires this obligation")

        # Cancellation is cooperative. Never return with active solver reservations.
        for job in jobs.values():
            job.stop("search deadline" if perf_counter() >= runner.deadline else "root settled")
        for future in tuple(jobs):
            commit(future)

    verdict = _search_verdict(roots, state, runner.deadline)
    if notify and verdict == "PROVED":
        notify("auditing", {})
    return state, verdict


def _validated_route(
    dispatch: Dispatch,
    remaining: float,
    plan: ProofPlan,
    state: ExecutionState,
    routes_by_id: dict[str, ProofRoute],
    ready_ids: set[str],
) -> ProofRoute:
    """Enforce the same plan, prerequisite and time limits for every policy."""
    route = dispatch.route
    if (
        routes_by_id.get(route.id) != route
        or route.id not in ready_ids
        or route.id in state.attempted
        or route.target in state.refuted
        or route.target in state.proofs
        or not set(plan.dependencies.get(route.target, ())) <= state.proofs.keys()
        or not set(route.premises) <= state.proofs.keys()
        or not 0 < dispatch.seconds <= remaining
        or (dispatch.review_after_s is not None and not 0 < dispatch.review_after_s < dispatch.seconds)
    ):
        raise ValueError("scheduler selected an invalid action")
    return route


def _next_wakeup(jobs, review_due, max_slots, deadline):
    """Wake once per pending review. A full pool must wait for a completion or the deadline."""
    if len(jobs) >= max_slots:
        return deadline
    wake = deadline
    for job in jobs.values():
        delay = job.dispatch.review_after_s
        if delay is not None and not job.cancel.is_set() and job.dispatch.route.id not in review_due:
            wake = min(wake, job.started + delay)
    return wake


def _record_outcome(state: ExecutionState, route: ProofRoute, outcome: Outcome):
    """Only a proof or a counterexample settles a goal. Other attempts stay in the event log."""
    if outcome.verdict == "PROVED":
        if route.target in state.refuted:
            raise ValueError("conflicting outcomes for the same proof obligation")
        # Racing attempts can both succeed. Keep the first proof and its matching route.
        state.proofs.setdefault(route.target, outcome.proof)
        state.winners.setdefault(route.target, route.id)
    elif outcome.verdict == "DISPROVED":
        if route.target in state.proofs:
            raise ValueError("conflicting outcomes for the same proof obligation")
        # A counterexample to one premise leaves other ways to prove its parent open.
        state.refuted.add(route.target)


def _search_verdict(roots: set[str], state: ExecutionState, deadline: float) -> str:
    """Settled roots take precedence over timeouts and errors from alternative routes."""
    if roots <= state.proofs.keys():
        return "PROVED"
    if roots & state.refuted:
        return "DISPROVED"
    if perf_counter() >= deadline or any(e["verdict"] == "TIMEOUT" for e in state.events):
        return "TIMEOUT"
    if any(e["verdict"] == "REJECTED" for e in state.events):
        return "ERROR"
    if state.events and all(e["verdict"] == "ERROR" for e in state.events):
        return "ERROR"
    return "UNCLOSED"
