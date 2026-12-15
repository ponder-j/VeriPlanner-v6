"""Bounded search over consistent unions of proof routes.

One candidate maps each required goal to one supplier. Merging sibling maps
charges a shared goal just once. Width limits affect rankings only. If two
truncated lists cannot be reconciled, ordinary local ranking stays available.
"""

from functools import lru_cache
from math import fsum


def shared_choices(plan, frontier, state, cost, *, width=12, trace=None):
    if type(width) is not int or width < 1:
        raise ValueError("positive beam width required")
    active = {r.target: r for r in state.running.values()}
    prices = {
        id(r): (0.0 if r.target in active else cost(r))
        for routes in frontier.routes.values()
        for r in routes
    }

    def score(a):
        return fsum(prices[id(r)] for r in a.values())

    def best(candidates):
        unique = {}
        for assignment in candidates:
            token = frozenset(map(id, assignment.values()))
            unique.setdefault(token, assignment)

        return sorted(unique.values(), key=score)[:width]

    def combine(keys):
        partial = [{}]
        for key in dict.fromkeys(keys):
            if key in state.proofs:
                continue
            options = visit(key)
            partial = best(
                a | b for a in partial for b in options if all(a[k] is b[k] for k in a.keys() & b.keys())
            )
        return partial

    @lru_cache(None)
    def visit(key):
        routes = frontier.routes.get(key, ())
        if key in active:
            # Work with the canonical plan object even if a caller
            # reconstructed its in-flight route from a serialized snapshot.
            routes = tuple(r for r in routes if r == active[key])
        # Multiple solvers for the same leaf have exactly the same dependencies.
        # Keep the cheapest one for this decision. Others remain in Frontier.
        leaf = min((r for r in routes if r.action == "verify"), key=cost, default=None)
        proposals = []
        for r in routes:
            if r.action == "verify" and r is not leaf:
                continue
            required = (*plan.dependencies.get(key, ()), *r.premises)
            bundles = [{key: r} | part for part in combine(required)]
            if trace is not None and key in plan.roots.values() and bundles:
                # Totals correspond to actual unions examined by the beam, not
                # to an additive tree estimate that double-counts shared leaves.
                trace.setdefault("root_costs", {})[r.id] = round(min(map(score, bundles)), 6)
            proposals.extend(bundles)
        return best(proposals)

    solutions = combine(k for k in plan.roots.values() if k in frontier.routes)
    if not solutions:
        return {}
    chosen = solutions[0]
    if trace is not None:
        trace["selected"] = [chosen[k].id for k in plan.roots.values() if k in chosen]
        trace["leaves"] = sum(r.action == "verify" for r in chosen.values())
        trace["effort"] = round(score(chosen), 6)
    return chosen


def serial_admission(jobs, running, backends):
    """A session shared by several modes executes at most one query at a time."""

    def worker(route):
        b = backends.get(route.tool)
        return id(b.session) if b and b.session is not None else None

    busy = {worker(r) for r in running}
    for r, count in jobs:
        session = worker(r)
        if session is not None and session in busy:
            continue
        busy.add(session)
        yield r, count
