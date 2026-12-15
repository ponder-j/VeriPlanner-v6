"""Live AND/OR alternatives and demand for shared proofs.

Only a proven obligation, a counterexample to this precise obligation, or
exhaustion of ALL suppliers can remove demand. A low scheduling score cannot.
"""

from collections import Counter, defaultdict
from functools import lru_cache

from veriplanner.ir import ExecutionState, ProofPlan


class Frontier:
    def __init__(self, plan: ProofPlan, state: ExecutionState, *, excluded=()):
        by_goal = defaultdict(list)
        for r in plan.routes:
            key = r.id
            if r.tool in excluded and r.action == "verify":
                continue
            if key not in state.attempted or key in state.running:
                by_goal[r.target].append(r)

        visiting = set()

        @lru_cache(None)
        def feasible(key):
            if key in state.proofs:
                return True
            if key in state.refuted:
                return False
            if key in visiting:
                raise ValueError("cyclic proof dependency")
            visiting.add(key)
            if all(feasible(d) for d in plan.dependencies.get(key, ())):
                candidates[key] = [r for r in by_goal[key] if all(feasible(p) for p in r.premises)]
            visiting.remove(key)
            return bool(candidates.get(key))

        candidates = {}
        self.routes = {}
        self.consumers = Counter()
        pending = [k for k in plan.roots.values() if feasible(k)]
        while pending:
            key = pending.pop()
            if key in self.routes or key in state.proofs:
                continue
            self.routes[key] = candidates[key]
            pending.extend(plan.dependencies.get(key, ()))
            for route in candidates[key]:
                # A repeated premise within one hyperedge needs one computation.
                needed = set(route.premises).difference(state.proofs)
                self.consumers.update(needed)
                pending.extend(needed)

    def demands(self, route):
        return route in self.routes.get(route.target, ())
