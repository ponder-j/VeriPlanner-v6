"""Per-decision costs and tail estimates. No solver code or cross-request learning."""

from collections import Counter, defaultdict
from functools import lru_cache

from veriplanner.planner.context import signature, similarity
from veriplanner.planner.survival_cost import KaplanMeierEstimator, observations_from_events

_FAILURES = frozenset(("UNCLOSED", "UNKNOWN", "ERROR", "REJECTED", "UNSUPPORTED"))


def ranker(plan, events, remaining, priors, model, family, *, frozen, peers=False):
    samples = defaultdict(list)
    failures = Counter()
    spent = defaultdict(list)

    previous = getattr(model, "previous_attempts", None) if getattr(model, "history", None) else None
    competitors = defaultdict(set)
    if peers or previous:
        for route in plan.routes:
            if route.action == "verify":
                competitors[route.target].add((route.tool, route.tactic))

    @lru_cache(None)
    def pool(target):
        return frozenset(competitors.get(target, ()))

    @lru_cache(None)
    def context(key):
        return signature(plan.goals.get(key))

    if not frozen:
        for e in events:
            if e["action"] != "verify":
                continue
            group = e["tool"], e["tactic"], context(e.get("target")), pool(e.get("target"))
            samples[group].extend(observations_from_events([e], family or "current-request"))
            if e["verdict"] in _FAILURES:
                failures[group] += 1
                spent[group].append(e.get("worker_s", e.get("wall_s", 0.0)))

    @lru_cache(None)
    def learned(tool, tactic, key, cohort):
        prior = priors.get(tool, 3.0)
        if model is not None:
            profile = model.estimator(tool, tactic, family_id=family, context=key)
        else:
            profile = KaplanMeierEstimator()

        # Don't transfer a failed assertion to every unrelated goal served by
        # this tool. In particular a bad cut is not a tool-wide outage.
        trials = []
        failed = 0
        unsuccessful = []
        for group, history in samples.items():
            if (
                group[:2] == (tool, tactic)
                and group[3] == cohort
                and (group[2] == key or similarity(key, group[2]) >= 0.5)
            ):
                trials.extend(history)
                failed += failures[group]
                unsuccessful.extend(spent[group])
        curve = profile.updated(trials) if trials else profile
        if curve.has_observations:
            value = curve.cost_per_completion(min(remaining, 15.0), prior)
            prior = (
                value if profile.has_observations else (prior + len(trials) * value) / (1 + len(trials))
            )
        successes = sum(obs.event_observed for obs in trials)
        if previous:
            completed, extra = previous(tool, tactic, key, cohort, family_id=family)
            successes += completed
            unsuccessful.extend(extra)
        if peers or previous:
            # Amortize measured unsuccessful work over local completions plus
            # one pseudo-success. A quick error still costs one nominal attempt.
            # This never inserts failures into the time-to-success distribution.
            penalty = sum(max(prior, elapsed) for elapsed in unsuccessful)
            return prior + penalty / (1 + successes), curve
        return prior * (1 + failed / (1 + successes)), curve

    def prediction(r):
        return learned(r.tool, r.tactic, context(r.target), pool(r.target))

    return prediction
