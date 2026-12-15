"""Local Kaplan-Meier curves on anonymous operation counts, never on case identities."""

from collections import Counter, defaultdict
from dataclasses import asdict
from functools import lru_cache
from math import isfinite

from veriplanner.support._c_source import lex

from .survival_cost import KaplanMeierEstimator, SurvivalObservation, observations_from_events


@lru_cache(maxsize=1024)
def features(body, normal_post, return_post):
    """Ignore names, literal values, comments and clause order. No solver-specific rules."""
    counts = Counter()
    for origin, text in (("body", body), ("post", normal_post), ("post", return_post)):
        for token in lex(text):
            if token.lastgroup == "op" and token[0] not in "(){}[],;\\":
                counts[origin + token[0]] += 2 if origin == "body" else 1
    return tuple(sorted(counts.items()))


def signature(goal):
    return features(goal.body, goal.normal_post, goal.return_post) if goal is not None else ()


def context_rows(plan, events, family):
    rows = []
    for event in events:
        for sample in observations_from_events([event], family):
            goal = plan["goals"][event["target"]]
            key = features(goal["body"], goal["normal_post"], goal["return_post"])
            rows.append(dict(features=dict(key), **asdict(sample)))
    return rows


def similarity(a, b):
    """Weighted Jaccard similarity of two bags. Empty bags carry no evidence."""
    x, y = Counter(dict(a)), Counter(dict(b))
    return (x & y).total() / max(1, (x | y).total())


def attempt_history(plan, events, family):
    """Terminal attempts with meaningful search time, separate from KM events."""
    pools = defaultdict(set)
    for r in plan["routes"]:
        if r["action"] == "verify":
            pools[r["target"]].add((r["tool"], r["tactic"]))
    for e in events:
        if e["action"] != "verify" or e["verdict"] not in {"PROVED", "UNCLOSED", "UNKNOWN"}:
            continue
        goal = plan["goals"][e["target"]]
        yield dict(
            family=family,
            tool=e["tool"],
            tactic=e["tactic"],
            features=dict(features(goal["body"], goal["normal_post"], goal["return_post"])),
            pool=[list(pair) for pair in sorted(pools[e["target"]])],
            verdict=e["verdict"],
            seconds=e.get("worker_s", e["wall_s"]),
        )


def _feature_key(ops):
    if not isinstance(ops, dict) or any(
        not isinstance(k, str) or type(v) is not int or v < 1 for k, v in ops.items()
    ):
        raise ValueError("invalid context features")
    return tuple(sorted(ops.items()))


class ContextModel:
    """Nearest operation histograms, pooling repetitions only after choosing neighbors."""

    def __init__(self, manifest, rows, history=()):
        self.manifest = manifest
        self.groups = defaultdict(lambda: defaultdict(list))
        for row in rows:
            fields = dict(row)
            ops = fields.pop("features")
            sample = SurvivalObservation(**fields)
            if sample.family_id not in manifest.calibration_families:
                raise ValueError("unexpected family in contextual profile")
            self.groups[sample.tool, sample.cluster_key][_feature_key(ops)].append(sample)
        self.history = defaultdict(list)
        for record in history:
            group = record["tool"], record["tactic"]
            elapsed = record["seconds"]
            pool = frozenset(tuple(pair) for pair in record["pool"])
            if (
                group not in pool
                or any(len(p) != 2 or not all(isinstance(t, str) for t in p) for p in pool)
                or record["family"] not in manifest.calibration_families
                or record["verdict"] not in {"PROVED", "UNCLOSED", "UNKNOWN"}
                or type(elapsed) not in (int, float)
                or not isfinite(elapsed)
                or elapsed < 0
            ):
                raise ValueError("invalid calibration attempt")
            self.history[group, pool].append(
                (_feature_key(record["features"]), record["verdict"] == "PROVED", elapsed)
            )

    def previous_attempts(self, tool, tactic, key, pool, *, family_id):
        self.manifest.held_out(family_id)
        successes, failed = 0, []
        for other, ok, elapsed in self.history.get(((tool, tactic), pool), ()):
            if key == other or similarity(key, other) >= 0.5:
                if ok:
                    successes += 1
                else:
                    failed.append(elapsed)
        return successes, failed

    def estimator(self, tool, tactic, *, family_id, context):
        # Enforce the same fold test even when we have no neighbors.
        self.manifest.held_out(family_id)
        groups = self.groups.get((tool, tactic), {})
        matches = [(similarity(context, key), key) for key in groups]
        scores = sorted((s for s, _ in matches), reverse=True)
        cutoff = max(1 / 3, scores[2] if len(scores) >= 3 else 0)
        return KaplanMeierEstimator(
            sample for score, key in matches if score >= cutoff for sample in groups[key]
        )
