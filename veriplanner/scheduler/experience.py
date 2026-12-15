"""Prices for the open portfolio. Only dispatch order and time slices use this data."""

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from math import isfinite
from pathlib import Path

from veriplanner.ir import sha256_canonical_json
from veriplanner.ir.proof import read_json
from veriplanner.planner.context import signature, similarity
from veriplanner.support._c_source import lex

PROFILE = Path(__file__).with_name("data") / "attempts.json"
FORMAT = "veriplanner.attempts.v1"
DECISIVE = {"PROVED", "DISPROVED"}


@lru_cache(maxsize=2048)
def _shape(body, normal, post, floating):
    # No function names, variable names or constants. A loop in the remaining
    # C code distinguishes a whole-loop task from its one-iteration step.
    tokens = [m[0] for m in lex(body) if m.lastgroup != "comment"]
    phase = "logic" if not tokens else "loop" if {"while", "for", "do"}.intersection(tokens) else "code"
    spec = [m[0] for m in lex(normal + "; " + post)]
    calls = any(a == "\\" and b == "(" for a, b in zip(spec, spec[2:]))
    bits = bool({"<<", ">>", "^", "&", "|", "~"}.intersection(tokens + spec))
    return (phase, "real" if floating else "scalar", "bits" if bits else "calls" if calls else "plain")


def shape(goal):
    if goal is None:
        return ("unknown",) * 3
    types = [getattr(goal, "return_type", ""), *(t for _, t in getattr(goal, "parameters", ()))]
    return _shape(
        goal.body, goal.normal_post, goal.return_post, any(t in ("float", "double") for t in types)
    )


def pools(plan):
    available = defaultdict(set)
    for r in plan.routes:
        if r.action == "verify":
            available[r.target].add(r.tool)
    return {key: tuple(sorted(tools)) for key, tools in available.items()}


@dataclass(frozen=True)
class Sample:
    verdict: str
    seconds: float


@dataclass(frozen=True)
class Forecast:
    score: float
    historical: int
    completed: int
    feedback: int
    recent_failures: int
    tail: float

    def window(self, remaining, alternatives, can_split):
        if alternatives == 1:
            return remaining
        # Reserve a second attempt. In particular a speculative direct proof
        # must not spend half the entire budget before a decomposition starts.
        share = 0.25 if can_split else 0.8
        return min(remaining, max(1.0, min(share * remaining, 0.5 + 2.0 * self.tail)))


def forecast(prior, historical, current):
    """Smoothed work per decisive result, in seconds of effort, not a wall-clock prediction."""
    completed = sum(x.verdict in DECISIVE for x in historical)
    recent = sum(x.verdict in DECISIVE for x in current)
    # Limit the influence of old measurements so one live miss matters even
    # when many similar leaves came from the same calibration batch.
    weight = min(1.0, 4 / max(1, len(historical)))

    def work(samples):
        return sum(x.seconds if x.verdict in DECISIVE else max(prior, x.seconds) for x in samples)

    # One prior observation taking prior seconds, with a 1/2 chance of resolving
    # the goal. Timeout exposure counts as work but not as a completed proof.
    score = (prior + weight * work(historical) + work(current)) / (0.5 + weight * completed + recent)
    observed = [x.seconds for x in (*historical, *current) if x.verdict in DECISIVE]
    tail = max(observed, default=max((x.seconds for x in historical), default=prior))
    return Forecast(
        score, len(historical), completed, len(current), len(current) - recent, max(prior, tail)
    )


class Experience:
    """Immutable cross-run measurements. Online observations are private to a search."""

    def __init__(self, document, sources, *, frozen=False):
        if document["format"] != FORMAT:
            raise ValueError("incompatible portfolio measurements")
        self.digest = sha256_canonical_json(document)
        self.frozen = frozen
        self.history = defaultdict(list)
        # Never score a program from its own calibration observations.
        for batch in document["training"]:
            if batch["source"] in sources:
                continue
            for group in batch["groups"]:
                context = tuple(group["shape"])
                pool = tuple(group["pool"])
                features = tuple((op, n) for op, n in group["features"])
                for tool, tactic, verdict, seconds in group["samples"]:
                    if not isfinite(seconds) or seconds < 0 or verdict == "CANCELLED":
                        raise ValueError("invalid portfolio observation")
                    self.history[context, tool, tactic].append(
                        (pool, features, Sample(verdict, seconds))
                    )

    @classmethod
    def load(cls, spec, *, frozen=False):
        # Without local measurements, use tool priors and feedback from this search.
        profile = read_json(PROFILE) if PROFILE.is_file() else {"format": FORMAT, "training": []}
        return cls(profile, set(spec.sources.values()), frozen=frozen)

    def predictor(self, plan, events, priors):
        available = pools(plan)
        live = defaultdict(list)

        @lru_cache(None)
        def context(key):
            return shape(plan.goals.get(key)), available.get(key, ())

        if not self.frozen:
            for event in events:
                if event["action"] != "verify" or event["verdict"] == "CANCELLED":
                    continue
                bucket = context(event["target"]), event["tool"], event["tactic"]
                elapsed = event.get("worker_s", event.get("wall_s", 0.0))
                live[bucket].append(
                    (signature(plan.goals.get(event["target"])), Sample(event["verdict"], elapsed))
                )

        @lru_cache(None)
        def price(key, features, tool, tactic):
            category, pool = key
            records = self.history.get((category, tool, tactic), ())
            peers = [(ops, s) for cohort, ops, s in records if cohort == pool]
            matches = peers or [(ops, s) for _, ops, s in records]
            # For large groups, retain the nearest operation histograms,
            # preserving ties. Pool changes cannot erase all prior experience.
            scored = [(similarity(features, ops), s) for ops, s in matches]
            threshold = sorted((v for v, _ in scored), reverse=True)[2] if len(scored) >= 3 else 0
            training = [sample for v, sample in scored if v >= threshold]
            feedback = [
                sample
                for ops, sample in live.get((key, tool, tactic), ())
                if ops == features or similarity(ops, features) >= 0.5
            ]
            return forecast(priors[tool], training, feedback)

        @lru_cache(None)
        def ops(target):
            return signature(plan.goals.get(target))

        return lambda r: price(context(r.target), ops(r.target), r.tool, r.tactic)
