"""Right-censored solver times, calibrated on disjoint program families."""

from __future__ import annotations

import json
import math
import os
from bisect import bisect_right
from collections import Counter, defaultdict
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from tempfile import NamedTemporaryFile


def _nonnegative(value: float, name: str) -> None:
    if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
        raise ValueError(f"{name} must be finite and non-negative")


def _label(value: str, name: str) -> None:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"missing {name}")


@dataclass(frozen=True, slots=True)
class SurvivalObservation:
    """family_id is the split unit, shared by all variants/receipts of a function."""

    tool: str
    cluster_key: str
    family_id: str
    elapsed_s: float
    event_observed: bool
    is_derived: bool = False

    def __post_init__(self):
        if self.is_derived is not False:
            raise ValueError("derived results are not solver observations")
        if type(self.event_observed) is not bool:
            raise ValueError("event_observed must be boolean")
        for name in ("tool", "cluster_key", "family_id"):
            _label(getattr(self, name), name)
        if self.cluster_key == "global":
            raise ValueError("global is reserved for the tool-wide fallback")
        _nonnegative(self.elapsed_s, "elapsed_s")


def observations_from_events(events, family_id):
    """Yield accepted leaf proofs and right-censored timeouts only.

    A cancellation after an alternative succeeds is informative selection,
    not ordinary censoring. A concrete error, counterexample or exhausted
    tactic is a separate outcome, not a measured time to proof.
    """
    _label(family_id, "observation family_id")
    for row in events:
        if row["action"] != "verify" or row["verdict"] not in {"PROVED", "TIMEOUT"}:
            continue
        measured = row["wall_s"]
        _nonnegative(measured, "observed wall time")
        if row["verdict"] == "TIMEOUT":
            # Time spent killing a container is not exposure to proof search.
            limit = row.get("timeout_s", measured)
            _nonnegative(limit, "timeout")
            measured = min(measured, limit)
        yield SurvivalObservation(
            row["tool"], row["tactic"], family_id, measured, row["verdict"] == "PROVED"
        )


@dataclass(frozen=True, slots=True)
class RouteCostEstimate:
    success_prob: float
    expected_time_s: float
    mem_mb: int
    cpu_slots: int
    hazard_drop_point_s: float | None = None

    def __post_init__(self):
        _nonnegative(self.success_prob, "success_prob")
        if self.success_prob > 1:
            raise ValueError("success_prob exceeds one")
        _nonnegative(self.expected_time_s, "expected_time_s")
        for value in (self.mem_mb, self.cpu_slots):
            if type(value) is not int or value <= 0:
                raise ValueError("resource envelope must contain positive integers")
        if self.hazard_drop_point_s is not None:
            _nonnegative(self.hazard_drop_point_s, "hazard_drop_point_s")


class KaplanMeierEstimator:
    """Product-limit curve. Tied events use the risk set before *any* tied exits.

    The right-continuous step function stays flat beyond the last observation.
    Empty calibration has S=1 and restricted mean equal to the whole slice.
    """

    def __init__(self, observations: Iterable[SurvivalObservation] = ()):
        counts = Counter()
        for obs in observations:
            if obs.is_derived:
                raise ValueError("derived results cannot enter a KM curve")
            counts[obs.elapsed_s, obs.event_observed] += 1
        self._build(_event_table(counts))

    def _build(self, rows):
        self._rows = tuple(tuple(row) for row in rows)
        previous = -1
        for t, deaths, censored in self._rows:
            _nonnegative(t, "observation time")
            if (
                t <= previous
                or type(deaths) is not int
                or deaths < 0
                or type(censored) is not int
                or censored < 0
                or deaths + censored == 0
            ):
                raise ValueError("invalid KM event table")
            previous = t
        self._times = []
        self._survival = []
        self._area = []
        self._hazards = []
        self.hazard_drop_point_s = None
        risk = sum(d + c for _, d, c in self._rows)
        last_t, survival, area = 0.0, 1.0, 0.0
        last_rate, largest_drop = None, 0.0
        for t, deaths, censored in self._rows:
            dt = t - last_t
            area += survival * dt
            hazard = deaths / risk
            survival *= (risk - deaths) / risk
            self._times.append(t)
            self._area.append(area)
            self._survival.append(survival)
            self._hazards.append(hazard)
            # Locate the start of the largest observed decline in conditional
            # completion mass per second over adjacent observation intervals.
            if dt:
                rate = hazard / dt
                if last_rate is not None and last_rate - rate > largest_drop:
                    largest_drop = last_rate - rate
                    self.hazard_drop_point_s = last_t
                last_rate = rate
            last_t = t
            risk -= deaths + censored

    @classmethod
    def _from_rows(cls, rows):
        curve = cls.__new__(cls)
        curve._build(rows)
        return curve

    @property
    def has_observations(self):
        return bool(self._rows)

    def updated(self, observations: Iterable[SurvivalObservation]):
        """Return a request-local curve without modifying the fitted holdout model."""
        counts = Counter()
        for t, deaths, censored in self._rows:
            counts[t, True] = deaths
            counts[t, False] = censored
        for obs in observations:
            if obs.is_derived:
                raise ValueError("derived results cannot enter a KM curve")
            counts[obs.elapsed_s, obs.event_observed] += 1
        return self._from_rows(_event_table(counts))

    def cost_per_completion(self, horizon: float, prior: float):
        """Finite ranking proxy even when no success has yet been observed."""
        _nonnegative(horizon, "horizon")
        _nonnegative(prior, "prior")
        if not self._rows:
            return prior
        if all(deaths == 0 for _, deaths, _ in self._rows):
            # All data are lower bounds; adding the largest confirmed wait
            # avoids extrapolating arbitrarily far beyond a tiny timeout.
            return prior + min(horizon, self._times[-1])
        return self.restricted_mean(horizon) / max(0.05, self.completion_probability(horizon))

    @property
    def completions(self):
        return sum(deaths for _, deaths, _ in self._rows)

    def completion_quantile(self, probability):
        """Only return an observed crossing. Never extrapolate from a censored tail."""
        if not 0 < probability <= 1:
            raise ValueError("invalid quantile")
        return next(
            (t for t, survival in zip(self._times, self._survival)
             if 1 - survival >= probability), None
        )

    def _index(self, t):
        _nonnegative(t, "time")
        return bisect_right(self._times, t) - 1

    def survival_probability(self, t: float) -> float:
        i = self._index(t)
        return self._survival[i] if i >= 0 else 1.0

    def completion_probability(self, t: float) -> float:
        return 1.0 - self.survival_probability(t)

    def restricted_mean(self, t: float) -> float:
        i = self._index(t)
        if i < 0:
            return float(t)
        return self._area[i] + (t - self._times[i]) * self._survival[i]

    def hazard_rate(self, t: float) -> float:
        """Discrete KM conditional hazard d_j/n_j at a knot, zero between knots."""
        i = self._index(t)
        return self._hazards[i] if i >= 0 and t == self._times[i] else 0.0

    def should_preempt_and_reroute(
        self, elapsed_s: float, remaining_budget: float, alt_route_stats: RouteCostEstimate
    ) -> bool:
        """Compare completion probability per occupied second over the same remaining slice."""
        survival = self.survival_probability(elapsed_s)
        _nonnegative(remaining_budget, "remaining_budget")
        if (
            self.hazard_drop_point_s is None
            or elapsed_s < self.hazard_drop_point_s
            or remaining_budget == 0
            or survival == 0
            or alt_route_stats.success_prob == 0
        ):
            return False
        end = elapsed_s + remaining_budget
        probability = 1 - self.survival_probability(end) / survival
        duration = (self.restricted_mean(end) - self.restricted_mean(elapsed_s)) / survival
        return alt_route_stats.success_prob * duration > probability * alt_route_stats.expected_time_s


def _event_table(counts):
    return [(t, counts[t, True], counts[t, False]) for t in sorted({t for t, _ in counts})]


def _family_ids(values):
    if isinstance(values, (str, bytes, Mapping)):
        raise ValueError("supply a collection of family IDs")
    families = frozenset(values)
    for family in families:
        _label(family, "family_id")
    return families


@dataclass(frozen=True, slots=True)
class _CalibrationProfile:
    curves: Mapping[tuple[str, str], KaplanMeierEstimator]
    calibration_families: frozenset[str]
    excluded_families: frozenset[str]


class SurvivalCostModel:
    """Estimate solver runtime from held-out families and explicit cluster labels."""

    def __init__(self):
        self._profile = _CalibrationProfile({}, frozenset(), frozenset())

    @property
    def calibration_families(self) -> frozenset[str]:
        return self._profile.calibration_families

    @property
    def excluded_families(self) -> frozenset[str]:
        return self._profile.excluded_families

    def fit(self, observations: Iterable[SurvivalObservation], exclude_families: Iterable[str] = ()):
        excluded = _family_ids(exclude_families)
        groups = defaultdict(Counter)
        families = set()
        for obs in observations:
            if obs.is_derived:
                raise ValueError("derived results cannot enter calibration")
            if obs.family_id in excluded:
                continue
            families.add(obs.family_id)
            groups[obs.tool, obs.cluster_key][obs.elapsed_s, obs.event_observed] += 1
        curves = {
            key: KaplanMeierEstimator._from_rows(_event_table(counts)) for key, counts in groups.items()
        }
        self._pool_by_tool(curves)
        # Publish the fold and its curves together. Concurrent predictions
        # must never check one fold's manifest and read another fold's times.
        self._profile = _CalibrationProfile(curves, frozenset(families), excluded)
        return self

    @staticmethod
    def _pool_by_tool(curves):
        totals = defaultdict(Counter)
        for (tool, _), curve in curves.items():
            for t, d, c in curve._rows:
                totals[tool][t, True] += d
                totals[tool][t, False] += c
        for tool, counts in totals.items():
            curves[tool, "global"] = KaplanMeierEstimator._from_rows(_event_table(counts))

    def held_out(self, family_id: str) -> _CalibrationProfile:
        """Return the same immutable fold that passed the family check."""
        _label(family_id, "prediction family_id")
        profile = self._profile
        if (
            family_id in profile.calibration_families
            or profile.excluded_families
            and family_id not in profile.excluded_families
        ):
            raise ValueError("prediction family is not held out from calibration")
        return profile

    def estimator(self, tool: str, cluster_key: str, *, family_id: str, context=()) -> KaplanMeierEstimator:
        """Basic calibration pools all contexts within a tool and tactic."""
        profile = self.held_out(family_id)
        for key in ((tool, cluster_key), (tool, "global")):
            if key in profile.curves:
                return profile.curves[key]
        return KaplanMeierEstimator()

    def route_cost_estimate(
        self,
        tool: str,
        cluster_key: str,
        time_slice_s: float,
        *,
        family_id: str,
        mem_mb: int,
        cpu_slots: int,
    ) -> RouteCostEstimate:
        """Estimate one solver slice without depending on a particular plan representation."""
        curve = self.estimator(tool, cluster_key, family_id=family_id)
        return RouteCostEstimate(
            curve.completion_probability(time_slice_s),
            curve.restricted_mean(time_slice_s),
            mem_mb,
            cpu_slots,
            curve.hazard_drop_point_s,
        )

    def save_profile(self, path: str | Path) -> None:
        """Publish a complete profile atomically, even when replacing an earlier fold."""
        path = Path(path)
        profile = self._profile
        data = {
            "version": 1,
            "calibration_families": sorted(profile.calibration_families),
            "excluded_families": sorted(profile.excluded_families),
            "groups": [
                {"tool": tool, "cluster_key": key, "rows": curve._rows}
                for (tool, key), curve in sorted(profile.curves.items())
                if key != "global"
            ],
        }
        with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            temp_path = Path(tmp.name)
        try:
            temp_path.write_text(json.dumps(data, allow_nan=False, sort_keys=True), encoding="utf-8")
            os.replace(temp_path, path)
        finally:
            temp_path.unlink(missing_ok=True)

    @classmethod
    def load_profile(cls, path: str | Path) -> SurvivalCostModel:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        if data["version"] != 1:
            raise ValueError("unsupported survival profile version")
        families = _family_ids(data["calibration_families"])
        excluded = _family_ids(data["excluded_families"])
        if families & excluded:
            raise ValueError("overlapping calibration and evaluation families")
        if bool(families) != bool(data["groups"]):
            raise ValueError("calibration manifest disagrees with event tables")
        curves = {}
        for group in data["groups"]:
            tool, key = group["tool"], group["cluster_key"]
            _label(tool, "tool")
            _label(key, "cluster_key")
            if key == "global" or (tool, key) in curves or not group["rows"]:
                raise ValueError("invalid or duplicate calibration group")
            curves[tool, key] = KaplanMeierEstimator._from_rows(group["rows"])
        cls._pool_by_tool(curves)
        model = cls()
        model._profile = _CalibrationProfile(curves, families, excluded)
        return model
