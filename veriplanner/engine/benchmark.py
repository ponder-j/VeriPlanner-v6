"""Compare schedulers on a single source-bound plan per case."""

from collections import Counter
from dataclasses import asdict
from math import fsum
from pathlib import Path
from statistics import median
from tempfile import mkdtemp
from time import perf_counter

from veriplanner.ir import sha256_file
from veriplanner.ir.proof import read_json, write_json
from veriplanner.planner.calibration import PORTFOLIO_POLICIES, PROFILE_POLICIES
from veriplanner.runtime.capacity import resolve
from veriplanner.scheduler.policy import ALL_POLICIES, POLICIES
from veriplanner.support._c_source import output_path

from .api import plan, run
from .session import Limits

BENCHMARK_POLICIES = (*ALL_POLICIES, *PROFILE_POLICIES, *PORTFOLIO_POLICIES)
FORMAT = "veriplanner.benchmark.v6"
_FAILURES = (KeyError, TypeError, ValueError, RuntimeError, OSError)


def trial_order(schedulers, repeat, case_index):
    """Balance the first slot across cases as well as within repeated trials."""
    for turn in range(repeat):
        start = (case_index + turn) % len(schedulers)
        for position, name in enumerate(schedulers[start:] + schedulers[:start], 1):
            yield turn + 1, position, name


def slot_seconds(execution):
    if "slotSeconds" in execution:
        return execution["slotSeconds"]
    # Earlier records kept only a capped trace. Never treat a partial sum as a total.
    if execution["timelineDropped"]:
        return None
    return sum(e["slots"] * (e["endS"] - e["startS"]) for e in execution["timeline"])


def metrics(trials):
    """Each trial asks for one root, including trials that never got a viable plan."""
    closed = sum(r["verdict"] == "PROVED" and r["audit_ok"] is True for r in trials)
    # If final replay fails the engine records ERROR but retains the proposed root.
    proposed = sum(
        r["verdict"] == "PROVED" or bool(r.get("roots")) and all(r["roots"].values()) for r in trials
    )
    walls = [r["wall_s"] for r in trials]
    slots = [r["slot_s"] for r in trials]
    missing = slots.count(None)
    return {
        "trials": len(trials),
        "closed_roots": closed,
        "root_closure_rate": closed / len(trials),
        "replay_attempts": proposed,
        "replay_rate": closed / proposed if proposed else None,
        "median_wall_s": median(walls),
        "total_wall_s": fsum(walls),
        "missing_slot_samples": missing,
        "total_slot_s": None if missing else fsum(slots),
        "median_slot_s": None if missing else median(slots),
    }


def _failure(stage, exc, seconds):
    return {
        "failed_stage": stage,
        "verdict": "TIMEOUT" if isinstance(exc, TimeoutError) else "ERROR",
        "audit_ok": False,
        "diagnostic": str(exc),
        "wall_s": seconds,
        "slot_s": None,
    }


def _options(base, item, search):
    opts = {k: item[k] for k in ("modular", "cil", "rules", "tools", "tactics") if k in item}
    opts.update(search)
    if "tactics" in search:
        opts["tactics"] = item.get("tactics", {}) | search["tactics"]
    if "hints" in item:
        opts["hints"] = base / item["hints"]
    opts["extra_sources"] = [base / p for p in item.get("extra_sources", ())]
    return opts


def benchmark(
    suite,
    *,
    schedulers=POLICIES,
    repeat=1,
    cost_profile=None,
    family=None,
    speculate=False,
    z3_first=True,
    out=None,
    budget_s=60,
    max_slots=None,
    max_mem_mb=None,
    max_points=1 << 25,
    **search,
):
    manifest = Path(suite).resolve(strict=True)
    cases = read_json(manifest)
    schedulers = list(schedulers)
    if type(repeat) is not int or repeat < 1:
        raise ValueError("repeat must be a positive integer")
    if (
        not schedulers
        or len(set(schedulers)) != len(schedulers)
        or set(schedulers) - set(BENCHMARK_POLICIES)
    ):
        raise ValueError("expected distinct schedulers from " + ", ".join(BENCHMARK_POLICIES))
    if (
        not isinstance(cases, list)
        or not cases
        or any(
            not isinstance(c, dict)
            or not all(isinstance(c.get(k), str) and c[k] for k in ("source", "function"))
            for c in cases
        )
    ):
        raise ValueError("expected a nonempty suite of source and function pairs")
    max_slots, max_mem_mb = resolve(max_slots, max_mem_mb)
    limits = {"budget_s": budget_s, "max_slots": max_slots, "max_mem_mb": max_mem_mb}
    run_limits = asdict(Limits(**limits, max_points=max_points))
    base = output_path(out or ".tmp/benchmarks")
    base.mkdir(parents=True, exist_ok=True)
    folder = Path(mkdtemp(dir=base, prefix="bench-")).resolve()
    protocol = {
        "format": FORMAT,
        "tactic_overrides": "per-tool",
        "directory": str(folder),
        "suite": str(manifest),
        "suite_sha256": sha256_file(manifest),
        "limits": run_limits,
        "cases": len(cases),
        "schedulers": schedulers,
        "repeat": repeat,
        "search": search,
    }
    fitted = set(schedulers).intersection(PROFILE_POLICIES)
    if fitted and not cost_profile:
        raise ValueError(", ".join(sorted(fitted)) + " require --cost-profile")
    if (
        cost_profile
        and not fitted
        and "adaptive" not in schedulers
        or speculate
        and not set(schedulers).intersection({"adaptive", "profiled"})
    ):
        raise ValueError("include adaptive to use a cost profile or speculative execution")
    profile_hash = sha256_file(cost_profile) if cost_profile else None
    protocol["policy_options"] = {
        "profile_sha256": profile_hash,
        "family": family,
        "speculate": speculate,
        "z3_first": z3_first,
    }
    write_json(folder / "protocol.json", protocol)
    rows = []
    for i, item in enumerate(cases):
        frozen = folder / f"case-{i}.json"
        failure = None
        started = perf_counter()
        try:
            graph = plan(
                manifest.parent / item["source"],
                functions=(item["function"],),
                out=folder,
                **limits,
                **_options(manifest.parent, item, search),
            )
            graph.save(frozen)
            plan_info = {"plan_id": graph.fingerprint(), "plan_sha256": sha256_file(frozen)}
        except _FAILURES as exc:
            failure = _failure("plan", exc, perf_counter() - started)
            plan_info = {}
        prep = failure["wall_s"] if failure else perf_counter() - started
        write_json(
            folder / f"preparation-{i}.json", dict(shared_plan_s=prep, **plan_info, failure=failure)
        )

        for turn, position, name in trial_order(schedulers, repeat, i):
            row = dict(
                case=item["source"],
                function=item["function"],
                case_index=i,
                round=turn,
                position=position,
                scheduler=name,
                limits=run_limits,
                shared_plan_s=prep,
                **plan_info,
            )
            if failure:
                row.update(failure)
            else:
                started = perf_counter()
                try:
                    # Restore the same snapshot every time, with a fresh execution state.
                    adaptive = name in ("adaptive", "profiled")
                    use_profile = name in fitted or (name == "adaptive" and not fitted)
                    if cost_profile and sha256_file(cost_profile) != profile_hash:
                        raise ValueError("benchmark cost profile changed")
                    record = run(
                        frozen,
                        out=folder,
                        scheduler=name,
                        **run_limits,
                        cost_profile=cost_profile if use_profile else None,
                        family=item.get("family", family) if use_profile and cost_profile else None,
                        speculate=adaptive and speculate,
                        z3_first=z3_first,
                    )
                except _FAILURES as exc:
                    row.update(_failure("run", exc, perf_counter() - started))
                    write_json(folder / f"failure-{len(rows)}.json", row)
                else:
                    if (
                        record["scheduler"] != name
                        or record["limits"] != run_limits
                        or record["plan_id"] != plan_info["plan_id"]
                    ):
                        raise ValueError("run diverged from its benchmark plan or resource limits")
                    directory = Path(record["directory"])
                    execution = record["execution"]
                    row.update({k: v for k, v in record.items() if k != "execution"})
                    row.update(
                        slot_s=slot_seconds(execution),
                        timeline_dropped=execution["timelineDropped"],
                        verification_sha256=sha256_file(directory / "verification.json"),
                        schedule_sha256=sha256_file(directory / "schedule.json"),
                    )
            rows.append(row)

    groups = {name: [r for r in rows if r["scheduler"] == name] for name in schedulers}
    result = dict(
        **protocol,
        summary={k: dict(Counter(r["verdict"] for r in group)) for k, group in groups.items()},
        metrics={k: metrics(group) for k, group in groups.items()},
        rows=rows,
    )
    write_json(folder / "benchmark.json", result)
    return result
