"""Fit scheduling hints from frozen, verified attempts. Never grant proof credit."""

from pathlib import Path

from veriplanner.evidence.replay import replay
from veriplanner.ir import sha256_file
from veriplanner.ir.proof import read_json, write_json

from .context import ContextModel, attempt_history, context_rows
from .survival_cost import SurvivalCostModel, observations_from_events

PORTFOLIO_POLICIES = ("auto", "auto-frozen")
PROFILE_POLICIES = ("profiled", "frozen", "selective", "joint-frozen", "joint")


def calibrate(batch, out, *, family, contextual=False, failure_aware=False):
    contextual = contextual or failure_aware
    if not family or not family.strip():
        raise ValueError("label the calibration program family")
    folder = Path(batch).resolve(strict=True)
    dest = Path(out)
    if dest.exists():
        raise FileExistsError(dest)
    report = read_json(folder / "benchmark.json")
    manifest = Path(report["suite"])
    if sha256_file(manifest) != report["suite_sha256"]:
        raise ValueError("benchmark manifest changed")
    cases = read_json(manifest)
    samples, digests, seen = [], set(), set()
    contexts = []
    history = []
    for row in report["rows"]:
        if "directory" not in row:
            continue
        run = Path(row["directory"]).resolve(strict=True)
        if run.parent != folder or run in seen:
            raise ValueError("invalid or duplicate calibration run")
        seen.add(run)
        for name in ("plan", "verification", "schedule"):
            if sha256_file(run / f"{name}.json") != row[name + "_sha256"]:
                raise ValueError(f"changed training {name}")
        info = read_json(run / "verification.json")
        case = cases[row["case_index"]]
        graph = read_json(run / "plan.json")
        inputs = graph["problem"]["sources"]
        if info["verdict"] == "PROVED":
            replay(run, source=manifest.parent / case["source"])
        if info["verdict"] == "ERROR":
            continue
        if any(sha256_file(p) != sha for p, sha in inputs.items()):
            raise ValueError("changed training input")
        digests.update(inputs.values())
        events = read_json(run / "schedule.json")
        label = case.get("family", family)
        samples.extend(observations_from_events(events, label))
        if contextual:
            contexts.extend(context_rows(graph, events, label))
        if failure_aware:
            history.extend(attempt_history(graph, events, label))
    if not samples:
        raise ValueError("no leaf observations in batch")
    model = SurvivalCostModel().fit(samples)
    dest.parent.mkdir(exist_ok=True, parents=True)
    model.save_profile(dest)
    metadata = dict(
        sources=sorted(digests),
        benchmark_sha256=sha256_file(folder / "benchmark.json"),
        observations=len(samples),
        censored=sum(not s.event_observed for s in samples),
    )
    extra = {"contexts": contexts} if contextual else {}
    if failure_aware:
        # A family without timing data cannot pass the model's fold check.
        extra["attempts"] = [r for r in history if r["family"] in model.calibration_families]
    write_json(dest, read_json(dest) | metadata | extra)
    return {"profile": str(dest.resolve()), "families": sorted(model.calibration_families), **metadata}


def policy_for(name, spec, *, cost_profile=None, family=None, speculate=False, z3_first=True):
    from veriplanner.scheduler.hedging import calibrated_window, primary_window
    from veriplanner.scheduler.policy import Policy

    if not isinstance(name, str):
        if cost_profile or family or speculate or not z3_first:
            raise ValueError("configure a custom scheduling policy directly")
        return name, {}
    if name in PORTFOLIO_POLICIES:
        from veriplanner.scheduler.experience import Experience

        if cost_profile or family or speculate:
            raise ValueError("auto uses the built-in portfolio profile without speculative races")
        profile = Experience.load(spec, frozen=name == "auto-frozen")
        return Policy("adaptive", shared=True, z3_first=z3_first, experience=profile), {
            "profile_sha256": profile.digest,
            "online": not profile.frozen,
            "z3_first": z3_first,
        }
    if name in ("selective", "joint", "joint-frozen") and speculate:
        raise ValueError(f"{name} cannot use immediate speculation")
    if name in PROFILE_POLICIES and cost_profile is None:
        raise ValueError(f"{name} requires a cost profile")
    model = None
    options = dict(z3_first=z3_first, speculate=speculate)
    if cost_profile is not None:
        if not family or not family.strip():
            raise ValueError("a calibrated run requires a held-out family")
        path = Path(cost_profile)
        digest = sha256_file(path)
        metadata = read_json(path)
        if not metadata.get("sources") or set(spec.sources.values()).intersection(metadata["sources"]):
            raise ValueError("missing training provenance or source overlap")
        model = SurvivalCostModel.load_profile(path)
        if sha256_file(path) != digest:
            raise ValueError("cost profile changed during loading")
        model.held_out(family)
        if "contexts" in metadata:
            if len(metadata["contexts"]) != metadata.get("observations"):
                raise ValueError("incomplete contextual calibration")
            model = ContextModel(model, metadata["contexts"], metadata.get("attempts", ()))
        options.update(profile_sha256=digest, family=family)
    ranked = "adaptive" if name in PROFILE_POLICIES else name
    return Policy(
        ranked,
        model=model,
        family_id=family,
        speculate=speculate,
        z3_first=z3_first,
        frozen=name in ("frozen", "joint-frozen"),
        shared=name in ("joint", "joint-frozen"),
        timing=calibrated_window if name == "selective" else primary_window,
    ), options
