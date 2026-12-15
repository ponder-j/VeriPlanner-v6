"""Present existing engine artifacts without exposing local paths or loading user code."""

from __future__ import annotations

import re
from collections import Counter
from dataclasses import asdict
from pathlib import Path
from tempfile import TemporaryDirectory

from veriplanner import engine
from veriplanner.backends.execute import Runner
from veriplanner.engine.session import search_listener
from veriplanner.extensions import default_catalog
from veriplanner.ir.proof import DEFAULT_RULES, read_json
from veriplanner.planner.portfolio import TOOLS, recipes
from veriplanner.runtime.capacity import capacity
from veriplanner.tactics.return_ranges import count_return_clauses
from veriplanner.web.positions import positions

HERE = Path(__file__).resolve().parent

SUMMARY = (
    "verdict",
    "audit_ok",
    "scheduler",
    "plan_id",
    "wall_s",
    "search_s",
    "replay_s",
    "roots",
    "goals",
    "routes",
    "attempts",
)
EVENT = (
    "order",
    "route",
    "target",
    "action",
    "tool",
    "tactic",
    "started_s",
    "worker_s",
    "checker_s",
    "wall_s",
    "timeout_s",
    "estimate_s",
    "consumers",
    "verdict",
    "backup_for",
    "decision",
)


def catalog_options():
    runner = Runner()
    reservations = {name: runner.reservation(name) for name in TOOLS}
    return dict(
        tools=TOOLS,
        rules=DEFAULT_RULES,
        recipes=recipes(),
        scheduler="auto",
        reservations=reservations,
        capacity=asdict(capacity()),
    )


def selection(payload):
    # Only public, locally bundled recipe names. No user-provided tactics,
    # arguments or executable callbacks enter the service.
    allowed = recipes(payload.tools, payload.rules)
    for group, requested in payload.recipes.items():
        if (
            group not in allowed
            or (not requested and not (group == "domain" and (payload.hints or {}).get("return_ranges")))
            or len(set(requested)) != len(requested)
            or set(requested) - set(allowed[group])
        ):
            raise ValueError("invalid recipe selection")
        allowed[group] = [name for name in allowed[group] if name in requested]
    return allowed


def setup(payload):
    catalog = default_catalog()
    hints = payload.hints or {}
    target = hints.get("function")
    functions = tuple(payload.functions) or ((target,) if target else ())
    if target and functions != (target,):
        raise ValueError("hint function differs from entry")
    opts = dict(
        functions=functions,
        hints=payload.hints,
        tactics=selection(payload),
        rules=tuple(payload.rules),
        tools=tuple(payload.tools),
        budget_s=payload.budget_s,
        max_slots=payload.max_slots,
        max_mem_mb=payload.max_mem_mb,
    )
    return catalog, opts, dict(scheduler=payload.scheduler)


def rejection_summary(rejected):
    """Expose fixed labels and counts, never free-form diagnostics or paths."""
    results = {}
    for row in rejected:
        tool, _, _ = row["candidate"].partition("/")
        if tool not in TOOLS:
            continue
        reason = row["reason"]
        if reason == "source loop annotations require full WP checks":
            category = "loop_annotations"
        elif reason.startswith("tactic ") and "inapplicable" in reason:
            category = "recipe"
        elif "empty statement" in reason or "empty C body" in reason or "no C execution" in reason:
            category = "logic_only"
        elif "straight-line" in reason:
            category = "straight_line"
        elif "pointer" in reason:
            category = "memory"
        elif "finite" in reason or "bound" in reason:
            category = "bounds"
        elif "not exact" in reason:
            category = "precision"
        else:
            category = "fragment"
        results.setdefault(tool, Counter())[category] += 1
    return results


def project(doc, source):
    goals = {
        key: {field: g[field] for field in ("body", "pre", "normal_post", "return_post", "return_type")}
        for key, g in doc["goals"].items()
    }
    routes = []
    for r in doc["routes"]:
        args = r["arguments"].get("params", r["arguments"])
        row = {k: r[k] for k in ("id", "target", "premises", "action", "tool", "tactic")}
        row["params"] = {
            k: args[k]
            for k in (
                "split_index",
                "R",
                "invariant",
                "return_post",
                "facts",
                "exit_kind",
                "logic_count",
                "eps_rnd",
                "eps_approx",
            )
            if k in args
        }
        routes.append(row)
    name, root = next(iter(doc["roots"].items()))
    locations = positions(source, name)
    locations["clause_count"] = count_return_clauses(goals[root]["return_post"])
    return dict(
        roots=doc["roots"],
        goals=goals,
        routes=routes,
        dependencies=doc["dependencies"],
        rejected=len(doc["rejected"]),
        # Only identifiers from the trusted catalog, never translator diagnostics.
        filtered=rejection_summary(doc["rejected"]),
        recipes=doc["problem"]["tactics"],
        locations=locations,
    )


def event(row):
    item = {k: row[k] for k in EVENT if k in row}
    # Never forward free-form tool diagnostics. Keep only simple scalar
    # counterexample assignments, e.g. the x = -1 in countdown's exit gate.
    if row.get("verdict") == "DISPROVED" and row.get("tool") == "z3":
        item["witness"] = dict(
            re.findall(
                r"\b([a-zA-Z_]\w{0,100})\s*=\s*(-?\d{1,80}|True|False)(?=\s*[,\]])",
                row.get("diagnostic", ""),
            )
        )
    return item


def result(report, source):
    folder = Path(report["directory"])
    doc = read_json(folder / "plan.json")
    events = [event(e) for e in read_json(folder / "schedule.json")]
    accepted = {}
    if report["audit_ok"] is True and report["verdict"] == "PROVED":
        index = read_json(folder / "evidence.json")
        for proof in index["proofs"].values():
            accepted.update({target: binding["route"] for target, binding in proof["bindings"].items()})
    resources = report["execution"]
    return dict(
        summary={k: report[k] for k in (*SUMMARY, "selection_s", "plan_s", "limits", "policy_options")},
        usage={k: resources[k] for k in ("peakSlots", "peakMemMb", "slotSeconds", "queueWaitS")},
        graph=project(doc, source),
        accepted=accepted,
        events=sorted(events, key=lambda e: e["order"]),
    )


def evaluate(payload, emit=None):
    catalog, opts, scheduling = setup(payload)
    if not opts["functions"]:
        opts["functions"] = (positions(payload.source)["function"],)
    with TemporaryDirectory(prefix="veriplanner-ui-") as tmp, catalog.activate():
        source = Path(tmp) / "input.c"
        source.write_bytes(payload.source.encode("utf-8"))
        if emit is None:
            graph = engine.plan(source, out=tmp, **opts)
            return dict(
                graph=project(graph.to_dict(), payload.source),
                plan_id=graph.fingerprint(),
                selection=dict(
                    rules=payload.rules,
                    tools=payload.tools,
                    scheduler=payload.scheduler,
                    recipes=opts["tactics"],
                ),
            )

        def observe(kind, fields):
            emit(kind, event(fields))

        token = search_listener.set(observe)
        try:
            report = engine.verify(source, out=tmp, **opts, **scheduling)
            return result(report, payload.source)
        finally:
            search_listener.reset(token)
