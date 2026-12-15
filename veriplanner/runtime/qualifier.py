"""Cross-check Frama-C WP results against its log and kernel property table."""

from __future__ import annotations

import csv
import io
import json
import re
from collections import defaultdict
from enum import StrEnum
from pathlib import PurePosixPath


class WPVerdict(StrEnum):
    PROVED = "PROVED"
    UNKNOWN = "UNKNOWN"
    TIMEOUT = "TIMEOUT"


def _origin(function: str, prop: str) -> str:
    # WP strips leading underscores from generated identifiers.
    return prop.lstrip("_").removeprefix(function.lstrip("_") + "_")


def _matches_property(function: str, prop: str, kind: str) -> bool:
    # WP names a VC by its ACSL origin. The kernel table prints the ACSL
    # expression instead, and uses the same kind for assigns and loop assigns.
    origin = _origin(function, prop)
    if kind.startswith("precondition of "):
        callee = kind.removeprefix("precondition of ").lstrip("_")
        return prop.lstrip("_").startswith(callee + "_requires")
    if origin.startswith("assert_rte_"):
        return re.sub(r"_\d+$", "", origin.removeprefix("assert_rte_")) == kind
    kinds = {"ensures": "postcondition", "exits": "postcondition", "terminates": "termination clause",
             "loop_invariant": "loop invariant", "loop_variant": "loop variant",
             "loop_assigns": "assigns clause", "assigns": "assigns clause", "assert": "user assertion"}
    return any(origin.startswith(prefix) and kind == expected for prefix, expected in kinds.items())


def _check_properties(tsv: str, goals: list[dict], terminating: int, unreachable: int) -> None:
    reader = csv.DictReader(io.StringIO(tsv), delimiter="\t", strict=True)
    required = {"function", "property", "property kind", "status"}
    if not required.issubset(reader.fieldnames or ()):
        raise ValueError("missing native property table columns")
    functions = {g["function"] for g in goals}
    rows = []
    for row in reader:
        if None in row or not all(row[k] for k in required):
            raise ValueError("incomplete property table row")
        if row["function"] in functions and row["property kind"] != "precondition":
            rows.append(row)

    # Multiple split VCs establish a single property iff all parts pass.
    groups = defaultdict(list)
    for g in goals:
        key = (g["function"], g["property"], g.get("file", ""), str(g.get("line", "")))
        groups[key].append(g)
    for (function, prop, file, line), parts in groups.items():
        valid = all(g["passed"] and g["verdict"] == "valid" for g in parts)
        matches = [i for i, row in enumerate(rows) if row["function"] == function
                   and (not line or row.get("line") == line)
                   and (not file or PurePosixPath(file).name == row.get("file"))
                   and (row["property"] == prop or _matches_property(function, prop, row["property kind"]))]
        # Frama-C 33 does not export a kernel row for a WP loop-variant VC.
        if not matches and _origin(function, prop).startswith("loop_variant"):
            continue
        # Two dereferences or call preconditions can share one location. Each
        # consumes one distinct row. With mixed statuses the match is ambiguous.
        if not matches or (len(matches) > 1 and
                           (not file or not line or len({rows[i]["status"] for i in matches}) > 1)):
            raise ValueError(f"missing or ambiguous property table evidence for {prop}")
        row = rows.pop(matches[0])
        if (row["status"] == "Valid") != valid:
            raise ValueError(f"property status disagrees with WP goals for {prop}")

    # The table contains the properties discharged by CFG shortcuts, omitted
    # from JSON. Smoke diagnostics do not create kernel properties.
    if (len(rows) != terminating + unreachable or any(r["status"] != "Valid" for r in rows)
            or sum(r["property kind"] == "termination clause" for r in rows) < terminating):
        raise ValueError("property table and native shortcut counts disagree")


def _wp_verdict(wp_json, stdout: str, properties_tsv: str, target: str | None = None) -> WPVerdict:
    report = json.loads(wp_json) if isinstance(wp_json, (str, bytes)) else wp_json
    if not isinstance(report, list) or not report:
        raise ValueError("missing WP goal report")
    ids = set()
    for goal in report:
        if (not isinstance(goal, dict) or type(goal.get("smoke")) is not bool
                or type(goal.get("passed")) is not bool or not all(
                    isinstance(goal.get(k), str) and goal[k] for k in ("function", "property", "verdict"))):
            raise ValueError("incomplete WP goal evidence")
        if "goal" in goal:
            if goal["goal"] in ids:
                raise ValueError("duplicate WP goal")
            ids.add(goal["goal"])
    raw = [g for g in report if not g["smoke"]]
    smoke = [g for g in report if g["smoke"]]
    functions = {g["function"] for g in raw}
    if not raw or any(g["function"] not in functions for g in smoke):
        raise ValueError("missing non-smoke WP evidence for a reported function")
    if (target is not None and target not in functions) or not all(
            any(g["function"] == f and "_ensures" in g["property"] for g in raw) for f in functions):
        raise ValueError("missing functional verification conditions")
    summary = re.findall(r"^\s*(?:\[wp\]\s*)?Proved goals:\s*(\d+)\s*/\s*(\d+)\s*$", stdout, re.M)
    if len(summary) != 1:
        raise ValueError("missing or ambiguous WP summary")
    shortcuts = {}
    for name, value in re.findall(r"^[ \t]*(Unreachable|Terminating):([^\r\n]*)", stdout, re.M):
        if name in shortcuts or not value.strip().isdecimal():
            raise ValueError(f"malformed or duplicate {name} summary")
        shortcuts[name] = int(value)
    failures = [g for g in raw if not g["passed"] or g["verdict"] != "valid"]
    smoke_passed = sum(g["passed"] for g in smoke)
    total = len(report) + sum(shortcuts.values())
    passed = total - len(failures) - (len(smoke) - smoke_passed)
    if tuple(map(int, summary[0])) != (passed, total):
        raise ValueError("WP JSON and stdout goal counts disagree")
    smoke_counts = re.findall(r"^[ \t]*Smoke Tests:([^\r\n]*)", stdout, re.M)
    if smoke_counts and (len(smoke_counts) != 1 or not re.fullmatch(
            rf"\s*{smoke_passed}\s*/\s*{len(smoke)}\s*", smoke_counts[0])):
        raise ValueError("WP JSON and stdout smoke counts disagree")
    _check_properties(properties_tsv, raw, shortcuts.get("Terminating", 0), shortcuts.get("Unreachable", 0))
    for line in stdout.splitlines():
        if ("Warning:" in line and re.search(r"unsupported|not supported|memory model|unsound|skipped", line, re.I)
                and "Skipped RTE guards: unaligned pointers" not in line
                and "Skipped RTE guards: invalid function pointer calls" not in line):
            raise ValueError("native WP diagnostic requires review: " + line.strip())
    if smoke_passed != len(smoke):
        return WPVerdict.UNKNOWN
    if any(g["verdict"] in ("timeout", "stepout") for g in failures):
        return WPVerdict.TIMEOUT
    return WPVerdict.UNKNOWN if failures else WPVerdict.PROVED
