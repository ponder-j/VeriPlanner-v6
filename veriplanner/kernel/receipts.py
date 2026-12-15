"""Rebuild solver inputs and validate the evidence for a single proof leaf."""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict

from veriplanner.ir import sha256_file
from veriplanner.runtime.evidence import receipt_path
from veriplanner.support._c_source import parse_units

from .goals import _has_loop_annotations, _loop_properties
from .proof import _goal_digest


def _audit_leaf(node, replayed_smt=None):
    """Authorize the original theorem using an explicitly installed, pinned verifier."""
    from veriplanner.extensions import Evidence, current_catalog, default_catalog

    r = node.receipt
    if not r or node.children or r.verdict != "PROVED" or r.goal_sha256 != _goal_digest(node.goal):
        raise ValueError("incomplete or mismatched Verify receipt")
    catalog = current_catalog()
    if r.tool in default_catalog().backends:
        backend = catalog.backend(r.tool)
        if node.arguments != {"tool": r.tool}:
            raise ValueError("unexpected built-in backend binding")
        checker = catalog.checkers[backend.checker]
        wp = "wp-timeout" in backend.capabilities
    else:
        # No import and no solver discovery from a serialized plan. New producers can
        # be absent at replay time when a registered checker knows their evidence.
        binding = node.arguments.get("adapter")
        if (
            set(node.arguments) != {"tool", "adapter"}
            or node.arguments["tool"] != r.tool
            or not isinstance(binding, dict)
            or binding.get("backend") != r.tool
        ):
            raise ValueError("missing external backend binding")
        checker = catalog.checkers.get(binding.get("checker"))
        if not checker or binding.get("checker_version") != checker.version:
            raise ValueError("unknown or incompatible evidence checker")
        if r.tool in catalog.backends and binding != catalog.manifest(r.tool):
            raise ValueError("extension changed since execution")
        wp = False
    if r.wp_goal_timeout is not None and (
        not wp or type(r.wp_goal_timeout) is not int or r.wp_goal_timeout < 1
    ):
        raise ValueError("invalid Frama-C WP goal timeout")
    folder = receipt_path(r.directory)
    files = {p.name: sha256_file(p) for p in folder.iterdir() if p.is_file()}
    if r.files != files:
        raise ValueError("leaf evidence SHA256 mismatch")
    log = json.loads((folder / "execution.json").read_bytes())
    if "adapter" in node.arguments and (
        log.get("adapter") != node.arguments["adapter"]
        or log.get("tool") != r.tool
        or log.get("verdict") != "PROVED"
    ):
        raise ValueError("certificate belongs to another adapter")
    if checker.verify(Evidence(node, folder, log, replayed_smt)) is not True:
        raise ValueError("independent evidence check failed")
    if _has_loop_annotations(node.goal):
        if r.tool != "framac-wp":
            raise ValueError("unchecked loop annotations in leaf")
        _audit_loop_properties(node)


def _audit_loop_properties(child):
    """Check that full WP emitted each annotated invariant, frame and variant obligation."""
    from veriplanner.translators.wp import lower_wp

    code = lower_wp(child.goal).code
    task = next(u for u in parse_units(code) if u.function.name == "vp_block")
    counts = Counter(_loop_properties(task))
    if any(kind not in ("invariant", "assigns", "variant") for _, kind in counts):
        raise ValueError("cannot audit unsupported loop annotation")
    goals = json.loads((receipt_path(child.receipt.directory) / "goals.json").read_bytes())
    properties = defaultdict(set)
    for g in goals:
        if g["smoke"] or g["verdict"] != "valid" or not g["passed"]:
            continue
        prop = re.fullmatch(r"vp_block_loop_(invariant|assigns|variant)(?:_\w+)?", g["property"])
        if prop is None:
            continue
        part = re.search(r"_(established|preserved|positive|decrease)(?:_part\d+)?$", g.get("goal", ""))
        if prop[1] == "assigns" or part:
            properties[g["line"], prop[1], "frame" if part is None else part[1]].add(g["property"])
    required = {
        "invariant": ("established", "preserved"),
        "assigns": ("frame",),
        "variant": ("positive", "decrease"),
    }
    for (line, kind), count in counts.items():
        if any(len(properties[line, kind, part]) < count for part in required[kind]):
            raise ValueError(f"incomplete loop {kind} evidence")
