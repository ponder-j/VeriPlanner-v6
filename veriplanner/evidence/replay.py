"""Proof correctness is independent of search statistics and policy selection."""

from dataclasses import asdict
from pathlib import Path

from veriplanner.evidence.checker import bind
from veriplanner.frontend.problem import recover
from veriplanner.ir import sha256_canonical_json, sha256_file
from veriplanner.ir.proof import (
    FORMAT,
    ProofRoute,
    VerificationProblem,
    read_json,
    write_json,
)
from veriplanner.kernel.audit import audit_proof_tree
from veriplanner.kernel.proof import ProofTree
from veriplanner.runtime.evidence import receipt_path

EVIDENCE_FORMAT = "veriplanner.evidence.v6.1"


def _trace_bindings(key, tree, state, edges):
    positions = {id(node): i for i, node in enumerate(tree.nodes())}
    pending, result = [key], {}
    while pending:
        target = pending.pop()
        if target in result:
            continue
        rid = state.winners[target]
        result[target] = {"route": rid, "node": positions[id(state.proofs[target])]}
        pending.extend(edges[rid].premises)
    return result


def _recheck_bindings(document, name, key, tree, bindings):
    """Check the selected AND/OR path without rerunning the policy or importing plugins."""
    nodes = list(tree.nodes())
    edges = {r["id"]: r for r in document["routes"]}
    if len(edges) != len(document["routes"]) or bindings[key]["node"] != 0:
        raise ValueError("duplicate route or wrong root proof")
    visited = set()

    def resolve(k):
        if k not in bindings:
            raise ValueError("missing selected premise")
        idx = bindings[k]["node"]
        if type(idx) is not int or not 0 <= idx < len(nodes):
            raise ValueError("invalid proof position")
        return nodes[idx]

    pending = [key]
    while pending:
        target = pending.pop()
        if target in visited:
            continue
        visited.add(target)
        node = resolve(target)
        raw = edges.get(bindings[target]["route"])
        if raw is None or raw["target"] != target:
            raise ValueError("selected route does not prove the requested goal")
        route = ProofRoute(**{k: v for k, v in raw.items() if k != "id"})
        if (
            route.id != raw["id"]
            or sha256_canonical_json([name, target in document["roots"].values(), asdict(node.goal)])
            != target
            or sha256_canonical_json(document["goals"][target])
            != sha256_canonical_json(asdict(node.goal))
        ):
            raise ValueError("selected route or goal identity mismatch")
        if route.action == "verify" and (
            route.premises or route.tactic != route.arguments.get("recipe", {}).get("name", "default")
        ):
            raise ValueError("invalid leaf binding")
        children = tuple(resolve(child) for child in route.premises)
        bind(route, node.goal, children, node)
        pending.extend(route.premises)
    if visited != set(bindings):
        raise ValueError("unexpected proof binding")


def save_proofs(plan, state, folder):
    goals, _ = recover(plan.problem, plan.frontend_records)
    index = {}
    edges = {r.id: r for r in plan.routes}
    for i, (name, goal) in enumerate(goals.items()):
        # A modular entry also needs all callee contracts. Unused helpers
        # are never inferred from the success of just the top-level call.
        key = sha256_canonical_json([name, name in plan.roots, asdict(goal)])
        tree = ProofTree(state.proofs[key])
        file = folder / f"tree-{i}.json"
        file.write_bytes(tree.to_json().encode())
        index[name] = {
            "path": file.name,
            "sha256": sha256_file(file),
            "bindings": _trace_bindings(key, tree, state, edges),
        }
    write_json(
        folder / "evidence.json",
        {
            "format": EVIDENCE_FORMAT,
            "plan_sha256": sha256_file(folder / "plan.json"),
            "proofs": index,
        },
    )


def replay(directory, *, source=None):
    folder = Path(directory).resolve(strict=True)
    index = read_json(folder / "evidence.json")
    if (
        index["format"] != EVIDENCE_FORMAT
        or sha256_file(folder / "plan.json") != index["plan_sha256"]
    ):
        raise ValueError("proof plan hash mismatch")
    doc = read_json(folder / "plan.json")
    if doc.get("format") != FORMAT:
        raise ValueError("invalid plan format")
    spec = VerificationProblem.load(doc["problem"])
    if source is not None and sha256_file(source) != spec.sources[spec.source]:
        raise ValueError("different original source")
    records = doc["frontend_records"]
    goals, needs = recover(spec, records)
    requested = spec.functions if spec.frontend == "modular" else goals.keys()
    if set(goals) != set(index["proofs"]) or set(doc["roots"]) != set(requested):
        raise ValueError("proof does not cover exactly the requested roots and callees")
    trees = {}
    keys = {}
    for name, goal in goals.items():
        row = index["proofs"][name]
        file = (folder / row["path"]).resolve(strict=True)
        if file.parent != folder or sha256_file(file) != row["sha256"]:
            raise ValueError("changed proof tree")
        keys[name] = key = sha256_canonical_json([name, name in doc["roots"], asdict(goal)])
        if name in doc["roots"] and doc["roots"][name] != key:
            raise ValueError("root identity mismatch")
        if sha256_canonical_json(doc["goals"][key]) != sha256_canonical_json(asdict(goal)) or doc[
            "dependencies"
        ].get(key, []) != [keys[d] for d in needs.get(name, ())]:
            raise ValueError("goal or dependency mismatch")
        tree = ProofTree.from_json(file.read_text(encoding="utf-8"))
        for node in tree.nodes():
            if node.tactic in ("error_decomp", "rel_error_decomp", "symbolic_binade"):
                comp = node.arguments.get("composition")
                if not isinstance(comp, dict) or not receipt_path(
                    comp["directory"]
                ).resolve().is_relative_to(folder):
                    raise ValueError("composition evidence is outside the run")
            if node.tactic == "symbolic_binade":
                table = node.arguments.get("table")
                if not isinstance(table, dict) or not receipt_path(table["directory"]).resolve().is_relative_to(folder):
                    raise ValueError("table evidence is outside the run")
            if node.receipt and not receipt_path(node.receipt.directory).resolve().is_relative_to(
                folder
            ):
                raise ValueError("leaf evidence is outside the run")
        audit_proof_tree(tree, expected_root=goal)
        _recheck_bindings(doc, name, key, tree, row["bindings"])
        trees[name] = tree
    if spec.frontend == "modular":
        from veriplanner.frontend.modules import audit

        if not audit(records, trees):
            raise ValueError("invalid modular certificate")
    return True
