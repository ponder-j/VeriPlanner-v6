"""Direct, library-internal calls, with C linkage and weak-alias resolution."""
from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

from pycparser import c_ast as C

from .musl_prep import Function

if TYPE_CHECKING:
    from veriplanner.kernel.proof import ProofTree

    from .cil_frontend import CILArtifact


class _Calls(C.NodeVisitor):
    def __init__(self, function):
        self.scopes = [set(function.parameters)]
        self.names = set()
        self.indirect = False
        self.visit(function.ast.body)

    def visit_Compound(self, node):
        self.scopes.append(set())
        self.generic_visit(node)
        self.scopes.pop()

    visit_For = visit_Compound

    def visit_Decl(self, node):
        if not isinstance(node.type, C.FuncDecl):
            self.scopes[-1].add(node.name)
            self.visit(node.type)
        if node.init:
            self.visit(node.init)

    def visit_UnaryOp(self, node):
        if node.op not in ("sizeof", "_Alignof"):
            self.generic_visit(node)

    def visit_FuncCall(self, node):
        if isinstance(node.name, C.ID) and not any(node.name.name in s for s in self.scopes):
            self.names.add(node.name.name)
        else:
            self.indirect = True
        self.generic_visit(node)


@dataclass
class CallDAG:
    nodes: dict[str, Function]
    edges: frozenset[tuple[str, str]]

    @classmethod
    def from_snapshot(cls, snapshot, view="portable"):
        return cls.from_units(snapshot.units(view))

    @classmethod
    def from_units(cls, units):
        functions, aliases = [], {}
        for defs, names in units:
            functions.extend(defs)
            aliases.update(names)
        counts = Counter(f.name for f in functions)
        nodes, local, external = {}, {}, {}
        for f in functions:
            static = "static" in f.ast.decl.storage
            key = f"{f.path}::{f.name}" if static and counts[f.name] > 1 else f.name
            if key in nodes:
                raise ValueError(f"duplicate definition: {key}")
            nodes[key] = f
            if static:
                local[f.path, f.name] = key
            else:
                external[f.name] = key
        edges = set()
        for caller, f in nodes.items():
            for name in _Calls(f).names:
                visited = set()
                while name in aliases and name not in visited and (f.path, name) not in local:
                    visited.add(name)
                    name = aliases[name]
                callee = local.get((f.path, name), external.get(name))
                if callee is not None:
                    edges.add((caller, callee))
        return cls(nodes, frozenset(edges))

    def callees(self, name):
        return frozenset(b for a, b in self.edges if a == name)

    @classmethod
    def from_cil(cls, raw_cil, function):
        """Read the closed reachable graph of an elaborated CIL program."""
        from .cil_frontend import _inspect_cil_calls

        dag, missing, objects = _inspect_cil_calls(raw_cil, function)
        if missing or objects:
            from veriplanner.support._c_source import Unsupported

            raise Unsupported("missing definitions: " + ", ".join(sorted(missing | objects)))
        return dag

    def bottom_up(self, root, *, stop_at=()):
        """Return callee-first order, optionally treating selected vertices as leaves."""
        from veriplanner.support._c_source import Unsupported

        if root not in self.nodes:
            raise Unsupported(f"missing definition of {root}")
        order, done, visiting = [], set(), set()

        def visit(name):
            if name in visiting:
                raise Unsupported(f"recursive helper call to {name}")
            if name in done:
                return
            visiting.add(name)
            if name == root or name not in stop_at:
                for child in sorted(self.callees(name)):
                    visit(child)
            visiting.remove(name)
            done.add(name)
            order.append(name)

        visit(root)
        return tuple(order)

    def transitive_closure(self):
        adjacency = {name: self.callees(name) for name in self.nodes}
        closure = {}
        for name in self.nodes:
            pending, reached = list(adjacency[name]), set()
            while pending:
                child = pending.pop()
                if child not in reached:
                    reached.add(child)
                    pending.extend(adjacency[child] - reached)
            closure[name] = frozenset(reached)
        return closure

    def sccs(self):
        closure = self.transitive_closure()
        return frozenset(frozenset({a} | {b for b in closure[a] if a in closure[b]})
                         for a in self.nodes)

    @property
    def is_acyclic(self):
        return all(a not in reachable for a, reachable in self.transitive_closure().items())


def _helper_declaration(name, goal):
    from veriplanner.kernel.goals import _signature
    from veriplanner.support._predicate import parse, rename_free

    old = {snapshot: rf"\old({formal})" for formal, snapshot in goal.entry_snapshots.items()}
    ensures = rename_free(parse(goal.return_post), old).text
    return (f"/*@\n  requires {goal.pre};\n  assigns \\nothing;\n  ensures {ensures};\n*/\n"
            + _signature(goal.return_type, name, goal.parameters) + ";")


def _helper_contract(function):
    """Validate the source contract, leaving unannotated helpers for inlining."""
    from veriplanner.support._c_source import Unsupported

    from .acsl_slicer import parse_contract

    if not function.contract:
        return None
    clauses = parse_contract(function.contract)
    if not any(c.kind == "ensures" for c in clauses) or any(
            c.behavior or c.kind not in ("requires", "ensures")
            and (c.kind != "assigns" or c.text != r"\nothing") for c in clauses):
        raise Unsupported(f"unsupported modular contract of {function.name}")
    return function.contract


@dataclass(frozen=True)
class ModularProof:
    function: str
    artifact: CILArtifact
    proof_tree: ProofTree


@dataclass(frozen=True)
class ModularCertificate:
    """A CIL program and a callee-first list of source-bound proof trees."""

    program: CILArtifact
    proofs: tuple[ModularProof, ...]

    def to_json(self):
        def location(artifact):
            return {"directory": artifact.directory, "metadata_sha256": artifact.files["cil_meta.json"]}

        return json.dumps({"program": location(self.program), "proofs": [
            {"function": step.function, "artifact": location(step.artifact),
             "proof_tree": json.loads(step.proof_tree.to_json())} for step in self.proofs]}, indent=2)

    @classmethod
    def from_json(cls, raw):
        from veriplanner.kernel.proof import ProofTree

        from .cil_frontend import CILArtifact

        def load(location):
            folder = Path(location["directory"])
            meta = json.loads((folder / "cil_meta.json").read_bytes())
            return CILArtifact(meta["function_name"], (folder / "canonical.c").read_bytes().decode(),
                               (folder / "cil_raw.c").read_bytes().decode(), meta["raw_source_sha256"],
                               meta["canonical_sha256"], meta["raw_cil_sha256"], meta["de_folded_returns"],
                               meta["frama_c_command"], str(folder),
                               {**meta["files"], "cil_meta.json": location["metadata_sha256"]},
                               tuple(meta["warnings"]))

        data = json.loads(raw)
        return cls(load(data["program"]), tuple(
            ModularProof(step["function"], load(step["artifact"]), ProofTree.from_json(json.dumps(step["proof_tree"])))
            for step in data["proofs"]))


def audit_modular_certificate(certificate, *, expected_root=None):
    """Audit the source inputs, every proof tree, and every call-site contract."""
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.goals import DualExitGoal
    from veriplanner.support._c_source import contracted_helpers

    from .cil_frontend import _check_helper_effects, _extract, _prepare, _units, read_checked_cil

    if isinstance(certificate, str):
        certificate = ModularCertificate.from_json(certificate)
    program = certificate.program
    meta = read_checked_cil(program).metadata
    root = program.function_name
    if meta.get("helper_mode") != "bundle" or meta["contract_override"] is not None:
        raise ValueError("modular audit requires the original bundled program")
    dag = CallDAG.from_cil(program.raw_cil_c, root)
    order = dag.bottom_up(root)
    names = tuple(step.function for step in certificate.proofs)
    expected_names = tuple(n for n in order if n == root or _helper_contract(dag.nodes[n]) is not None)
    if names != expected_names:
        raise ValueError("modular proof steps do not match the contracted call DAG")
    exported = {}
    for step in certificate.proofs:
        artifact = step.artifact
        name = step.function
        part = read_checked_cil(artifact).metadata
        order = dag.bottom_up(name, stop_at=set(names) - {name})
        frontier = set(order) & (set(names) - {name})
        inline = [n for n in order if n != name and n not in frontier]
        if (artifact.function_name != name or part.get("helper_mode") != "inline"
                or part.get("source_path") != meta.get("source_path")
                or part["raw_source_sha256"] != meta["raw_source_sha256"]
                or part.get("extra_sources") != meta.get("extra_sources")
                or part["files"].get("cil_before_inline.c") != program.raw_cil_sha256
                or part["inline_calls"] != inline or part["modular_calls"] != sorted(frontier)
                or part.get("build_inputs") != meta.get("build_inputs")
                or not inline and artifact.raw_cil_sha256 != program.raw_cil_sha256
                or part["contract_override"] is not None):
            raise ValueError(f"modular implementation mismatch for {name}")
        stubs = {callee: exported[callee] for callee in frontier}
        expected, *_ = _extract(artifact.raw_cil_c, name, True,
                                inlined=bool(inline), retain_cil_returns=True, stubs=stubs)
        if expected != artifact.canonical_c:
            raise ValueError(f"modular contract stub mismatch for {name}")
        goal = DualExitGoal.from_source(expected, name)
        if goal.fp_contract != certificate.proofs[-1].proof_tree.root.goal.fp_contract:
            raise ValueError("modular proofs disagree on floating-point contraction")
        calls = _Calls(goal._unit.function)
        if calls.indirect or calls.names != frontier or set(contracted_helpers(goal._unit)) != frontier:
            raise ValueError(f"modular proof must bind every call in {name}")
        if name != root:
            # Stub effects are covered by previous proofs. Check every concrete
            # body summarized by this theorem, including any inlined descendants.
            for callee in (name, *inline):
                source, *_ = _prepare(program.raw_cil_c, callee, True, defold_only=True)
                unit, = _units(source)
                _check_helper_effects(unit, dag, scalar=callee == name, modular=True)
        audit_proof_tree(step.proof_tree, expected_root=goal)
        exported[name] = _helper_declaration(name, goal)
    if expected_root is not None and goal != expected_root:
        raise ValueError("modular proof has a different root theorem")
    return True
