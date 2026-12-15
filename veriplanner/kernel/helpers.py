"""Bind modular helper certificates to the exact proof scope."""

from __future__ import annotations

import re
from dataclasses import dataclass

from pycparser import c_ast as C

from veriplanner.decomp.musl_prep import walk
from veriplanner.support._c_source import (
    Unsupported,
    value_type,
)
from veriplanner.support._c_source import digest as _digest
from veriplanner.support._predicate import parse, rename_free
from veriplanner.translators.domains import _SCALARS, TOOL


@dataclass(frozen=True)
class VerifiedHelperContract:
    function_name: str
    declaration: str
    proof_tree_sha256: str


def export_verified_helper_contract(tree, *, function_name):
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.goals import _signature
    from veriplanner.kernel.proof import ProofTree

    if isinstance(tree, str):
        tree = ProofTree.from_json(tree)
    node = tree.root
    if (
        not re.fullmatch(r"[A-Za-z_]\w*", function_name)
        or function_name.startswith(("vp_", "__"))
        or node.receipt is None
        or node.receipt.tool != TOOL
    ):
        raise Unsupported("verified helper export needs an exhaustive root proof and a public name")
    audit_proof_tree(tree, expected_root=node.goal)
    goal = node.goal
    old = {s: rf"\old({n})" for n, s in goal.entry_snapshots.items()}
    clauses = (
        f"/*@\n  requires {goal.pre};\n  assigns \\nothing;\n"
        f"  ensures {rename_free(parse(goal.return_post), old).text};\n*/\n"
    )
    declaration = clauses + _signature(goal.return_type, function_name, goal.parameters) + ";"
    return VerifiedHelperContract(function_name, declaration, _digest(tree.to_json()))


def _contract_constants(goal, formals, pre, post):
    """Bind every exported scalar constant under its own translation unit."""
    from veriplanner.decomp.musl_prep import render
    from veriplanner.kernel.goals import _names
    from veriplanner.support._c_source import scalar_constants

    unit = goal._unit
    typedefs = unit.function.typedefs
    constants = scalar_constants(unit)
    refs = _names(pre + " " + post) - set(formals)
    bindings = {}
    for name in sorted(refs & constants.keys()):
        decl = constants[name]
        typ = value_type(decl.type, typedefs)
        if typ not in _SCALARS or decl.init is None:
            raise ValueError("helper contract requires an initialized scalar global")
        # The same printed cast can have a different meaning under a typedef.
        casts = tuple(value_type(n.type, typedefs) for n in walk(decl.init) if isinstance(n, C.Typename))
        if any(c not in _SCALARS for c in casts) or any(isinstance(n, C.ID) for n in walk(decl.init)):
            raise ValueError("helper contract constant is not self-contained")
        bindings[name] = (typ, render(decl.init), casts)
    return bindings


def _check_helper_links(goal, declarations, children):
    from veriplanner.kernel.goals import _conjunction
    from veriplanner.kernel.proof import ProofTree
    from veriplanner.support._c_source import contracted_helpers

    helpers = contracted_helpers(goal._unit)
    called = {
        n.name.name
        for n in walk(goal._unit.function.ast.body)
        if isinstance(n, C.FuncCall) and isinstance(n.name, C.ID)
    }
    if (
        not called
        or called != {d["function"] for d in declarations}
        or len(called) != len(declarations)
        or len(children) != len(declarations)
    ):
        raise ValueError("proof must bind every external contract exactly once")
    for declaration, helper_node in zip(declarations, children):
        name = declaration["function"]
        proof = ProofTree(helper_node)
        export = export_verified_helper_contract(proof, function_name=name)
        if name not in helpers:
            raise ValueError("caller lacks the required helper contract")
        bound = helpers[name]
        exact = helper_node.goal
        caller_constants = _contract_constants(
            goal, dict(bound.parameters), _conjunction(bound.requires), _conjunction(bound.ensures)
        )
        helper_constants = _contract_constants(
            exact, dict(exact.parameters), exact.pre, exact.return_post
        )
        if caller_constants != helper_constants:
            raise ValueError("caller and helper contract constants differ")
        rename = {p: n for (p, _), (n, _) in zip(bound.parameters, exact.parameters)}
        snapshots = {n: f"vp_pre_{n}" for n, _ in exact.parameters}
        from veriplanner.support._predicate import pre_expr

        req = rename_free(parse(_conjunction(bound.requires)), rename).text
        post = pre_expr(rename_free(parse(_conjunction(bound.ensures)), rename), snapshots)
        post = rename_free(post, snapshots).text
        if (
            export.proof_tree_sha256 != declaration["proof_tree_sha256"]
            or goal.fp_contract
            and not exact.fp_contract
            or bound.return_type != exact.return_type
            or [t for _, t in bound.parameters] != [t for _, t in exact.parameters]
            or req != exact.pre
            or post != exact.return_post
        ):
            raise ValueError("caller contract differs from the independently certified helper")


def link_verified_helper_contracts(tree, helpers):
    """Attach independently audited callee proofs to a modular caller tree."""
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.proof import ProofNode, ProofTree

    declarations, children = [], []
    for name, proof in sorted(helpers.items()):
        export = export_verified_helper_contract(proof, function_name=name)
        declarations.append({"function": name, "proof_tree_sha256": export.proof_tree_sha256})
        children.append(proof.root)
    _check_helper_links(tree.root.goal, declarations, children)
    linked = ProofTree(
        ProofNode(tree.root.goal, "verified_helpers", (tree.root, *children), {"bindings": declarations})
    )
    audit_proof_tree(linked, expected_root=tree.root.goal)
    return linked
