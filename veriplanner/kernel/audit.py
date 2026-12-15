"""Reconstruct all premises from the root without consulting the scheduler."""

from __future__ import annotations

from contextlib import contextmanager
from contextvars import ContextVar

from .inference import derive
from .proof import ProofTree
from .receipts import _audit_leaf, _audit_loop_properties

_internal_smt = ContextVar("veriplanner_internal_smt", default=None)


@contextmanager
def internal_replay_scope():
    """Share only replayed UNSAT queries during one portfolio invocation.

    Each leaf still reconstructs its task and reads its evidence. A new scope
    starts empty, and callers doing final disk replay run outside this scope.
    """
    token = _internal_smt.set(set())
    try:
        yield
    finally:
        _internal_smt.reset(token)


def audit_proof_tree(tree, *, expected_root=None, on_visit=None):
    """Replay every rule and check every leaf against its on-disk evidence.

    Supply expected_root when importing someone else's JSON to pin the theorem.
    Native transcripts are evidence from the trusted runner, not signatures.
    """
    if isinstance(tree, str):
        tree = ProofTree.from_json(tree)
    if expected_root is not None and tree.root.goal != expected_root:
        raise ValueError("proof tree has a different root theorem")
    replayed_smt = _internal_smt.get()
    if replayed_smt is None:
        replayed_smt = set()

    def visit(n, path):
        on_visit(path, False)
        check(n, path)
        on_visit(path, True)

    def check(n, path):
        if n.tactic == "verify":
            _audit_leaf(n, replayed_smt)
            return
        if n.tactic == "verified_helpers":
            from veriplanner.kernel.helpers import _check_helper_links

            if (
                n.receipt is not None
                or len(n.children) < 2
                or n.children[0].goal != n.goal
                or set(n.arguments) != {"bindings"}
                or len(n.arguments["bindings"]) != len(n.children) - 1
            ):
                raise ValueError("malformed modular helper proof")
            _check_helper_links(n.goal, n.arguments["bindings"], n.children[1:])
            audit(n.children[0], path + ".0" if on_visit else "")
            return
        if n.receipt is not None:
            raise ValueError("unexpected receipt on a proof rule")
        children = derive(n.goal, n.tactic, n.arguments, replay=True)
        if children != tuple(child.goal for child in n.children):
            raise ValueError(f"{n.tactic} premises do not close this goal")
        if n.tactic == "loop_annotate":
            (child,) = n.children
            if child.tactic != "verify" or child.receipt is None or child.receipt.tool != "framac-wp":
                raise ValueError("loop annotation requires a full Frama-C WP receipt")
        for i, child in enumerate(n.children):
            audit(child, f"{path}.{i}" if on_visit else "")
        if n.tactic == "loop_annotate":
            _audit_loop_properties(n.children[0])

    audit = visit if on_visit else check
    audit(tree.root, "0")
    return True
