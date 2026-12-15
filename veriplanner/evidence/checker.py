"""The event loop cannot promote a candidate to a proof without this check."""

from veriplanner.ir.proof import read_json
from veriplanner.kernel.audit import audit_proof_tree
from veriplanner.kernel.proof import ProofTree
from veriplanner.runtime.evidence import receipt_path


def check(route, goal, children, outcome):
    if outcome.verdict != "PROVED":
        return
    bind(route, goal, children, outcome.proof)
    audit_proof_tree(ProofTree(outcome.proof), expected_root=goal)


def bind(route, goal, children, node):
    """Verify the link between a plan edge and its concrete proof subtree."""
    if not node or node.goal != goal:
        raise ValueError("backend returned a proof of another goal")
    if route.action != "verify":
        from veriplanner.rules.assembly import check_assembly

        return check_assembly(route, goal, children, node)
    if node.tactic != "verify" or not node.receipt or node.receipt.tool != route.tool:
        raise ValueError("unexpected solver receipt")
    if node.arguments.get("adapter") != route.arguments.get("adapter"):
        raise ValueError("evidence belongs to a different backend or translator")
    log = read_json(receipt_path(node.receipt.directory) / "execution.json")
    if log.get("tactic") != route.arguments.get("recipe"):
        raise ValueError("evidence for a different strategy")
