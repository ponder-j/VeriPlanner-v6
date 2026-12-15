"""Planner candidates and independently reconstructed domain joins."""

import json
from dataclasses import replace

import pytest

from veriplanner.decomp import domain_partition, dual_exit
from veriplanner.decomp.dual_exit import (
    DualExitGoal,
    ProofNode,
    ProofTree,
    audit_proof_tree,
    tactic_conditional,
    verify_goal,
)
from veriplanner.rules.partition import join, propose

GUARDED = r"""/*@ requires -1 <= z <= 1;
    ensures z <= 0 ==> \abs(\result - \exp(z)) <= 0.01;
    ensures 0 <= z ==> \abs(\result - \exp(z)) <= 0.02; */
    double polynomial(double z) {return 1.0 + z;}"""


def bounded():
    return DualExitGoal.from_source(
        r"""/*@ requires -2 <= x <= 2; ensures \true; */
        void clip(double x){if (x < 0.0) {} }""",
        normal_post=r"\true",
    )


def full(typ="double"):
    return DualExitGoal("", r"\true", r"\true", r"\true", {"x": typ}, return_type=typ)


def prove(g, folder):
    if not g.body.strip():
        node = verify_goal(g, "z3", log_dir=folder)
        assert node.verdict == "PROVED"
        return node
    parts = tuple(verify_goal(p, "z3", log_dir=folder) for p in tactic_conditional(g))
    return ProofNode(g, "conditional", parts)


def test_proposals_do_not_start_a_solver(monkeypatch):
    def forbidden(*_args, **_kwargs):
        pytest.fail("a planning pass launched a solver")

    for module in (dual_exit, domain_partition):
        monkeypatch.setattr(module, "verify_goal", forbidden)
    for root in (bounded(), full(), DualExitGoal.from_source(GUARDED)):
        assert propose(root) == propose(root)
    root = DualExitGoal.from_source(
        r"/*@ requires -1 <= x <= 1; ensures \result == x; */ double f(double x){return x;}"
    )
    assert propose(root) is None
    assert propose(replace(root, at_entry=False)) is None


@pytest.mark.parametrize("root", [bounded(), full(), full("float")])
def test_partition_join_is_an_ordinary_auditable_tree(root, tmp_path, monkeypatch):
    action, args, premises = propose(root)
    assert action == "partition_join"
    assert args["logic_count"] == 3
    assert args["predicates"] == [g.pre for g in premises[3:]]
    assert all(not g.body for g in premises[:3])
    if root.pre == r"\true":
        assert args["predicates"] == [
            r"\is_NaN(x)",
            r"\is_plus_infinity(x)",
            r"\is_minus_infinity(x)",
            r"\is_finite(x)",
        ]
    else:
        assert len(premises) == 5
    children = tuple(prove(g, tmp_path) for g in premises)
    # No rediscovery is allowed at commit or replay.
    monkeypatch.setattr(
        domain_partition,
        "suggest_domain_boundaries",
        lambda *_a, **_k: pytest.fail("new search"),
    )
    result = join(root, action, json.loads(json.dumps(args)), children)
    assert result == join(root, action, args, children)
    assert result.tactic == "consequence" and result.children[-1].tactic == "cases_pre"
    assert result.children[:3] == children[:3]
    assert audit_proof_tree(ProofTree(result).to_json(), expected_root=root)
    for changed in (
        children[1:],
        children[:-1],
        (*children[:-2], children[-1], children[-2]),
    ):
        with pytest.raises(ValueError, match="premises"):
            join(root, action, args, changed)
    with pytest.raises(ValueError):
        join(root, action, args | {"logic_count": 1}, children)
    with pytest.raises(ValueError):
        join(root, action, args | {"predicates": args["predicates"][::-1]}, children)


def test_guarded_return_retains_both_obligations_at_overlap(tmp_path):
    # An empty C body makes each branch directly checkable by the Z3 adapter.
    source = GUARDED.replace("z <= 0", "z <= 1").replace("0 <= z", "z <= 1")
    root = replace(DualExitGoal.from_source(source), body="", normal_post=r"\true")
    action, args, premises = propose(root)
    assert (action, args) == ("guarded_return", {})
    cover, left, right = premises
    assert left.pre == right.pre and left.return_post != right.return_post
    children = tuple(prove(g, tmp_path) for g in (cover, left, right))
    proof = join(root, action, args, children)
    assert audit_proof_tree(ProofTree(proof).to_json(), expected_root=root)
    with pytest.raises(ValueError, match="premises"):
        join(root, action, args, (children[0], children[2], children[1]))


def test_guarded_split_does_not_require_an_error_bound_pattern(tmp_path):
    root = DualExitGoal.from_source(r"""/*@ requires -1 <= z <= 1;
        ensures z < 0 ==> \result == 0;
        ensures z >= 0 ==> \result == 1; */
        double indicator(double z){ return z >= 0; }""")
    action, args, (cover, *cells) = propose(root)
    assert action == "guarded_return" and args == {} and len(cells) == 2
    assert verify_goal(cover, "z3", log_dir=tmp_path).verdict == "PROVED"


def test_coverage_gap_is_never_assumed(tmp_path):
    source = GUARDED.replace("z <= 0", "z < 0").replace("0 <= z", "0 < z")
    goal = DualExitGoal.from_source(source)
    action, _, (cover, *cells) = propose(goal)
    assert action == "guarded_return" and len(cells) == 2
    assert verify_goal(cover, "z3", log_dir=tmp_path).verdict == "DISPROVED"
    assert propose(DualExitGoal.from_source(GUARDED.replace("z <= 0", r"\result <= 0"))) is None
