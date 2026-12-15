"""Error composition consumes checked child nodes without launching any leaf backend."""

import os
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

import pytest

from veriplanner.backends import dispatch, smt
from veriplanner.decomp import coq_error_compose as errors
from veriplanner.decomp import dual_exit
from veriplanner.decomp.dual_exit import DualExitGoal, ProofNode, ProofTree, Receipt
from veriplanner.ir import sha256_file
from veriplanner.runtime.budget import ResourceBudget

ABS = "error_decomp"
REL = "rel_error_decomp"
ABS_ARGS = {"eps_rnd": "0.125", "eps_approx": "0.125"}
REL_ARGS = {"eps_rnd_abs": "0.125", "eps_approx_rel": "0.25"}


def goal_for(action):
    allowance = r"0.25 + 0.5 * \abs(x)" if action == REL else "0.25"
    return DualExitGoal.from_source(
        r"/*@ requires 1 <= x <= 2; ensures \abs((real)\result - x) <= "
        + allowance
        + "; */ double f(double x) { return x + 0.0; }"
    )


def children_for(goal, action, args):
    # Boundary fixture only. Full tree replay is exercised separately with actual tools.
    def node(task, tool):
        receipt = Receipt(tool, "PROVED", dual_exit._goal_digest(task), 1, "unused", {}, "")
        return ProofNode(task, "verify", arguments={"tool": tool}, receipt=receipt)

    premises = errors.error_premises(goal, action, args)
    tools = ("z3", "gappa", "coq-interval", "coq-interval")
    return tuple(node(g, t) for g, t in zip(premises, tools[: len(premises)], strict=True))


@pytest.fixture
def runner(monkeypatch):
    """Simulate the compiler process only, leaving task reconstruction and hashes intact."""
    from receipt_fixtures import docker_argv
    calls = []

    def run(name, args, *, mounts, timeout_s):
        calls.append(name)
        folder = Path(mounts[0].host_path)
        if name == "coq-interval":
            (folder / "IntervalGoal.vo").write_bytes(b"fixture")
        command = docker_argv(name, args, folder, "coq-interval")
        return SimpleNamespace(
            command=command,
            returncode=0,
            stdout="Closed under the global context\n" if name == "coq-interval" else "",
            stderr="",
            timed_out=False,
            cancelled=False,
            termination_confirmed=True,
        )

    def unexpected(*args, **kwargs):
        pytest.fail("composition must not query a leaf or re-run the solver")

    monkeypatch.setattr(dispatch, "verify_goal", unexpected)
    monkeypatch.setattr(smt, "_solve", unexpected)
    monkeypatch.setattr(errors, "_prove_premises", unexpected)
    return SimpleNamespace(run=run, calls=calls, budget=ResourceBudget(2, 4096))


@pytest.mark.parametrize("action,args", [(ABS, ABS_ARGS), (REL, REL_ARGS)])
@pytest.mark.parametrize("reduced", [False, True])
def test_ordered_premises_composition_and_cache_recheck(tmp_path, runner, action, args, reduced):
    goal = goal_for(action)
    if reduced:
        args = args | {"ideal_red_expr": "vp_pre_x + 0"}
    before = args.copy()
    children = children_for(goal, action, args)
    assert len(children) == (4 if reduced else 3)
    budget, rounding, approximation, *_ = (n.goal for n in children)
    assert not budget.body and rounding.body == goal.body and not approximation.body
    options = {"runner": runner, "log_dir": tmp_path / "jobs", "timeout_s": 10}
    verdict, node, diagnostic = errors.compose_error(goal, action, args, children, **options)
    assert verdict == "PROVED" and not diagnostic and args == before
    assert node.arguments["eps_red_abs" if action == REL else "eps_red"] == "0"
    restored = ProofTree.from_json(ProofTree(node).to_json()).root
    errors.bind_error(goal, action, args, children, restored)
    assert runner.calls == ["coq-interval", "coqchk"]

    receipt = node.arguments["composition"]
    source = Path(receipt["directory"]) / "IntervalGoal.v"
    source.write_bytes(source.read_bytes() + b"\n")
    with pytest.raises(ValueError, match="SHA256"):
        errors.compose_error(goal, action, args, children, **options)
    assert runner.calls == ["coq-interval", "coqchk"]
    receipt["files"][source.name] = sha256_file(source)
    with pytest.raises(ValueError, match="source implication"):
        errors.bind_error(goal, action, args, children, node)


@pytest.mark.parametrize(
    "action,args",
    [
        ("unknown", ABS_ARGS),
        (None, ABS_ARGS),
        (ABS, []),
        (ABS, {}),
        (ABS, ABS_ARGS | {"composition": None}),
        (ABS, ABS_ARGS | {"eps_rnd": True}),
        (ABS, ABS_ARGS | {"eps_rnd": 0.125}),
        (ABS, ABS_ARGS | {"eps_red": None}),
        (ABS, ABS_ARGS | {"exact_poly_expr": "x * 2"}),
        (ABS, ABS_ARGS | {"ideal_red_expr": ""}),
        (ABS, ABS_ARGS | {"eps_rnd": "-0.1"}),
        (ABS, ABS_ARGS | {"eps_rnd": "0.5"}),
        (REL, REL_ARGS | {"eps_red_rel": "0.01"}),
        (REL, ABS_ARGS),
        # The product of two 25% error factors exceeds a 50% target.
        (REL, {"eps_rnd_rel": "0.25", "eps_approx_rel": "0.25"}),
    ],
)
def test_invalid_static_rule(action, args):
    with pytest.raises(ValueError):
        errors.error_premises(goal_for(action), action, args)


@pytest.mark.parametrize("action,args", [(ABS, ABS_ARGS), (REL, REL_ARGS)])
def test_analysis_cannot_substitute_an_entry_value_for_a_modified_exit_variable(action, args):
    # At entry the ideal x equals the exact value 1. At return it is zero.
    goal = DualExitGoal(
        "x = 0.0; return 1.0;",
        "x == 1",
        r"\false",
        r"\abs(\result - x) <= 0.25",
        (("x", "double"),),
        return_type="double",
        at_entry=False,
    )
    with pytest.raises(ValueError, match="stable input"):
        errors.error_premises(goal, action, args)


def test_bad_children_rejected_before_composition(tmp_path, runner):
    goal = goal_for(ABS)
    children = children_for(goal, ABS, ABS_ARGS)
    first = children[0]
    options = {"runner": runner, "log_dir": tmp_path, "timeout_s": 10}
    for bad in (
        children[::-1],
        children[1:],
        [*children],
        (None, *children[1:]),
        (replace(first, receipt=replace(first.receipt, verdict="UNKNOWN")), *children[1:]),
        (replace(first, receipt=children[1].receipt), *children[1:]),
    ):
        with pytest.raises(ValueError):
            errors.compose_error(goal, ABS, ABS_ARGS, bad, **options)
    for invalid in (True, float("nan"), -1):
        with pytest.raises(ValueError):
            errors.compose_error(
                goal, ABS, ABS_ARGS, children, **(options | {"timeout_s": invalid})
            )
    verdict, node, _ = errors.compose_error(
        goal, ABS, ABS_ARGS, children, **(options | {"timeout_s": 0})
    )
    assert verdict == "TIMEOUT" and node is None and runner.calls == []


def test_binding_rejects_substitution(tmp_path, runner):
    goal = goal_for(ABS)
    children = children_for(goal, ABS, ABS_ARGS)
    _, node, _ = errors.compose_error(
        goal, ABS, ABS_ARGS, children, runner=runner, log_dir=tmp_path, timeout_s=5
    )
    for bad in (
        replace(node, goal=replace(goal, pre="x == 1")),
        replace(node, tactic=REL),
        replace(node, receipt=children[0].receipt),
        replace(node, children=children[::-1]),
        replace(node, arguments=node.arguments | {"eps_rnd": "0x1p-3"}),
        replace(node, arguments=node.arguments | {"composition": {"directory": []}}),
        replace(node, arguments=ABS_ARGS),
    ):
        with pytest.raises(ValueError):
            errors.bind_error(goal, ABS, ABS_ARGS, children, bad)
    assert runner.calls == ["coq-interval", "coqchk"]


@pytest.mark.docker
@pytest.mark.skipif(os.getenv("RUN_DOCKER_ENGINE") != "1", reason="set RUN_DOCKER_ENGINE=1")
@pytest.mark.parametrize("action,args", [(ABS, ABS_ARGS), (REL, REL_ARGS)])
def test_recompose_existing_proof_with_real_kernel(tmp_path, action, args):
    from veriplanner.runtime.docker_runner import NativeDockerRunner

    goal = goal_for(action)
    active = NativeDockerRunner()
    options = {"runner": active, "log_dir": tmp_path, "timeout_s": 25}
    if action == ABS:
        tree = errors.verify_error_decomp(goal, **args, **options)["proof_tree"]
    else:
        tree = errors.verify_rel_error_decomp(goal, **args, **options)
    assert tree and dual_exit.audit_proof_tree(tree, expected_root=goal)
    children = tree.root.children
    verdict, node, diagnostic = errors.compose_error(goal, action, args, children, **options)
    assert verdict == "PROVED", diagnostic
    errors.bind_error(goal, action, args, children, node)
    assert dual_exit.audit_proof_tree(ProofTree(node).to_json(), expected_root=goal)
