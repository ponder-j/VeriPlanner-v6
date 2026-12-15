"""Dual-exit rules, native input/evidence checks, and opt-in musl acceptance."""
import hashlib
import json
import os
import re
from dataclasses import FrozenInstanceError, replace
from pathlib import Path

import pytest
from pycparser import c_ast as C
from receipt_fixtures import docker_argv

from veriplanner.decomp.dual_exit import (
    DualExitGoal,
    ProofNode,
    ProofTree,
    audit_proof_tree,
    lower_goal_to_task,
    tactic_cases_pre,
    tactic_conditional,
    tactic_consequence,
    tactic_seq,
    tactic_split_post,
    tactic_while,
    tool_preconditions,
    verify_goal,
)
from veriplanner.decomp.musl_prep import walk
from veriplanner.runtime.docker_runner import DockerRunResult
from veriplanner.support._c_source import Unsupported, parse_units
from veriplanner.support._native import gappa_script, wp_verdict
from veriplanner.support._obligations import Task, bmc_harness

BMC, WP = "esbmc-bitwuzla", "framac-wp"
docker = pytest.mark.skipif(os.environ.get("RUN_DOCKER_DUAL_EXIT") != "1",
                            reason="set RUN_DOCKER_DUAL_EXIT=1 to run native acceptance")


# Adapted from musl src/math/log1p.c (FreeBSD msun).
# Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
# Developed at SunPro, a Sun Microsystems, Inc. business.
# Permission to use, copy, modify, and distribute this software is freely
# granted, provided that this notice is preserved.
LOG1P = r"""
#include <stdint.h>
#include <math.h>
static const double
 ln2_hi = 6.93147180369123816490e-01, ln2_lo = 1.90821492927058770002e-10,
 Lg1 = 6.666666666666735130e-01, Lg2 = 3.999999999940941908e-01,
 Lg3 = 2.857142874366239149e-01, Lg4 = 2.222219843214978396e-01,
 Lg5 = 1.818357216161805012e-01, Lg6 = 1.531383769920937332e-01,
 Lg7 = 1.479819860511658591e-01;
/*@ requires 0 <= x <= 1; ensures -4 <= \result <= 4; */
double log1p_segment(double x) {
    if (x < 0x1p-53) return x;
    double_t hfsq, f, c, s, z, R, w, t1, t2, dk;
    int k;
    {
        union {double f; uint64_t i;} u = {1.0 + x};
        uint32_t hu = u.i >> 32;
        hu += 0x3ff00000 - 0x3fe6a09e;
        k = (int)(hu >> 20) - 0x3ff;
        c = (x - (u.f - 1.0)) / u.f;
        hu = (hu & 0x000fffff) + 0x3fe6a09e;
        u.i = ((uint64_t)hu << 32) | (u.i & 0xffffffff);
        f = u.f - 1.0;
    }
    hfsq = 0.5*f*f;
    s = f/(2.0+f);
    z = s*s;
    w = z*z;
    t1 = w*(Lg2+w*(Lg4+w*Lg6));
    t2 = z*(Lg1+w*(Lg3+w*(Lg5+w*Lg7)));
    R = t2 + t1;
    dk = k;
    return s*(hfsq+R) + (dk*ln2_lo+c) - hfsq + f + dk*ln2_hi;
}
"""


def log1p_blocks():
    root = DualExitGoal.from_source(LOG1P)
    # Branches on both sides of the tiny-x guard are feasible.
    r1 = "0 <= x <= 1"
    guard, rest = tactic_seq(root, 1, r1)
    r2 = "-0.5 <= f <= 0.5 && 0 <= k <= 1 && -1 <= c <= 1"
    reduction, polynomial = tactic_seq(rest, 3, r2)
    return root, guard, rest, reduction, polynomial, r1, r2


# musl scalbn structure, including both rounds of gradual exponent clamping.
SCALBN = r"""
#include <math.h>
#include <stdint.h>
/*@ requires 0 <= x <= 0x1p-1070 && -2100 <= n <= 2090; ensures 0 <= \result <= 0x1p1023; */
double scalbn_segment(double x, int n) {
    double_t y = x;
    if (n > 1023) {
        y *= 0x1p1023;
        n -= 1023;
        if (n > 1023) {
            y *= 0x1p1023;
            n -= 1023;
            if (n > 1023) n = 1023;
        }
    } else if (n < -1022) {
        y *= 0x1p-1022 * 0x1p53;
        n += 1022 - 53;
        if (n < -1022) {
            y *= 0x1p-1022 * 0x1p53;
            n += 1022 - 53;
            if (n < -1022) n = -1022;
        }
    }
    union {double f; uint64_t i;} u;
    u.i = (uint64_t)(0x3ff+n)<<52;
    return y * u.f;
}
"""


def scalbn_blocks():
    root = DualExitGoal.from_source(SCALBN)
    r = "-1022 <= n <= 1023 && 0 <= y <= 0x1p976 && (y <= 1 || n <= 44)"
    return root, *tactic_seq(root, 2, r), r


def test_musl_fragments_preflight_and_kernel_input():
    _, guard, _, reduction, tail, _, _ = log1p_blocks()
    for g in (guard, reduction):
        c = lower_goal_to_task(g, BMC)
        assert "void vp_block(" in c.code and "double_t" not in c.code
        harness = bmc_harness(c, BMC)
        assert len(parse_units(harness)) == 2
        assert "__ESBMC_assert" in harness and "static const double" in harness
    task = lower_goal_to_task(tail, "gappa")
    assert "double vp_block(double f, double c, int k)" in task.code
    script = gappa_script(task)
    assert "rnd(" in script and "not (" in script and script.count("in [0,1]") >= 3
    assert "Lg7" in task.code and "float<ieee_64, ne>" in script
    assert all(lower_goal_to_task(tail, tool).target == "ensures" for tool in (WP, BMC))
    _, a, b, _ = scalbn_blocks()
    assert tool_preconditions(a, BMC) and tool_preconditions(b, BMC)
    assert "uint64_t" in lower_goal_to_task(b, BMC).code
    for g in (guard, reduction, tail, a, b):
        assert all(s not in lower_goal_to_task(g, WP).code.lower() for s in ("admit", "axiom", r"assume \false"))


def test_three_blocks_entry_value_and_typed_early_returns():
    src = r"""/*@ requires 0 <= x <= 9; ensures \result >= x; */
    int f(int x) { if (x == 0) return x++; x++; if (x == 3) return x; x++; return x; }"""
    root = DualExitGoal.from_source(src)
    a, rest = tactic_seq(root, 2, r"x == \old(x) + 1")
    b, c = tactic_seq(rest, 2, r"x == \at(x,Pre) + 2")
    assert a.entry_snapshots == b.entry_snapshots == c.entry_snapshots == {"x": "vp_pre_x"}
    with pytest.raises(TypeError):
        a.entry_snapshots["x"] = "changed"
    with pytest.raises(FrozenInstanceError):
        a.pre = "0"
    left, middle, tail = (lower_goal_to_task(g, BMC) for g in (a, b, c))
    assert "const int vp_pre_x = x;" in left.code and left.code.count("x++") == 2
    assert "if (x == 0) {" in left.code and "int vp_ret = (x++);" in left.code
    assert "int vp_pre_x)" in middle.code and "int vp_pre_x)" in tail.code
    assert "vp_pre_x = x;" not in middle.code + tail.code
    assert r"ensures (\result >= vp_pre_x)" in tail.code
    harness = bmc_harness(left, BMC)
    unit = parse_units(harness)[0]
    branch = next(n for n in walk(unit.function.ast.body) if isinstance(n, C.If))
    items = branch.iftrue.block_items
    assert [type(n) for n in items] == [C.Decl, C.FuncCall, C.Return]
    assert items[1].name.name == "__ESBMC_assert" and harness.count("__ESBMC_assert(") == 2


def test_nested_dangling_else_all_exits_and_false_fallthrough():
    g = DualExitGoal.from_source(r"/*@ ensures \result > 0; */ int f(int x){"
                                 "if(x) if(x>2) return 3; else return 1; return 2;}")
    left, _ = tactic_seq(g, 1, r"\false")
    code = lower_goal_to_task(left, WP).code
    assert code.count("assert vp_return_goal:") == 2 and r"assert vp_normal_goal: \false;" in code
    assert bmc_harness(lower_goal_to_task(left, BMC), BMC).count("__ESBMC_assert(") == 3
    assert lower_goal_to_task(g, WP).target == "ensures"


def test_conditional_epsilon_valid_and_invalid_without_docker(tmp_path):
    g = DualExitGoal.from_source(r"/*@ ensures \result == x; */ int f(int x){if(x < 0) return x;}",
                                 normal_post="x >= 0")
    yes, no = tactic_conditional(g)
    assert yes.statements == ("return x;",) and no.statements == ()
    assert lower_goal_to_task(yes, BMC).target == "ensures"
    proof = verify_goal(no, "z3", log_dir=tmp_path, runner=object())
    assert proof.verdict == "PROVED" and audit_proof_tree(ProofTree(proof).to_json())
    bad = verify_goal(replace(no, normal_post="x > 0"), "z3", log_dir=tmp_path)
    assert bad.verdict == "DISPROVED" and "x" in bad.receipt.diagnostic
    with pytest.raises(ValueError):
        audit_proof_tree(ProofTree(bad))


def test_while_cases_consequence_and_split_post(tmp_path):
    g = DualExitGoal.from_source(r"/*@ requires x == 1 || x == 2; ensures 0 <= \result && \result < 3; */"
                                 "int f(int x){while (x > 0) { if(x == 2)return x; --x; }}",
                                 normal_post="x == 0 && x < 1")
    a, b = tactic_cases_pre(g)
    assert (a.pre, b.pre) == ("(x == 1)", "(x == 2)")
    init, body, end = tactic_while(g, "0 <= x <= 2")
    assert init.statements == end.statements == () and len(body.statements) == 2
    assert all(verify_goal(i, "z3", log_dir=tmp_path).verdict == "PROVED" for i in (init, end))
    assert lower_goal_to_task(body, BMC).code.count("vp_return_goal:") == 1
    assert [n.normal_post for n in tactic_split_post(g)] == ["(x == 0)", "(x < 1)"]
    assert [n.return_post for n in tactic_split_post(g, "return")] == [r"(0 <= \result)", r"(\result < 3)"]
    sides, inner = tactic_consequence(g, pre="x >= 0", normal_post="x == 0", return_post=r"\result == 2")
    assert len(sides) == 3 and inner.return_post == r"(\result == 2)"
    assert [verify_goal(s, "z3", log_dir=tmp_path).verdict for s in sides] == ["PROVED"] * 3


def test_atomic_loops_disjoint_variables_and_local_gotos():
    g = DualExitGoal.from_source(r"/*@ ensures \result >= 0; */ int f(int x){"
        "for(int i=0;i<2;i++){if(x==0)continue; if(x==1)break;} "
        "for(int i=0;i<3;i++){if(i==x)return i;} return 0;}")
    a, b = tactic_seq(g, 1, r"\true")
    assert tool_preconditions(a, BMC) and tool_preconditions(b, BMC)
    loop = replace(a, body="while(x>0){if(x==2)break; --x;}")
    assert tool_preconditions(loop, WP)
    with pytest.raises(Unsupported, match="boundary"):
        tactic_while(loop, "x >= 0")
    jump = DualExitGoal.from_source(r"/*@ ensures \result == 1; */ int f(void){goto L; L: return 1;}")
    assert tool_preconditions(jump, BMC)
    with pytest.raises(Unsupported, match="goto"):
        tactic_seq(jump, 1, r"\true")


@pytest.mark.parametrize("body", ["goto missing;", "break;", "if(1)continue;"])
def test_escaping_control_is_rejected(body):
    with pytest.raises(Unsupported):
        DualExitGoal(body, r"\true", r"\true", r"\true")


def test_tool_preconditions_fail_before_execution(tmp_path):
    _, guard, _, reduction, _, _, _ = log1p_blocks()
    for goal, tool in [(guard, "gappa"), (guard, "z3"), (reduction, "no-adapter")]:
        with pytest.raises(Unsupported):
            verify_goal(goal, tool, log_dir=tmp_path, runner=object())
    assert list(tmp_path.iterdir()) == []
    for context in ("int mutable;", "static const double *ptr;", "volatile const int v = 1;"):
        with pytest.raises(Unsupported):
            DualExitGoal.from_source(context + r"/*@ ensures \result == 0; */ int f(void){return 0;}")
    unsafe = DualExitGoal.from_source(r"/*@ ensures \result == 0; */ int f(int x){if(x++)return 0;}",
                                      normal_post=r"\true")
    with pytest.raises(Unsupported):
        tactic_conditional(unsafe)
    with pytest.raises(Unsupported, match="finite"):
        lower_goal_to_task(DualExitGoal.from_source(r"/*@ ensures \result <= 0; */ double f(double x){return x;}"),
                           "gappa")


def test_aliases_constants_and_nested_assertion_locations():
    src = r"""const float_t cap = 2.0f;
    /*@ ensures \result >= 0; */ float_t f(float_t x){if(x>0){if(x>cap){
    /*@ assert positive: x >= cap; */ return cap;}} return 0;}"""
    c = bmc_harness(Task(src, "f", "ensures"), BMC)
    assert "const float cap" in c and "float_t" not in c and c.count("__ESBMC_assert(") == 3
    unbraced = src.replace("if(x>cap){", "if(x>cap)").replace("return cap;}}", "return cap;}")
    inner = [n for n in walk(parse_units(bmc_harness(Task(unbraced, "f", "ensures"), BMC))[0].function.ast.body)
             if isinstance(n, C.If)][1]
    assert isinstance(inner.iftrue, C.Compound) and len(inner.iftrue.block_items) == 2
    malformed = src.replace("/*@ assert positive: x >= cap; */ return cap;",
                            "return /*@ assert positive: x >= cap; */ cap;")
    with pytest.raises(Unsupported, match="boundary"):
        bmc_harness(Task(malformed, "f", "ensures"), BMC)


def test_original_entry_in_suffix_annotation_and_explicit_math_typedef():
    src = r"""typedef double double_t;
    static const double shift = 1;
    /*@ requires 0 <= x <= 1; ensures \result >= \old(x + shift); */
    double_t f(double_t x){ x += shift; x += shift;
    /*@ assert kept: x >= \at(x,Pre); */ return x; }"""
    root = DualExitGoal.from_source(src)
    a, rest = tactic_seq(root, 1, r"x >= \old(x)")
    _, c = tactic_seq(rest, 1, r"x >= \old(x)")
    entry = lower_goal_to_task(a, WP).code
    assert "const double vp_pre_x = x;" in entry
    # Inspect syntactic lowering independently. The cut did not establish
    # finiteness of the rewritten x, so this WP model must decline it.
    from veriplanner.decomp.dual_exit import _lower_c
    with pytest.raises(Unsupported, match="finite floating"):
        lower_goal_to_task(c, WP)
    tail = _lower_c(c).code
    assert "assert kept: (x >= vp_pre_x);" in tail and "double_t" not in tail
    assert "vp_pre_x = x;" not in tail and "vp_pre_x + shift" in tail


def test_z3_keeps_ieee_special_values_and_exact_literals(tmp_path):
    g = DualExitGoal("{}", r"\true", "x == x", r"\true", {"x": "float_t"})
    assert verify_goal(g, "z3", log_dir=tmp_path).verdict == "DISPROVED"
    finite = replace(g, pre=r"\is_finite(x)")
    assert audit_proof_tree(ProofTree(verify_goal(finite, "z3", log_dir=tmp_path)))
    src = r"/*@ ensures \result <= 0x1.000000000000001p0; */ double f(void){return 1.0;}"
    with pytest.raises(Unsupported, match="not exact"):
        lower_goal_to_task(DualExitGoal.from_source(src), BMC)


def test_wp_needs_kernel_rows_at_both_exits(tmp_path):
    _, guard, *_ = log1p_blocks()
    task = lower_goal_to_task(guard, WP)
    locations = [(task.code.count("\n", 0, m.start())+1, m[1]) for m in re.finditer(
        r"/\*@ assert (vp_\w+_goal):", task.code)]
    assert len(locations) == 2
    for rows in (locations, locations[:1], locations[1:]):
        goals = [dict(function=task.name, property="vp_block_assert_"+name, line=line, file="/work/input.c",
                      passed=True, smoke=False, verdict="valid") for line, name in rows]
        (tmp_path / "goals.json").write_text(json.dumps(goals))
        table = "file\tline\tfunction\tproperty kind\tproperty\tstatus\n" + "".join(
            f"input.c\t{g['line']}\tvp_block\tuser assertion\t{g['property']}\tValid\n" for g in goals)
        (tmp_path / "properties.tsv").write_text(table)
        result = DockerRunResult((), "fixture", 0, f"[wp] Proved goals: {len(rows)} / {len(rows)}\n",
                                 "", 1, False, False, True)
        assert wp_verdict(result, task, tmp_path) == ("PROVED" if rows == locations else "ERROR")


class ReportedBMC:
    """Test double for evidence transport only."""

    def run(self, tool, args, **kwargs):
        return DockerRunResult(docker_argv(tool,args,kwargs["mounts"][0].host_path), "fixture", 0, "VERIFICATION SUCCESSFUL\n", "", 0.1,
                               False, False, True)


def test_tree_replays_rules_and_rejects_tampering(tmp_path):
    g = DualExitGoal.from_source(r"/*@ ensures \result == 2; */ int f(int x){if(x<0)return 2;}",
                                 normal_post="x >= 0")
    a, b = tactic_conditional(g)
    leaves = (verify_goal(a, BMC, runner=ReportedBMC(), log_dir=tmp_path),
              verify_goal(b, "z3", log_dir=tmp_path))
    tree = ProofTree(ProofNode(g, "conditional", leaves))
    assert audit_proof_tree(tree.to_json(), expected_root=g)
    for change in ("delete", "swap", "spec", "tool", "hash", "root"):
        data = json.loads(tree.to_json())
        node = data["root"]
        if change == "delete":
            node["children"].pop()
        elif change == "swap":
            node["children"].reverse()
        elif change == "spec":
            node["children"][0]["goal"]["return_post"] = r"\true"
        elif change == "tool":
            node["children"][0]["receipt"]["tool"] = "gappa"
        elif change == "hash":
            node["children"][0]["receipt"]["files"]["execution.json"] = "0" * 64
        else:
            node["goal"]["pre"] = r"\false"
        with pytest.raises(ValueError):
            audit_proof_tree(json.dumps(data), expected_root=g)
    (Path(leaves[0].receipt.directory) / "harness.c").write_bytes(b"tampered")
    with pytest.raises(ValueError, match="SHA256"):
        audit_proof_tree(tree)


def test_audit_rebuilds_native_command_even_with_matching_log_digest(tmp_path):
    root, *_ = scalbn_blocks()
    leaf = verify_goal(root, BMC, log_dir=tmp_path, runner=ReportedBMC())
    receipt = leaf.receipt
    path = Path(receipt.directory) / "execution.json"
    data = json.loads(path.read_bytes())
    data["runs"][0]["command"].insert(1, "--no-assertions")
    path.write_bytes(json.dumps(data).encode())
    files = receipt.files | {path.name: hashlib.sha256(path.read_bytes()).hexdigest()}
    with pytest.raises(ValueError, match="arguments"):
        audit_proof_tree(ProofTree(replace(leaf, receipt=replace(receipt, files=files))))


@pytest.mark.parametrize("legacy_math", [False, True])
@pytest.mark.parametrize("assertion_labels", [True, False])
def test_audit_requires_exact_bmc_math_harness(tmp_path, legacy_math, assertion_labels):
    goal = DualExitGoal.from_source(r"/*@ requires \is_finite(x); ensures \abs(\result) >= 0; */ "
                                    "double f(double x) { return x; }")
    task = lower_goal_to_task(goal, BMC)
    leaf = verify_goal(goal, BMC, log_dir=tmp_path, runner=ReportedBMC())
    receipt = leaf.receipt
    path = Path(receipt.directory) / "harness.c"
    assert b"__builtin_fabs(" in path.read_bytes()
    harness = bmc_harness(task, BMC, exact_logic=True).encode()
    if legacy_math:
        harness = b"#include <math.h>\n" + harness.replace(b"__builtin_fabs",b"fabs")
    if not assertion_labels:
        harness = re.sub(rb'"[^"\n]*goal"', b'"ACSL obligation"', harness)

    def tree_with_harness(contents):
        path.write_bytes(contents)
        files = receipt.files | {path.name: hashlib.sha256(contents).hexdigest()}
        return ProofTree(replace(leaf, receipt=replace(receipt, files=files)))

    if legacy_math or not assertion_labels:
        if harness != bmc_harness(task, BMC, exact_logic=True).encode():
            with pytest.raises(ValueError, match="BMC harness"):
                audit_proof_tree(tree_with_harness(harness))
            return
    assert audit_proof_tree(tree_with_harness(harness))
    weakened = harness.replace(b" >= ((double)0LL)", b" >= ((double)-1LL)", 1)
    assert weakened != harness
    for tampered in (weakened, harness + b"\n"):
        with pytest.raises(ValueError, match="BMC harness or verdict mismatch"):
            audit_proof_tree(tree_with_harness(tampered))


def test_audit_verifies_docker_entrypoint_and_mount_binding(tmp_path):

    class DockerArgvBMC:
        def run(self, tool, args, *, mounts, timeout_s):
            cmd = docker_argv(tool,args,mounts[0].host_path)
            return DockerRunResult(cmd, "test-c", 0, "VERIFICATION SUCCESSFUL\n", "", 0.1,
                                   False, False, True)

    root, *_ = scalbn_blocks()
    leaf = verify_goal(root, BMC, log_dir=tmp_path, runner=DockerArgvBMC())
    assert audit_proof_tree(ProofTree(leaf))
    path = Path(leaf.receipt.directory) / "execution.json"
    data = json.loads(path.read_bytes())
    data["runs"][0]["command"][-1] = "/work/other.c"
    path.write_bytes(json.dumps(data).encode())
    files = leaf.receipt.files | {path.name: hashlib.sha256(path.read_bytes()).hexdigest()}
    with pytest.raises(ValueError, match="Docker binding"):
        audit_proof_tree(ProofTree(replace(leaf, receipt=replace(leaf.receipt, files=files))))


def test_offline_tree_replays_every_rule(tmp_path):
    root = DualExitGoal.from_source(r"/*@ requires x == 1 || x == 2; ensures 0 <= \result && \result <= 2; */"
                                    "int f(int x){while(x > 0){if(x == 2)return x; --x;} return x;}")
    def leaf(g, tool=BMC):
        return verify_goal(g, tool, runner=ReportedBMC(), log_dir=tmp_path)

    loop, tail = tactic_seq(root, 1, "x == 0")
    cases = []
    for g in tactic_cases_pre(loop):
        init, body, exit_ = tactic_while(g, "0 <= x <= 2")
        guard, decrement = tactic_seq(body, 1, "0 < x <= 2")
        yes, no = tactic_conditional(guard)
        branch = ProofNode(guard, "conditional", (leaf(yes), leaf(no, "z3")))
        step = ProofNode(body, "seq", (branch, leaf(decrement)), dict(split_index=1, R="0 < x <= 2"))
        cases.append(ProofNode(g, "while", (leaf(init, "z3"), step, leaf(exit_, "z3")),
                               dict(invariant="0 <= x <= 2")))
    sides, strong = tactic_consequence(tail, return_post=r"\result == 0 && \result <= 1")
    split = ProofNode(strong, "split_post", tuple(leaf(g) for g in tactic_split_post(strong, "return")),
                      dict(exit_kind="return"))
    finish = ProofNode(tail, "consequence", (*[leaf(g, "z3") for g in sides], split),
                       dict(return_post=strong.return_post))
    tree = ProofTree(ProofNode(root, "seq", (ProofNode(loop, "cases_pre", tuple(cases)), finish),
                              dict(split_index=1, R="x == 0")))
    assert audit_proof_tree(tree.to_json(), expected_root=root)
    changed = json.loads(tree.to_json())
    changed["root"]["children"][0]["children"][1]["arguments"]["invariant"] = "x > 0"
    with pytest.raises(ValueError, match="while premises"):
        audit_proof_tree(json.dumps(changed))


def test_gappa_leaf_audit_requires_all_three_native_invocations(tmp_path):
    class Kernel:
        def run(self, tool, args, *, mounts, timeout_s):
            output = ""
            if tool == "gappa":
                output = "Section Generated_by_Gappa. Lemma l1 : True. Proof. exact I. Qed. End Generated_by_Gappa."
            if tool == "coqc":
                output = "Closed under the global context\n"
                (Path(mounts[0].host_path) / "Certificate.vo").write_bytes(b"test object")
            return DockerRunResult(docker_argv(tool,args,mounts[0].host_path,"gappa"), "fixture", 0, output, "", 0.1, False, False, True)
    _, _, _, _, tail, *_ = log1p_blocks()
    node = verify_goal(tail, "gappa", runner=Kernel(), log_dir=tmp_path)
    assert audit_proof_tree(ProofTree(node))
    r = node.receipt
    path = Path(r.directory) / "execution.json"
    log = json.loads(path.read_bytes())
    log["runs"].pop()
    path.write_bytes(json.dumps(log).encode())
    r = replace(r, files=r.files | {path.name: hashlib.sha256(path.read_bytes()).hexdigest()})
    with pytest.raises(ValueError, match="chain"):
        audit_proof_tree(ProofTree(replace(node, receipt=r)))


@pytest.mark.docker
@docker
def test_docker_biconditional_accepts_matching_truth_values(tmp_path):
    source = r"""/*@ ensures \result != 0 <==> d == c; */
int equivalent(int d, int c) { return d == c ? -3 : 0; }"""
    goal = DualExitGoal.from_source(source)
    leaf = verify_goal(goal, BMC, log_dir=tmp_path, timeout_s=30)
    assert leaf.verdict == "PROVED"
    assert audit_proof_tree(ProofTree(leaf), expected_root=goal)

    for result in ("0", "-3"):
        wrong = DualExitGoal.from_source(source.replace("d == c ? -3 : 0", result))
        rejected = verify_goal(wrong, BMC, log_dir=tmp_path, timeout_s=30)
        assert rejected.verdict == "ERROR"
        log = json.loads((Path(rejected.receipt.directory) / "execution.json").read_bytes())
        run, = log["runs"]
        output = run["stdout"] + run["stderr"]
        assert "VERIFICATION FAILED" in output and re.search(r"FAILED.*vp_return_goal", output)


@pytest.mark.docker
@docker
def test_docker_log1p(tmp_path):
    root, guard, rest, reduction, polynomial, r1, r2 = log1p_blocks()
    def certify(g, tool):
        n = verify_goal(g, tool, log_dir=tmp_path, timeout_s=180)
        assert n.verdict == "PROVED", n.receipt
        return n
    tail = ProofNode(rest, "seq", (certify(reduction, BMC), certify(polynomial, "gappa")),
                     {"split_index": 3, "R": r2})
    for tool in (WP, BMC):
        tree = ProofTree(ProofNode(root, "seq", (certify(guard, tool), tail), {"split_index": 1, "R": r1}))
        path = tmp_path / f"log1p-{tool}.json"
        path.write_text(tree.to_json(), encoding="utf-8")
        assert audit_proof_tree(path.read_text(encoding="utf-8"), expected_root=root)


@pytest.mark.docker
@docker
def test_docker_scalbn(tmp_path):
    root, prefix, suffix, r = scalbn_blocks()
    leaves = tuple(verify_goal(g, BMC, log_dir=tmp_path, timeout_s=180) for g in (prefix, suffix))
    assert [n.verdict for n in leaves] == ["PROVED", "PROVED"], [n.receipt for n in leaves]
    tree = ProofTree(ProofNode(root, "seq", leaves, {"split_index": 2, "R": r}))
    path = tmp_path / "scalbn.json"
    path.write_text(tree.to_json(), encoding="utf-8")
    assert audit_proof_tree(path.read_text(encoding="utf-8"), expected_root=root)
