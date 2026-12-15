"""Regression checks for order-sensitive obligations and scalar translations."""

import os
from contextlib import nullcontext

import pytest
from pycparser import c_parser

from veriplanner.decomp.dual_exit import DualExitGoal, ProofTree, audit_proof_tree, verify_goal
from veriplanner.decomp.lean4_worker import Lean4WorkerPool
from veriplanner.support._c_source import Unsupported, literal_fraction
from veriplanner.support._native import _bounded_floats, _gappa_equal_inputs, _gappa_rational
from veriplanner.support._predicate import parse
from veriplanner.tactics import use_tactic
from veriplanner.tactics.angle_patterns import _anchor
from veriplanner.translators import translate
from veriplanner.translators.literals import _number

REAL_BACKENDS = ("coq-interval", "lean4-real")
BAD_PRE = r"\is_finite(x) && x == 0 && 1.0 / x == 1.0"
GOOD_PRE = r"\is_finite(x) && x > 0 && 1.0 / x == 1.0"


def scalar(pre, post, typ="double"):
    return DualExitGoal("", pre, post, r"\true", {"x": typ})


@pytest.mark.parametrize("backend", REAL_BACKENDS)
def test_premise_must_not_establish_its_own_domain(backend):
    statement = translate(scalar(BAD_PRE, r"\false"), backend)
    declaration = statement.declaration
    first, tail = declaration.split("/\\" if backend == "coq-interval" else "∧", 1)
    assert "v0 = " in first and ("v0 <> 0" in first or "v0 ≠ 0" in first)
    assert "/ v0" not in first
    assert "/ v0" in tail and "False" in tail


@pytest.mark.parametrize("backend", REAL_BACKENDS)
def test_multiple_premise_domains_use_strict_prefixes(backend):
    pre = r"\is_finite(x) && x > 0 && 1.0 / x == 1.0 && \log(x) == 0 && x < 2"
    decl = translate(scalar(pre, r"\sqrt(x) == \sqrt(x)"), backend).declaration
    first, second, third, final = decl.split("/\\" if backend == "coq-interval" else "∧")
    assert "v0 > " in first and "/ v0" not in first
    assert "/ v0" in second and "ln v0" not in second and "Real.log" not in second
    assert ("ln v0" in third or "Real.log" in third) and "v0 < " in third
    assert "sqrt" not in third and "sqrt" in final


@pytest.mark.parametrize("backend", REAL_BACKENDS)
def test_later_contradiction_cannot_discharge_initial_domain(backend):
    pre = r"\is_finite(x) && 1.0/x == 1.0 && x > 0 && x < 0"
    decl = translate(scalar(pre, r"\false"), backend).declaration
    first = decl.split("/\\" if backend == "coq-interval" else "∧", 1)[0]
    assert "v0 > " not in first and "v0 < " not in first and "/ v0" not in first


@pytest.mark.parametrize("op", [r"\sqrt", r"\log", r"\log1p", r"\tan", r"\asin", r"\acos"])
@pytest.mark.parametrize("backend", REAL_BACKENDS)
def test_domain_of_partial_function_precedes_its_premise(op, backend):
    pre = rf"\is_finite(x) && {op}(x) == 1"
    decl = translate(scalar(pre, r"\false"), backend).declaration
    first, tail = decl.split("/\\" if backend == "coq-interval" else "∧", 1)
    assert " = " not in first and "False" in tail


@pytest.mark.parametrize("guard", ["x == 0 || 1.0/x > 0", "x != 0 ==> 1.0/x > 0"])
def test_short_circuit_inside_premise(guard):
    decl = translate(scalar(r"\is_finite(x) && (" + guard + ")", "x >= 0"), "coq-interval")
    assert "-> (v0 <> 0)" in decl.domains[0] and "/ v0" not in decl.domains[0]


@pytest.mark.parametrize(
    "post",
    [
        r"\abs(x) / 2 == 0.5",
        r"(real)(\abs(x) / 2) == 0.5",
        r"\exp(x/2) == \exp(x/2)",
        r"\abs(x + 2) / \abs(x) == 1",
    ],
)
def test_coq_refuses_integer_division_even_inside_real_terms(post):
    with pytest.raises(Unsupported, match="integer division"):
        translate(scalar("x == 1", post, "int"), "coq-interval")


@pytest.mark.parametrize("numerator", [r"\expm1(x)", r"\log1p(x)", r"\abs((real)x)", r"\abs(x) + 1.0"])
def test_explicit_real_operands_support_division(numerator):
    goal = scalar("x == 1", f"{numerator} / 2 >= 0", "int")
    assert "/ 2" in translate(goal, "coq-interval").declaration


@pytest.mark.parametrize("quantifier", [r"\forall real x;", r"\exists integer x;"])
def test_shadowed_binder_cannot_inherit_float_finiteness(quantifier):
    with pytest.raises(Unsupported, match="unshadowed"):
        translate(scalar(r"\is_finite(x)", quantifier + r" \is_finite(x)"), "lean4-real")
    good = scalar(r"\is_finite(x)", quantifier + " x == x")
    assert "q0_0 = q0_0" in translate(good, "lean4-real").declaration


@pytest.mark.parametrize(
    "typ, limit, oversized",
    [
        ("float", "0x1.fffffep127", "0x1p128"),
        ("double", "0x1.fffffffffffffp1023", "0x1p1024"),
        ("double", "1e308", "1e500"),
        ("float", "1e38", "1e39"),
    ],
)
def test_finite_bounds_respect_actual_format(typ, limit, oversized):
    bounded = parse(f"-{limit} <= x <= {limit}")
    assert "x" in _bounded_floats([bounded], types={"x": typ})
    impossible = f"-{oversized} <= x <= {oversized}"
    assert "x" not in _bounded_floats([parse(impossible)], types={"x": typ})
    for tool in REAL_BACKENDS:
        with pytest.raises(Unsupported, match="finite"):
            translate(scalar(impossible, "x == x", typ), tool)
    with pytest.raises(Unsupported, match="finite input range"):
        _gappa_equal_inputs([parse(f"x == {oversized}")], {"x": typ})


def test_exact_literals_use_octal_consistently_across_backends():
    assert literal_fraction("010") == _number(parse("010")) == 8
    assert literal_fraction("-010") == -8
    assert _gappa_rational("010") == "8"
    assert _number(parse("010.0")) == _number(parse("010e0")) == 10
    with pytest.raises(Unsupported, match="octal"):
        _number(parse("08"))
    goal = scalar(r"\true", "x == 010", "int")
    assert "(v0 = 8)" in translate(goal, "coq-interval").declaration
    assert "(8 : ℤ)" in translate(goal, "lean4-real").declaration
    g = DualExitGoal.from_source(r"/*@ ensures \result == 010; */ int f(void) {return 010;}")
    assert "(8#32) = (8#32)" in translate(g, "lean4-bv").declaration


@pytest.mark.parametrize(
    "expression", ["(x-y)/(1+2*x)", "(x-2)/(y+2*x)", "(x-2)/(1+y*x)", "(x-2)/(1+x*y)"]
)
def test_nonliteral_anchor_is_an_inapplicable_strategy(expression):
    fn = c_parser.CParser().parse(f"double f(double x, double y) {{return {expression};}}")
    assert _anchor(fn.ext[0].body.block_items[0].expr, "x") is None


@pytest.mark.docker
@pytest.mark.skipif(
    not (os.environ.get("RUN_DOCKER_TACTICS") == "1" or os.environ.get("RUN_DOCKER_ALL") == "1"),
    reason="enable Docker tactics",
)
@pytest.mark.parametrize("tool, tactic", [("coq-interval", "arithmetic"), ("lean4-real", "algebra")])
def test_real_backends_refuse_vacuous_proof_and_accept_prior_nonzero(tool, tactic, tmp_path):
    with Lean4WorkerPool() if tool == "lean4-real" else nullcontext() as pool:
        with use_tactic(tool, tactic):
            bad = verify_goal(
                scalar(BAD_PRE, r"\false"), tool, runner=pool, log_dir=tmp_path, timeout_s=30
            )
            assert bad.verdict == "UNCLOSED", bad.receipt.diagnostic
            goal = scalar(GOOD_PRE, "x > 0")
            good = verify_goal(goal, tool, runner=pool, log_dir=tmp_path, timeout_s=30)
            assert good.verdict == "PROVED", good.receipt.diagnostic
            assert audit_proof_tree(ProofTree(good), expected_root=goal)
