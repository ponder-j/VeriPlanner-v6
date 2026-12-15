"""Identify candidate binary64 angle-addition anchors without calling any solver."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, frexp, isfinite

from pycparser import c_ast as C

from veriplanner.decomp.coq_error_compose import _c_constant, _literal
from veriplanner.kernel.goals import _top_decls
from veriplanner.kernel.rules import _inert_decl
from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import parse


@dataclass(frozen=True)
class AnglePlan:
    split_index: int
    name: str
    snapshot: str
    anchor: str
    inputs: str
    interval: str
    negative: bool


def _constant(node):
    if isinstance(node, C.UnaryOp) and node.op in ("+", "-"):
        return _constant(node.expr) * (-1 if node.op == "-" else 1)
    if isinstance(node, C.Constant):
        return Fraction(_c_constant(node))
    raise Unsupported("expected a literal angle anchor")


def _anchor(expr, variable):
    """Recognize (x-a)/(1+a*x), allowing either order of + and *."""

    def is_var(n):
        return isinstance(n, C.ID) and n.name == variable

    if not isinstance(expr, C.BinaryOp) or expr.op != "/":
        return None
    num, den = expr.left, expr.right
    if not (
        isinstance(num, C.BinaryOp)
        and num.op == "-"
        and is_var(num.left)
        and isinstance(den, C.BinaryOp)
        and den.op == "+"
    ):
        return None
    try:
        anchor = _constant(num.right)
        for product, one in ((den.left, den.right), (den.right, den.left)):
            if isinstance(product, C.BinaryOp) and product.op == "*" and _constant(one) == 1:
                for x, a in ((product.left, product.right), (product.right, product.left)):
                    if is_var(x) and _constant(a) == anchor:
                        return anchor
    except Unsupported:
        # Nonliteral anchors do not match. The ordinary error rule may still apply.
        return None
    return None


def angle_plan(goal, ideal, absolute, box):
    """Propose a reduction only for a finite same-sign interval and literal anchor."""
    term = parse(ideal)
    if (
        not goal.at_entry
        or goal.fp_contract
        or goal.return_type != "double"
        or absolute <= 0
        or term.op != r"\atan"
        or len(term.args) != 1
    ):
        return None
    arg = term.args[0]
    if arg.op == "(real)":
        arg = arg.args[0]
    variable = next((v for v, s in goal.entry_snapshots.items() if s == arg.op), None)
    if arg.args or variable not in box or dict(goal.parameters).get(variable) != "double":
        return None
    lo, hi = box[variable]
    unit = goal._unit
    for index, (_, node) in enumerate(unit.statements, 1):
        if _inert_decl(node):
            continue
        if isinstance(node, C.Decl):
            name, expr = node.name, node.init
        elif isinstance(node, C.Assignment) and node.op == "=" and isinstance(node.lvalue, C.ID):
            name, expr = node.lvalue.name, node.rvalue
        else:
            return None
        if index >= len(goal.statements) or _top_decls(unit).get(name) != "double":
            return None
        anchor = _anchor(expr, variable)
        if not anchor or not (0 < lo <= hi and anchor > 0 or lo <= hi < 0 and anchor < 0):
            return None
        # The exact ratio is monotone on this interval. Round its proposed
        # magnitude upward to a short dyadic. Gappa proves the actual bound.
        radius = max(abs((x - anchor) / (1 + anchor * x)) for x in (lo, hi)) + absolute / 16
        if radius >= 1:
            return None
        quantum = Fraction(2) ** (frexp(float(radius))[1] - 5)
        bound = _literal(ceil(radius / quantum) * quantum)
        if not all(isfinite(float(x)) and Fraction(float(x)) == x for x in (lo, hi, anchor)):
            return None
        inputs = f"{float(lo).hex()} <= {arg.op} && {arg.op} <= {float(hi).hex()}"
        interval = f"-({bound}) <= {name} && {name} <= {bound}"
        return AnglePlan(index, name, arg.op, float(anchor).hex(), inputs, interval, hi < 0)
    return None
