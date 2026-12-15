"""Exact ACSL number literals shared by statement translators and the finite oracle."""
import re
from fractions import Fraction

from veriplanner.support._c_source import Unsupported, literal_fraction

_NUMBER = re.compile(r"(?:0[xX][\da-fA-F]+|0[xX][\da-fA-F.]+[pP][+-]?\d+|"
                     r"(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\Z")


def _number(expr):
    if not expr.args and _NUMBER.fullmatch(expr.op):
        return literal_fraction(expr.op)
    if expr.op in ("-", "+", "(real)") and len(expr.args) == 1:
        value = _number(expr.args[0])
        return -value if expr.op == "-" else value
    if expr.op in ("+", "-", "*", "/") and len(expr.args) == 2:
        a, b = map(_number, expr.args)
        if expr.op == "/":
            if not b or all(v.denominator == 1 for v in (a, b)) and not any(
                    _real_literal(arg) for arg in expr.args):
                raise Unsupported("real division needs a nonzero denominator and a real operand")
            return a / b
        return {"+": Fraction.__add__, "-": Fraction.__sub__, "*": Fraction.__mul__}[expr.op](a, b)
    raise Unsupported("expected an exact numeric constant")


def _real_literal(e):
    if not e.args and _NUMBER.fullmatch(e.op):
        spelling = e.op.lower()
        return "." in spelling or "p" in spelling or "e" in spelling and not spelling.startswith("0x")
    return e.op == "(real)" or any(_real_literal(a) for a in e.args)
