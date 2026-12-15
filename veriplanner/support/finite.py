"""Conservative finite bounds shared by the scalar backends."""
from __future__ import annotations

import re

from veriplanner.support._c_source import (
    literal_fraction,
)

_GAPPA_HEX = re.compile(r'0[xX](?:[0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?|\.[0-9a-fA-F]+)[pP][+-]?\d+')
_GAPPA_DEC = re.compile(r'(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?')

def _signed_term(node):
    negative = False
    while len(node.args) == 1 and node.op in ("+", "-"):
        negative ^= node.op == "-"
        node = node.args[0]
    return node, negative


_MAX_FINITE = {"float": (2**24 - 1) << 104, "double": (2**53 - 1) << 971}


def _bounded_floats(predicates, finite_constants=(), *, signed_equalities=False, types=None):
    """Infer finiteness only from explicit atoms or representable scalar bounds."""
    low, high = set(), set()
    types = types or {}

    def valid_bound(value, variable):
        literal, _ = _signed_term(value)
        if variable.args or literal.args:
            return False
        if literal.op in finite_constants:
            return True
        if not (_GAPPA_HEX.fullmatch(literal.op) or _GAPPA_DEC.fullmatch(literal.op)
                or re.fullmatch(r"0[xX][a-fA-F\d]+", literal.op)):
            return False
        limit = _MAX_FINITE.get(types.get(variable.op), _MAX_FINITE["double"])
        return abs(literal_fraction(literal.op)) <= limit

    def collect(n):
        if n.op == "&&":
            for child in n.args:
                collect(child)
        elif n.op == r"\is_finite" and len(n.args) == 1 and not n.args[0].args:
            low.add(n.args[0].op)
            high.add(n.args[0].op)
        elif n.op in ("<", "<=", ">", ">=", "=="):
            x, y = n.args if n.op not in (">", ">=") else reversed(n.args)
            if n.op == "==" and signed_equalities:
                x, _ = _signed_term(x)
                y, _ = _signed_term(y)
            if valid_bound(x, y):
                low.add(y.op)
                if n.op == "==":
                    high.add(y.op)
            if valid_bound(y, x):
                high.add(x.op)
                if n.op == "==":
                    low.add(x.op)

    for p in predicates:
        collect(p)
    return low & high

def _floating_types(goal):
    return dict(goal.parameters) | {s: dict(goal.formals)[n] for n, s in goal.entry_snapshots.items()}
