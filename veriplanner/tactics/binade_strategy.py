"""Declarative binary64 exponential strategy.

Candidate guards use one interval endpoint solely to choose a path. Every
discarded branch, contract projection and finite box becomes a checked goal.
This module is never required for proof replay.
"""

import math
import operator

from pycparser import c_ast as C

from veriplanner.decomp.coq_error_compose import _literal
from veriplanner.decomp.floating_cases import _binary64_cell, _class_contract, _literal_intervals
from veriplanner.decomp.tabular_assembly import _binade_rule
from veriplanner.kernel.goals import _conjuncts
from veriplanner.kernel.rules import (
    _control,
    tactic_conditional,
    tactic_consequence,
    tactic_frame_return,
)
from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import parse
from veriplanner.translators.literals import _number

from .domain import Application
from .domain import _register as register_domain_tactic

_COMPARE = {
    "==": operator.eq,
    "!=": operator.ne,
    "<": operator.lt,
    "<=": operator.le,
    ">": operator.gt,
    ">=": operator.ge,
}


def _eligible(goal):
    return (
        goal.at_entry
        and not goal.fp_contract
        and goal.return_type == "double"
        and len(goal.parameters) == 1
        and goal.parameters[0][1] == "double"
        and r"\exp(" in goal.return_post
    )


def _endpoint(goal, name):
    for pred in _conjuncts(parse(goal.pre)):
        if len(pred.args) == 1 and pred.args[0].op == name:
            if pred.op == r"\is_NaN":
                return math.nan
            if pred.op == r"\is_plus_infinity":
                return math.inf
            if pred.op == r"\is_minus_infinity":
                return -math.inf
    lower, upper = _literal_intervals(goal.pre)
    if name in lower:
        value, strict = lower[name]
        n = float(value)
        return math.nextafter(n, math.inf) if n < value or strict and n == value else n
    if name in upper:
        value, closed = upper[name]
        n = float(value)
        return math.nextafter(n, -math.inf) if n > value or not closed and n == value else n
    raise Unsupported("binade requires a partitioned scalar interval")


def _choose(expr, names, endpoint):
    if not expr.args and expr.op in names:
        return endpoint
    if expr.op in _COMPARE or expr.op in ("&&", "||"):
        a, b = (_choose(arg, names, endpoint) for arg in expr.args)
        if expr.op == "&&":
            return a and b
        if expr.op == "||":
            return a or b
        return _COMPARE[expr.op](a, b)
    if expr.op == "!":
        return not _choose(expr.args[0], names, endpoint)
    if expr.op in (r"\is_finite", r"\is_NaN", r"\is_plus_infinity", r"\is_minus_infinity"):
        x = _choose(expr.args[0], names, endpoint)
        return {
            r"\is_finite": math.isfinite(x),
            r"\is_NaN": math.isnan(x),
            r"\is_plus_infinity": x == math.inf,
            r"\is_minus_infinity": x == -math.inf,
        }[expr.op]
    return _number(expr)


def _binade(goal):
    params = {"version": 5}
    _, _, budget, _ = _binade_rule(goal, params)
    polynomial = Application(
        "error_decomp",
        {
            "eps_rnd": _literal(budget / 64),
            "eps_approx": _literal(3 * budget / 64),
        },
    )
    return Application("symbolic_binade", params, (None, None, polynomial, None, None))


@register_domain_tactic("exp.binade", applicable=_eligible)
def exponential_cell(goal):
    """Expose ordered prefix, reduction, polynomial, suffix and scale obligations."""
    name = goal.parameters[0][0]
    x = _endpoint(goal, name)
    names = (name, goal.entry_snapshots[name])
    frame = _class_contract(goal, lambda side: _choose(parse(side.normal_post), names, x))
    program = tactic_frame_return(goal, **frame)[-1] if frame else goal
    path = []
    for _ in range(16):
        try:
            test, _, _ = _control(program, C.If)
        except Unsupported:
            break
        direction = 0 if _choose(test, names, x) else 1
        path.append(direction)
        program = tactic_conditional(program)[direction]

    pre = _binary64_cell(program) if math.isfinite(x) else None
    core = tactic_consequence(program, pre=pre)[-1] if pre else program
    body = None
    if r"\exp(" in core.return_post and any(isinstance(n, C.Decl) for _, n in core._unit.statements):
        body = _binade(core)
    if pre and core != program:
        body = Application("consequence", {"pre": pre}, (None, None, None, body))
    for direction in reversed(path):
        dead = Application("infeasible")
        children = (dead, body) if direction else (body, dead)
        body = Application("conditional", {}, children)
    return Application("frame_return", frame, (None, None, body)) if frame else body
