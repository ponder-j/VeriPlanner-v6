"""Pure proposals for scalar IEEE branches and binary64 angle reduction.

Interval recognition only proposes a path. Each discarded arm has an explicit
infeasibility premise. Every proposed box or sign needs its own implication.
"""

from fractions import Fraction
from math import ulp

from veriplanner.decomp.coq_error_compose import (
    _error_target,
    _literal,
    tactic_error_decomp,
)
from veriplanner.decomp.floating_cases import (
    _binary64_cell,
    _class_contract,
    _closed_box,
    _literal_intervals,
    _obviously_empty,
)
from veriplanner.kernel.goals import _conjunction, _conjuncts
from veriplanner.kernel.rules import (
    tactic_conditional,
    tactic_consequence,
    tactic_frame_return,
    tactic_seq,
)
from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import parse

from .angle_patterns import angle_plan
from .domain import Application
from .domain import _register as register_domain_tactic


def _restrict(pre, subproof=None):
    return Application("consequence", {"pre": pre}, (None, None, None, subproof))


def _angle(goal, plan, total):
    name, x, a = plan.name, plan.snapshot, plan.anchor
    rnd, red = total / 4, total / 16
    quotient = f"((real)({x} - ({a})) / (1.0 + ({a}) * {x}))"
    difference = rf"\abs({name} - {quotient}) <= {_literal(red)}"
    # The input interval must establish that the quotient is defined before
    # any premise containing the quotient can be used.
    split = dict(split_index=plan.split_index, R=_conjunction([plan.interval, plan.inputs, difference]))
    _, tail = tactic_seq(goal, **split)
    first = Application("observe_normal", {"variable": name})
    args = dict(
        ideal_red_expr=rf"\atan({a}) + \atan({name})",
        eps_rnd=_literal(rnd),
        eps_approx=_literal(total - rnd - red),
        eps_red=_literal(red),
    )
    transfer = None
    if plan.negative:
        *_, reduction = tactic_error_decomp(tail, **args)
        # The principal-angle identity needs the signs as well as the quotient.
        signs = rf"\atan({x}) <= 0 && \atan({a}) <= 0"
        stronger = {"pre": _conjunction([reduction.pre, signs])}
        halves = Application(
            "split_post", {"exit_kind": "normal"}, (_restrict(plan.inputs), _restrict(plan.inputs))
        )
        domain = Application("split_post", {"exit_kind": "normal"}, (None, halves))
        transfer = Application("consequence", stronger, (domain, None, None, None))
    second = Application(
        "error_decomp", args, (None, _restrict(plan.interval), _restrict(plan.interval), transfer)
    )
    return Application("seq", split, (first, second))


def _scalar(g):
    return (
        g.at_entry
        and g.return_type == "double"
        and len(g.parameters) == 1
        and g.parameters[0][1] == "double"
    )


@register_domain_tactic("atan.reduction", applicable=_scalar)
def angle_reduction(goal):
    ideal, total, _ = _error_target(goal.return_post)
    candidate = angle_plan(goal, ideal, total, _closed_box(goal.pre))
    if candidate is not None:
        return _angle(goal, candidate, total)


def _empty_arm(g):
    if _obviously_empty(g.pre):
        return True
    name = g.parameters[0][0]
    atoms = _conjuncts(parse(g.pre))
    if any(a.op == "!=" and a.args[0] == a.args[1] for a in atoms):
        return True
    lower, upper = _literal_intervals(g.pre)
    return name in lower and name in upper and _binary64_cell(g) is None


def _dispatch(g):
    original = g
    path = []
    for _ in range(16):
        try:
            yes, no = tactic_conditional(g)
        except Unsupported:
            break
        if _empty_arm(yes):
            path.append(1)
            g = no
        elif _empty_arm(no):
            path.append(0)
            g = yes
        else:
            raise Unsupported("both branch arms may be reachable on this domain")
    box = _binary64_cell(g) or original.pre
    _, core = tactic_consequence(g, pre=box)
    ideal, total, _ = _error_target(core.return_post)
    plan = angle_plan(core, ideal, total, _closed_box(core.pre))
    if plan is not None:
        result = _angle(core, plan, total)
    else:
        share = min(total / 4, max(total / 16, 4 * Fraction(ulp(1.0))))
        result = Application(
            "error_decomp", {"eps_rnd": _literal(share), "eps_approx": _literal(total - share)}
        )
    if core != g:
        result = _restrict(box, result)
    for live in reversed(path):
        dead = Application("infeasible")
        result = Application("conditional", {}, (result, dead) if live == 0 else (dead, result))
    return result


@register_domain_tactic("analytic.cells", applicable=_scalar)
def analytic_cells(goal):
    """Select a scalar contract from an IEEE cell, keeping all frame premises."""
    frame = _class_contract(goal)
    if not frame:
        return _dispatch(goal)
    _, _, program = tactic_frame_return(goal, **frame)
    exceptional = any(
        a.op in {r"\is_NaN", r"\is_plus_infinity", r"\is_minus_infinity"}
        for a in _conjuncts(parse(goal.pre))
    )
    return Application("frame_return", frame, (None, None, None if exceptional else _dispatch(program)))
