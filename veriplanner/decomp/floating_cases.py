"""Pure floating-domain proposals. All solving and joining belongs to the engine."""
from __future__ import annotations

from pycparser import c_ast as C

from veriplanner.kernel.goals import _conjunction, _conjuncts
from veriplanner.kernel.rules import _logic, tactic_guarded_return
from veriplanner.support._c_source import (
    Unsupported,
    source_int_constant,
)
from veriplanner.support._predicate import Expr, parse, rename_free
from veriplanner.translators.literals import _number

from .coq_error_compose import (
    _literal,
)
from .domain_partition import (
    CasePlan,
    _direct_literal,
    _finite_box,
    _successor,
    domain_cases,
    scalar_samples,
    suggest_domain_boundaries,
)
from .musl_prep import walk
from .table_spec import (
    scalar_table_entry,
)


def _literal_intervals(pre):
    flips = {">": "<", ">=": "<=", "<": ">", "<=": ">=", "==": "=="}
    lower, upper = {}, {}
    for atom in _conjuncts(parse(pre)):
        negated = atom.op == "!"
        atom = atom.args[0] if negated else atom
        if atom.op not in flips:
            continue
        op = atom.op
        if negated:
            complement = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
            if op not in complement:
                continue
            op = complement[op]
        a, b = atom.args
        for name, literal, direction in ((a, b, op), (b, a, flips[op])):
            if name.args or not name.op.isidentifier():
                continue
            try:
                value = _number(literal)
            except Unsupported:
                continue
            if direction in (">", ">=", "=="):
                pair = value, direction == ">"
                lower[name.op] = max(lower.get(name.op, pair), pair)
            if direction in ("<", "<=", "=="):
                pair = value, direction != "<"
                upper[name.op] = min(upper.get(name.op, pair), pair)
    return lower, upper

def _obviously_empty(pre):
    """Only propose infeasibility for contradictory literal interval bounds."""
    if Expr(r"\false") in _conjuncts(parse(pre)):
        return True
    lower, upper = _literal_intervals(pre)
    for name in lower.keys() & upper.keys():
        a, left_open = lower[name]
        b, right_closed = upper[name]
        if a>b or a==b and (left_open or not right_closed):
            return True
    return False

def _entry_bounds(goal):
    return rename_free(parse(goal.pre), goal.entry_snapshots).text if goal.at_entry else goal.pre

def _early_values(goal):
    values = {}
    unit = goal._unit
    for n in walk(unit.function.ast.body):
        if not isinstance(n, C.Return):
            continue
        expr = n.expr
        candidates = expr.children() if isinstance(expr, C.BinaryOp) and expr.op == "+" else (("", expr),)
        for _, candidate in candidates:
            while isinstance(candidate, C.Cast):
                candidate = candidate.expr
            if isinstance(candidate, C.ID):
                if goal.at_entry and candidate.name in goal.entry_snapshots:
                    values[goal.entry_snapshots[candidate.name]] = None
                elif not goal.at_entry and candidate.name in dict(goal.parameters):
                    values[candidate.name] = None
            try:
                if isinstance(candidate, C.ArrayRef):
                    index = source_int_constant(candidate.subscript)
                    value, _ = scalar_table_entry(unit, candidate, index)
                else:
                    value = _direct_literal(candidate)
                values[_literal(value)] = None
            except Unsupported:
                continue
    return tuple(values)[:4]

_FLOATS = {"float", "double"}

def _closed_box(pre):
    lower, upper = _literal_intervals(pre)
    return {n: (lower[n][0], upper[n][0]) for n in lower.keys() & upper.keys()}

def _disjunction(parts):
    if len(parts) == 1:
        return parts[0]
    middle = len(parts) // 2
    return f"({_disjunction(parts[:middle])}) || ({_disjunction(parts[middle:])})"

_IEEE_CLASSES = {r"\is_finite", r"\is_NaN", r"\is_nan", r"\is_plus_infinity", r"\is_minus_infinity"}

def _class_contract(g, prove=None):
    """Propose a return frame for the guards decided on this input cell.

    A failed guard proof says nothing about its negation. Keep undecided
    implications intact. The frame rule rechecks all selected facts jointly
    and proves the implication back to the complete original contract.
    """
    if not g.at_entry:
        return None
    classes = {g.entry_snapshots.get(a.args[0].op): a.op.lower() for a in _conjuncts(parse(g.pre))
               if a.op in _IEEE_CLASSES and len(a.args) == 1 and not a.args[0].args}
    facts, post, decisions = [], [], {}
    for clause in _conjuncts(parse(g.return_post)):
        if clause.op == "==>":
            guard, conclusion = clause.args
            if guard.op in _IEEE_CLASSES | {r"\is_infinite"} and len(guard.args) == 1:
                kind = classes.get(guard.args[0].op)
                if kind and not guard.args[0].args:
                    holds = kind == guard.op.lower() or (guard.op == r"\is_infinite" and kind.endswith("infinity"))
                    facts.append(guard.text if holds else Expr("!", (guard,)).text)
                    if holds:
                        post.append(conclusion.text)
                    continue
            if prove is not None and r"\result" not in guard.text:
                if guard not in decisions:
                    try:
                        if prove(_logic(g, g.pre, guard.text, entry=True)):
                            decisions[guard] = True
                        elif prove(_logic(g, g.pre, Expr("!", (guard,)).text, entry=True)):
                            decisions[guard] = False
                        else:
                            decisions[guard] = None
                    except Unsupported:
                        decisions[guard] = None
                holds = decisions[guard]
                if holds is not None:
                    facts.append(guard.text if holds else Expr("!", (guard,)).text)
                    if holds:
                        post.append(conclusion.text)
                    continue
        post.append(clause.text)
    if facts and post:
        return dict(pre=g.pre, facts=_conjunction(list(dict.fromkeys(facts))),
                    return_post=_conjunction(list(dict.fromkeys(post))))

def _binary64_cell(g):
    """Suggest a closed IEEE enclosure. Every use requires consequence."""
    if not g.at_entry or len(g.parameters) != 1 or g.parameters[0][1] != "double":
        return None
    name = g.parameters[0][0]
    lower, upper = _literal_intervals(g.pre)
    if name not in lower or name not in upper:
        return None
    lo, left_open = lower[name]
    hi, right_closed = upper[name]
    samples = scalar_samples(lo, hi, left_open=left_open, right_open=not right_closed)
    if not samples:
        return None
    return f"{min(samples).hex()} <= {name} && {name} <= {max(samples).hex()}"

def _guarded_accuracy(goal):
    """Split clauses guarded by entry inputs, retaining every obligation at overlaps."""
    if "==>" not in goal.return_post:
        return None
    try:
        cover, *branches = tactic_guarded_return(goal)
        if not 2 <= len(branches) <= 16:
            return None
        # Backends decide which postconditions they support, independently of this rule.
    except (Unsupported, ValueError):
        return None
    return cover, branches

def floating_partition(goal):
    """Discover a scalar or guarded split without evaluating any proof attempt."""
    opts = [n for n, t in goal.parameters if t in _FLOATS and goal.at_entry]
    if not opts:
        return None
    parameter = next((n for n in opts if not _finite_box(goal, n)), opts[0])
    full = not _finite_box(goal, parameter)
    thresholds = ()
    candidates = suggest_domain_boundaries(goal, parameter, ieee_endpoints=full)
    if full:
        width = 64 if dict(goal.parameters)[parameter] == "double" else 32
        guards = {e.value for e in candidates}
        thresholds = tuple(
            v
            for op, edge in ((r"\atan", 2**54), (r"\tanh", 22))
            if op + "(" in goal.return_post
            for v in (-edge, edge)
            if _successor(v, width) not in guards
        )
    plan = domain_cases(
        goal, parameter, full=full, tail_thresholds=thresholds, candidates=candidates
    )
    if plan is not None:
        return plan
    guarded = _guarded_accuracy(goal)
    if guarded:
        cover, branches = guarded
        return CasePlan(goal, (cover,), tuple(branches))
    return None
