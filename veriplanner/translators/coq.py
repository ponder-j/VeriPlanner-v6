"""Translate the finite scalar fragment of ACSL to Coq reals.

Partial operations contribute proof obligations on the paths where they are
evaluated. Their Coq interpretations are total functions, which on their own
would silently allow formulas such as 1/x = 1/x at x = 0.
"""
from dataclasses import dataclass, replace
from types import MappingProxyType
from typing import Mapping

from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import Expr, map_children, parse
from veriplanner.support.finite import _bounded_floats

from .definedness import checked_implication
from .literals import _number, _real_literal


@dataclass(frozen=True)
class CoqStatement:
    declaration: str
    pre: Expr
    post: Expr
    terms: Mapping
    bounded_vars: tuple[str, ...]
    used: frozenset[str]
    rounded: tuple[Expr, ...]
    domains: tuple[str, ...]
    conclusion: str
    guarded_premises: bool


_OPS = {"+":"+","-":"-","*":"*","/":"/","==":"=","!=":"<>","<":"<","<=":"<=",">":">",">=":">=",
        "&&":"/\\","||":"\\/","==>":"->","<==>":"<->"}
_FUNCTIONS = {r"\abs":"Rabs",r"\sqrt":"sqrt",r"\exp":"exp",r"\log":"ln",r"\sin":"sin",
              r"\cos":"cos",r"\tan":"tan",r"\atan":"atan",r"\sinh":"sinh",r"\cosh":"cosh",
              r"\tanh":"tanh",r"\asin":"asin",r"\acos":"acos"}


def rational_coq(number):
    return (str(number.numerator) if number.denominator == 1 else
            f"({number.numerator} / {number.denominator})")


def _real_source(expr, names):
    if expr in names:
        return names[expr]
    if not expr.args:
        if expr.op == r"\true":
            return "True"
        if expr.op == r"\false":
            return "False"
        if expr.op in names:
            return names[expr.op]
        return rational_coq(_number(expr))
    op, args = expr.op, expr.args
    if len(args) == 1:
        value = _real_source(args[0],names)
        if op in ("+", "(real)"):
            return value
        if op == "-":
            return f"(-{value})"
        if op == "!":
            return f"(~ {value})"
        if op in _FUNCTIONS:
            return f"({_FUNCTIONS[op]} {value})"
        if op == r"\exp2":
            return f"(exp ({value} * ln 2))"
        if op == r"\expm1":
            return f"(exp {value} - 1)"
        if op == r"\log1p":
            return f"(ln (1 + {value}))"
        if op == r"\log2":
            return f"(ln {value} / ln 2)"
        if op == r"\log10":
            return f"(ln {value} / ln 10)"
    if len(args) == 2 and op == r"\pow":
        try:
            power = _number(args[1])
        except Unsupported:
            power = None
        value = _real_source(args[0],names)
        if power is not None and power.denominator==1 and 0 <= power <= 32:
            return f"({value} ^ {power.numerator})"
        return f"(Rpower {value} {_real_source(args[1],names)})"
    if len(args) == 2 and op in _OPS:
        a,b = (_real_source(v,names) for v in args)
        return f"({a} {_OPS[op]} {b})"
    raise Unsupported(f"unsupported CoqInterval expression: {expr.text}")


def _atoms(e):
    if e.op == "&&":
        for arg in e.args:
            yield from _atoms(arg)
    else:
        yield e


def _rounded_terms(expr):
    if expr.op == r"\round_double":
        yield expr
    elif expr.op != r"\is_finite":
        for arg in expr.args:
            if isinstance(arg, Expr):
                yield from _rounded_terms(arg)


def _idents(node):
    if node.op in (r"\forall", r"\exists"):
        raise Unsupported("CoqInterval does not support quantified input")
    if not node.args:
        return {node.op}
    return set().union(*(_idents(child) for child in node.args))


def _check_division_types(expr, types):
    """Classify scalar terms before erasing integral variables to Coq reals.

    The class is propagated through unary signs, abs, and arithmetic. A cast
    around an integer quotient cannot retroactively turn it into real division.
    """
    op, args = expr.op, expr.args
    if not args:
        return types.get(op) in ("float", "double") or _real_literal(expr) or op == r"\pi"
    real = tuple(_check_division_types(a, types) for a in args)
    if op == "/" and not any(real):
        raise Unsupported("integer division is not real division")
    if op in ("+", "-", "*", "/", r"\abs"):
        return any(real)
    return op in _FUNCTIONS or op in {
        "(real)", r"\round_double", r"\pow", r"\exp2", r"\expm1", r"\log1p", r"\log2", r"\log10",
    }


def _domains(expr, terms):
    """Collect necessary conditions, preserving short-circuit guards."""
    op, args = expr.op, expr.args
    if not args:
        return
    if op in ("&&", "||", "==>"):
        lhs, rhs = args
        yield from _domains(lhs, terms)
        for condition in _domains(rhs, terms):
            guard = _real_source(lhs, terms)
            if op == "||":
                guard = f"(~ {guard})"
            yield f"({guard} -> {condition})"
        return
    for child in args:
        yield from _domains(child, terms)
    if op == "/":
        # Nonzero numeric literals are discharged exactly by rational arithmetic.
        try:
            if _number(args[1]) != 0:
                return
        except Unsupported:
            pass
        yield f"({_real_source(args[1], terms)} <> 0)"
    elif op == r"\pow":
        try:
            exponent = _number(args[1])
            if exponent.denominator == 1 and 0 <= exponent <= 32:
                return
        except Unsupported:
            pass
        # The remaining powers use Rpower, so the base must be strictly positive.
        yield f"(0 < {_real_source(args[0], terms)})"
    elif op in (r"\sqrt", r"\log", r"\log2", r"\log10", r"\log1p", r"\tan", r"\asin", r"\acos"):
        x = _real_source(args[0], terms)
        if op == r"\sqrt":
            yield f"(0 <= {x})"
        elif op == r"\log1p":
            yield f"(-1 < {x})"
        elif op == r"\tan":
            yield f"(cos {x} <> 0)"
        elif op in (r"\asin", r"\acos"):
            yield f"(-1 <= {x})"
            yield f"({x} <= 1)"
        else:
            yield f"(0 < {x})"


def normalize_interval_goal(goal):
    """Use interval-supported real primitives for pi and hyperbolic tangent."""
    def expand(term):
        if term == Expr(r"\pi"):
            return parse(r"4 * \atan(1.0)")
        term = map_children(term, expand)
        if term.op == r"\tanh":
            x, = term.args
            return parse(rf"1 - 2.0 / (1 + \exp(2 * {x.text}))")
        return term

    updates = {name: expand(parse(value)).text for name in ("pre", "normal_post")
               if r"\tanh" in (value := getattr(goal, name)) or r"\pi" in value}
    return replace(goal, **updates) if updates else goal


def translate_coq(goal, *, normalize=True):
    from veriplanner.kernel.goals import _uses_pointer
    from veriplanner.kernel.rules import _empty
    if not _empty(goal) or _uses_pointer(goal) or goal.label_posts:
        raise Unsupported("CoqInterval requires a scalar implication with no C execution")
    if normalize:
        goal = normalize_interval_goal(goal)
    pre = parse(goal.pre)
    post = parse(goal.normal_post)
    types = dict(goal.parameters)
    types.update({s:dict(goal.formals)[n] for n,s in goal.entry_snapshots.items()})
    used = types.keys() & (_idents(pre) | _idents(post))
    bounded = _bounded_floats([pre], types=types)

    def case_finiteness(expr):
        if expr.op == "||":
            return case_finiteness(expr.args[0]) & case_finiteness(expr.args[1])
        return _bounded_floats([expr], signed_equalities=True, types=types)

    for atom in _atoms(pre):
        if atom.op == "||":
            bounded |= case_finiteness(atom)

    if goal.at_entry:
        bounded |= {s for n,s in goal.entry_snapshots.items() if n in bounded}
    if any(types[n] in ("float","double") and n not in bounded for n in used):
        raise Unsupported("CoqInterval requires finite floating inputs")
    ids = {}
    for name in sorted(used):
        root = next((n for n,s in goal.entry_snapshots.items() if s==name),name) if goal.at_entry else name
        ids[name] = root
    keys = {n:f"v{i}" for i,n in enumerate(sorted(set(ids.values())))}
    terms = {n:keys[root] for n,root in ids.items()}
    # Finite explicitly rounded terms can be treated as arbitrary reals for
    # algebraic reasoning. Identical terms must share the same real value.
    rounded = sorted(set(_rounded_terms(pre)) | set(_rounded_terms(post)), key=lambda e:e.text)
    finite_terms = {a.args[0] for a in _atoms(pre) if a.op == r"\is_finite"}
    if any(e not in finite_terms for e in rounded):
        raise Unsupported("Coq algebra requires a finiteness premise for each rounded term")
    opaque = {term:f"r{i}" for i,term in enumerate(rounded)}
    terms.update(opaque)
    for expr in (pre, post):
        _check_division_types(expr, types)
    clauses = [
        (None if a.op == r"\is_finite" else _real_source(a, terms), tuple(_domains(a, terms)))
        for a in _atoms(pre)
    ]
    conclusion = _real_source(post, terms)
    binders = (*keys.values(), *opaque.values())
    header = "forall " + " ".join(binders) + " : R, " if binders else ""
    bounded_vars = [terms[n] for n in sorted(used) if n in bounded]
    checked, domains, guarded_premises = checked_implication(
        clauses, conclusion, _domains(post, terms), arrow=" -> ", conjunction=" /\\ ", wrap_post=False)
    declaration = "Theorem certificate : " + header + checked + "."
    return CoqStatement(declaration, pre, post, MappingProxyType(terms), tuple(bounded_vars),
                        frozenset(used), tuple(rounded), domains, conclusion, guarded_premises)
