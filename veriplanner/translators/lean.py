"""Translate finite scalar ACSL implications into typed Lean declarations."""
from dataclasses import dataclass

from veriplanner.support._c_source import _TYPES, Unsupported
from veriplanner.support._predicate import parse
from veriplanner.support.finite import _bounded_floats

from .definedness import checked_implication
from .literals import _number, _real_literal


@dataclass(frozen=True)
class LeanStatement:
    declaration: str
    numerals: tuple[int, ...]


_FUNCTIONS = {**{f"\\{f}": "Real." + f for f in ("sin", "cos", "tan", "sinh", "cosh", "tanh",
                                                   "sqrt", "exp", "log")},
              r"\atan": "Real.arctan", r"\asin": "Real.arcsin", r"\acos": "Real.arccos",
              r"\abs": "abs"}
_LOGIC = {"&&": "∧", "||": "∨", "==>": "→", "<==>": "↔"}
_CMP = {"==": "=", "!=": "≠", "<=": "≤", ">=": "≥", "<": "<", ">": ">"}


def translate_real(goal):
    from veriplanner.kernel.goals import _conjuncts
    from veriplanner.kernel.rules import _empty
    if not _empty(goal):
        raise Unsupported("real-analysis leaves require an empty C body")
    pre, post = parse(goal.pre), parse(goal.normal_post)
    bindings, binders, numerals = {}, [], set()
    names = dict(goal.parameters)
    names.update({s: names[n] for n, s in goal.entry_snapshots.items()})
    finite = _bounded_floats([pre], signed_equalities=True, types=names)
    for name, typ in (*goal.parameters, *[(s, dict(goal.formals)[n]) for n, s in goal.entry_snapshots.items()]):
        if typ not in _TYPES and typ not in ("double", "float"):
            continue
        original = next((n for n, s in goal.entry_snapshots.items() if s == name), name)
        if goal.at_entry and original != name:
            bindings[name] = bindings[original]
            if name in finite or original in finite:
                finite.update((name, original))
            continue
        ident = f"v{len(binders)}"
        kind = "ℤ" if typ in _TYPES else "ℝ"
        binders.append(f"({ident} : {kind})")
        bindings[name] = (ident, kind)

    def convert(term, kind):
        value, actual = term
        if actual == kind:
            return value
        if actual == "ℤ" and kind == "ℝ":
            return f"({value} : ℝ)"
        raise Unsupported("Lean predicate has incompatible sorts")

    def expr(e, env, required, depth=0):
        op, args = e.op, e.args
        if not args:
            if op in env:
                if op in names and names[op] in ("float", "double") and op not in finite and env[op] == bindings[op]:
                    raise Unsupported("real projection of a C floating input requires finiteness")
                return env[op]
            if op in (r"\true", r"\false"):
                return ("True" if op == r"\true" else "False"), "Prop"
            if op == r"\pi":
                return "Real.pi", "ℝ"
            n = _number(e)
            if n.denominator == 1:
                numerals.add(n.numerator)
            if not _real_literal(e):
                return f"({n.numerator} : ℤ)", "ℤ"
            return f"({n.numerator} / {n.denominator} : ℝ)", "ℝ"
        if op in (r"\forall", r"\exists"):
            typ, variables, body = args
            if typ not in ("integer", "real"):
                raise Unsupported("expected a mathematical quantifier")
            kind = "ℤ" if typ == "integer" else "ℝ"
            local = {n: (f"q{depth}_{i}", kind) for i, n in enumerate(variables)}
            domains = []
            value = convert(expr(body, env | local, domains, depth + 1), "Prop")
            quantifier = "∀" if op == r"\forall" else "∃"
            vs = " ".join(v for v, _ in local.values())
            required.extend(f"(∀ {vs} : {kind}, {domain})" for domain in domains)
            return f"({quantifier} {vs} : {kind}, {value})", "Prop"
        if op == r"\is_finite":
            if (len(args) != 1 or args[0].args or args[0].op not in finite
                    or names.get(args[0].op) not in ("double", "float")
                    or env[args[0].op] != bindings[args[0].op]):
                raise Unsupported("finiteness requires a finite, unshadowed floating input")
            return "True", "Prop"
        if op in _LOGIC and len(args) == 2:
            lhs = convert(expr(args[0], env, required, depth), "Prop")
            domains = []
            rhs = convert(expr(args[1], env, domains, depth), "Prop")
            guard = f"(¬ {lhs})" if op == "||" else lhs
            required.extend(domains if op == "<==>" else [f"({guard} → {d})" for d in domains])
            return f"({lhs} {_LOGIC[op]} {rhs})", "Prop"
        terms = [expr(a, env, required, depth) for a in args]
        if len(terms) == 1:
            t, = terms
            if op in ("+", "-") and t[1] != "Prop":
                return (t[0] if op == "+" else f"(-{t[0]})"), t[1]
            if op == "!":
                return f"(¬ {convert(t, 'Prop')})", "Prop"
            if op == r"\abs" and t[1] == "ℤ":
                return f"(abs {t[0]})", "ℤ"
            x = convert(t, "ℝ")
            if op in (r"\log", r"\log1p", r"\sqrt", r"\tan", r"\asin", r"\acos"):
                required.append({
                    r"\log": f"(0 < {x})", r"\log1p": f"(-1 < {x})", r"\sqrt": f"(0 ≤ {x})",
                    r"\tan": f"(Real.cos {x} ≠ 0)", r"\asin": f"(-1 ≤ {x} ∧ {x} ≤ 1)",
                    r"\acos": f"(-1 ≤ {x} ∧ {x} ≤ 1)",
                }[op])
            if op == "(real)":
                return x, "ℝ"
            if op in _FUNCTIONS:
                return f"({_FUNCTIONS[op]} {x})", "ℝ"
            if op == r"\expm1":
                return f"(Real.exp {x} - 1)", "ℝ"
            if op == r"\log1p":
                return f"(Real.log (1 + {x}))", "ℝ"
        if len(terms) == 2:
            a, b = terms
            if op == r"\pow" and b[1] != "Prop":
                base = convert(a, "ℝ")
                required.append(f"({b[0]} < 0 → {base} ≠ 0)" if b[1] == "ℤ" else f"(0 < {base})")
                return f"({base} ^ {b[0]})", "ℝ"
            kind = "ℝ" if "ℝ" in (a[1], b[1]) else "ℤ"
            x, y = convert(a, kind), convert(b, kind)
            if op in _CMP:
                return f"({x} {_CMP[op]} {y})", "Prop"
            if op == "/":
                required.append(f"({y} ≠ 0)")
                if kind == "ℤ":
                    return f"(Int.tdiv {x} {y})", kind
            if op in ("+", "-", "*", "/"):
                return f"({x} {op} {y})", kind
        raise Unsupported(f"unsupported Lean real expression {e.text}")

    clauses = []
    for atom in _conjuncts(pre):
        if atom.op != r"\true":
            required = []
            clauses.append((convert(expr(atom, bindings, required), "Prop"), required))
    required = []
    conclusion = convert(expr(post, bindings, required), "Prop")
    statement, _, _ = checked_implication(
        clauses, conclusion, required, arrow=" → ", conjunction=" ∧ ", wrap_post=True)
    return LeanStatement("theorem certificate " + " ".join(binders) + " : " + statement,
                         tuple(sorted(numerals)))
