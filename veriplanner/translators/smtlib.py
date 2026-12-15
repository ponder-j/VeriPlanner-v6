"""Translate a pure implication to an exact SMT-LIB counterexample query."""

from __future__ import annotations

import operator
import re
from fractions import Fraction
from functools import lru_cache

import z3
from pycparser import c_ast as C

from veriplanner.kernel.goals import (
    _FALSE,
    _MEMORY,
    _TRUE,
    _conjuncts,
    _names,
    _pointer_names,
)
from veriplanner.kernel.rules import (
    _empty,
)
from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    literal_fraction,
    scalar_constants,
    value_type,
)
from veriplanner.support._predicate import Expr, parse
from veriplanner.support.finite import _bounded_floats, _floating_types


def _memory_atom_supported(atom, goal):
    pointers = _pointer_names(goal)
    integers = {n for n, t in goal.parameters if t in _TYPES} | {
        goal.entry_snapshots[n] for n, t in goal.formals if t in _TYPES
    }
    integers.update(
        n
        for n, d in scalar_constants(goal._unit).items()
        if value_type(d.type, goal._unit.function.typedefs) in _TYPES
    )

    def integer(expr):
        if not expr.args:
            return expr.op in integers or re.fullmatch(r"0|[1-9]\d*|0[xX][\da-fA-F]+", expr.op)
        return (
            expr.op in {"+", "-", "*"}
            and all(integer(v) for v in expr.args)
            and (len(expr.args) == 2 or expr.op != "*")
        )

    def address(expr):
        if not expr.args:
            return expr.op in pointers
        if expr.op in ("+", "-") and len(expr.args) == 2:
            base, offset = expr.args
            return address(base) and (
                all(integer(v) for v in offset.args) if offset.op == ".." else integer(offset)
            )
        if expr.op == "&" and expr.args[0].op == "[]":
            base, index = expr.args[0].args
            return address(base) and integer(index)
        return False

    arity = len(atom.args) >= 2 if atom.op == r"\separated" else len(atom.args) == 1
    return arity and all(address(v) for v in atom.args)


def _z3_solver(goal):
    """Counterexample query. Integer ACSL operations use mathematical integers.

    For floating comparisons use the exact real value of finite IEEE inputs
    and handle NaN and infinities explicitly. Floating arithmetic in predicates
    requires finite inputs.
    """
    ctx = z3.Context()
    solver = z3.Solver(ctx=ctx)
    env = {}
    finite = _bounded_floats([parse(goal.pre)], types=_floating_types(goal))
    for n, t in (
        *goal.parameters,
        *((s, dict(goal.formals)[n]) for n, s in goal.entry_snapshots.items()),
    ):
        if t.endswith("*"):
            continue
        if t in _TYPES:
            v = z3.Int(n, ctx)
            lo, hi = _TYPES[t]
            solver.add(v >= lo, v <= hi)
        else:
            v = z3.FP(n, z3.Float32(ctx) if t == "float" else z3.Float64(ctx))
        env[n] = v
    if goal.at_entry:
        for n, s in goal.entry_snapshots.items():
            if n in env:
                env[s] = env[n]
    for n, d in scalar_constants(goal._unit).items():
        if n not in _names(goal.pre + " " + goal.normal_post):
            continue
        init = d.init
        sign = 1
        if isinstance(init, C.UnaryOp) and init.op in ("+", "-"):
            sign, init = (-1 if init.op == "-" else 1), init.expr
        if init is not None and not isinstance(init, C.Constant):
            raise Unsupported("Z3 needs literal scalar constant initializers")
        typ = value_type(d.type, goal._unit.function.typedefs)
        if init and (init.type not in ("int", "double") or re.match(r"0[0-9]", init.value)):
            raise Unsupported("unsupported Z3 constant initializer")
        num = sign * literal_fraction(init.value if init else "0")
        if init and init.type == "double":
            num = Fraction.from_float(float(num))
        if typ == "double":
            env[n] = z3.RealVal(str(Fraction.from_float(float(num))), ctx)
        elif typ in _TYPES and num.denominator == 1 and _TYPES[typ][0] <= num <= _TYPES[typ][1]:
            env[n] = z3.IntVal(int(num), ctx)
        else:
            raise Unsupported("unsupported Z3 scalar constant conversion")

    def real(v):
        return z3.fpToReal(v, ctx) if z3.is_fp(v) else v

    def compare(op, x, y):
        if not (z3.is_fp(x) or z3.is_fp(y)):
            return _CMP[op](x, y)
        # Avoid fp.to_real for exact cut points. Adjacent IEEE endpoints
        # can then be proved disjoint by the bit-vector decision procedure.
        sort = x.sort() if z3.is_fp(x) else y.sort()

        def exact_word(v):
            if z3.is_fp(v):
                return v if v.sort() == sort else None
            value = z3.simplify(v)
            if z3.is_int_value(value):
                value = z3.RealVal(value.as_long(), ctx)
            if z3.is_rational_value(value):
                word = z3.simplify(z3.fpRealToFP(z3.RNE(ctx), value, sort, ctx))
                if z3.simplify(z3.fpToReal(word, ctx)).eq(value):
                    return word
            return None

        a, b = exact_word(x), exact_word(y)
        if a is not None and b is not None:
            if op == "!=":
                return z3.Not(z3.fpEQ(a, b, ctx))
            return {"==": z3.fpEQ, "<": z3.fpLT, "<=": z3.fpLEQ, ">": z3.fpGT, ">=": z3.fpGEQ}[op](
                a, b, ctx
            )

        def flags(v):
            if z3.is_fp(v):
                inf = z3.fpIsInf(v, ctx)
                return (
                    z3.fpIsNaN(v, ctx),
                    z3.And(inf, z3.fpIsNegative(v, ctx)),
                    z3.And(inf, z3.fpIsPositive(v, ctx)),
                )
            return (z3.BoolVal(False, ctx),) * 3

        xn, xm, xp = flags(x)
        yn, ym, yp = flags(y)
        both = z3.Not(z3.Or(xm, xp, ym, yp))
        eq = z3.And(
            z3.Not(z3.Or(xn, yn)),
            z3.Or(z3.And(xm, ym), z3.And(xp, yp), z3.And(both, real(x) == real(y))),
        )
        if op in ("==", "!="):
            return eq if op == "==" else z3.Not(eq)
        if op in (">", ">="):
            return compare("<" if op == ">" else "<=", y, x)
        lt = z3.And(
            z3.Not(z3.Or(xn, yn)),
            z3.Or(z3.And(xm, z3.Not(ym)), z3.And(yp, z3.Not(xp)), z3.And(both, real(x) < real(y))),
        )
        return lt if op == "<" else z3.Or(lt, eq)

    memory_atoms = {}

    def integer_term(term):
        if not term.args:
            value = env.get(term.op)
            return (
                z3.is_int(value)
                if value is not None
                else bool(re.fullmatch(r"0|[1-9]\d*|0[xX][\da-fA-F]+", term.op))
            )
        return term.op in {"+", "-", "*", "%", ">>", "&", "|", "^", r"\abs"} and all(
            integer_term(a) for a in term.args
        )

    def nonnegative_width(term):
        if not term.args:
            for name, typ in (
                *goal.parameters,
                *((s, dict(goal.formals)[n]) for n, s in goal.entry_snapshots.items()),
            ):
                if name == term.op and typ in _TYPES and _TYPES[typ][0] >= 0:
                    return max(1, _TYPES[typ][1].bit_length())
            if re.fullmatch(r"0|[1-9]\d*|0[xX][\da-fA-F]+", term.op):
                return max(1, int(term.op, 0).bit_length())
        if term.op in ("&", "|", "^"):
            return max(map(nonnegative_width, term.args))
        raise Unsupported("bitwise implication needs bounded nonnegative integer operands")

    def logic(n):
        op = n.op
        if op in _MEMORY:
            # An empty statement observes one heap. Independent atoms are an
            # overapproximation. Only syntactically identical atoms share a value.
            if not _memory_atom_supported(n, goal):
                raise Unsupported("memory expression requires WP")
            if n.text not in memory_atoms:
                memory_atoms[n.text] = z3.Bool(f"vp_memory_{len(memory_atoms)}", ctx)
            return memory_atoms[n.text]
        if not n.args:
            if op in env:
                return env[op]
            if op in (_TRUE, _FALSE):
                return z3.BoolVal(op == _TRUE, ctx)
            v = literal_fraction(op)
            return z3.RealVal(str(v), ctx)
        if op in (r"\forall", r"\exists"):
            raise Unsupported("quantified implication requires WP")
        if op in (r"\round_double", r"\round_float"):
            raise Unsupported("this Z3 route does not encode explicit rounding")
        if op == "/":
            from veriplanner.translators.literals import _number

            return z3.RealVal(str(_number(n)), ctx)
        args = tuple(logic(a) for a in n.args)
        if op == r"\is_finite" and len(args) == 1 and z3.is_fp(args[0]):
            return z3.Not(z3.Or(z3.fpIsNaN(args[0], ctx), z3.fpIsInf(args[0], ctx)))
        if len(args) == 1 and z3.is_fp(args[0]):
            (x,) = args
            if op in (r"\is_NaN", r"\is_nan"):
                return z3.fpIsNaN(x, ctx)
            if op == r"\is_infinite":
                return z3.fpIsInf(x, ctx)
            if op in (r"\is_plus_infinity", r"\is_minus_infinity"):
                sign = z3.fpIsPositive if op == r"\is_plus_infinity" else z3.fpIsNegative
                return z3.And(z3.fpIsInf(x, ctx), sign(x, ctx))
        if op in _CMP and len(args) == 2:
            return compare(op, *args)
        if op in ("&&", "||", "!", "==>", "<==>"):
            if not all(map(z3.is_bool, args)):
                raise Unsupported("expected logical operands")
            return {"&&": z3.And, "||": z3.Or, "!": z3.Not, "==>": z3.Implies, "<==>": operator.eq}[op](
                *args
            )
        if any(z3.is_fp(v) and a.op not in finite for a, v in zip(n.args, args)):
            raise Unsupported("floating arithmetic in logic needs finite bounds")
        args = tuple(real(v) for v in args)
        if len(args) == 1 and op in ("-", "+", r"\abs"):
            (v,) = args
            return -v if op == "-" else z3.Abs(v) if op == r"\abs" else v
        if len(args) == 2 and op in ("+", "-", "*"):
            return {"+": operator.add, "-": operator.sub, "*": operator.mul}[op](*args)
        if (
            len(args) == 2
            and op == "%"
            and integer_term(n.args[0])
            and re.fullmatch(r"[1-9]\d*", n.args[1].op)
        ):
            value = z3.ToInt(args[0]) if z3.is_real(args[0]) else args[0]
            divisor = int(n.args[1].op)
            return z3.If(value >= 0, value % divisor, -((-value) % divisor))
        if len(args) == 2 and op == ">>" and integer_term(n.args[0]):
            shift = n.args[1].op
            if re.fullmatch(r"0|[1-9]\d*", shift) and int(shift) < 64:
                dividend = z3.ToInt(args[0]) if z3.is_real(args[0]) else args[0]
                # SMT-LIB integer division by a positive power of two is floor.
                # For nonnegative operands this is exactly logical right shift.
                return dividend / (1 << int(shift))
        if len(args) == 2 and op in ("&", "|", "^"):
            width = nonnegative_width(n)
            x, y = (z3.Int2BV(z3.ToInt(v) if z3.is_real(v) else v, width) for v in args)
            return z3.BV2Int({"&": operator.and_, "|": operator.or_, "^": operator.xor}[op](x, y))
        raise Unsupported(f"unsupported Z3 operation {op}")

    p, q = logic(parse(goal.pre)), logic(parse(goal.normal_post))
    if not z3.is_bool(p) or not z3.is_bool(q):
        raise Unsupported("implication needs two predicates")
    solver.add(p, z3.Not(q))
    return solver


_CMP = {
    "==": operator.eq,
    "!=": operator.ne,
    "<": operator.lt,
    "<=": operator.le,
    ">": operator.gt,
    ">=": operator.ge,
}


def _logical_projection(goal):
    antecedents = set(_conjuncts(parse(goal.pre)))

    def follows(clause):
        if clause.op == "==>":
            guard, conclusion = clause.args
            if Expr("!", (guard,)) in antecedents or all(follows(c) for c in _conjuncts(conclusion)):
                return True
        return clause in antecedents or clause.op == _TRUE

    return Expr(_FALSE) in antecedents or all(follows(c) for c in _conjuncts(parse(goal.normal_post)))


def _unsatisfiable_query():
    ctx = z3.Context()
    solver = z3.Solver(ctx=ctx)
    solver.add(z3.BoolVal(False, ctx))
    return _smt2(solver)


def _smt2(solver):
    # to_smt2() uses process-global AST IDs for temporary let binders.
    return solver.sexpr() + "\n(check-sat)\n"


@lru_cache(maxsize=256)
def lower_smtlib(goal):
    if not _empty(goal):
        raise Unsupported("Z3 requires an empty statement")
    if ("%" in goal.pre or "%" in goal.normal_post) and _logical_projection(goal):
        return _unsatisfiable_query()
    try:
        return _smt2(_z3_solver(goal))
    except Unsupported:
        if not _logical_projection(goal):
            raise
        return _unsatisfiable_query()
    except (ValueError, TypeError, OverflowError, z3.Z3Exception) as exc:
        raise Unsupported(str(exc)) from exc
