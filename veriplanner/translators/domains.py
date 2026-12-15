"""Check discreteness, termination and supported floating-point semantics."""

from __future__ import annotations

import math
from dataclasses import dataclass, replace
from fractions import Fraction
from graphlib import CycleError, TopologicalSorter
from typing import Literal

from pycparser import c_ast as C

from veriplanner.decomp.musl_prep import walk
from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    readonly_objects,
    resolve_type,
    value_type,
)
from veriplanner.support._predicate import parse
from veriplanner.translators.literals import _number

TOOL = "exhaustive-oracle"
MAX_CARDINALITY = 1 << 25
_MAX_WORKERS = 16
FLAGS = (
    "-std=c11",
    "-O2",
    "-frounding-math",
    "-fsignaling-nans",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-mno-fma",
    "-fexcess-precision=standard",
    "-fno-builtin",
    "-fsanitize=undefined,bounds,float-cast-overflow",
    "-fno-sanitize-recover=all",
)
ABI = "linux-x86_64-lp64-ieee-binary32-binary64"
# Inclusive order codes for -FLT_MAX and +FLT_MAX. In this order -0 and +0
# are adjacent (0x7fffffff, 0x80000000), and infinities and NaNs lie outside.
_B32 = (0x00800000, 0xFF7FFFFF)
_B64 = (-0x7FF0000000000000, 0x7FEFFFFFFFFFFFFF)
_INTS = {n: r for n, r in _TYPES.items() if -(1 << 31) <= r[0] and r[1] < 1 << 32}
_SCALARS = frozenset(_TYPES) | {"float", "double"}
_LONG_LONG = {"long long": "long", "unsigned long long": "unsigned long"}
_LOCAL_SCALARS = _SCALARS | _LONG_LONG.keys() | {"long double"}
_MATH = dict(
    zip(
        r"\sqrt \cbrt \exp \exp2 \expm1 \log \log2 \log10 \log1p \sin \cos \tan \asin \acos \atan \sinh \cosh \tanh".split(),
        "sqrt cbrt exp exp2 expm1 log log2 log10 log1p sin cos tan asin acos atan sinh cosh tanh".split(),
    )
)
_MATH.update(
    {
        "\\" + name: name
        for name in (
            "acosh",
            "asinh",
            "atanh",
            "erf",
            "erfc",
            "exp10",
            "tgamma",
            "lgamma",
            "j0",
            "j1",
            "round",
            "rint",
            "logb",
        )
    }
)


@dataclass(frozen=True)
class DiscreteDomain:
    name: str
    c_type: str
    lo_bits: int
    hi_bits: int

    @property
    def cardinality(self) -> int:
        return self.hi_bits - self.lo_bits + 1


@dataclass(frozen=True)
class ExhaustiveConfig:
    max_cardinality: int = MAX_CARDINALITY
    oracle_kind: Literal["exact_int", "mpfr_interval"] | None = None
    mpfr_prec_bits: int = 96
    rounding_mode: str = "FE_TONEAREST"
    compiler_flags: tuple[str, ...] = FLAGS
    workers: int = 2

    def __post_init__(self):
        if (
            type(self.max_cardinality) is not int
            or not 0 < self.max_cardinality < 1 << 63
            or self.oracle_kind not in ("exact_int", "mpfr_interval", None)
            or type(self.mpfr_prec_bits) is not int
            or not 64 <= self.mpfr_prec_bits <= 1024
            or type(self.workers) is not int
            or not 1 <= self.workers <= _MAX_WORKERS
            or self.rounding_mode != "FE_TONEAREST"
            or self.compiler_flags != FLAGS
        ):
            raise ValueError("invalid exhaustive oracle profile")


def _binary32(order: int) -> Fraction:
    raw = order ^ 0x80000000 if order >= 0x80000000 else order ^ 0xFFFFFFFF
    exponent = (raw >> 23) & 255
    significand = (raw & 0x7FFFFF) | (0x800000 if exponent else 0)
    return (-1 if raw >> 31 else 1) * significand * Fraction(2) ** (max(exponent, 1) - 150)


def _binary64(order: int) -> Fraction:
    # Signed order codes leave -0 and +0 adjacent and both endpoints in int64_t.
    magnitude = ~order if order < 0 else order
    exponent = magnitude >> 52
    significand = (magnitude & ((1 << 52) - 1)) | ((1 << 52) if exponent else 0)
    return (-1 if order < 0 else 1) * significand * Fraction(2) ** (max(exponent, 1) - 1075)


_IEEE_DOMAINS = {"float": (_B32, _binary32), "double": (_B64, _binary64)}


def _first(lo, hi, predicate):
    """First true member of a monotone predicate, or hi+1."""
    hi += 1
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def _atoms(e):
    if e.op == "&&":
        for a in e.args:
            yield from _atoms(a)
    else:
        yield e


def _bounds(goal, limits):
    params = dict(goal.parameters)
    bounds = {name: [None, None] for name in params}
    flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "=="}
    for atom in _atoms(parse(goal.pre)):
        if atom.op == r"\true":
            continue
        if (
            atom.op == r"\is_finite"
            and len(atom.args) == 1
            and not atom.args[0].args
            and atom.args[0].op in params
        ):
            name = atom.args[0].op
            if params[name] in _IEEE_DOMAINS:
                lo, hi = bounds[name]
                first, last = limits[name]
                bounds[name] = [first if lo is None else lo, last if hi is None else hi]
            continue
        if atom.op not in flip:
            raise Unsupported("finite domain requires a conjunction of scalar bounds")
        a, b = atom.args
        op = atom.op
        if a.args or a.op not in params:
            a, b, op = b, a, flip[op]
        if a.args or a.op not in params:
            raise Unsupported("domain bound is not on an input parameter")
        value = _number(b)
        lo, hi = limits[a.op]
        convert = _IEEE_DOMAINS.get(params[a.op], (None, Fraction))[1]
        if op in (">", ">=", "=="):
            low = _first(lo, hi, lambda n: convert(n) > value if op == ">" else convert(n) >= value)
            prev = bounds[a.op][0]
            bounds[a.op][0] = low if prev is None else max(prev, low)
        if op in ("<", "<=", "=="):
            high = _first(lo, hi, lambda n: convert(n) >= value if op == "<" else convert(n) > value) - 1
            prev = bounds[a.op][1]
            bounds[a.op][1] = high if prev is None else min(prev, high)
    return bounds


def _pure_terminating(goal):
    """Check a side-effect-free and acyclic C subset before native execution.

    The compiler's aborting UB instrumentation checks arithmetic at each point;
    the static pass separately checks definite initialization, memory and exits.
    """
    unit = goal._unit
    constants = readonly_objects(unit)
    typedefs = unit.function.typedefs
    if (
        not goal.at_entry
        or goal.label_posts
        or goal.normal_post != r"\false"
        or goal.return_type not in _SCALARS
    ):
        raise Unsupported("exhaustive execution requires a whole scalar-returning function")

    tags = {
        (type(n), n.name): n
        for d in unit.tree.ext
        if isinstance(d, (C.Decl, C.Typedef))
        for n in walk(d.type)
        if isinstance(n, (C.Struct, C.Union)) and n.decls and n.name
    }

    def readonly_type(typ):
        base, _ = resolve_type(typ, typedefs)
        if isinstance(base, C.ArrayDecl):
            return (readonly_type(base.type),)
        if isinstance(base, C.TypeDecl) and isinstance(base.type, (C.Struct, C.Union)):
            tag = base.type if base.type.decls else tags.get((type(base.type), base.type.name))
            if tag and all(d.name and not d.bitsize for d in tag.decls):
                fields = {d.name: readonly_type(d.type) for d in tag.decls}
                if isinstance(base.type, C.Struct) or same_width(fields):
                    return fields
        typ = value_type(typ, typedefs)
        if typ not in _SCALARS:
            raise Unsupported("oracle global must be a read-only scalar, struct or scalar table")
        return typ

    def constant_initializer(node):
        if isinstance(node, C.InitList):
            return all(constant_initializer(child) for child in node.exprs)
        if isinstance(node, C.NamedInitializer):
            return all(
                isinstance(part, C.ID) or constant_initializer(part) for part in node.name
            ) and constant_initializer(node.expr)
        return all(
            isinstance(
                n, (C.Constant, C.UnaryOp, C.BinaryOp, C.Cast, C.Typename, C.TypeDecl, C.IdentifierType)
            )
            for n in walk(node)
        )

    widths = {n: (max(abs(lo), hi + 1).bit_length() - 1) + int(lo < 0) for n, (lo, hi) in _TYPES.items()}
    widths.update(float=32, double=64)
    widths.update({n: widths[m] for n, m in _LONG_LONG.items()})

    def same_width(fields):
        if not all(isinstance(t, str) for t in fields.values()):
            return False
        width = {widths.get(t) for t in fields.values()}
        return len(width) == 1 and width <= {32, 64}

    globals_ = {name: readonly_type(decl.type) for name, decl in constants.items()}
    if any(decl.init and not constant_initializer(decl.init) for decl in constants.values()):
        raise Unsupported("oracle requires a constant aggregate initializer")
    locals_ = dict(goal.parameters) | {n: t for n, t in globals_.items() if isinstance(t, str)}
    qualified_locals = {
        n.name
        for n in walk(unit.function.ast.body)
        if isinstance(n, C.Decl) and resolve_type(n.type, typedefs)[1]
    }
    unary = {"+", "-", "!", "~"}
    binary = {
        "+",
        "-",
        "*",
        "/",
        "%",
        "<",
        "<=",
        ">",
        ">=",
        "==",
        "!=",
        "&&",
        "||",
        "&",
        "|",
        "^",
        "<<",
        ">>",
    }

    def type_of(node):
        base, quals = resolve_type(node, typedefs)
        if quals - {"const", "volatile"}:
            raise Unsupported("oracle rejects unsupported local qualifiers")
        if isinstance(base, C.TypeDecl) and isinstance(base.type, C.Union):
            if "volatile" in quals:
                raise Unsupported("oracle volatile locals must be scalars")
            tag = base.type if base.type.decls else tags.get((C.Union, base.type.name))
            if tag:
                fields = {d.name: value_type(d.type, typedefs) for d in tag.decls}
                if same_width(fields) and all(not d.bitsize for d in tag.decls):
                    return fields
        # A nonescaping automatic volatile scalar remains local state. Its
        # reads and writes are retained by the pinned native compiler.
        typ = value_type(node, typedefs).removeprefix("volatile ")
        if typ not in _LOCAL_SCALARS:
            raise Unsupported("oracle local needs a scalar or same-width bit-cast union")
        return typ

    def readonly_access(n, scope, known):
        if isinstance(n, C.ID):
            return globals_.get(n.name)
        if isinstance(n, C.StructRef) and n.type == "." and isinstance(n.field, C.ID):
            parent = readonly_access(n.name, scope, known)
            return parent.get(n.field.name) if isinstance(parent, dict) else None
        if isinstance(n, C.ArrayRef):
            parent = readonly_access(n.name, scope, known)
            if isinstance(parent, tuple):
                reads(n.subscript, scope, known)
                return parent[0]
        return None

    def declaration_type(n, scope):
        typ, quals = resolve_type(n.type, typedefs)
        if not isinstance(typ, C.PtrDecl):
            return type_of(n.type)
        init = n.init
        if (
            quals - {"const"}
            or set(typ.quals) - {"const"}
            or not isinstance(init, C.UnaryOp)
            or init.op != "&"
            or not isinstance(init.expr, C.ID)
        ):
            raise Unsupported("oracle pointer must be initialized with a local scalar address")
        target = init.expr.name
        scalar = scope.get(target)
        if (
            target in constants
            or target in qualified_locals
            or resolve_type(typ.type, typedefs)[1]
            or not isinstance(scalar, str)
            or scalar not in _LOCAL_SCALARS
            or type_of(typ.type) != scalar
        ):
            raise Unsupported("oracle pointer needs a pointee of the same scalar type")
        return (target,)

    def pointee(n, scope, known):
        if isinstance(n, C.UnaryOp) and n.op == "*" and isinstance(n.expr, C.ID):
            name = n.expr.name
            target = scope.get(name)
            if isinstance(target, tuple) and name in known and target[0] in scope:
                return target[0]
        return None

    def write_target(n, scope, known):
        if isinstance(n, C.ID) and isinstance(scope.get(n.name), (str, dict)):
            return n.name
        if (
            isinstance(n, C.StructRef)
            and n.type == "."
            and isinstance(n.name, C.ID)
            and isinstance(scope.get(n.name.name), dict)
            and n.field.name in scope[n.name.name]
        ):
            return n.name.name
        return pointee(n, scope, known)

    def reads(n, scope, known):
        if isinstance(n, C.ID):
            if n.name not in known or isinstance(scope.get(n.name), tuple):
                raise Unsupported("possibly uninitialized scalar read: " + n.name)
        elif isinstance(n, C.Constant):
            if n.type == "string":
                raise Unsupported("string or address in scalar oracle")
        elif (
            isinstance(n, C.StructRef)
            and n.type == "."
            and isinstance(n.name, C.ID)
            and (isinstance(scope.get(n.name.name), dict) and n.field.name in scope[n.name.name])
        ):
            reads(n.name, scope, known)
        elif isinstance(n, (C.ArrayRef, C.StructRef)) and isinstance(
            readonly_access(n, scope, known), str
        ):
            return
        elif isinstance(n, C.UnaryOp) and n.op == "*" and pointee(n, scope, known) in known:
            return
        elif isinstance(n, C.UnaryOp) and n.op in unary:
            reads(n.expr, scope, known)
        elif isinstance(n, C.UnaryOp) and n.op == "sizeof":
            # Only admitted scalar/aggregate types, so there is no VLA extent
            # or evaluated operand to account for.
            if isinstance(n.expr, C.Typename):
                type_of(n.expr.type)
            elif not isinstance(n.expr, C.ID) or n.expr.name not in globals_:
                reads(n.expr, scope, known | set(scope))
        elif isinstance(n, C.BinaryOp) and n.op in binary:
            reads(n.left, scope, known)
            reads(n.right, scope, known)
        elif isinstance(n, C.TernaryOp):
            for _, child in n.children():
                reads(child, scope, known)
        elif isinstance(n, C.Cast) and value_type(n.to_type.type, typedefs) in _LOCAL_SCALARS | {"void"}:
            reads(n.expr, scope, known)
        else:
            raise Unsupported("unverified operation in exhaustive C: " + type(n).__name__)

    def statement(n, scope, known):
        if isinstance(n, C.Compound):
            outer = set(scope)
            scope = scope.copy()
            for child in n.block_items or ():
                known, returns = statement(child, scope, known)
                if returns:
                    return known & outer, True
            return known & outer, False
        if isinstance(n, C.Decl):
            if n.storage or n.name in scope or n.name in constants:
                raise Unsupported("oracle local must be an automatic unqualified scalar")
            typ = declaration_type(n, scope)
            if n.init is not None:
                initial = n.init
                if isinstance(typ, dict) and isinstance(initial, C.InitList) and len(initial.exprs) == 1:
                    initial = initial.exprs[0]
                    if isinstance(initial, C.NamedInitializer):
                        if (
                            len(initial.name) != 1
                            or not isinstance(initial.name[0], C.ID)
                            or initial.name[0].name not in typ
                        ):
                            raise Unsupported("invalid union initializer")
                        initial = initial.expr
                if not isinstance(typ, tuple):
                    reads(initial, scope, known)
                known = known | {n.name}
            scope[n.name] = typ
        elif isinstance(n, C.Assignment):
            name = write_target(n.lvalue, scope, known)
            if name is None or name in constants or n.op != "=" and n.op[:-1] not in binary:
                raise Unsupported("oracle assignment targets a nonlocal or unsupported lvalue")
            if n.op != "=":
                reads(n.lvalue, scope, known)
            reads(n.rvalue, scope, known)
            known = known | {name}
        elif isinstance(n, C.UnaryOp) and n.op in ("++", "--", "p++", "p--"):
            name = write_target(n.expr, scope, known)
            if name is None or name in constants:
                raise Unsupported("oracle increment or decrement needs a local scalar lvalue")
            reads(n.expr, scope, known)
        elif isinstance(n, C.If):
            reads(n.cond, scope, known)
            yes, yr = statement(n.iftrue, scope.copy(), known)
            no, nr = statement(n.iffalse, scope.copy(), known) if n.iffalse else (known, False)
            return (no if yr else yes if nr else yes & no), yr and nr
        elif isinstance(n, C.Return):
            reads(n.expr, scope, known)
            return known, True
        elif not isinstance(n, C.EmptyStatement):
            raise Unsupported("oracle needs acyclic scalar C: " + type(n).__name__)
        return known, False

    body = unit.function.ast.body
    try:
        _, terminates = statement(body, locals_, set(locals_))
    except Unsupported:
        terminates = False
    if terminates:
        return

    # An inlined TU may use forward jumps for early returns. Validate every
    # reachable CFG edge and keep disjoint definite-initialization states at
    # joins, so correlations such as a constant branch selector survive.
    from veriplanner.decomp._cfg import CFG

    scopes, bindings = {}, set(locals_)

    def lexical(n, scope):
        scopes[id(n)] = dict(scope)
        if isinstance(n, C.Compound):
            scope = scope.copy()
            for child in n.block_items or ():
                lexical(child, scope)
        elif isinstance(n, C.Decl):
            if n.storage or n.name in bindings or n.name in constants:
                raise Unsupported("oracle CFG needs distinct automatic bindings")
            bindings.add(n.name)
            scope[n.name] = declaration_type(n, scope)
        elif isinstance(n, (C.While, C.DoWhile, C.For)):
            raise Unsupported("oracle CFG must be acyclic")
        elif isinstance(n, (C.Case, C.Default)):
            if isinstance(n, C.Case) and not constant_initializer(n.expr):
                raise Unsupported("oracle case label needs a constant expression")
            for child in n.stmts or ():
                lexical(child, scope)
        else:
            for _, child in n.children():
                lexical(child, scope)

    def simple_int(n, values):
        if isinstance(n, C.Constant) and n.type == "int":
            try:
                value = int(n.value, 0)
            except ValueError:
                return None
            return value if 0 <= value < 1 << 31 else None
        if isinstance(n, C.ID):
            return values.get(n.name)
        if isinstance(n, C.UnaryOp) and n.op in ("!", "+", "-"):
            value = simple_int(n.expr, values)
            if value is not None:
                return {"!": int(not value), "+": value, "-": -value}[n.op]
        if isinstance(n, C.BinaryOp) and n.op in ("==", "!=", "<", ">", "<=", ">="):
            a, b = simple_int(n.left, values), simple_int(n.right, values)
            if a is not None and b is not None:
                return int(
                    {"==": a == b, "!=": a != b, "<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b}[
                        n.op
                    ]
                )
        return None

    lexical(body, locals_.copy())
    cfg = CFG(unit.function)
    if cfg.exit not in cfg.blocks or any(
        cfg.blocks[i].kind != "return" for i in cfg.blocks[cfg.exit].predecessors
    ):
        raise Unsupported("oracle cannot establish return on every path")
    try:
        order = tuple(
            TopologicalSorter({i: b.predecessors for i, b in cfg.blocks.items()}).static_order()
        )
    except CycleError as exc:
        raise Unsupported("oracle CFG must be acyclic") from exc
    incoming = {i: set() for i in cfg.blocks}
    incoming[cfg.entry].add((frozenset(locals_), ()))
    for i in order:
        block = cfg.blocks[i]
        for known, frozen_values in incoming[i]:
            values = dict(frozen_values)
            decision = None
            for n in block.statements:
                scope = scopes[id(n)]
                if block.kind in ("branch", "switch"):
                    reads(n, scope, known)
                    if block.kind == "branch":
                        decision = simple_int(n, values)
                else:
                    known, _ = statement(n, scope.copy(), known)
                    if isinstance(n, C.Decl) and value_type(n.type, typedefs) == "int":
                        value = simple_int(n.init, values)
                        if value is not None:
                            values[n.name] = value
                    if isinstance(n, C.Assignment) and isinstance(n.lvalue, C.ID):
                        name = n.lvalue.name
                        value = (
                            simple_int(n.rvalue, values)
                            if n.op == "=" and scope[name] == "int"
                            else None
                        )
                        values.pop(name, None)
                        if value is not None:
                            values[name] = value
                    elif isinstance(n, (C.Assignment, C.UnaryOp)):
                        target = n.lvalue if isinstance(n, C.Assignment) else n.expr
                        values.pop(write_target(target, scope, known), None)
            state = frozenset(known), tuple(sorted(values.items()))
            for edge, successor in block.successors:
                if decision is None or bool(decision) == edge:
                    dest = incoming[successor]
                    dest.add(state)
                    if len(dest) > 64:
                        intersection = frozenset.intersection(*(k for k, _ in dest))
                        dest.clear()
                        dest.add((intersection, ()))


def extract_discrete_domain(
    goal, *, max_cardinality=MAX_CARDINALITY
) -> tuple[DiscreteDomain, ...] | None:
    if type(max_cardinality) is not int or not 0 < max_cardinality < 1 << 63:
        raise ValueError("invalid maximum domain cardinality")
    try:
        domains = _discrete_domain(goal, max_cardinality)
        _executable_goal(goal)
        return domains
    except Unsupported:
        return None


def _discrete_domain(goal, maximum):
    limits = {n: _IEEE_DOMAINS[t][0] if t in _IEEE_DOMAINS else _INTS.get(t) for n, t in goal.parameters}
    if any(ranges is None for ranges in limits.values()):
        raise Unsupported("oracle parameters must be binary32, binary64 or bounded-width integers")
    bounds = _bounds(goal, limits)
    if any(a is None or b is None or a > b for a, b in bounds.values()):
        raise Unsupported("oracle requires an explicit nonempty finite interval for each parameter")
    domains = tuple(DiscreteDomain(n, t, *bounds[n]) for n, t in goal.parameters)
    if math.prod(d.cardinality for d in domains) > maximum:
        raise Unsupported("oracle domain exceeds its cardinality limit")
    return domains


_UNREACHABLE_MARKER = "/* VP_ORACLE_UNREACHABLE */ 0"


def _check_contraction(goal):
    """Do not generalize an uncontracted run to a possibly fused expression.

    Detect a floating product inside an addition or subtraction. Assignment ends a
    full expression. Unknown loads through pointers or aggregates may be float.
    Integer-only arithmetic and binary representation access remain admissible.
    """
    if not goal.fp_contract:
        return
    unit = goal._unit
    body = unit.function.ast.body
    typedefs = unit.function.typedefs
    types = dict(goal.parameters)
    known_ints = {name for name, typ in types.items() if typ in _TYPES}
    declarations = [*readonly_objects(unit).values(), *(n for n in walk(body) if isinstance(n, C.Decl))]
    non_integer = set(types) - known_ints
    for decl in declarations:
        if value_type(decl.type, typedefs) in _TYPES:
            known_ints.add(decl.name)
        else:
            non_integer.add(decl.name)
    known_ints -= non_integer

    def floating(n):
        if isinstance(n, C.Constant):
            return n.type in ("float", "double", "long double")
        if isinstance(n, C.ID):
            return n.name not in known_ints
        if isinstance(n, C.Cast):
            return value_type(n.to_type.type, typedefs) not in _TYPES
        if isinstance(n, C.UnaryOp) and n.op in ("+", "-"):
            return floating(n.expr)
        if isinstance(n, C.BinaryOp):
            return n.op in ("+", "-", "*", "/") and (floating(n.left) or floating(n.right))
        return True

    for node in walk(body):
        if isinstance(node, C.BinaryOp) and node.op in ("+", "-"):
            operands = (node.left, node.right)
        elif isinstance(node, C.Assignment) and node.op in ("+=", "-="):
            operands = (node.rvalue,)
        else:
            continue
        if any(
            isinstance(part, C.BinaryOp) and part.op == "*" and floating(part)
            for arg in operands
            for part in walk(arg)
        ):
            raise Unsupported("possible floating multiply-add contraction requires FP_CONTRACT OFF")


def _executable_goal(goal, *, legacy=False):
    """Reject entry into unsupported nested blocks before executing their code."""
    _check_contraction(goal)
    try:
        _pure_terminating(goal)
        return goal, 0
    except Unsupported:
        if legacy or _UNREACHABLE_MARKER in goal.body:
            raise
        unit = goal._unit
        body = unit.function.ast.body
        jumps = [(unit.token_index(n), n.name) for n in walk(body) if isinstance(n, C.Goto)]
        edits = []

        def outer_cases(n):
            return not isinstance(n, C.Switch) and (
                isinstance(n, (C.Case, C.Default)) or any(outer_cases(c) for _, c in n.children())
            )

        def guard(n):
            unsupported_scope = (
                isinstance(n, C.Compound)
                and n is not body
                and any(
                    isinstance(c, (C.While, C.For, C.DoWhile))
                    or isinstance(c, C.Decl)
                    and isinstance(
                        resolve_type(c.type, unit.function.typedefs)[0], (C.ArrayDecl, C.PtrDecl)
                    )
                    or isinstance(c, C.Decl)
                    and isinstance(c.init, C.ID)
                    and c.init.name == c.name
                    for c in n.block_items or ()
                )
            )
            if unsupported_scope and not outer_cases(n):
                begin = unit.token_index(n)
                end = unit.end_statement(begin) - 1
                labels = {child.name for child in walk(n) if isinstance(child, C.Label)}
                if not any(name in labels and not begin <= i <= end for i, name in jumps):
                    start = unit.tokens[begin].start() - unit.opening - 1
                    stop = unit.tokens[end].end() - unit.opening - 1
                    edits.append((start, stop))
                    return
            for _, child in n.children():
                guard(child)

        guard(body)
        if not edits:
            raise
        source = unit.source[unit.opening + 1 : unit.closing]
        for start, stop in sorted(edits, reverse=True):
            source = source[:start] + "{ return " + _UNREACHABLE_MARKER + "; }" + source[stop:]
        guarded = replace(goal, body=source.strip())
        _pure_terminating(guarded)
        return guarded, len(edits)
