"""Translate a verified C fragment into a Gappa formula and bisection inputs."""

from __future__ import annotations

import operator
import re
from bisect import bisect_left
from contextlib import contextmanager
from fractions import Fraction
from functools import lru_cache

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import _ids, parse_contract, reference_children
from veriplanner.decomp.musl_prep import walk
from veriplanner.kernel.goals import _jump_posts, _uses_pointer
from veriplanner.support._c_source import (
    _TYPES,
    OPAQUE_POINTERS,
    Unsupported,
    annotation,
    annotation_body,
    check_helper_call,
    check_unused_opaque,
    contracted_helpers,
    literal_fraction,
    parameter_type,
    parse_units,
    readonly_formals_before,
    readonly_objects,
    readonly_scalar_reads,
    resolve_type,
    rounded_helper_expression,
    scalar_constants,
    source_int_constant,
    value_type,
)
from veriplanner.support._predicate import Expr, parse
from veriplanner.support.finite import _GAPPA_DEC, _GAPPA_HEX, _MAX_FINITE, _bounded_floats, _signed_term

from .c import _lower_c

_INT_COMPARISONS = {
    "==": operator.eq,
    "!=": operator.ne,
    "<": operator.lt,
    "<=": operator.le,
    ">": operator.gt,
    ">=": operator.ge,
}


def _gappa_rational(literal, *, binary64=False):
    if not (_GAPPA_HEX.fullmatch(literal) or _GAPPA_DEC.fullmatch(literal)):
        return None
    if not binary64 and _GAPPA_DEC.fullmatch(literal) and not re.fullmatch(r"0\d+", literal):
        return literal
    exact = literal_fraction(literal)
    if binary64:
        try:
            exact = Fraction.from_float(float(exact))
        except OverflowError as exc:
            raise Unsupported("C literal exceeds finite binary64") from exc
    if exact.denominator == 1:
        return str(exact.numerator)
    return f"{exact.numerator}b-{exact.denominator.bit_length() - 1}"


def gappa_script(task, *, bisect: int = 0):
    """Encode scalar IEEE nearest-even arithmetic and its safety conditions."""
    if type(bisect) is not int or bisect < 0:
        raise ValueError("expected a nonnegative integer bisection count")
    formula, inputs = _gappa_translation(task)
    return formula + _bisection_hint(inputs, bisect)


def _bisection_hint(inputs, count):
    if not inputs or not count:
        return ""
    return "$ " + ", ".join(f"{n} in {count}" for n in inputs[:2]) + ";\n"


def _gappa_translation(task):
    unit = next(u for u in parse_units(task.code) if u.function.name == task.name)
    f = unit.function
    locals_ = _NumericLocals(unit)
    mixed = any(
        value_type(t, f.typedefs) == "float" for t in (*f.parameters.values(), f.ast.decl.type.type)
    ) or any(isinstance(n, C.FuncCall) for n in walk(f.ast.body))
    table_reads = [
        n for n in locals_.array_refs if isinstance(n.subscript, C.ID) and n.name not in locals_.bindings
    ]
    if mixed or table_reads:
        pre = [parse(c.text) for c in parse_contract(f.contract) if c.kind == "requires"]
        branches = _gappa_pre_branches(pre)
        if branches:
            types = {n: value_type(t, f.typedefs) for n, t in f.parameters.items()}
            if table_reads:
                branches = _gappa_table_branches(unit, table_reads, branches, types)
            bindings = [_gappa_equal_inputs(branch, types) for branch in branches]
            if any(bindings):
                fragments = list(
                    dict.fromkeys(
                        _gappa_fragment(task, unit, pre_override=branch, aliases=aliases)[0]
                        for branch, aliases in zip(branches, bindings)
                    )
                )
                if len(fragments) == 1:
                    return fragments[0], []
                definitions, propositions = [], []
                for i, script in enumerate(fragments):
                    lines = script.splitlines()
                    # Each independently quantified branch uses a fresh set of
                    # input/intermediate symbols. The rounding operators agree.
                    ids = {m[1] for line in lines[:-1] if (m := re.match(r"\s*(\w+)\s*=", line))}
                    ids.update(re.findall(r"\b(?:x\d+|mt\d+)\b", script))
                    if ids:
                        tokens = re.compile(r"\b(?:" + "|".join(sorted(ids)) + r")\b")
                        lines = [tokens.sub(lambda m: f"b{i}_{m[0]}", line) for line in lines]
                    definitions.extend(line for line in lines[:-1] if not line.startswith("@"))
                    propositions.append("(" + lines[-1][2:-2] + ")")
                return "\n".join(
                    (
                        "@rnd32 = float<ieee_32, ne>;",
                        "@rnd = float<ieee_64, ne>;",
                        *definitions,
                        "{ " + " /\\ ".join(propositions) + " }",
                        "",
                    )
                ), []
    return _gappa_fragment(task, unit, locals_=locals_)


def _gappa_table_branches(unit, reads, branches, types):
    """Each branch is covered by a bounded, immutable integer input index."""
    names = {r.subscript.name for r in reads}
    if len(names) != 1 or not names <= readonly_formals_before(unit, unit.closing):
        raise Unsupported("Gappa variable table index must be one unchanged input")
    (index,) = names
    if types.get(index) not in _TYPES:
        raise Unsupported("Gappa variable table index must be integral")
    tables = readonly_objects(unit)
    limit = 32
    for read in reads:
        array = tables.get(read.name.name) if isinstance(read.name, C.ID) else None
        if array is None or not isinstance(array.init, C.InitList):
            raise Unsupported("Gappa variable lookup needs a fixed read-only table")
        limit = min(limit, len(array.init.exprs))
    result = []
    order = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "=="}
    for branch in branches:
        low, high = _TYPES[types[index]]
        for fact in branch:
            if fact.op in order:
                a, b = fact.args
                op = fact.op
                if b == Expr(index):
                    a, b, op = b, a, order[op]
                if a == Expr(index) and not b.args and re.fullmatch(r"0|[1-9]\d*", b.op):
                    v = int(b.op)
                    if op in (">", ">=", "=="):
                        low = max(low, v + (op == ">"))
                    if op in ("<", "<=", "=="):
                        high = min(high, v - (op == "<"))
        if not 0 <= low <= high < limit or len(result) + high - low + 1 > 32:
            raise Unsupported("Gappa does not have a small proven table-index domain")
        result.extend(branch + (Expr("==", (Expr(index), Expr(str(i)))),) for i in range(low, high + 1))
    return result


def _gappa_pre_branches(pre):
    """Bounded distribution of precondition disjunctions only."""

    def visit(node):
        if node.op not in ("&&", "||"):
            return [(node,)]
        a, b = (visit(n) for n in node.args)
        if not a or not b:
            return None
        if node.op == "||":
            return a + b if len(a) + len(b) <= 8 else None
        return [x + y for x in a for y in b] if len(a) * len(b) <= 8 else None

    branches = [()]
    for node in pre:
        part = visit(node)
        if not part or len(branches) * len(part) > 8:
            return None
        branches = [a + b for a in branches for b in part]
    return branches


def _gappa_equal_inputs(branch, types):
    """Specialize each branch on its own scalar input equalities."""
    groups = {name: name for name in types}
    for term in branch:
        if term.op != "==":
            continue
        a, b = term.args
        if a.op in types and b.op in types and types[a.op] == types[b.op] and not a.args and not b.args:
            lo, hi = sorted((groups[a.op], groups[b.op]), key=lambda n: (n.startswith("vp_pre_"), n))
            groups = {n: lo if g == hi else g for n, g in groups.items()}
    constants = {}
    for term in branch:
        if term.op != "==":
            continue
        a, b = term.args
        if b.op in types:
            a, b = b, a
        if a.op in types and not a.args and not b.args:
            literal = _gappa_rational(b.op)
            if literal is not None:
                if types[a.op] in _MAX_FINITE and abs(literal_fraction(b.op)) > _MAX_FINITE[types[a.op]]:
                    raise Unsupported("Gappa equality exceeds the finite input range")
                constants.setdefault(groups[a.op], literal)
    return {n: (g, constants.get(g)) for n, g in groups.items() if n != g or g in constants}


def _constant_condition(node, integer=source_int_constant):
    if isinstance(node, C.UnaryOp) and node.op == "!":
        return not _constant_condition(node.expr, integer)
    if isinstance(node, C.BinaryOp) and node.op in _INT_COMPARISONS:
        return _INT_COMPARISONS[node.op](integer(node.left), integer(node.right))
    return bool(integer(node))


class _NumericLocals:
    """Lexical bindings and alias checks shared by the two numeric lowerers."""

    def __init__(self, unit):
        self.typedefs = unit.function.typedefs
        self.bindings = {}
        self.uses = {}
        self.array_refs = []
        self.arrays = {}
        self.scopes = [{}]

        def visit(node, scope, parent=None, grandparent=None):
            if isinstance(node, C.If):
                try:
                    selected = node.iftrue if _constant_condition(node.cond) else node.iffalse
                except Unsupported:
                    pass
                else:
                    if selected is not None:
                        visit(selected, scope, node, parent)
                    return
            if isinstance(node, (C.Compound, C.For)):
                scope = scope.copy()
            if isinstance(node, C.Decl):
                if any(isinstance(t, C.Enum) and t.values is not None for t in walk(node.type)):
                    raise Unsupported(
                        "local enumeration definitions are unsupported in numeric lowering"
                    )
                visit(node.type, scope.copy(), node, parent)
                if node.name is not None:
                    scope[node.name] = node
                    self.uses[node] = []
                if node.init is not None:
                    visit(node.init, scope, node, parent)
                return
            if isinstance(node, C.ID) and node.name in scope:
                decl = scope[node.name]
                self.bindings[node] = decl
                self.uses[decl].append((node, parent, grandparent))
            if isinstance(node, C.ArrayRef):
                self.array_refs.append(node)
            for child in reference_children(node, unit):
                visit(child, scope, node, parent)

        visit(unit.function.ast.body, {})

    def inert(self, decl, *, observed=()):
        if decl.storage or self.uses.get(decl) or decl.name in observed:
            return False

        # Even an unused variably modified declarator can execute code. Follow
        # typedefs as well as explicit declarators when checking the extent.
        def fixed(typ):
            base, _ = resolve_type(typ, self.typedefs)
            if isinstance(base, C.ArrayDecl):
                return (base.dim is None or source_int_constant(base.dim) > 0) and fixed(base.type)
            if isinstance(base, C.PtrDecl):
                return fixed(base.type)
            return True

        try:
            if not fixed(decl.type):
                return False
        except Unsupported:
            return False
        if decl.init is None:
            return True

        # A zero initializer of plain numeric storage has no reads, rounding,
        # trapping conversions or observable stores. Named tag definitions
        # with no visible layout here remain outside this check.
        def plain_numeric(typ):
            base, quals = resolve_type(typ, self.typedefs)
            if quals - {"const"}:
                return False
            if isinstance(base, C.ArrayDecl):
                return not base.dim_quals and plain_numeric(base.type)
            if isinstance(base, C.TypeDecl) and isinstance(base.type, (C.Struct, C.Union)):
                return bool(base.type.decls) and all(
                    field.bitsize is None and plain_numeric(field.type) for field in base.type.decls
                )
            return value_type(typ, self.typedefs) in (_TYPES.keys() | {"float", "double", "long double"})

        def zero(node):
            if isinstance(node, C.InitList):
                return all(zero(child) for child in node.exprs)
            return isinstance(node, C.Constant) and node.type == "int" and node.value == "0"

        return plain_numeric(decl.type) and zero(decl.init)

    def branch(self, stmt):
        def integer(node):
            if isinstance(node, C.ID) and node in self.bindings:
                decl = self.bindings[node]
                if (
                    value_type(decl.type, self.typedefs) == "int"
                    and not decl.storage
                    and not any(
                        (isinstance(parent, C.Assignment) and parent.lvalue is ref)
                        or (
                            isinstance(parent, C.UnaryOp)
                            and parent.op in {"&", "++", "--", "p++", "p--"}
                        )
                        for ref, parent, _ in self.uses[decl]
                    )
                ):
                    return source_int_constant(decl.init)
            return source_int_constant(node)

        try:
            return stmt.iftrue if _constant_condition(stmt.cond, integer) else stmt.iffalse
        except Unsupported as exc:
            raise Unsupported("numeric lowering needs a provably constant integer condition") from exc

    def array(self, decl, permitted):
        base, quals = resolve_type(decl.type, self.typedefs)
        if not isinstance(base, C.ArrayDecl):
            return None
        typ = value_type(base.type, self.typedefs)
        if decl.storage or quals - {"const"} or base.dim_quals or typ not in permitted:
            raise Unsupported("local array needs an automatic array of plain scalar elements")
        try:
            size = source_int_constant(base.dim)
        except Unsupported as exc:
            raise Unsupported("local array needs a fixed constant extent") from exc
        if not 1 <= size <= 8:
            raise Unsupported("local scalar array extent must be between 1 and 8")
        for node, parent, grandparent in self.uses[decl]:
            if (
                not isinstance(parent, C.ArrayRef)
                or parent.name is not node
                or isinstance(grandparent, C.UnaryOp)
                and grandparent.op == "&"
            ):
                raise Unsupported("local array address or pointer decay is unsupported")
            self.index(parent.subscript, size)
        initializers = ()
        if decl.init is not None:
            if (
                not isinstance(decl.init, C.InitList)
                or len(decl.init.exprs) > size
                or any(isinstance(v, (C.InitList, C.NamedInitializer)) for v in decl.init.exprs)
            ):
                raise Unsupported("local scalar array needs positional scalar initializers")
            initializers = (
                *decl.init.exprs,
                *(C.Constant("int", "0") for _ in range(size - len(decl.init.exprs))),
            )
        _, element_quals = resolve_type(base.type, self.typedefs)
        self.arrays[decl] = (typ, size, "const" not in (quals | element_quals))
        return typ, initializers

    @staticmethod
    def index(expr, size):
        try:
            index = source_int_constant(expr)
        except Unsupported as exc:
            raise Unsupported("local array index must be an integer constant expression") from exc
        if not 0 <= index < size:
            raise Unsupported("local array index out of bounds")
        return index

    def element(self, node):
        if not isinstance(node, C.ArrayRef) or node.name not in self.bindings:
            return None
        decl = self.bindings[node.name]
        if decl not in self.arrays:
            raise Unsupported("unsupported local array access")
        _, size, _ = self.arrays[decl]
        return decl, self.index(node.subscript, size)

    def declare(self, name, typ, types, env, writable, *, mutable=False):
        scope = self.scopes[-1]
        if name in scope:
            raise Unsupported("redeclared local in the same scope")
        scope[name] = (types.get(name), env.get(name), name in writable)
        types[name] = typ
        env.pop(name, None)
        writable.discard(name)
        if mutable:
            writable.add(name)

    @contextmanager
    def block(self, types, env, writable):
        scope = {}
        self.scopes.append(scope)
        try:
            yield
        finally:
            self.scopes.pop()
            for name, (typ, value, mutable) in scope.items():
                types.pop(name)
                env.pop(name, None)
                writable.discard(name)
                if typ is not None:
                    types[name] = typ
                if value is not None:
                    env[name] = value
                if mutable:
                    writable.add(name)


def _gappa_fragment(
    task, unit, *, pre_override=None, aliases=None, namespace="", query_error=False, locals_=None
):
    f = unit.function
    if locals_ is None:
        locals_ = _NumericLocals(unit)
    constants = scalar_constants(unit)
    static_reads = readonly_scalar_reads(unit)
    tables = {}
    for n, d in readonly_objects(unit).items():
        actual, _ = resolve_type(d.type, f.typedefs)
        if (
            isinstance(actual, C.ArrayDecl)
            and isinstance(actual.dim, C.Constant)
            and re.fullmatch(r"[1-9]\d*", actual.dim.value)
            and isinstance(d.init, C.InitList)
            and len(d.init.exprs) <= int(actual.dim.value)
        ):
            tables[n] = (value_type(actual.type, f.typedefs), d.init.exprs)

    def scalar_type(typ):
        return value_type(typ, f.typedefs)

    types = {n: scalar_type(t) for n, t in f.parameters.items()}
    opaque = {
        n
        for n, t in types.items()
        if t.endswith("*") and parameter_type(f.parameters[n], f.typedefs) in OPAQUE_POINTERS
    }
    check_unused_opaque(unit, opaque)
    types = {n: t for n, t in types.items() if n not in opaque}
    ret = scalar_type(f.ast.decl.type.type)
    fp_types = {"float", "double"}
    fp = bool(
        fp_types
        & (
            {ret, *types.values()}
            | {scalar_type(n.type) for n in walk(f.ast.body) if isinstance(n, C.Decl)}
        )
    )
    typed = (
        "float" in {ret, *types.values()}
        or any("float" in (typ, init.type) for typ, init in static_reads.values())
        or any(
            scalar_type(d.type) == "float"
            or any(isinstance(n, C.Constant) and n.type == "float" for n in walk(d))
            for d in constants.values()
        )
        or any(
            isinstance(n, C.Decl)
            and scalar_type(n.type) == "float"
            or isinstance(n, C.Cast)
            and scalar_type(n.to_type.type) == "float"
            or isinstance(n, C.Constant)
            and n.type == "float"
            for n in walk(f.ast.body)
        )
    )
    typed |= any(
        isinstance(base := resolve_type(d.type, f.typedefs)[0], C.ArrayDecl)
        and locals_.uses[d]
        and scalar_type(base.type) in ({"float"} | (set(_TYPES) - {"int", "int32_t"}))
        for d in locals_.uses
    )
    integers = {"int", "int32_t"}
    wider = set(_TYPES) - integers
    typed |= bool(
        wider
        & (
            {ret, *types.values()}
            | {scalar_type(n.type) for n in walk(f.ast.body) if isinstance(n, C.Decl)}
        )
    )
    typed |= bool(tables)
    if typed:
        integers |= wider
    helpers = contracted_helpers(unit)
    calls = [n for n in walk(f.ast.body) if isinstance(n, C.FuncCall)]
    for call in calls:
        check_helper_call(call, helpers)
    if calls:
        typed = True
    permitted = integers | (fp_types if fp or typed else set())
    if any(t not in permitted for t in types.values()):
        raise Unsupported("Gappa needs int32 or supported IEEE floating inputs")
    if ret not in permitted | {"void"}:
        raise Unsupported("Gappa result must match the arithmetic fragment")
    inputs = {n: f"{namespace}x{i}" for i, n in enumerate(types)}
    env = inputs.copy()
    for n, (root, constant) in (aliases or {}).items():
        env[n] = constant if constant is not None else inputs[root]
    entry = env.copy()
    largest_double = (2**53 - 1) * 2**971
    bounds = f"[-{largest_double},{largest_double}]"
    largest_float = (2**24 - 1) * 2**104
    single_bounds = f"[-{largest_float},{largest_float}]"
    int_bounds = "[-2147483648,2147483647]"
    ranges = {
        "double": bounds,
        "float": single_bounds,
        **{n: f"[{_TYPES[n][0]},{_TYPES[n][1]}]" for n in integers},
    }
    hypotheses = [f"{v} in {ranges[types[n]]}" for n, v in env.items()]
    if typed:
        for n, v in env.items():
            if types[n] in fp_types:
                precision, quantum = (24, -149) if types[n] == "float" else (53, -1074)
                hypotheses.extend((f"@FLT({v},{precision})", f"@FIX({v},{quantum})"))
    definitions, goals = [], []

    def spec(n, state, old_state=entry):
        op, a = n.op, n.args
        if not a:
            if op in (r"\true", r"\false"):
                return "(0 in [0,0])" if op == r"\true" else "(1 in [0,0])"
            if op in state:
                return state[op]
            rat = _gappa_rational(op, binary64=False)
            if rat is not None:
                return rat
        if op == r"\old" or op == r"\at" and len(a) == 2 and a[1].op == "Pre":
            return spec(a[0], old_state, old_state)
        if op == "(real)" and len(a) == 1:
            return spec(a[0], state, old_state)
        if op == r"\round_double" and (fp or typed) and len(a) == 2 and a[0] == Expr(r"\NearestEven"):
            return round_value(spec(a[1], state, old_state), "double")
        if op == r"\sqrt" and len(a) == 1:
            return f"sqrt({spec(a[0], state, old_state)})"
        if len(a) == 1 and op in ("+", "-"):
            inner = spec(a[0], state, old_state)
            if _is_const_spec(a[0]):
                return f"{op}{inner}" if op == "-" else inner
            return f"({op}{inner})"
        if len(a) == 1 and op == r"\abs":
            return f"|{spec(a[0], state, old_state)}|"
        if len(a) == 1 and op == "!":
            return f"not ({spec(a[0], state, old_state)})"
        if (fp or typed) and op == r"\is_finite" and len(a) == 1:
            value, values = a[0], state
            if (
                value.op == r"\old"
                and len(value.args) == 1
                or value.op == r"\at"
                and len(value.args) == 2
                and value.args[1] == Expr("Pre")
            ):
                value, values = value.args[0], old_state
            if not value.args and value.op in values:
                return f"({spec(value, values, old_state)} in {bounds})"
            if value.op == r"\round_double":
                return f"({spec(value, values, old_state)} in {bounds})"
        if len(a) == 2 and op in ("+", "-", "*", "/", "==", "<=", ">=", "<", ">", "&&", "||"):
            x, y = (spec(c, state, old_state) for c in a)
            if op == "/":
                if all(_is_const_spec(c) for c in a) and any(re.search(r"[.eEpP]", c.text) for c in a):
                    if literal_fraction(a[1].text.strip("()")) == 0:
                        raise Unsupported("Gappa logic division by zero")
                elif any(c.op == "(real)" for c in a):
                    goals.append(f"not ({y} in [0,0])")
                else:
                    raise Unsupported("Gappa logic division requires real operands")
            if aliases and op in ("+", "*"):
                x, y = sorted((x, y))
            if typed and op in ("==", "<=", ">=", "<", ">"):
                folded = [dyadic_spec(c) for c in a]
                x, y = [v if v is not None else s for v, s in zip(folded, (x, y))]
            if aliases and x == y and op in ("==", "<=", ">="):
                return "(0 in [0,0])"
            x_const = dyadic_spec(a[0]) is not None if typed else _is_const_spec(a[0])
            y_const = dyadic_spec(a[1]) is not None if typed else _is_const_spec(a[1])
            if op in ("<", ">"):
                return f"not (({x} - {y}) {'>=' if op == '<' else '<='} 0)"
            if op in ("==", "<=", ">="):
                if y_const and not x_const:
                    if op == "==":
                        return f"({x} in [{y},{y}])"
                    return f"({x} {op} {y})"
                if x_const and not y_const:
                    flip = {"==": "==", "<=": ">=", ">=": "<="}[op]
                    if flip == "==":
                        return f"({y} in [{x},{x}])"
                    return f"({y} {flip} {x})"
                tail = {"==": "in [0,0]", "<=": "<= 0", ">=": ">= 0"}[op]
                return f"(({x} - {y}) {tail})"
            operation = {"&&": "/\\", "||": "\\/"}.get(op, op)
            return f"({x} {operation} {y})"
        raise Unsupported(f"unsupported Gappa predicate {n.text}")

    def _is_const_spec(n):
        if not n.args:
            return _gappa_rational(n.op, binary64=False) is not None
        if len(n.args) == 1 and n.op in ("+", "-"):
            return _is_const_spec(n.args[0])
        return False

    def numeric_spec(n):
        if not n.args and _is_const_spec(n):
            return literal_fraction(n.op)
        if len(n.args) == 1 and n.op in ("+", "-", "(real)"):
            value = numeric_spec(n.args[0])
            return -value if value is not None and n.op == "-" else value
        if len(n.args) == 2 and n.op in ("+", "-", "*"):
            a, b = map(numeric_spec, n.args)
            if a is not None and b is not None:
                return {"+": operator.add, "-": operator.sub, "*": operator.mul}[n.op](a, b)
        return None

    def dyadic_spec(n):
        number = numeric_spec(n)
        if number is None:
            return _gappa_rational(n.op) if not n.args else None
        power = number.denominator.bit_length() - 1
        return (
            (str(number.numerator) if not power else f"{number.numerator}b-{power}")
            if (number.denominator == 1 << power)
            else None
        )

    def normalize_hypothesis(n):
        if n.op in ("&&", "||"):
            return Expr(n.op, tuple(normalize_hypothesis(c) for c in n.args))
        if n.op != "==":
            return n
        left, right = n.args
        x, x_negative = _signed_term(left)
        y, y_negative = _signed_term(right)
        if x is left and y is right:
            return n
        x, y = sorted((x, y), key=lambda term: (_is_const_spec(term), term.text))
        if x_negative == y_negative:
            return Expr("==", (x, y))

        equality = Expr("==", (x, Expr("-", (y,))))
        if _is_const_spec(y):
            return equality
        # Gappa uses bounds on specific expressions. Supply both equivalent
        # differences so either orientation is available to discharge a goal.
        reverse = Expr("==", (y, Expr("-", (x,))))
        return Expr("&&", (equality, reverse))

    def floating(n):
        if (element := locals_.element(n)) is not None:
            return locals_.arrays[element[0]][0] == "double"
        if n in static_reads:
            return static_reads[n][0] == "double"
        if isinstance(n, C.ID):
            return types.get(n.name) == "double"
        if isinstance(n, C.Constant):
            return n.type == "double"
        if isinstance(n, C.Cast):
            return scalar_type(n.to_type.type) == "double"
        return any(floating(child) for child in reference_children(n, unit))

    def expression_type(n):
        if (element := locals_.element(n)) is not None:
            return locals_.arrays[element[0]][0]
        if n in static_reads:
            return static_reads[n][0]
        if isinstance(n, C.ID):
            return types.get(n.name)
        if isinstance(n, C.Constant):
            return n.type
        if isinstance(n, C.Cast):
            return scalar_type(n.to_type.type)
        if isinstance(n, C.UnaryOp):
            typ = expression_type(n.expr)
            return promoted(typ) if typ in integers else typ
        if isinstance(n, C.FuncCall):
            return check_helper_call(n, helpers).return_type
        if (
            isinstance(n, C.ArrayRef)
            and isinstance(n.name, C.ID)
            and n.name.name in tables
            and n.name.name not in types
        ):
            return tables[n.name.name][0]
        if isinstance(n, C.BinaryOp):
            operands = {expression_type(n.left), expression_type(n.right)}
            if not operands <= permitted:
                return None
            if "double" in operands or "float" in operands:
                return "double" if "double" in operands else "float"
            return arithmetic_type(*map(expression_type, (n.left, n.right)))
        return None

    def promoted(typ):
        lo, hi = _TYPES[typ]
        return "int" if -(2**31) <= lo and hi < 2**31 else typ

    def arithmetic_type(a, b):
        lo, hi = (promoted(a), promoted(b))
        a, b = sorted((lo, hi), key=lambda typ: (_TYPES[typ][1], -_TYPES[typ][0]))
        # Standard unsigned conversions never narrow a nonnegative value.
        # If a signed value is negative, the emitted range goal closes only
        # when the exact expression is valid without an implicit wrap.
        return b

    def exact32(n):
        return expression_type(n) == "float" or (
            isinstance(n, C.Cast)
            and expression_type(n) == "double"
            and expression_type(n.expr) == "float"
        )

    def round_value(expr, typ):
        goals.append(f"({expr} in {ranges[typ]})")
        return f"{'rnd32' if typ == 'float' else 'rnd'}({expr})"

    def convert(expr, source_type, to_type):
        if source_type not in permitted or to_type not in permitted:
            raise Unsupported("unsupported Gappa scalar conversion")
        if to_type == "float" and source_type != "float":
            return round_value(expr, to_type)
        if (
            to_type == "double"
            and source_type in integers
            and max(map(abs, _TYPES[source_type])) > 2**53
        ):
            return round_value(expr, to_type)
        if to_type not in fp_types and source_type in fp_types:
            raise Unsupported("Gappa cannot narrow a floating result to int32")
        if to_type in integers and source_type in integers:
            lo, hi = _TYPES[source_type]
            d_lo, d_hi = _TYPES[to_type]
            if lo < d_lo or hi > d_hi:
                goals.append(f"({expr} in {ranges[to_type]})")
        return expr

    def rounded_helper(n):
        helper = check_helper_call(n, helpers)
        args = n.args.exprs if n.args else ()
        # Bind argument values once. Prove each call's precondition using the
        # caller state before modeling the effect-free deterministic result.
        state = {name: env[name] for name in constants if name in env}
        for arg, (param, typ) in zip(args, helper.parameters):
            state[param] = convert(value(arg), expression_type(arg), typ)
        exact = rounded_helper_expression(helper)
        goals.extend(spec(parse(p), state, state) for p in helper.requires)
        return round_value(spec(exact, state, state), helper.return_type)

    def value(n, *, intermediate=False):
        if (element := locals_.element(n)) is not None:
            if element not in env:
                raise Unsupported("uninitialized local array element")
            return env[element]
        if n in static_reads:
            typ, init = static_reads[n]
            if typ not in fp_types or init.type != typ:
                raise Unsupported("read-only scalar member needs an exact declared floating type")
            return value(init)
        if isinstance(n, C.ID) and n.name in env:
            return env[n.name]
        if isinstance(n, C.UnaryOp) and n.op in ("+", "-"):
            inner = value(n.expr, intermediate=intermediate)
            if n.op == "+":
                return inner
            name = f"{namespace}t{len(definitions)}"
            definitions.append(f"{name} = -{inner};")
            if not (expression_type(n) in fp_types if typed else floating(n)):
                goals.append(
                    f"{name} in {ranges.get(expression_type(n), int_bounds) if typed else int_bounds}"
                )
            return name
        if typed and isinstance(n, C.Cast):
            return convert(value(n.expr), expression_type(n.expr), scalar_type(n.to_type.type))
        if typed and isinstance(n, C.FuncCall):
            return rounded_helper(n)
        if (
            typed
            and isinstance(n, C.ArrayRef)
            and isinstance(n.name, C.ID)
            and n.name.name in tables
            and n.name.name not in types
        ):
            index = value(n.subscript)
            table_type, entries = tables[n.name.name]
            if not re.fullmatch(r"0|[1-9]\d*", index) or int(index) >= len(entries):
                raise Unsupported("Gappa table read must select one explicitly initialized element")
            init = entries[int(index)]
            if isinstance(init, C.NamedInitializer) or any(
                isinstance(e, C.NamedInitializer) for e in entries
            ):
                raise Unsupported("Gappa table read does not infer designated initializer indices")
            return convert(value(init), expression_type(init), table_type)
        if isinstance(n, C.Cast) and scalar_type(n.to_type.type) == "double":
            return value(n.expr)
        if isinstance(n, C.Constant) and n.type == "int" and re.fullmatch(r"0|[1-9]\d*", n.value):
            if int(n.value) <= 2147483647:
                return n.value
        if typed and isinstance(n, C.Constant) and n.type in integers:
            raw = re.sub(r"[uUlL]+$", "", n.value)
            if re.fullmatch(r"0|[1-9]\d*|0[xX][0-9a-fA-F]+", raw):
                number = int(raw, 0)
                if _TYPES[n.type][0] <= number <= _TYPES[n.type][1]:
                    return str(number)
        if (fp or typed) and isinstance(n, C.Constant) and n.type == "double":
            rat = _gappa_rational(n.value, binary64=True)
            if rat is not None:
                return rat
        if typed and isinstance(n, C.Constant) and n.type == "float":
            rat = _gappa_rational(n.value.rstrip("fF"))
            if rat is not None:
                return round_value(rat, "float")
        if isinstance(n, C.BinaryOp) and n.op in ("+", "-", "*", "/"):
            kind = expression_type(n) if typed else "double" if floating(n) else "int"
            if kind not in permitted:
                raise Unsupported("unsupported Gappa operands")
            if n.op == "/" and kind not in fp_types:
                raise Unsupported("Gappa cannot encode truncating integer division")
            left, right = value(n.left, intermediate=True), value(n.right, intermediate=True)
            if typed and kind in fp_types:
                left = convert(left, expression_type(n.left), kind)
                right = convert(right, expression_type(n.right), kind)
                if n.op == "*" and "1" in (left, right):
                    return right if left == "1" else left
            if typed and kind in integers:
                left = convert(left, expression_type(n.left), kind)
                right = convert(right, expression_type(n.right), kind)
            name = f"{namespace}t{len(definitions)}"
            definitions.append(f"{name} = {left} {n.op} {right};")
            if n.op == "/":
                goals.append(f"not ({right} in [0,0])")
            goals.append(f"{name} in {ranges[kind]}")
            if kind in fp_types:
                # The product of two finite binary32 values, including
                # subnormals, fits exactly in binary64.
                if typed and kind == "double" and n.op == "*" and exact32(n.left) and exact32(n.right):
                    return name
                rounded = "r" + name
                rnd = "rnd32" if kind == "float" else "rnd"
                definitions.append(f"{rounded} = {rnd}({name});")
                if intermediate and task.fp_contract:
                    # C permits contraction within an expression. Include both
                    # the exact and rounded intermediate in the proved interval.
                    mix = "m" + name
                    hypotheses.append(f"{mix} in [0,1]")
                    definitions.append(f"v{name} = {name} + {mix} * ({rounded} - {name});")
                    return "v" + name
                return rounded
            return name
        raise Unsupported("unsupported Gappa C operation or uninitialized value")

    contract = parse_contract(f.contract)
    double_inputs = [n for n in entry if types[n] in fp_types]
    pending = [m for m in unit.comments if annotation(m) and unit.opening < m.start() < unit.closing]
    assertions = {m.start(): parse_contract(annotation_body(m)) for m in pending}
    referenced = _ids(f.ast.body, unit)
    predicates = {
        c: parse(c.text)
        for clauses in (contract, *assertions.values())
        for c in clauses
        if c.kind in ("requires", "ensures", "assert")
    }
    observed = set()

    def collect_names(node):
        if node.op in (r"\forall", r"\exists"):
            raise Unsupported("Gappa cannot encode quantified predicates")
        if not node.args:
            referenced.add(node.op)
            observed.add(node.op)
        for child in node.args[:1] if node.op == r"\at" else node.args:
            collect_names(child)

    for predicate in predicates.values():
        collect_names(predicate)
    pre = (
        [predicates[c] for c in contract if c.kind == "requires"]
        if pre_override is None
        else pre_override
    )
    for n, d in constants.items():
        if n not in referenced:
            continue
        if n in types:
            raise Unsupported("shadowed Gappa global constant")
        typ = scalar_type(d.type)
        literal = d.init
        sign = ""
        if isinstance(literal, C.UnaryOp) and literal.op in ("+", "-"):
            sign = "-" if literal.op == "-" else ""
            literal = literal.expr
        if typ not in permitted or (
            literal is not None
            and (not isinstance(literal, C.Constant) or literal.type not in {"double", "float", "int"})
        ):
            raise Unsupported("Gappa needs literal scalar constant initializers")
        if (
            typ not in fp_types
            and literal is not None
            and (
                literal.type != "int"
                or not re.fullmatch(r"0|[1-9]\d*", literal.value)
                or not -(2**31) <= int(sign + literal.value) < 2**31
            )
        ):
            raise Unsupported("Gappa constant outside int32")
        if (
            literal is not None
            and literal.type == "int"
            and not re.fullmatch(r"0|[1-9]\d*", literal.value)
        ):
            raise Unsupported("unsupported Gappa integer literal")
        raw = (
            literal.value.rstrip("fF")
            if literal is not None and literal.type == "float"
            else (literal.value if literal is not None else "0")
        )
        binary64_literal = literal is not None and literal.type == "double"
        rat = _gappa_rational(
            raw,
            binary64=binary64_literal
            or (typ == "double" and (literal is None or literal.type != "float")),
        )
        if rat is None:
            raise Unsupported("unsupported Gappa constant")
        # First round a float literal in its own format, including when its
        # value is widened into a double constant.
        storage = "float" if literal is not None and literal.type == "float" else typ
        if storage == "float":
            exact = literal_fraction(raw)
            if binary64_literal:
                exact = Fraction.from_float(float(exact))
            if exact > largest_float:
                raise Unsupported("non-finite Gappa float constant")
        env[n] = entry[n] = f"rnd32({sign + rat})" if storage == "float" else sign + rat
        types[n] = typ
    finite = _bounded_floats(pre, constants.keys() & referenced, signed_equalities=True, types=types)
    available = {entry[n] for n in finite if n in entry}
    available.update(constant for _, constant in (aliases or {}).values() if constant is not None)
    if set(entry[n] for n in double_inputs) - available:
        raise Unsupported("Gappa needs finite input bounds for every double parameter")

    def entry_fact(p):
        # The integer lattice is justified only by an explicit positive
        # conjunct about a finite argument. Never infer it from samples.
        if not aliases and p.op == "&&":
            return "(" + " /\\ ".join(entry_fact(c) for c in p.args) + ")"
        if not aliases and p.op == "==":
            for x, rhs in (p.args, p.args[::-1]):
                if (
                    not x.args
                    and x.op in double_inputs
                    and x.op in finite
                    and rhs == Expr(r"\floor", (x,))
                ):
                    return f"@FIX({entry[x.op]},0)"
        return spec(normalize_hypothesis(p), entry)

    hypotheses.extend(entry_fact(p) for p in pre)
    if aliases:
        hypotheses = sorted(set(hypotheses) - {"(0 in [0,0])"})
    if fp or typed:
        definitions.insert(0, "@rnd = float<ieee_64, ne>;")
    if typed:
        definitions.insert(0, "@rnd32 = float<ieee_32, ne>;")
    writable = {n for n, t in f.parameters.items() if "const" not in resolve_type(t, f.typedefs)[1]}

    def assigned(n, typ):
        if typed:
            return convert(value(n), expression_type(n), typ)
        if typ != "double" and floating(n):
            raise Unsupported("Gappa cannot narrow a floating result to int32")
        return value(n)

    def statement(n, *, terminal=False):
        if (
            isinstance(n, C.Decl)
            and "volatile" in resolve_type(n.type, f.typedefs)[1]
            and n.name not in referenced
            and n.init is not None
            and not n.storage
        ):
            underlying = scalar_type(n.type).removeprefix("volatile ")
            if underlying not in permitted:
                raise Unsupported("Gappa volatile evaluation must use a scalar")
            # Evaluate the initializer and retain its safety goals. The only
            # ignored effect is the store to an unread automatic object.
            locals_.declare(n.name, underlying, types, env, writable)
            assigned(n.init, underlying)
        elif isinstance(n, C.Decl) and not n.storage:
            typ = scalar_type(n.type)
            if typ in permitted:
                mutable = "const" not in resolve_type(n.type, f.typedefs)[1]
                locals_.declare(n.name, typ, types, env, writable, mutable=mutable)
                if n.init is not None:
                    env[n.name] = assigned(n.init, typ)
            elif locals_.inert(n, observed=observed):
                if n.name is not None:
                    locals_.declare(n.name, typ, types, env, writable)
            elif (array := locals_.array(n, permitted)) is not None:
                locals_.declare(n.name, typ, types, env, writable)
                element_type, initializers = array
                initialized = [assigned(init, element_type) for init in initializers]
                env.update(((n, i), value) for i, value in enumerate(initialized))
            else:
                raise Unsupported("Gappa needs straight-line scalar arithmetic (live nonscalar local)")
        elif isinstance(n, C.Assignment) and n.op in ("=", "+=", "-=", "*=", "/="):
            element = locals_.element(n.lvalue)
            if element is not None:
                typ, _, mutable = locals_.arrays[element[0]]
                name = element
            elif isinstance(n.lvalue, C.ID):
                name = n.lvalue.name
                typ, mutable = types.get(name), name in writable
            else:
                raise Unsupported("unsupported Gappa assignment target")
            if not mutable:
                raise Unsupported("Gappa assignment needs a writable scalar")
            expr = n.rvalue if n.op == "=" else C.BinaryOp(n.op[0], n.lvalue, n.rvalue)
            env[name] = assigned(expr, typ)
        elif isinstance(n, C.Return) and terminal:
            state = entry.copy()
            if n.expr is not None:
                state[r"\result"] = assigned(n.expr, ret)
            for c in contract:
                if c.kind != "ensures":
                    continue
                expr = predicates[c]
                if query_error and expr.op == "<=" and expr.args[0].op == r"\abs":
                    goals.append("(" + spec(expr.args[0], state) + " in ?)")
                else:
                    goals.append(spec(expr, state))
            return True
        elif isinstance(n, C.EmptyStatement):
            return
        elif isinstance(n, C.If):
            if (selected := locals_.branch(n)) is not None:
                return statement(selected, terminal=terminal)
        elif isinstance(n, C.Compound):
            items = n.block_items or ()
            with locals_.block(types, env, writable):
                for i, child in enumerate(items):
                    if statement(child, terminal=terminal and i == len(items) - 1):
                        return True
        else:
            raise Unsupported("Gappa needs straight-line scalar arithmetic")

    returned = False
    for i, (offset, n) in enumerate(unit.statements):
        if pending and pending[0].start() == offset:
            # Unit offsets include the first attached annotation. Consume the
            # entire prefix up to the first C token, never an in-expression assert.
            first_token = bisect_left(unit.tokens, offset, key=lambda token: token.start())
            while pending and pending[0].end() <= unit.tokens[first_token].start():
                for c in assertions[pending.pop(0).start()]:
                    if c.kind != "assert":
                        raise Unsupported("unsupported Gappa annotation")
                    goals.append(spec(predicates[c], env))
        returned = statement(n, terminal=i == len(unit.statements) - 1)
    if pending or not goals or not returned:
        raise Unsupported("incomplete Gappa obligation")
    conj = " /\\ "
    conclusion = conj.join(goals)
    formula = (conj.join(hypotheses) + " -> " if hypotheses else "") + conclusion
    return "\n".join([*definitions, "{ " + formula + " }", ""]), [inputs[n] for n in double_inputs]


def gappa_error_query(task):
    """Construct a noncertifying error-radius query using the same C model."""
    unit = next(u for u in parse_units(task.code) if u.function.name == task.name)
    script, _ = _gappa_fragment(task, unit, query_error=True)
    if script.count(" in ?") != 1:
        raise Unsupported("tight error query needs one absolute-error conclusion")
    return script


@lru_cache(maxsize=256)
def lower_gappa(goal):
    if _jump_posts(goal):
        raise Unsupported("Gappa cannot verify a labeled exit")
    task = _lower_c(goal)
    if _uses_pointer(goal):
        raise Unsupported("pointer-referencing fragment requires WP")
    if task.target != "ensures" and (
        task.target != "assert"
        or any(isinstance(n, C.Return) for n in walk(goal._unit.function.ast.body))
    ):
        raise Unsupported("Gappa needs a straight-line fragment with one exit")
    formula, inputs = _gappa_translation(task)
    return task, formula, tuple(inputs)
