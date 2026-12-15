"""Exact BMC harness for the supported scalar and pointer fragments."""

from __future__ import annotations

import re
from dataclasses import replace
from fractions import Fraction
from functools import lru_cache

from pycparser import c_ast as C

from veriplanner.decomp._cfg import CFG
from veriplanner.decomp.acsl_slicer import parse_contract
from veriplanner.decomp.musl_prep import walk
from veriplanner.kernel.goals import _top_decls, _uses_pointer
from veriplanner.support._c_source import (
    _ALL_BMC_TYPES,
    _FLOAT_TYPES,
    _TYPES,
    OPAQUE_POINTERS,
    Unsupported,
    annotation,
    annotation_body,
    check_helper_call,
    check_unused_opaque,
    contracted_helpers,
    declare,
    lex,
    literal_fraction,
    normalize_math_types,
    parameter_type,
    parse_units,
    scalar_constants,
    standard_math_calls,
    value_type,
)
from veriplanner.support._predicate import Expr, map_children, parse, pre_expr, rename_free

from .c import _lower_c

_FLOAT_LIT = re.compile(
    r"(?:0[xX](?:[0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?|\.[0-9a-fA-F]+)[pP][+-]?\d+|"
    r"(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)"
)


def bmc_expression(
    node, types, *, exact_logic=False, round_checks=None, known_finite=frozenset(), math_prefix=""
):
    """Compile mathematical integers (checked 64-bit) or IEEE-754 float predicates."""

    def operand(term):
        cast = term.op == "(real)"
        term = term.args[0] if cast else term
        base = term.args[0] if term.op in ("-", "+") and len(term.args) == 1 else term
        if base.args and base.op != r"\round_double":
            raise Unsupported("rounded operands need explicit intermediate rounding")
        value, span = lower(term)
        if span is None:
            round_checks.add(f"{math_prefix}isfinite({value})")
            return value, True
        if max(map(abs, span)) > 2**53:
            raise Unsupported("an operand of binary64 rounding is not exactly representable")
        return f"((double){value})", cast

    def lower(n):
        op, args = n.op, n.args
        if op == r"\round_double":
            if len(args) == 2 and args[0] == Expr(r"\NearestEven"):
                exact = args[1]
                basis = exact.args[0] if exact.op == r"\abs" and len(exact.args) == 1 else exact
                if not basis.args and basis.op in known_finite and types.get(basis.op) in _FLOAT_TYPES:
                    # Magnitude of a finite IEEE value is exactly representable.
                    return lower(exact)
            if round_checks is None or len(args) != 2 or args[0] != Expr(r"\NearestEven"):
                raise Unsupported(
                    "explicit rounding needs a checked nearest-even assertion without contraction"
                )
            term = args[1]
            if term.op in ("+", "-", "*", "/") and len(term.args) == 2:
                (left, left_real), (right, right_real) = map(operand, term.args)
                if term.op == "/":
                    if not (left_real or right_real):
                        raise Unsupported("rounding does not turn integer division into real division")
                    round_checks.add(f"({right} != 0.0)")
                value = f"((double)({left} {term.op} {right}))"
            else:
                value, _ = operand(term)
            round_checks.add(f"{math_prefix}isfinite({value})")
            return value, None
        if op in (r"\forall", r"\exists"):
            raise Unsupported("quantified ACSL needs a deductive verifier")
        if exact_logic and op in (r"\bits32", r"\bits64"):
            # Read the original object representation, without the usual float
            # promotion in lower().  In particular, +0 and -0 are distinct.
            width = int(op[-2:])
            fp, word = ("float", "unsigned int") if width == 32 else ("double", "unsigned long long")
            if len(args) != 1 or args[0].args or types.get(args[0].op) != fp:
                raise Unsupported(f"{op} needs a {fp} variable of matching width")
            view = f"((union {{ {fp} fp; {word} word; }}){{ .fp = {args[0].op} }}).word"
            return (f"((long long){view})" if width == 32 else view), (0, (1 << width) - 1)
        if not args:
            if op in (r"\true", r"\false"):
                v = int(op == r"\true")
                return str(v), (v, v)
            if op in types:
                t = types[op]
                if t in _FLOAT_TYPES:
                    return f"((double){op})", None
                if t in _TYPES:
                    lo, hi = _TYPES[t]
                    if lo >= -(2**63) and hi < 2**63:
                        return f"((long long){op})", (lo, hi)
                    return f"((unsigned long long){op})", (lo, hi)
            if re.fullmatch(r"(?:0|[1-9]\d*|0[xX][a-fA-F0-9]+)", op):
                value = int(op, 0)
                if value < 2**63:
                    return f"{value}LL", (value, value)
                if value < 2**64:
                    return f"{value}ULL", (value, value)
            if _FLOAT_LIT.fullmatch(op):
                if exact_logic:
                    number = literal_fraction(op)
                    try:
                        if number != Fraction.from_float(float(number)):
                            raise Unsupported("ACSL real literal is not exact in binary64")
                    except OverflowError as exc:
                        raise Unsupported("ACSL real literal exceeds binary64") from exc
                return f"((double){op})", None
            raise Unsupported(f"BMC fragment cannot represent {op}")
        compiled = [lower(a) for a in args]
        if len(args) == 1:
            x, bounds = compiled[0]
            if op == "!":
                return f"(!{x})", (0, 1)
            if op == r"\abs":
                if bounds is None:
                    return f"{math_prefix}fabs((double){x})", None
                lo, hi = bounds
                if lo > -(2**63) and hi < 2**63:
                    return f"(({x}) < 0 ? -({x}) : ({x}))", (0, max(abs(lo), abs(hi)))
                raise Unsupported("ACSL abs may exceed harness width")
            if op == r"\is_finite":
                return f"{math_prefix}isfinite((double){x})", (0, 1)
            if op == "-":
                if bounds is None:
                    return f"(-{x})", None
                lo, hi = bounds
                if lo > -(2**63) and hi < 2**63:
                    return f"(-{x})", (-hi, -lo)
                raise Unsupported("ACSL integer negation may exceed harness width")
            if op == "+":
                return compiled[0]
        if len(args) != 2:
            raise Unsupported(f"unsupported BMC operation {op}")
        (a, b1), (b, b2) = compiled
        if op in ("&&", "||"):
            return f"({a} {op} {b})", (0, 1)
        if op == "==>":
            return f"(!({a}) || ({b}))", (0, 1)
        if op == "<==>":
            return f"((!({a})) == (!({b})))", (0, 1)
        if b1 is None or b2 is None:
            if exact_logic and (
                op in ("+", "-", "*", "/")
                or any(span and max(map(abs, span)) > 2**53 for span in (b1, b2))
            ):
                raise Unsupported("ACSL real operation is not exact in the BMC harness")
            fa = a if b1 is None else f"((double){a})"
            fb = b if b2 is None else f"((double){b})"
            if op in ("==", "!=", "<", ">", "<=", ">="):
                return f"({fa} {op} {fb})", (0, 1)
            if op in ("+", "-", "*", "/"):
                return f"({fa} {op} {fb})", None
            raise Unsupported(f"unsupported BMC float operation {op}")
        lo, hi = b1
        lo2, hi2 = b2
        if op in ("==", "!=", "<", ">", "<=", ">="):
            if hi >= 2**63 or hi2 >= 2**63:
                if lo < 0 or lo2 < 0:
                    if exact_logic:
                        return f"(((__int128){a}) {op} ((__int128){b}))", (0, 1)
                    raise Unsupported("mixed signed/64-bit unsigned comparison in BMC")
            return f"({a} {op} {b})", (0, 1)
        if op == ">>" and lo >= 0 and hi < 2**64 and lo2 == hi2 and 0 <= lo2 < 64:
            shifted = f"(((unsigned long long){a}) >> {lo2})"
            lo, hi = lo >> lo2, hi >> lo2
            return (f"((long long){shifted})" if hi < 2**63 else shifted), (lo, hi)
        if exact_logic and op in ("&", "|", "^") and min(lo, lo2) >= 0 and max(hi, hi2) < 2**64:
            if op == "&":
                upper = min(hi, hi2)
            else:
                upper = (1 << max(hi, hi2).bit_length()) - 1
            cast = "long long" if upper < 2**63 else "unsigned long long"
            return f"(({cast})(((unsigned long long){a}) {op} ((unsigned long long){b})))", (0, upper)
        if op == "+":
            bounds = lo + lo2, hi + hi2
        elif op == "-":
            bounds = lo - hi2, hi - lo2
        elif op == "*":
            products = [x * y for x in (lo, hi) for y in (lo2, hi2)]
            bounds = min(products), max(products)
        elif op in ("/", "%") and lo >= 0 and lo2 > 0:
            bounds = (lo // hi2, hi // lo2) if op == "/" else (0, min(hi, hi2 - 1))
        else:
            raise Unsupported(f"unsupported BMC operation {op}")
        if (
            bounds[1] >= 2**63
            and lo >= 0
            and lo2 >= 0
            and max(hi, hi2) < 2**64
            and 0 <= bounds[0] <= bounds[1] < 2**64
        ):
            # The exact nonnegative mathematical range fits uint64_t, even
            # when the input types would otherwise promote to signed long long.
            return f"(((unsigned long long){a}) {op} ((unsigned long long){b}))", bounds
        if bounds[0] < -(2**63) or bounds[1] >= 2**63:
            if exact_logic and -(2**127) <= bounds[0] <= bounds[1] < 2**127:
                return f"(((__int128){a}) {op} ((__int128){b}))", bounds
            raise Unsupported("ACSL integer operation may exceed harness width")
        value = f"({a} {op} {b})"
        if max(hi, hi2) >= 2**63:
            if bounds[0] < 0:
                if exact_logic:
                    return f"(((__int128){a}) {op} ((__int128){b}))", bounds
                raise Unsupported("negative mathematical result of unsigned 64-bit arithmetic")
            # C still gives this subexpression an unsigned type, even when
            # its entire value range fits in signed 64 bits (e.g. u64 * 0).
            value = f"((long long){value})"
        return value, bounds

    return lower(node)[0]


def _assertion_boundaries(unit):
    """Statement gaps and the end of each controlled statement needing braces."""
    gaps = []
    for block in walk(unit.function.ast.body):
        if isinstance(block, C.Compound):
            first = unit.token_index(block)
            cursor = first + 1
            while True:
                gaps.append((unit.tokens[cursor - 1].end(), unit.tokens[cursor].start(), None))
                if cursor == unit.pairs[first]:
                    break
                cursor = unit.end_statement(cursor)
        if isinstance(block, (C.If, C.For, C.While, C.DoWhile, C.Switch)):
            i = unit.token_index(block)
            first = i + 1 if isinstance(block, C.DoWhile) else unit.pairs[i + 1] + 1
            end = unit.end_statement(first)
            gaps.append(
                (unit.tokens[first - 1].end(), unit.tokens[first].start(), unit.tokens[end - 1].end())
            )
            if isinstance(block, C.If) and block.iffalse:
                gaps.append(
                    (
                        unit.tokens[end].end(),
                        unit.tokens[end + 1].start(),
                        unit.tokens[unit.end_statement(end + 1) - 1].end(),
                    )
                )
    return gaps


def _visible_locals(unit, offset):
    types = {}
    for block in walk(unit.function.ast.body):
        if isinstance(block, C.Compound):
            start = unit.token_index(block)
            end = unit.pairs[start]
            items = block.block_items or ()
        elif isinstance(block, C.For) and isinstance(block.init, C.DeclList):
            start = unit.token_index(block)
            end = unit.end_statement(start) - 1
            items = block.init.decls
        else:
            continue
        if unit.tokens[start].start() < offset < unit.tokens[end].end():
            for decl in items:
                if isinstance(decl, C.Decl) and unit.tokens[unit.token_index(decl)].start() < offset:
                    types[decl.name] = value_type(decl.type, unit.function.typedefs)
    return types


_NONDET_C = {
    "double": "double",
    "float": "float",
    "ulong": "unsigned long",
    "long": "long",
    "uint": "unsigned int",
    "int": "int",
}


def _generator(typ):
    if typ in _FLOAT_TYPES:
        return typ
    low, high = _TYPES[typ]
    if high > 2**32 - 1:
        return "ulong" if low == 0 else "long"
    return "uint" if low == 0 else "int"


def _nondet_decl(kind):
    return f"extern {_NONDET_C[kind]} __VERIFIER_nondet_{kind}(void);"


def _contract_stub(helper, constants, check, assume, *, symbol=None, math_prefix=""):
    params = dict(helper.parameters)
    types = constants | params
    entry = {n: n for n in types}
    kind = _generator(helper.return_type)
    formals = ", ".join(declare(t, n) for n, t in helper.parameters) or "void"
    lines = [_nondet_decl(kind), f"static {helper.return_type} {symbol or helper.name}({formals}) {{"]
    known_finite = set()
    for p in helper.requires:
        predicate = pre_expr(parse(p), entry)
        if predicate.op == r"\is_finite" and len(predicate.args) == 1 and not predicate.args[0].args:
            known_finite.add(predicate.args[0].op)
        expr = bmc_expression(predicate, types, exact_logic=True, math_prefix=math_prefix)
        lines.append(f'    {check}({expr}, "vp_call_pre_{helper.name}");')
    lines.append(f"    {helper.return_type} vp_call_ret = __VERIFIER_nondet_{kind}();")
    for q in helper.ensures:
        pred = rename_free(pre_expr(parse(q), entry), {r"\result": "vp_call_ret"})
        expr = bmc_expression(
            pred,
            types | {"vp_call_ret": helper.return_type},
            exact_logic=True,
            known_finite=known_finite,
            math_prefix=math_prefix,
        )
        lines.append(f"    {assume}({expr});")
    return "\n".join([*lines, "    return vp_call_ret;", "}"])


def _readable_buffer(function, params, pre, calls):
    """Realize one const-input array under a fixed valid_read contract."""
    pointers = {n: t for n, t in params.items() if t.endswith("*")}
    if not pointers:
        return None, pre
    if len(pointers) != 1 or calls:
        raise Unsupported("BMC buffer requires one read-only pointer and no external calls")
    name, typ = next(iter(pointers.items()))
    elem = typ.removeprefix("const ").removesuffix(" *")
    if not typ.startswith("const ") or elem not in _TYPES:
        raise Unsupported("BMC buffer requires an integer const pointee")
    nodes = tuple(walk(function.ast.body))
    aliases = {name}
    for n in nodes:
        if isinstance(n, C.Decl) and isinstance(n.type, C.PtrDecl):
            if parameter_type(n.type, function.typedefs) != typ:
                raise Unsupported("BMC buffer cannot change the pointee representation")
            aliases.add(n.name)

    def pointer_value(n):
        if isinstance(n, C.ID):
            return n.name in aliases
        if isinstance(n, C.Cast):
            return isinstance(n.to_type.type, C.PtrDecl)
        if isinstance(n, C.BinaryOp):
            return n.op in ("+", "-") and pointer_value(n.left) != pointer_value(n.right)
        if isinstance(n, C.TernaryOp):
            return pointer_value(n.iftrue) or pointer_value(n.iffalse)
        if isinstance(n, C.ExprList):
            return pointer_value(n.exprs[-1])
        return (
            isinstance(n, C.UnaryOp)
            and n.op in ("++", "--", "p++", "p--", "+")
            and pointer_value(n.expr)
        )

    for node in nodes:
        if (
            isinstance(node, C.UnaryOp)
            and node.op == "&"
            or isinstance(node, C.Cast)
            and pointer_value(node.expr)
            and not pointer_value(node)
            or isinstance(node, C.Cast)
            and pointer_value(node)
            and (
                parameter_type(node.to_type.type, function.typedefs) != typ
                or not pointer_value(node.expr)
                and not (isinstance(node.expr, C.Constant) and node.expr.value == "0")
            )
            or isinstance(node, C.Assignment)
            and pointer_value(node.rvalue)
            and not pointer_value(node.lvalue)
            or isinstance(node, C.Decl)
            and pointer_value(node.init)
            and node.name not in aliases
            or isinstance(node, C.BinaryOp)
            and node.op in ("<", ">", "<=", ">=")
            and (pointer_value(node.left) or pointer_value(node.right))
            or isinstance(node, C.InitList)
            and any(pointer_value(n) for n in node.exprs)
            or isinstance(node, C.Union)
            or isinstance(node, C.Struct)
            and any(isinstance(t, C.PtrDecl) for t in walk(node))
        ):
            raise Unsupported("BMC buffer cannot leak a pointer representation")

    def atoms(e):
        if e.op == "&&":
            for a in e.args:
                yield from atoms(a)
        else:
            yield e

    bound, remaining = None, []
    for atom in (a for e in pre for a in atoms(e)):
        if atom.op != r"\valid_read" or len(atom.args) != 1:
            remaining.append(atom)
            continue
        arg = atom.args[0]
        if arg.op != "+" or arg.args[0] != Expr(name) or arg.args[1].op != "..":
            raise Unsupported("BMC buffer needs valid_read(p + (0..literal))")
        low, high = arg.args[1].args
        if low != Expr("0") or high.args or not re.fullmatch(r"0|[1-9]\d{0,2}", high.op):
            raise Unsupported("BMC buffer needs a small fixed zero-based extent")
        bound = max(int(high.op) + 1, bound or 0)
    if bound is None:
        raise Unsupported("BMC buffer is missing a finite readable extent")
    return (name, elem, bound), remaining


_MATH_HEADER = re.compile(r'(?m)^[ \t]*(#)[ \t]*include[ \t]*(?:<math\.h>|"math\.h")[ \t]*\r?$')
_MATH_MACRO = re.compile(
    r"(?:FP_\w+|M_\w+|HUGE_VAL[FL]?|INFINITY|NAN|math_errhandling|"
    r"__?(?:MATH|FINITE|FP|HUGE)\w*|signgam|fpclassify|signbit|"
    r"isfinite|isinf|isnan|isnormal|isgreater|isgreaterequal|isless|islessequal|islessgreater|isunordered)"
)


def _isolate_esbmc_math(code):
    # The ESBMC library loader instruments global initializers in its libm
    # models even when the target never calls libm. Keep a source include
    # whenever the TU still uses a macro or object supplied by that header.
    tokens = lex(code)
    if any(t.lastgroup == "id" and _MATH_MACRO.fullmatch(t[0]) for t in tokens):
        return code
    directives = {t.start() for t in tokens if t[0] == "#"}
    return _MATH_HEADER.sub(lambda m: " " * len(m[0]) if m.start(1) in directives else m[0], code)


def bmc_harness(task, tool, *, exact_logic=False):
    units = parse_units(task.code)
    unit = next(u for u in units if u.function.name == task.name)
    f = unit.function
    constants = scalar_constants(unit)
    if len(units) != 1:
        raise Unsupported("BMC harness needs a standalone function")
    calls = [n for n in walk(f.ast.body) if isinstance(n, C.FuncCall)]
    helpers = contracted_helpers(unit) if calls else {}
    math_calls = standard_math_calls(unit, helpers)
    referenced = {check_helper_call(call, helpers).name for call in calls if call not in math_calls}
    assume, check = (
        ("__CPROVER_assume", "__CPROVER_assert")
        if tool == "cbmc"
        else ("__ESBMC_assume", "__ESBMC_assert")
    )
    math_prefix = "__builtin_" if tool.startswith("esbmc-") else ""
    params = {k: parameter_type(t, f.typedefs) for k, t in f.parameters.items()}
    opaque = {n: t for n, t in params.items() if t in OPAQUE_POINTERS}
    check_unused_opaque(unit, opaque.keys())
    inputs = {n: t for n, t in params.items() if n not in opaque}
    if any(t not in _ALL_BMC_TYPES and not t.endswith("*") for t in params.values()):
        raise Unsupported("BMC entry parameters need nondeterministic scalar inputs")
    clauses = parse_contract(f.contract)
    require = [c.text for c in clauses if c.kind == "requires"]
    buffer = None
    if any(t.endswith("*") for t in inputs.values()):
        buffer, remaining = _readable_buffer(f, inputs, [parse(p) for p in require], calls)
        require = [p.text for p in remaining]
    ret = value_type(f.ast.decl.type.type, f.typedefs)
    if ret != "void":
        cfg = CFG(f)
        if cfg.exit not in cfg.blocks or any(
            cfg.blocks[p].kind != "return" for p in cfg.blocks[cfg.exit].predecessors
        ):
            raise Unsupported("non-void BMC target can fall through")
    types = {n: value_type(d.type, f.typedefs) for n, d in constants.items()} | params
    snapshot = {n: "vp_entry_" + n for n in inputs}
    types.update({v: params[k] for k, v in snapshot.items()})
    types["vp_result"] = ret

    def expression(text, post=False, locals_=None, round_checks=None):
        node = pre_expr(parse(text), snapshot)

        def replace(n):
            if n.op == r"\result":
                return Expr("vp_result")
            if post and n.op in snapshot:
                return Expr(snapshot[n.op])
            return map_children(n, replace)

        return bmc_expression(
            replace(node),
            types | (locals_ or {}),
            exact_logic=exact_logic,
            round_checks=round_checks,
            math_prefix=math_prefix,
        )

    pre = [expression(p) for p in require]

    def assertion(p, label):
        return f'{check}({p}, "{label}");'

    def checked_expression(text, label, *, post=False, locals_=None):
        domain = set() if exact_logic and not task.fp_contract else None
        predicate = expression(text, post, locals_, domain)
        return [
            *(assertion(p, "vp_round_domain") for p in sorted(domain or ())),
            assertion(predicate, label),
        ]

    post_label = "vp_return_goal" if task.name == "vp_block" else "ACSL obligation"
    post = [
        s
        for c in clauses
        if c.kind == "ensures"
        for s in checked_expression(c.text, post_label, post=True)
    ]
    entry = "\n".join(
        [*(f"{params[n]} {v} = {n};" for n, v in snapshot.items()), *(f"{assume}({p});" for p in pre)]
    )
    edits = [(unit.opening + 1, unit.opening + 1, "\n" + entry + "\n")]
    constant_types = {n: value_type(d.type, f.typedefs) for n, d in constants.items()}
    # The generated logic uses the library's fabs. Give a contracted C call
    # its own symbol so its stub neither shadows the header nor calls itself.
    private = {name: f"vp_bmc_helper_{name}" for name in referenced & {"fabs", "fabsf"}}
    for name in sorted(referenced):
        helper = helpers[name]
        edits.append(
            (
                helper.start,
                helper.stop,
                _contract_stub(
                    helper,
                    constant_types,
                    check,
                    assume,
                    symbol=private.get(name),
                    math_prefix=math_prefix,
                ),
            )
        )
    call_edits = []
    for call in calls:
        symbol = private.get(call.name.name)
        if call in math_calls and math_prefix:
            symbol = math_prefix + math_calls[call]
        if symbol:
            tok = unit.tokens[unit.token_index(call.name)]
            call_edits.append((tok.start(), tok.end(), symbol))
    gaps = _assertion_boundaries(unit)
    wrapped = set()
    for m in unit.comments:
        if unit.opening < m.start() < unit.closing and annotation(m):
            statements = []
            for c in parse_contract(annotation_body(m)):
                if c.kind == "assert":
                    gap = next((g for g in gaps if g[0] <= m.start() and m.end() <= g[1]), None)
                    if gap is None:
                        raise Unsupported("BMC assertion outside a statement boundary")
                    if gap[2] is not None and gap not in wrapped:
                        wrapped.add(gap)
                        statements.append("{")
                        edits.append((gap[2], gap[2], "\n}"))
                    statements.extend(
                        checked_expression(
                            c.text, c.name or "ACSL assertion", locals_=_visible_locals(unit, m.start())
                        )
                    )
                else:
                    raise Unsupported(f"unsupported BMC annotation {c.kind}")
            edits.append((m.start(), m.end(), "\n".join(statements)))
    tokens = [m for m in lex(task.code) if m.lastgroup != "comment"]
    for i, m in enumerate(tokens):
        if m[0] == "return" and post and unit.opening < m.start() < unit.closing:
            end = next(t for t in tokens[i + 1 :] if t[0] == ";")
            value = task.code[m.end() : end.start()]
            embedded = [edit for edit in call_edits if m.end() <= edit[0] < end.start()]
            for first, last, symbol in sorted(embedded, reverse=True):
                value = value[: first - m.end()] + symbol + value[last - m.end() :]
                call_edits.remove((first, last, symbol))
            temp = f"{ret} vp_result = ({value});" if ret != "void" else ""
            result = "vp_result" if ret != "void" else ""
            body = " ".join([temp, *post, f"return {result};"])
            edits.append((m.start(), end.end(), "{ " + body + " }"))
    if post and ret == "void":
        edits.append((unit.closing, unit.closing, "\n" + "\n".join(post) + "\n"))
    edits.extend(call_edits)
    code = task.code
    for a, b, v in sorted(edits, reverse=True):
        code = code[:a] + v + code[b:]
    if task.name == "main":
        raise Unsupported("main is reserved for the nondeterministic BMC driver")
    if math_prefix:
        code = _isolate_esbmc_math(code)
    elif re.search(r"\b(?:fabs|isfinite)\s*\(", code) and "math" not in unit.headers:
        code = "#include <math.h>\n" + code
    generators = {name: _generator(typ) for name, typ in params.items() if not typ.endswith("*")}
    kinds = set(generators.values())
    body = ""
    values = {n: f"({params[n]})__VERIFIER_nondet_{k}()" for n, k in generators.items()}
    values.update({n: f"({t})0" for n, t in opaque.items()})
    if buffer:
        name, elem, size = buffer
        kind = _generator(elem)
        kinds.add(kind)
        body = f"{elem} vp_buffer[{size}]; " + "".join(
            f"vp_buffer[{i}] = ({elem})__VERIFIER_nondet_{kind}(); " for i in range(size)
        )
        values[name] = "vp_buffer"
    declarations = [_nondet_decl(k) for k in sorted(kinds)]
    args = ", ".join(values[n] for n in params)
    return (
        normalize_math_types(code)
        + "\n"
        + "\n".join(declarations)
        + f"\nint main(void) {{ {body}{task.name}({args}); return 0; }}\n"
    )


def _bmc_ieee_goal(goal):
    """Express special-value tests in the exact comparison subset of the BMC harness."""
    types = dict(goal.parameters) | {s: dict(goal.formals)[n] for n, s in goal.entry_snapshots.items()}
    types.update(_top_decls(goal._unit))
    types[r"\result"] = goal.return_type

    def translate(term):
        if term.op in (r"\forall", r"\exists"):
            return term
        if (
            len(term.args) == 1
            and types.get(term.args[0].op) in ("float", "double")
            and not term.args[0].args
        ):
            (x,) = term.args
            if term.op in (r"\is_nan", r"\is_NaN"):
                return Expr("!=", (x, x))
            if term.op in (r"\is_infinite", r"\is_plus_infinity", r"\is_minus_infinity"):
                ordered = (
                    Expr("==", (x, x))
                    if term.op == r"\is_infinite"
                    else Expr(">" if term.op == r"\is_plus_infinity" else "<", (x, Expr("0")))
                )
                return Expr("&&", (Expr("!", (Expr(r"\is_finite", (x,)),)), ordered))
        return map_children(term, translate)

    fields = {
        k: translate(parse(v)).text
        for k in ("pre", "normal_post", "return_post")
        if "\\is_" in (v := getattr(goal, k)) and re.search(r"\\is_(?!finite\b)", v)
    }
    return replace(goal, **fields) if fields else goal


@lru_cache(maxsize=256)
def lower_bmc(goal, tool):
    task = _lower_c(_bmc_ieee_goal(goal))
    if _uses_pointer(goal) and not (goal.at_entry and task.target == "ensures"):
        raise Unsupported("pointer-referencing fragment requires WP")
    return task, bmc_harness(task, tool, exact_logic=True)
