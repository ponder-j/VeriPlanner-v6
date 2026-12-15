"""Generate the exact C harness over the validated finite domain."""

from __future__ import annotations

import math
import re
from dataclasses import asdict, dataclass
from fractions import Fraction

from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    annotation,
)
from veriplanner.support._predicate import Expr, parse
from veriplanner.translators.literals import _number, _real_literal

from .domains import (
    _MATH,
    _UNREACHABLE_MARKER,
    DiscreteDomain,
    ExhaustiveConfig,
    _atoms,
    _discrete_domain,
    _executable_goal,
)


def _post(goal):
    indices = {n: i for i, (n, _) in enumerate(goal.parameters)}
    indices.update({v: indices[k] for k, v in goal.entry_snapshots.items()})
    indices[r"\result"] = len(goal.parameters)
    env = {n: Expr(f"vp_arg_{i}") for n, i in indices.items()}
    atoms = [
        x
        for x in _atoms(parse(goal.return_post))
        if x not in (Expr(r"\true"), Expr(r"\is_finite", (Expr(r"\result"),)))
    ]
    return atoms, env


class _Expressions:
    def __init__(self, env, *, interval, legacy=False):
        self.env = env
        self.interval = interval
        self.legacy = legacy
        self.lines = []
        self.constants = {}
        self.memo = {}
        self.binary32 = {}
        self.binary64 = {}

    def bits(self, e, width=32):
        encodings = self.binary32 if width == 32 else self.binary64
        sign = f"UINT{width}_C(0x{1 << (width - 1):x})"
        mask = f"UINT{width}_C(0x{(1 << (width - 1)) - 1:x})"
        if not e.args and e.op in encodings:
            return encodings[e.op]
        if e.op == r"\abs" and len(e.args) == 1:
            return f"({self.bits(e.args[0], width)} & {mask})"
        if e.op == r"\copysign" and len(e.args) == 2:
            a, b = (self.bits(arg, width) for arg in e.args)
            return f"(({a} & {mask}) | ({b} & {sign}))"
        if e.op == r"\nextafter" and len(e.args) == 2:
            a, b = (self.bits(arg, width) for arg in e.args)
            return f"vp_next_bits({a}, {b}, {sign})"
        if e.op == "-" and len(e.args) == 1:
            return f"({self.bits(e.args[0], width)} ^ {sign})"
        raise Unsupported(f"oracle needs a binary{width} value for {e.text}")

    def value(self, e):
        if self.legacy:
            return self._value(e)
        if e not in self.memo:
            self.memo[e] = self._value(e)
        return self.memo[e]

    def _value(self, e):
        if not e.args and e.op in self.env:
            return "&" + self.env[e.op].op
        if e.op == "(real)" and len(e.args) == 1:
            return self.value(e.args[0])
        literal = None
        try:
            literal = _number(e)
        except Unsupported:
            pass
        if literal is not None:
            call = f'vp_rat(&vp_temp_{{}}, "{literal.numerator}/{literal.denominator}")'
        elif not self.legacy and e.op in (r"\bits32", r"\bits64") and len(e.args) == 1:
            call = f"vp_set_u(&vp_temp_{{}}, {self.bits(e.args[0], int(e.op[-2:]))})"
        elif len(e.args) == 1 and e.op in ("-", "+", r"\abs"):
            child = self.value(e.args[0])
            op = {"-": "neg", "+": "identity", r"\abs": "abs"}[e.op]
            call = f"vp_{op}(&vp_temp_{{}}, {child})"
        elif len(e.args) == 2 and e.op in ("+", "-", "*", "/"):
            if e.op == "/" and not any(_real_literal(a) or self._variable_is_real(a) for a in e.args):
                raise Unsupported("integer logic division is outside the oracle subset")
            a, b = map(self.value, e.args)
            call = (
                f"vp_{ {'+': 'add', '-': 'sub', '*': 'mul', '/': 'div'}[e.op] }(&vp_temp_{{}}, {a}, {b})"
            )
        elif self.interval and len(e.args) == 1 and e.op in _MATH:
            call = f"vp_{_MATH[e.op]}(&vp_temp_{{}}, {self.value(e.args[0])})"
        elif not self.legacy and len(e.args) == 1 and e.op in (r"\floor", r"\ceil", r"\trunc"):
            call = f"vp_{e.op[1:]}(&vp_temp_{{}}, {self.value(e.args[0])})"
        elif (
            not self.legacy
            and self.interval
            and len(e.args) == 1
            and (e.op == r"\ulp32" or e.op == r"\ulp" and r"\result" in self.binary32)
        ):
            call = f"vp_ulp32(&vp_temp_{{}}, {self.value(e.args[0])})"
        elif (
            not self.legacy
            and self.interval
            and e.op in (r"\round_float", r"\round_double")
            and len(e.args) == 2
            and e.args[0] == Expr(r"\NearestEven")
        ):
            width = 32 if e.op == r"\round_float" else 64
            call = f"vp_round{width}(&vp_temp_{{}}, {self.value(e.args[1])})"
        elif not self.legacy and len(e.args) == 2 and e.op in (r"\min", r"\max"):
            a, b = map(self.value, e.args)
            call = f"vp_{e.op[1:]}(&vp_temp_{{}}, {a}, {b})"
        elif self.interval and e.op == r"\pow" and len(e.args) == 2:
            # Raising a positive real to a real power is enclosed by the
            # four endpoints. A nonpositive base is undecided.
            a, b = map(self.value, e.args)
            call = f"vp_pow(&vp_temp_{{}}, {a}, {b})"
        else:
            raise Unsupported(f"oracle cannot enclose {e.text}")
        i = len(self.lines)
        self.lines.append(call.format(i) + ";")
        if literal is not None and not self.legacy:
            self.constants[i] = self.lines[i]
        return f"&vp_temp_{i}"

    def _variable_is_real(self, e):
        return (
            not e.args
            and self.env.get(e.op) is not None
            and self.env[e.op].op in self.real_variables
            or e.op in _MATH
            or e.op == r"\pow"
            or any(self._variable_is_real(a) for a in e.args)
        )


def _radical(expr):
    if len(expr.args) == 1 and expr.op in (r"\sqrt", r"\cbrt"):
        return (2 if expr.op == r"\sqrt" else 3), expr.args[0]
    if expr.op == r"\pow" and len(expr.args) == 2:
        try:
            power = _number(expr.args[1])
        except Unsupported:
            return None
        if power in (Fraction(1, 2), Fraction(1, 3)):
            return power.denominator, expr.args[0]
    return None


def _radical_check(c, atom, ret, *, binary32_result):
    if atom.op == "<=" and atom.args[0].op == r"\abs":
        err, eps = atom.args[0].args[0], atom.args[1]
        if err.op == "-":
            for result, expected in (err.args, err.args[::-1]):
                if result not in (Expr(r"\result"), Expr("(real)", (Expr(r"\result"),))):
                    continue
                radical = _radical(expected)
                if radical:
                    power, arg = radical
                    return f"vp_radical_error({ret}, {c.value(arg)}, {c.value(eps)}, {power})"
    if atom.op == "==" and binary32_result:
        for result, expected in (atom.args, atom.args[::-1]):
            if result not in (Expr(r"\result"), Expr("(real)", (Expr(r"\result"),))):
                continue
            if (
                expected.op == r"\round_float"
                and len(expected.args) == 2
                and expected.args[0] == Expr(r"\NearestEven")
                and (root := _radical(expected.args[1]))
            ):
                power, arg = root
                while arg.op == "(real)" and len(arg.args) == 1:
                    arg = arg.args[0]
                if not arg.args and arg.op in c.float_inputs:
                    return f"vp_radical_round_binary32(vp_result, vp_get_f(code[{c.float_inputs[arg.op]}]), {power})"
                return f"vp_radical_round(vp_result, {c.value(arg)}, {power})"
    raise Unsupported("no exact radical decision procedure for this predicate")


def _checker(goal, domains, config, kind, *, legacy=False):
    atoms, env = _post(goal)
    interval = kind == "mpfr_interval"
    c = _Expressions(env, interval=interval, legacy=legacy)
    features = (*[d.c_type for d in domains], goal.return_type)
    c.real_variables = {f"vp_arg_{i}" for i, typ in enumerate(features) if typ in ("float", "double")}
    c.float_inputs = {
        name: i
        for i, d in enumerate(domains)
        if d.c_type == "float"
        for name in (d.name, goal.entry_snapshots[d.name])
    }
    c.binary32 = {n: f"vp_get_bits(code[{i}])" for n, i in c.float_inputs.items()}
    c.binary64 = {
        n: f"vp_get_bits64(code[{i}])"
        for i, d in enumerate(domains)
        if d.c_type == "double"
        for n in (d.name, goal.entry_snapshots[d.name])
    }
    if goal.return_type == "float":
        c.binary32[r"\result"] = "(*out)"
    elif goal.return_type == "double":
        c.binary64[r"\result"] = "(*out)"
    checks = []
    operators = {"==": "VP_EQ", "!=": "VP_NE", "<": "VP_LT", ">": "VP_GT", "<=": "VP_LE", ">=": "VP_GE"}
    for atom in atoms:
        if (
            not legacy
            and atom.op in ("==", "!=")
            and len(atom.args) == 2
            and all(e.op in (r"\bits32", r"\bits64") and len(e.args) == 1 for e in atom.args)
        ):
            a, b = (c.bits(e.args[0], int(e.op[-2:])) for e in atom.args)
            checks.append(f"({a} {atom.op} {b})")
            continue
        mark = len(c.lines)
        if not interval and atom.op in ("<=", "=="):
            memo = c.memo.copy()
            try:
                checks.append(
                    _radical_check(
                        c, atom, f"&vp_arg_{len(domains)}", binary32_result=goal.return_type == "float"
                    )
                )
                continue
            except Unsupported:
                del c.lines[mark:]
                c.constants = {i: line for i, line in c.constants.items() if i < mark}
                c.memo = memo
        if atom.op not in operators:
            raise Unsupported(f"oracle cannot decide {atom.text}")
        a, b = map(c.value, atom.args)
        if atom.op == "<=" and atom.args[0].op == r"\abs":
            checks.append(f"vp_error_cmp({a}, {b})")
        else:
            checks.append(f"vp_cmp({a}, {b}, {operators[atom.op]})")
    getters = {"float": "f", "double": "d"}
    values = [f"vp_get_{getters.get(d.c_type, 'i')}(code[{i}])" for i, d in enumerate(domains)]
    arg_names = ", ".join(values)
    values.append("vp_result")
    cast = "vp_float_bits" if goal.return_type == "float" else "vp_double_bits"
    result_bits = (
        f"{cast}(vp_result)" if goal.return_type in ("float", "double") else "(uint64_t)vp_result"
    )
    chunks = [
        "#define VP_INTERVAL " + str(int(interval)),
        f"#define VP_PREC {config.mpfr_prec_bits}",
        '#include "oracle_runtime.h"',
        '#include "input.c"',
        f"#define VP_PARAMS {len(domains)}",
        f"static vp_num {', '.join(f'vp_arg_{i}' for i in range(len(values)))};",
    ]
    chunks += [f"static vp_num vp_temp_{i};" for i in range(len(c.lines))]
    used = set(re.findall(r"\bvp_arg_\d+\b", "\n".join(c.lines + checks)))
    variables = sorted(used) + [f"vp_temp_{i}" for i in range(len(c.lines))]
    if not legacy:
        chunks += [
            f"#define VP_WORKERS {config.workers}",
            f"#define VP_TOTAL UINT64_C({math.prod(d.cardinality for d in domains)})",
            "static void vp_prepare(long precision) {",
            "    if (vp_prepared && vp_precision == precision) return;",
            "    vp_precision = precision;",
            *[f"    vp_prepare_num(&{n});" for n in variables],
            *["    " + line for line in c.constants.values()],
            "    vp_prepared = 1;",
            "}",
            "static void vp_release(void) {",
            *[f"    vp_clear(&{n});" for n in variables],
            "    vp_release_scratch();",
            "}",
        ]
    finite_required = Expr(r"\is_finite", (Expr(r"\result"),)) in tuple(_atoms(parse(goal.return_post)))
    chunks += [
        "static int vp_check(const int64_t *code, uint64_t *out) {",
        f"    {goal.return_type} vp_result = vp_block({arg_names});",
        f"    *out = {result_bits};",
        f"    if (!isfinite((double)vp_result)) return {0 if finite_required else -1};",
    ]
    if legacy:
        chunks += [f"    vp_init(&{n});" for n in variables]
    for i, (typ, val) in enumerate(zip(features, values)):
        if f"vp_arg_{i}" not in used:
            continue
        if typ in ("float", "double"):
            setter, cast = "vp_set", "double"
        elif _TYPES[typ][0] < 0:
            setter, cast = "vp_set_i", "int64_t"
        else:
            setter, cast = "vp_set_u", "uint64_t"
        chunks.append(f"    {setter}(&vp_arg_{i}, ({cast})({val}));")
    guarded = " && ".join(f"(vp_merge(&status, {expr}), 1)" for expr in checks)
    chunks += [
        *["    " + line for i, line in enumerate(c.lines) if i not in c.constants],
        "    int status = 1;",
        *(["    (void)(" + guarded + ");"] if guarded else []),
        *([f"    vp_clear(&{n});" for n in variables] if legacy else []),
        "    return status;",
        "}",
    ]
    for name in ("lo", "hi"):
        encoded = ", ".join(str(getattr(d, name + "_bits")) for d in domains) or "0"
        chunks.append(f"static const int64_t vp_{name}[] = {{{encoded}}};")
    chunks.append(
        "static const unsigned vp_is_float[] = {"
        + (", ".join(str({"float": 1, "double": 2}.get(d.c_type, 0)) for d in domains) or "0")
        + "};"
    )
    chunks.append('#include "oracle_loop.h"')
    return "\n".join(chunks) + "\n"


@dataclass(frozen=True)
class OracleTask:
    code: str
    harness: str
    domains: tuple[DiscreteDomain, ...]
    config: ExhaustiveConfig
    oracle_kind: str
    original_code: str | None = None

    @property
    def domain(self):
        return {
            "parameters": [{"cardinality": d.cardinality, **asdict(d)} for d in self.domains],
            "total_cardinality": math.prod(d.cardinality for d in self.domains),
        }


def lower_oracle(goal, config=ExhaustiveConfig()):
    return _lower_oracle(goal, config, legacy=False)


def _lower_oracle(goal, config, *, legacy):
    from veriplanner.translators.c import _lower_c

    # This runner compiles C and checks the return value. Compiling an ACSL
    # body annotation as a C comment would silently discard that obligation.
    unit = goal._unit
    if any(annotation(m) and unit.opening < m.start() < unit.closing for m in unit.comments):
        raise Unsupported("exhaustive execution cannot discharge statement annotations")
    domains = _discrete_domain(goal, config.max_cardinality)
    executable, guarded = _executable_goal(goal, legacy=legacy)
    code = _lower_c(executable).code
    original_code = None
    if guarded:
        if code.count(_UNREACHABLE_MARKER) != guarded:
            raise Unsupported("could not bind each unreachable-block guard")
        code = code.replace(_UNREACHABLE_MARKER, "vp_unreachable()")
        original_code = _lower_c(goal).code
    if config.oracle_kind == "mpfr_interval":
        kind = config.oracle_kind
    else:
        try:
            return OracleTask(
                code,
                _checker(goal, domains, config, "exact_int", legacy=legacy),
                domains,
                config,
                "exact_int",
                original_code,
            )
        except Unsupported:
            if config.oracle_kind is not None:
                raise
            kind = "mpfr_interval"
    return OracleTask(
        code, _checker(goal, domains, config, kind, legacy=legacy), domains, config, kind, original_code
    )
