"""Static binary64 binade layout for proof reconstruction. No execution or probing."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from pycparser import c_ast as C

from veriplanner.kernel.goals import _top_decls
from veriplanner.support._c_source import Unsupported, source_int_constant, value_type
from veriplanner.support._predicate import Expr, parse

from .coq_error_compose import _c_constant, _literal
from .floating_cases import _literal_intervals
from .musl_prep import walk
from .table_spec import _table_object, scalar_table_size


@dataclass(frozen=True)
class BinadeLayout:
    size: int
    index: str
    exponent: str
    table: str
    packed: bool
    bias: int
    k_min: int
    k_max: int
    observations: tuple[tuple[str, str], ...] = ()
    downshift: int = 0


def _require(condition):
    if not condition:
        raise Unsupported("unrecognized binary64 split-grid layout")


def _literal_double(node):
    if isinstance(node, C.UnaryOp) and node.op in ("-", "+"):
        return (-1 if node.op == "-" else 1) * _literal_double(node.expr)
    _require(isinstance(node, C.Constant) and node.type == "double")
    return _c_constant(node)


def _binary(n, op):
    _require(isinstance(n, C.BinaryOp) and n.op == op)
    return n.left, n.right


def _variable(node):
    _require(isinstance(node, C.ID))
    return node.name


def _split_grid(term, source, q, x):
    first, low = _binary(term, "-")
    name, high = _binary(first, "-")
    _require(_variable(name) == source)
    hi_name, hi = _binary(high, "*")
    lo_name, lo = _binary(low, "*")
    _require(_variable(hi_name) == _variable(lo_name) == q)
    hi, lo = _literal_double(hi), _literal_double(lo)
    step = hi + lo
    _require(step > 0)

    def rn(value):
        return rf"\round_double(\NearestEven, {value})"

    upper = rn(f"{q} * {_literal(hi)}")
    lower = rn(f"{q} * {_literal(lo)}")
    inner = rn(f"{x} - {upper}")
    return step, parse(rn(f"{inner} - {lower}"))


def static_binade_plan(goal, ideal):
    """Derive a candidate from syntax and exact literals, never empirical extrema.

    The endpoint computation only sizes the proposed quotient interval. A proof
    of the actual C prefix must establish that bound and every table/bit link.
    Unsupported layouts fail closed rather than falling back to sampled facts.
    """
    _require(goal.at_entry and not goal.fp_contract and goal.return_type == "double")
    _require(len(goal.parameters) == 1 and goal.parameters[0][1] == "double")
    source = goal.parameters[0][0]
    x = goal.entry_snapshots[source]
    ref = parse(ideal)
    _require(ref.op == r"\exp" and len(ref.args) == 1 and ref.args[0] in (Expr(x), parse(f"(real){x}")))
    unit = goal._unit
    types = _top_decls(unit)
    body = [stmt for _, stmt in unit.statements]
    _require(len(body) >= 9 and len(body) == len(goal.statements) and isinstance(body[-1], C.Return))
    _require(all(isinstance(d, C.Decl) and d.name and d.init is not None for d in body[:7]))
    cell, quotient, reduce, index, exponent, word, scale = body[:7]
    _require(types.get(cell.name) in ("int", "int32_t"))
    _require(
        isinstance(cell.init, C.Cast)
        and value_type(cell.init.to_type.type, unit.function.typedefs) == "int"
    )
    inp, multiplier = _binary(cell.init.expr, "*")
    _require(_variable(inp) == source)
    coefficient = _literal_double(multiplier)
    _require(coefficient > 0)
    _require(isinstance(quotient.init, C.Cast) and _variable(quotient.init.expr) == cell.name)
    _require(types.get(quotient.name) == types.get(reduce.name) == types.get(scale.name) == "double")
    step, model = _split_grid(reduce.init, source, quotient.name, x)

    reads = [n for n in walk(word.init) if isinstance(n, C.ArrayRef)]
    _require(len(reads) == 1 and _variable(reads[0].subscript) == index.name)
    read = reads[0]
    size = scalar_table_size(unit, read)
    _require(1 < size <= 256 and not (size & (size - 1)))
    tab, fields = _table_object(unit, read)
    left, mask = _binary(index.init, "&")
    right, shift = _binary(exponent.init, ">>")
    _require(
        _variable(left) == _variable(right) == cell.name
        and source_int_constant(mask) == size - 1
        and source_int_constant(shift) == size.bit_length() - 1
    )
    _require(isinstance(scale.init, C.StructRef) and _variable(scale.init.name) == word.name)

    suffix = body[-1].expr
    downshift = 0
    if isinstance(suffix, C.BinaryOp) and suffix.op == "*":
        suffix, factor = _binary(suffix, "*")
        factor = _literal_double(factor)
        downshift = factor.denominator.bit_length() - 1
        _require(0 < downshift <= 1022 and factor == Fraction(2) ** (-downshift))
    base, product = _binary(suffix, "+")
    repeat, correction = _binary(product, "*")
    _require(_variable(base) == _variable(repeat) == scale.name)
    tmp = _variable(correction)
    _require(types.get(tmp) == "double")
    lower, upper = _literal_intervals(goal.pre)
    _require(source in lower and source in upper)
    try:
        # Monotone x -> (int) RN(x*c). No C expression evaluator or solver is
        # invoked here. Even if the interval is too small, the prefix fails.
        bounds = tuple(int(float(b[source][0] * coefficient)) for b in (lower, upper))
    except (ValueError, OverflowError) as exc:
        raise Unsupported("unbounded binary64 quotient") from exc
    _require(-(2**31) <= bounds[0] <= bounds[1] < 2**31)
    layout = BinadeLayout(
        size,
        index.name,
        exponent.name,
        ".".join((tab, *fields)),
        True,
        0,
        bounds[0] // size,
        bounds[1] // size,
        downshift=downshift,
    )
    return dict(
        binade=layout,
        quotient=quotient.name,
        reduced=reduce.name,
        scale=scale.name,
        tmp=tmp,
        step=step,
        model=model,
        coordinate=x,
        q_values=bounds,
        mode="add",
        phase_offset=0,
        ratio=1,
        logarithm=None,
        tail="0.0",
        poly_start=7,
        poly_end=len(body) - 1,
        end=len(body) - 1,
    )
