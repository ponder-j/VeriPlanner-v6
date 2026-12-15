"""Audited CoqInterval bounds for finite, initialized readonly scalar tables."""

from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass
from fractions import Fraction
from hashlib import sha256
from uuid import uuid4

from pycparser import c_ast as C

from veriplanner.ir import sha256_file
from veriplanner.runtime.docker_runner import NativeDockerRunner
from veriplanner.runtime.evidence import receipt_path
from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    output_path,
    readonly_subobject,
    resolve_type,
    source_int_constant,
    value_type,
)
from veriplanner.support._predicate import check_scope, parse
from veriplanner.translators.coq import _real_source, rational_coq
from veriplanner.translators.literals import _number

from .coq_error_compose import _c_constant, _literal
from .coq_interval import CoqTask, audit_coq_task, execute_coq_interval
from .musl_prep import walk


@dataclass(frozen=True)
class TableCertificate:
    table_name: str
    verdict: str
    directory: str
    files: dict[str, str]
    diagnostic: str


def _source_array(unit, name):
    root, *fields = name.split(".")
    typ, init = readonly_subobject(unit, root, fields)
    array, _ = resolve_type(typ, unit.function.typedefs)
    if not isinstance(array, C.ArrayDecl) or not isinstance(init, C.InitList):
        raise Unsupported("table lemma requires a fixed, initialized array")
    return array, init.exprs


def _uint64_bits(node, typedefs):
    if isinstance(node, C.Cast) and _TYPES.get(value_type(node.to_type.type, typedefs)) == (
        0,
        (1 << 64) - 1,
    ):
        node = node.expr
    if not isinstance(node, C.Constant) or "int" not in node.type:
        raise Unsupported("packed tables require explicit unsigned bit patterns")
    spelling = node.value.rstrip("uUlL")
    if re.fullmatch(r"0[xX][\da-fA-F]{1,16}", spelling):
        return int(spelling, 16)
    if re.fullmatch(r"0|[1-9]\d{0,19}", spelling) and int(spelling) < 1 << 64:
        return int(spelling)
    raise Unsupported("packed table bit pattern exceeds uint64")


def _binary64_value(bits):
    exponent = (bits >> 52) & 0x7FF
    if exponent == 0x7FF:
        raise Unsupported("packed table entry must decode to a finite binary64 value")
    significand = bits & ((1 << 52) - 1)
    if exponent:
        significand |= 1 << 52
    return (-1 if bits >> 63 else 1) * significand * Fraction(2) ** (max(exponent, 1) - 1075)


def _constant(node):
    if isinstance(node, C.Constant):
        return _c_constant(node), node.type
    if isinstance(node, C.UnaryOp) and node.op in ("+", "-"):
        v, t = _constant(node.expr)
        return (-v if node.op == "-" else v), t
    raise Unsupported("table lemma requires individually declared scalar literals")


def _table_object(unit, read):
    fields = []
    node = read.name
    while isinstance(node, C.StructRef) and node.type == "." and isinstance(node.field, C.ID):
        fields.append(node.field.name)
        node = node.name
    if (
        not isinstance(node, C.ID)
        or node.name in unit.function.parameters
        or any(isinstance(n, C.Decl) and n.name == node.name for n in walk(unit.function.ast.body))
    ):
        raise Unsupported("table read needs an unshadowed read-only object")
    return node.name, tuple(reversed(fields))


def scalar_table_entry(unit, read, index):
    """Read a positional initializer with an explicitly modeled storage value."""
    name, fields = _table_object(unit, read)
    typ, init = readonly_subobject(unit, name, (*fields, index))
    stored = value_type(typ, unit.function.typedefs)
    value, original = _constant(init)
    if stored == original:
        return value, stored
    if stored in ("float", "double") and original == "int" and abs(value) <= 2**24:
        return value, stored
    if stored in _TYPES and original in _TYPES and _TYPES[stored][0] <= value <= _TYPES[stored][1]:
        return value, stored
    raise Unsupported("table storage conversion needs its own rounding model")


def scalar_table_size(unit, read):
    name, fields = _table_object(unit, read)
    array, entries = _source_array(unit, ".".join((name, *fields)))
    size = source_int_constant(array.dim)
    if size < 1 or len(entries) != size or any(isinstance(n, C.NamedInitializer) for n in entries):
        raise Unsupported("finite-index discovery requires complete positional initializers")
    return size


def packed_table_word(unit, read, index):
    """Read the unsigned storage word of a positional uint64 initializer."""
    name, fields = _table_object(unit, read)
    typ, init = readonly_subobject(unit, name, (*fields, index))
    if _TYPES.get(value_type(typ, unit.function.typedefs)) != (0, (1 << 64) - 1):
        raise Unsupported("packed lookup requires unsigned 64-bit storage")
    return _uint64_bits(init, unit.function.typedefs)


def packed_table_entry(unit, read, index, *, bias=0):
    """Interpret an initialized word after unsigned addition as binary64."""
    return _binary64_value((packed_table_word(unit, read, index) + bias) % (1 << 64))


def decoded_table_bindings(rows, columns):
    """Express a finite relation over decoded table columns as exact real literals.

    This predicate can be a native postcondition and a Coq precondition. The
    relation only becomes evidence after verification against the C fragment.
    """
    from veriplanner.kernel.goals import _conjunction

    from .floating_cases import _disjunction

    if not 1 <= len(rows) <= 256 or not columns or len(set(columns)) != len(columns):
        raise Unsupported("decoded relation needs at most 256 rows and distinct columns")
    return _disjunction([_conjunction([f"{n} == {_literal(row[n])}" for n in columns]) for row in rows])


def binary64_union_fields(unit, typ):
    """Identify the floating and unsigned members of an equal-width union."""
    typedefs = unit.function.typedefs
    resolved, _ = resolve_type(typ, typedefs)
    if not isinstance(resolved, C.TypeDecl) or not isinstance(resolved.type, C.Union):
        raise Unsupported("packed reinterpretation requires a union")
    union = resolved.type
    fields = union.decls or next(
        (
            n.decls
            for n in walk(unit.tree)
            if isinstance(n, C.Union) and n.name == union.name and n.decls
        ),
        (),
    )
    if len(fields) != 2:
        raise Unsupported("packed reinterpretation requires two scalar members")
    types = {f.name: value_type(f.type, typedefs) for f in fields}
    floating = [n for n, t in types.items() if t == "double"]
    integer = [n for n, t in types.items() if _TYPES.get(t) == (0, (1 << 64) - 1)]
    if len(floating) != 1 or len(integer) != 1:
        raise Unsupported("packed reinterpretation requires binary64 and uint64 members")
    return floating[0], integer[0]


def tactic_table_spec(goal, *, table_name, reference, epsilon, bit_biases=None, combine=None):
    """Build a quantified table lemma tied to actual C initializer values.

    A packed column bias is either an integer slope or a sequence of explicit
    unsigned additions, one per row. Word addition always wraps at 64 bits.
    """
    unit = goal._unit
    array, inits = _source_array(unit, table_name)
    size = source_int_constant(array.dim)
    if size < 1 or len(inits) != size:
        raise Unsupported("table lemma needs one explicit value per index")
    typ = value_type(array.type, unit.function.typedefs)
    columns = {}
    observed = "source_table i"
    if bit_biases is None and combine is None:
        if size > 256:
            raise Unsupported("table lemma supports at most 256 rows")
        values = []
        for node in inits:
            value, original = _constant(node)
            converted = (
                original == typ
                or original == "int"
                and typ in ("float", "double")
                and abs(value) <= 2**24
            )
            if not converted:
                raise Unsupported("table storage conversion needs its own rounding model")
            values.append(value)
        columns["source_table"] = values
    elif bit_biases and combine:
        stride = len(bit_biases)
        if _TYPES.get(typ) != (0, (1 << 64) - 1) or not 1 <= stride <= 8 or size % stride:
            raise Unsupported("packed table needs complete uint64 rows and integer column biases")
        size //= stride
        if size > 256:
            raise Unsupported("table lemma supports at most 256 rows")
        biases = [
            tuple(i * spec for i in range(size)) if type(spec) is int else spec for spec in bit_biases
        ]
        if any(
            (type(spec) is int and abs(spec) >= 1 << 64)
            or (
                type(spec) is not int
                and (
                    not isinstance(spec, (list, tuple))
                    or len(spec) != size
                    or any(type(v) is not int or abs(v) >= 1 << 64 for v in spec)
                )
            )
            for spec in bit_biases
        ):
            raise Unsupported("packed table needs integer biases for every column and row")
        bits = [_uint64_bits(node, unit.function.typedefs) for node in inits]
        columns = {
            f"t{j}": [
                _binary64_value((bits[stride * i + j] + addends[i]) % (1 << 64)) for i in range(size)
            ]
            for j, addends in enumerate(biases)
        }
        formula = parse(combine)
        check_scope(formula, set(columns), set())
        observed = _real_source(formula, {name: f"({name} i)" for name in columns})
    else:
        raise Unsupported("packed table certificates need both a layout and a combination expression")
    expr = parse(reference)
    check_scope(expr, {"i"}, {"i"})
    real = _real_source(expr, {"i": "(INR i)"})
    bound = _number(parse(epsilon))
    if bound < 0:
        raise ValueError("table error bound must be nonnegative")
    definitions = []
    for name, values in columns.items():
        entries = " | ".join(f"{i}%nat => {rational_coq(q)}" for i, q in enumerate(values))
        definitions.append(f"Definition {name} (i:nat) : R := match i with {entries} | _ => 0 end.")
    lines = [
        "Require Import Reals Psatz Lia Interval.Tactic.",
        "Open Scope R_scope.",
        *definitions,
        f"Theorem table_accuracy : forall i:nat, (i < {size})%nat ->",
        f"  Rabs ({observed} - {real}) <= {rational_coq(bound)}.",
        "Proof. intros i H.",
        f"  do {size} (destruct i as [|i]; [cbn [{' '.join(columns)} INR]; interval with (i_prec 130)|]).",
        "  lia.",
        "Qed.",
        "",
    ]
    return CoqTask("\n".join(lines))


def verify_table_spec(
    goal,
    *,
    table_name,
    reference,
    epsilon,
    bit_biases=None,
    combine=None,
    runner=None,
    log_dir,
    timeout_s=150,
):
    """Share checked table proofs only within a request and its evidence directory."""
    params = dict(reference=reference, epsilon=epsilon, bit_biases=bit_biases, combine=combine)
    task = tactic_table_spec(goal, table_name=table_name, **params)
    directory = output_path(log_dir)
    active = runner if runner is not None else NativeDockerRunner()

    def compile_table(seconds):
        folder = directory / uuid4().hex
        directory.mkdir(parents=True, exist_ok=True)
        verdict, message = execute_coq_interval(task, folder, active, seconds)
        files = {p.name: sha256_file(p) for p in folder.iterdir() if p.is_file()}
        proof = TableCertificate(table_name, verdict, str(folder), files, message)
        if verdict == "PROVED":
            audit_table_spec(goal, proof, **params)
        # ResourceBudget shares immutable data only. Callers get distinct dicts.
        return verdict, json.dumps(asdict(proof))

    budget = getattr(active, "budget", None)
    if budget is None:
        verdict, raw = compile_table(timeout_s)
    else:
        key = (str(directory), table_name, sha256(task.source.encode()).digest())
        verdict, raw = budget.shared(
            "table", key, timeout_s, compile_table, lambda item: item[0] == "PROVED"
        )
    proof = TableCertificate(**json.loads(raw))
    if verdict == "PROVED":
        audit_table_spec(goal, proof, **params)
    return proof


def audit_table_spec(goal, certificate, *, reference, epsilon, bit_biases=None, combine=None):
    folder = receipt_path(certificate.directory)
    if certificate.verdict != "PROVED" or certificate.files != {
        p.name: sha256_file(p) for p in folder.iterdir() if p.is_file()
    }:
        raise ValueError("table certificate is incomplete or modified")
    task = tactic_table_spec(
        goal,
        table_name=certificate.table_name,
        reference=reference,
        epsilon=epsilon,
        bit_biases=bit_biases,
        combine=combine,
    )
    audit_coq_task(task, folder, json.loads((folder / "execution.json").read_bytes()))
    return True
