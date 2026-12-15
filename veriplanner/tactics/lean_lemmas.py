"""Versioned, data-only applications of lemmas from the pinned Lean prelude.

A registered strategy selects a template. The trusted template infers its own
arguments from the translated statement. The receipt contains integer positions
and constants, never Lean expressions or executable rendering callbacks.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, fields
from types import MappingProxyType


@dataclass(frozen=True, slots=True)
class MulShiftDiv:
    """One invocation of u32_mul_shift_div, identified by a division and an input."""

    division_index: int
    input_index: int
    multiplier: int
    shift: int
    divisor: int

    @classmethod
    def read(cls, data):
        if (
            not isinstance(data, dict)
            or set(data) != {f.name for f in fields(cls)}
            or any(type(n) is not int or not 0 <= n < 2**32 for n in data.values())
            or data["shift"] >= 64
            or data["divisor"] == 0
        ):
            raise ValueError("invalid u32_mul_shift_div arguments")
        return cls(**data)

    def manifest(self):
        return asdict(self)

    @classmethod
    def discover(cls, statement):
        """Find unsigned 32-bit divisions implemented by a widened product and shift."""
        products, shifts, instances = {}, {}, {}
        for op, a, b, result in statement.operations:
            if op == "*" and not a.signed and a.width == 64:
                # The pinned lemma requires the widened input on the left
                # and a UInt32 shift. Other forms fall back to plain bv_decide.
                x, c = a, b
                for index, v in enumerate(statement.inputs):
                    if (
                        v.width == 32
                        and not v.signed
                        and not v.floating
                        and x == v.resize(64)
                        and c.numeral is not None
                    ):
                        products[result.term] = index, c.numeral
            if op == ">>" and a.term in products and b.numeral is not None and b.width == 32:
                shifts[result.resize(32).term] = (*products[a.term], b.numeral)
        bound = (1 << 32) - 1
        for index, (prop, lhs, num, den) in enumerate(statement.divisions):
            if lhs.term not in shifts:
                continue
            input_index, m, s = shifts[lhs.term]
            d = den.numeral
            # This filter avoids futile proof attempts. Lean independently checks
            # all six premises of the lemma and the remaining definedness claims.
            if (
                num.term == statement.inputs[input_index].term
                and d
                and d <= bound
                and m <= bound
                and s < 64
                and (scale := 1 << s) <= d * m
                and bound // d * (d * m - scale) + (d - 1) * m < scale
            ):
                instances[prop] = cls(index, input_index, m, s, d)
        return tuple(instances.values())

    def fact(self, statement):
        prop = statement.divisions[self.division_index][0]
        x = statement.inputs[self.input_index].term
        invocation = f"u32_mul_shift_div {x} {self.multiplier} {self.shift} {self.divisor}"
        return prop, invocation + " (by decide)" * 6


# New templates require a reviewed implementation, not a command from a plugin.
_TEMPLATES = MappingProxyType({("lean4-bv", "u32_mul_shift_div", "1"): MulShiftDiv})


def template(tool, lemma, version):
    if type(lemma) is not str or type(version) is not str:
        raise ValueError("invalid Lean lemma or version")
    scheme = _TEMPLATES.get((tool, lemma, version))
    if scheme is None:
        raise ValueError("unsupported Lean lemma, backend or version")
    return scheme


def checked_facts(statement, recipe=None):
    """Recompute every application, even on replay without a live tactic registry."""
    if recipe is None:
        instances = MulShiftDiv.discover(statement)
    else:
        scheme = template("lean4-bv", recipe.lemma, recipe.version)
        instances = scheme.discover(statement)
        if not instances or instances != recipe.applications:
            raise ValueError("Lean lemma arguments do not match the source goal")
    return tuple(instance.fact(statement) for instance in instances)
