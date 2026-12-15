"""Compile explicit return-range hints to ordinary split_post / frame_return proposals."""

import re
from decimal import Decimal
from functools import partial

from veriplanner.kernel.goals import _conjuncts
from veriplanner.support._predicate import check_scope, parse, rename_free

from .domain import Application, DomainTactic

MAX_RANGES = 16
MAX_CLAUSES = 32
_DECIMAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?")


def _bound(value):
    # Strings retain the exact decimal literal through browsers and JSON replay.
    if not isinstance(value, str) or len(value) > 64 or not _DECIMAL.fullmatch(value):
        raise ValueError("return range bounds must be plain decimal strings of at most 64 characters")
    return Decimal(value)


def validate_return_ranges(ranges):
    if not isinstance(ranges, list) or len(ranges) > MAX_RANGES:
        raise ValueError(f"return_ranges must be an array of at most {MAX_RANGES} intervals")
    seen = set()
    for item in ranges:
        if not isinstance(item, dict) or set(item) - {"lower", "upper", "clauses"}:
            raise ValueError("expected lower, upper and optional clauses for a return range")
        pair = _bound(item.get("lower")), _bound(item.get("upper"))
        if pair[0] > pair[1] or pair in seen:
            raise ValueError("return ranges must be distinct with lower <= upper")
        seen.add(pair)
        if "clauses" in item:
            clauses = item["clauses"]
            if (
                not isinstance(clauses, list)
                or not 1 <= len(clauses) <= MAX_CLAUSES
                or any(type(i) is not int or not 1 <= i <= MAX_CLAUSES for i in clauses)
                or len(set(clauses)) != len(clauses)
            ):
                raise ValueError(f"expected distinct return clause indices in 1..{MAX_CLAUSES}")


def count_return_clauses(return_post):
    """Count the left-to-right leaves of the kernel's return conjunction."""
    return sum(1 for _ in _conjuncts(parse(return_post)))


def range_strategy(goal, ranges):
    """Bind validated candidates to this entry only, without mutating the tactic catalog."""
    if goal.return_type == "void":
        raise ValueError("return ranges need a value-returning function")
    size = count_return_clauses(goal.return_post)
    if size > MAX_CLAUSES:
        raise ValueError(f"return ranges support at most {MAX_CLAUSES} return clauses")
    columns = [[] for _ in range(size)]
    for item in ranges:
        for i in item.get("clauses", range(1, size + 1)):
            if i > size:
                raise ValueError(f"return clause {i} exceeds the {size} conjuncts in the contract")
            columns[i - 1].append((item["lower"], item["upper"]))

    # Shared clause goals merge alternatives from different rows. Repeating
    # an existing alternative adds no routes, so a Cartesian product is unnecessary.
    matrix = [
        tuple(options[min(i, len(options) - 1)] if options else None for options in columns)
        for i in range(max(map(len, columns)))
    ]
    return DomainTactic("hints.return_ranges", "1", partial(propose, matrix=matrix), None)


def propose(goal, *, matrix):
    """Supply one candidate per conjunct, leaving uncovered clauses to the tools."""
    saved = rename_free(parse(goal.pre), goal.entry_snapshots)
    scalar_inputs = {goal.entry_snapshots[n] for n, t in goal.formals if not t.endswith("*")}
    try:
        check_scope(saved, scalar_inputs, set())
        facts = saved.text
    except ValueError:
        # The pointer itself may be unchanged while the underlying object changes.
        # Keep the full precondition on the code, but assume no memory facts on exit.
        facts = r"\true"

    def visit(term, intervals):
        if term.op == "&&":
            children = tuple(visit(child, intervals) for child in term.args)
            return Application("split_post", {"exit_kind": "return"}, children)
        interval = next(intervals)
        if interval is None:
            return None
        low, high = interval
        return Application(
            "frame_return",
            {"pre": goal.pre, "facts": facts, "return_post": rf"{low} <= \result <= {high}"},
        )

    post = parse(goal.return_post)
    width = sum(1 for _ in _conjuncts(post))
    for row in matrix:
        if len(row) != width:
            raise ValueError("expected one interval per return clause")
        yield visit(post, iter(row))
