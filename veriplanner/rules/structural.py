"""External hints propose applications of checked rules. They confer no trust."""

from veriplanner.kernel.rules import tactic_consequence, tactic_seq, tactic_while
from veriplanner.support._c_source import Unsupported
from veriplanner.tactics.return_ranges import validate_return_ranges


def validate_hints(hints):
    if not isinstance(hints, dict) or set(hints) - {"function", "cuts", "invariants", "return_ranges"}:
        raise ValueError("hints accept function, cuts, invariants and return_ranges")
    if "return_ranges" in hints:
        validate_return_ranges(hints["return_ranges"])
    if "function" in hints and (not isinstance(hints["function"], str) or not hints["function"]):
        raise ValueError("expected a function name")
    if not isinstance(hints.get("cuts", []), list):
        raise ValueError("cuts must be an array")
    for c in hints.get("cuts", []):
        if (
            not isinstance(c, dict)
            or set(c) - {"split_index", "assertion", "invariants", "prefix_return_post"}
            or type(c.get("split_index")) is not int
            or c["split_index"] <= 0
            or not isinstance(c.get("assertion"), str)
            or not c["assertion"].strip()
        ):
            raise ValueError("a cut needs a positive split_index and an assertion")
        if "prefix_return_post" in c and (
            not isinstance(c["prefix_return_post"], str) or not c["prefix_return_post"].strip()
        ):
            raise ValueError("prefix_return_post must be a predicate")
    for item in [hints, *hints.get("cuts", [])]:
        inv = item.get("invariants", [])
        if not isinstance(inv, list) or not all(isinstance(i, str) and i.strip() for i in inv):
            raise ValueError("invariants must be an array of predicates")


def expand(goal, hints, rules, reject):
    if "seq" in rules:
        for c in hints.get("cuts", []):
            args = {"split_index": c["split_index"], "R": c["assertion"]}
            try:
                left, right = tactic_seq(goal, **args)
            except (Unsupported, ValueError) as exc:
                reject("seq", str(exc))
                continue
            hints_left = {k: c[k] for k in ("invariants", "prefix_return_post") if k in c}
            yield "seq", args, ((left, hints_left), (right, {}))
    if "prefix_return_post" in hints:
        # A proposed stronger return contract also needs an implication to the
        # original return contract. In particular false must be PROVED on exits.
        args = {"return_post": hints["prefix_return_post"]}
        try:
            sides, inner = tactic_consequence(goal, **args)
        except (Unsupported, ValueError) as exc:
            reject("consequence", str(exc))
        else:
            yield "consequence", args, tuple((child, {}) for child in (*sides, inner))
    if "while" in rules:
        for inv in hints.get("invariants", []):
            try:
                children = tactic_while(goal, inv)
            except (Unsupported, ValueError) as exc:
                reject("while", str(exc))
                continue
            yield "while", {"invariant": inv}, tuple((child, {}) for child in children)
