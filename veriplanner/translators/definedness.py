"""Order-sensitive domain checks for real-valued backend statements."""

from collections.abc import Iterable


def checked_implication(
    clauses: Iterable[tuple[str | None, Iterable[str]]],
    conclusion: str,
    post_domains: Iterable[str],
    *,
    arrow: str,
    conjunction: str,
    wrap_post: bool,
) -> tuple[str, tuple[str, ...], bool]:
    """Guard each domain by exactly the earlier assumptions.

    The backend may totalize partial operators, e.g. division at zero. A
    premise containing such an operator must not prove its own domain, even
    indirectly through a later premise. Keep the original declaration when
    only the conclusion needs checks to preserve existing valid receipts.
    """
    premises = []
    checks = []

    def guarded(prop):
        return "(" + arrow.join([*premises, prop]) + ")" if premises else prop

    for clause, domains in clauses:
        checks.extend(guarded(d) for d in domains)
        if clause is not None:
            premises.append(clause)

    if checks:
        checks.extend(guarded(d) for d in post_domains)
        distinct = tuple(dict.fromkeys(checks))
        body = conjunction.join((*distinct, guarded(conclusion)))
        return "(" + body + ")", distinct, True

    distinct = tuple(dict.fromkeys(post_domains))
    if distinct:
        conclusion = conjunction.join((*distinct, conclusion))
        if wrap_post:
            conclusion = "(" + conclusion + ")"
    return arrow.join([*premises, conclusion]), distinct, False
