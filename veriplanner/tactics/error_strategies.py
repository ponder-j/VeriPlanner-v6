"""Exact rational error allocations. No solver calls or evidence are produced here."""

from fractions import Fraction

from veriplanner.decomp.coq_error_compose import _literal, _rel_error_target
from veriplanner.support._c_source import Unsupported

from .domain import Application
from .domain import _register as register_domain_tactic


def in_scope(goal):
    if goal.return_type not in ("float", "double") or not goal.body.strip():
        return False
    try:
        _rel_error_target(goal.return_post)
    except Unsupported:
        return False
    return True


def allocate(goal, rounding_share, relative_share=None):
    """Allocate a fraction of each allowance to rounding, including mixed cross terms."""
    if not isinstance(rounding_share, (Fraction, int)) or not 0 <= rounding_share <= 1:
        raise ValueError("expected a rational share between zero and one")
    if relative_share is None:
        relative_share = rounding_share
    if not isinstance(relative_share, (Fraction, int)) or not 0 <= relative_share <= 1:
        raise ValueError("expected a rational relative share between zero and one")
    _, absolute, relative, _ = _rel_error_target(goal.return_post)
    ra = absolute * rounding_share
    if not relative:
        return Application(
            "error_decomp", {"eps_rnd": _literal(ra), "eps_approx": _literal(absolute - ra)}
        )
    rr = relative * relative_share
    return Application(
        "rel_error_decomp",
        {
            "eps_rnd_abs": _literal(ra),
            "eps_rnd_rel": _literal(rr),
            "eps_approx_abs": _literal((absolute - ra) / (1 + rr)),
            "eps_approx_rel": _literal((relative - rr) / (1 + rr)),
        },
    )


def _register(name, share, relative_share=None, *, default=False):
    @register_domain_tactic(name, applicable=in_scope, enabled_by_default=default)
    def apply(goal):
        return allocate(goal, share, relative_share)


_register("error.balanced", Fraction(1, 2), default=True)
_register("error.rounding", Fraction(3, 4), default=True)
_register("error.approximation", Fraction(1, 4), default=True)
_register("error.tight", Fraction(31, 32))
_register("error.exact", 1)
_register("error.hybrid", 1, 0)
