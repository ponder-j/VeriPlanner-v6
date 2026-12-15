"""Reviewed proof rules, shared by planning and replay.

Only the kernel can introduce a primitive inference rule. Domain tactics build
trees of these rules and cannot register a shortcut around their premises.
"""

from types import MappingProxyType

from . import rules as hoare

PURE = MappingProxyType(
    {
        "seq": hoare.tactic_seq,
        "while": hoare.tactic_while,
        "consequence": hoare.tactic_consequence,
        "conditional": hoare.tactic_conditional,
        "split_post": hoare.tactic_split_post,
        "frame_normal": hoare.tactic_frame_normal,
        "frame_return": hoare.tactic_frame_return,
        "observe_normal": hoare.tactic_observe_normal,
        "infeasible": hoare.tactic_infeasible,
        "cases_pre": hoare.tactic_cases_pre,
        "guarded_return": hoare.tactic_guarded_return,
        "loop_annotate": hoare.tactic_annotate_loops,
    }
)

# The first obligation on these edges is the checked arithmetic budget.
ERROR_RULES = frozenset(("error_decomp", "rel_error_decomp"))
COMPOSITION_RULES = ERROR_RULES | {"symbolic_binade"}
DOMAIN_RULES = (PURE.keys() - {"loop_annotate", "guarded_return"}) | COMPOSITION_RULES
DOMAIN_RULES = frozenset(DOMAIN_RULES)


def derive(goal, rule, args, *, replay=False):
    """Return the canonical ordered premises. Never evaluate a proposal callback."""
    if not replay and rule not in DOMAIN_RULES:
        raise ValueError(f"unknown domain rule {rule}")
    if rule in ERROR_RULES:
        from veriplanner.decomp.coq_error_compose import (
            audit_composition,
            audit_rel_composition,
            error_premises,
        )

        if replay:
            inspect = audit_composition if rule == "error_decomp" else audit_rel_composition
            args = inspect(goal, args)
        return error_premises(goal, rule, args)
    if rule == "symbolic_binade":
        from veriplanner.decomp.tabular_assembly import binade_premises, tactic_symbolic_binade

        if replay:
            return tactic_symbolic_binade(goal, **args)
        return binade_premises(goal, args)
    if rule not in PURE:
        raise ValueError(f"unknown rule {rule}")
    children = PURE[rule](goal, **args)
    if rule == "consequence":
        sides, inner = children
        return (*sides, inner)
    return children
