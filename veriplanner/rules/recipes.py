"""Reconstruct domain strategy applications with checked, ordered Hoare rules."""

from __future__ import annotations

import json
from dataclasses import dataclass

from veriplanner.ir.proof import ProofRoute
from veriplanner.kernel.goals import DualExitGoal
from veriplanner.kernel.inference import COMPOSITION_RULES, DOMAIN_RULES, ERROR_RULES, derive
from veriplanner.tactics.domain import Application, valid_manifest


@dataclass(frozen=True)
class Expansion:
    goal: DualExitGoal
    rule: str
    arguments: dict
    children: tuple[Expansion | DualExitGoal, ...]


def expand_application(goal, application):
    """Build the entire proposal before changing the search graph."""
    count = 0

    def visit(g, item, ancestors):
        nonlocal count
        count += 1
        if count > 512 or len(ancestors) >= 40:
            raise ValueError("domain proposal exceeds the expansion limit")
        if g in ancestors:
            raise ValueError("a proof rule reproduced an ancestor")
        if not isinstance(item, Application) or not isinstance(item.rule, str):
            raise ValueError("expected a domain rule application")
        if (
            type(item.arguments) is not dict
            or not all(type(k) is str for k in item.arguments)
            or type(item.children) is not tuple
        ):
            raise ValueError("invalid domain arguments or child list")
        args = json.loads(json.dumps(item.arguments, allow_nan=False))
        goals = derive(g, item.rule, args)
        if not goals or item.children and len(item.children) != len(goals):
            raise ValueError("domain application has the wrong number of children")
        next_ancestors = ancestors | {g}
        if any(child in next_ancestors for child in goals):
            raise ValueError("a proof rule reproduced an ancestor")
        nested = item.children or (None,) * len(goals)
        children = tuple(
            child if sub is None else visit(child, sub, next_ancestors)
            for child, sub in zip(goals, nested, strict=True)
        )
        return Expansion(g, item.rule, args, children)

    return visit(goal, application, frozenset())


def action_route(target, application, premises, strategy):
    return ProofRoute(
        target,
        application.rule,
        premises,
        {"domain": strategy.manifest(), "params": application.arguments},
        tool="coq-compose" if application.rule in COMPOSITION_RULES else "",
        tactic=strategy.name,
    )


def parameters(route):
    """Check the data-only descriptor without consulting a plugin registry."""
    arg = route.arguments
    expected = "coq-compose" if route.action in COMPOSITION_RULES else ""
    if (
        set(arg) != {"domain", "params"}
        or not valid_manifest(arg["domain"])
        or arg["domain"]["name"] != route.tactic
        or type(arg["params"]) is not dict
        or route.tool != expected
        or route.action not in DOMAIN_RULES
    ):
        raise ValueError("invalid domain strategy binding")
    return arg["params"]


def bind_application(route, goal, children, node):
    args = parameters(route)
    if route.action == "symbolic_binade":
        from veriplanner.decomp.tabular_assembly import bind_binade

        bind_binade(goal, args, children, node)
    elif route.action in ERROR_RULES:
        from veriplanner.decomp.coq_error_compose import bind_error

        bind_error(goal, route.action, args, children, node)
    elif (
        node.tactic != route.action
        or node.arguments != args
        or node.children != children
        or node.receipt is not None
    ):
        raise ValueError("domain strategy does not bind its checked premises")
