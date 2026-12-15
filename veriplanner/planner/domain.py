"""Compile locally registered proposals to ordinary planner nodes and edges."""

from itertools import islice

from veriplanner.extensions import current_catalog
from veriplanner.kernel.inference import COMPOSITION_RULES
from veriplanner.rules.recipes import Expansion, expand_application
from veriplanner.support._c_source import Unsupported
from veriplanner.tactics.domain import Application, domain_tactics

MAX_PROPOSALS = 16


def selected_tactics(spec):
    if "domain" not in spec.rules:
        if "domain" in spec.tactics:
            raise ValueError("domain tactics require the domain rule")
        return ()
    registered = domain_tactics()
    defaults = tuple(t.name for t in registered.values() if t.enabled_by_default)
    names = spec.tactics.get("domain", defaults)
    if (
        not isinstance(names, (tuple, list))
        or (not names and not spec.hints.get("return_ranges"))
        or any(type(name) is not str or name not in registered for name in names)
        or len(names) != len(set(names))
    ):
        raise ValueError("expected distinct registered domain tactics")
    return tuple(registered[name] for name in names)


def requires_composition(node):
    return node.rule in COMPOSITION_RULES or any(
        requires_composition(c) for c in node.children if isinstance(c, Expansion)
    )


def candidates(goal, strategies, tools, reject):
    for strategy in strategies:
        try:
            if strategy.applicable is not None and not strategy.applicable(goal):
                continue
            items = strategy.propose(goal)
            if items is None:
                continue
            if isinstance(items, Application):
                items = (items,)
            proposals = list(islice(items, MAX_PROPOSALS + 1))
            if len(proposals) > MAX_PROPOSALS:
                raise ValueError("too many proposals from one domain tactic")
            for item in proposals:
                try:
                    checked = expand_application(goal, item)
                    if requires_composition(checked) and not any(
                        "coq-composition" in current_catalog().backend(t).capabilities for t in tools
                    ):
                        raise Unsupported(
                            "error composition requires coq-interval and its kernel checker"
                        )
                    yield strategy, checked
                except (Unsupported, ValueError, TypeError, ArithmeticError) as exc:
                    reject(strategy.name, str(exc))
        except (Unsupported, ValueError, TypeError, ArithmeticError) as exc:
            reject(strategy.name, str(exc))
