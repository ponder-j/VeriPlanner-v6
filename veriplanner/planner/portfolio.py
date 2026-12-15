"""Resolve the full proof search space independently of source and examples."""

from veriplanner.defaults import DEFAULT_RULES
from veriplanner.defaults import DEFAULT_TOOLS as TOOLS
from veriplanner.tactics import bundled_recipes
from veriplanner.tactics.domain import bundled_names


def recipes(tools=TOOLS, rules=DEFAULT_RULES):
    """Resolve names now, so the exact choices are bound into the saved plan."""
    selected = {tool: list(names) for tool in tools if (names := bundled_recipes(tool))}
    if "domain" in rules:
        selected["domain"] = list(bundled_names())
    return selected
