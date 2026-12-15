"""Local proposal providers. The serialized part can only describe known rules.

The registry is used for planning, never imported from the plan itself. A
provider cannot supply a proof, a user-defined checker, or an arbitrary goal.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field
from threading import RLock


@dataclass(frozen=True)
class Application:
    """Apply a checked rule. None in a child position leaves it to the portfolio."""

    rule: str
    arguments: dict = field(default_factory=dict)
    children: tuple[Application | None, ...] = ()


@dataclass(frozen=True)
class DomainTactic:
    name: str
    version: str
    propose: Callable
    applicable: Callable | None
    enabled_by_default: bool = False

    def manifest(self):
        return {"name": self.name, "version": self.version}


_registry: dict[str, DomainTactic] = {}
_bundled: set[str] = set()
_lock = RLock()


def valid_manifest(data):
    return (
        type(data) is dict
        and set(data) == {"name", "version"}
        and type(data["name"]) is str
        and type(data["version"]) is str
        and re.fullmatch(r"[a-z][a-z0-9_.-]{0,63}", data["name"]) is not None
        and re.fullmatch(r"[0-9][a-zA-Z0-9_.-]{0,31}", data["version"]) is not None
    )


def register_domain_tactic(name, propose=None, *, version="1", applicable=None):
    """Register a planning callback directly or as a decorator. Opt in by name."""
    builtin_domain_tactics()  # Reserve built-in names before accepting a local provider.
    return _register(name, propose, version=version, applicable=applicable, bundled=False)


def _register(name, propose=None, *, version="1", applicable=None, enabled_by_default=False, bundled=True):
    if not valid_manifest({"name": name, "version": version}):
        raise ValueError("invalid domain tactic name or version")
    if applicable is not None and not callable(applicable):
        raise ValueError("applicable must be a predicate")

    def register(provider):
        if not callable(provider):
            raise ValueError("expected a proposal function")
        with _lock:
            if name in _registry:
                raise ValueError(f"duplicate domain tactic {name}")
            _registry[name] = DomainTactic(name, version, provider, applicable, enabled_by_default)
            if bundled:
                _bundled.add(name)
        return provider

    return register if propose is None else register(propose)


def builtin_domain_tactics():
    # Import built-ins lazily to keep the leaf backends independent.
    from . import angle_strategy, binade_strategy, error_strategies, scalar_strategy  # noqa: F401

    with _lock:
        return dict(_registry)


def bundled_names():
    """Names shipped with the application, excluding process-local plugins."""
    return tuple(name for name in builtin_domain_tactics() if name in _bundled)


def domain_tactics():
    from veriplanner.extensions import current_catalog

    return {**builtin_domain_tactics(), **current_catalog().strategies}


def available_domain_tactics(goal=None):
    return tuple(
        name
        for name, tactic in domain_tactics().items()
        if goal is None or tactic.applicable is None or tactic.applicable(goal)
    )
