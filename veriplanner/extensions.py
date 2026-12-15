"""Versioned, request-local extension catalog. No discovery from untrusted inputs.

Adding a translator or evidence checker enlarges the local trusted base. A
proposal provider merely describes applications of already checked rules.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field, replace
from functools import lru_cache
from math import isfinite
from pathlib import Path
from types import MappingProxyType
from typing import Any

from veriplanner.support._c_source import Unsupported as Unsupported


def _name(name, version):
    if not isinstance(name, str) or not re.fullmatch(r"[a-z][a-z0-9_.-]{0,63}", name):
        raise ValueError(f"invalid extension name: {name!r}")
    if not isinstance(version, str) or not re.fullmatch(r"[0-9][a-zA-Z0-9_.-]{0,31}", version):
        raise ValueError("invalid extension version")


@dataclass(frozen=True)
class Options:
    """Translation never receives an executor, budget handle, or output path."""

    tool: str
    planning: bool = False
    executing: bool = False
    oracle_config: Any = None
    max_points: int | None = None
    workers: int = 1
    wp_goal_timeout: int | None = None


@dataclass(frozen=True)
class Invocation:
    tool: str
    directory: Path
    runner: Any
    timeout_s: float
    wp_goal_timeout: int | None = None

    @property
    def cancel(self):
        return getattr(self.runner, "cancel", None)


@dataclass(frozen=True)
class Result:
    verdict: str
    diagnostic: str = ""
    # An external backend supplies a JSON certificate, persisted by the host.
    evidence: dict | None = None


@dataclass(frozen=True)
class Evidence:
    node: Any
    folder: Path
    log: dict
    replayed_smt: set | None = None

    @property
    def goal(self):
        return self.node.goal

    @property
    def receipt(self):
        return self.node.receipt


@dataclass(frozen=True)
class Translator:
    name: str
    lower: Callable
    version: str = "1"

    def __post_init__(self):
        _name(self.name, self.version)
        if not callable(self.lower):
            raise TypeError("a translator needs lower(goal, options)")


@dataclass(frozen=True)
class Checker:
    """An explicit trust decision. Check the original goal, never a supplied goal string."""

    name: str
    verify: Callable[[Evidence], bool]
    version: str = "1"

    def __post_init__(self):
        _name(self.name, self.version)
        if not callable(self.verify):
            raise TypeError("a trusted checker needs verify(evidence)")


@dataclass(frozen=True)
class Backend:
    name: str
    translator: str
    run: Callable
    checker: str
    version: str = "1"
    prior_s: float = 3.0
    # Optional pure proof-body renderer and per-session resource manager.
    render: Callable | None = None
    session: Callable | None = None
    logical_gate: bool = False
    tactic_family: str | None = None
    capabilities: frozenset[str] = frozenset()
    # For in-process extensions. Leave unset only when the runner handles admission.
    reservation: tuple[int, int] | None = None

    def __post_init__(self):
        _name(self.name, self.version)
        if not callable(self.run) or not isinstance(self.checker, str):
            raise TypeError("every backend needs run(task, invocation) and an independent checker name")
        if not isfinite(self.prior_s) or self.prior_s <= 0:
            raise ValueError("prior_s must be positive and finite")
        for callback in (self.render, self.session):
            if callback is not None and not callable(callback):
                raise TypeError("invalid backend hook")
        if self.reservation is not None:
            if (
                not isinstance(self.reservation, tuple)
                or len(self.reservation) != 2
                or any(type(n) is not int for n in self.reservation)
                or self.reservation[0] < 1
                or self.reservation[1] < 0
            ):
                raise ValueError("invalid reservation (CPU slots, MiB)")
        object.__setattr__(self, "capabilities", frozenset(self.capabilities))


@dataclass(frozen=True)
class Catalog:
    """Persistent snapshots. Extending one catalog never changes another request."""

    translators: Mapping[str, Translator] = field(default_factory=dict)
    checkers: Mapping[str, Checker] = field(default_factory=dict)
    backends: Mapping[str, Backend] = field(default_factory=dict)
    strategies: Mapping = field(default_factory=dict)
    recipes: Mapping = field(default_factory=dict)

    def __post_init__(self):
        for attr in ("translators", "checkers", "backends", "strategies", "recipes"):
            object.__setattr__(self, attr, MappingProxyType(dict(getattr(self, attr))))

    def _add(self, attr, key, item):
        items = getattr(self, attr)
        if key in items:
            raise ValueError(f"duplicate {attr} registration: {key}")
        return replace(self, **{attr: {**items, key: item}})

    def with_translator(self, translator: Translator):
        if not isinstance(translator, Translator):
            raise TypeError("expected a Translator")
        return self._add("translators", translator.name, translator)

    def trust_checker(self, checker: Checker):
        if not isinstance(checker, Checker):
            raise TypeError("expected a Checker")
        return self._add("checkers", checker.name, checker)

    def with_backend(self, backend: Backend):
        if not isinstance(backend, Backend):
            raise TypeError("expected a Backend")
        if backend.checker not in self.checkers:
            raise ValueError(f"unknown evidence checker {backend.checker}")
        if backend.translator not in self.translators:
            raise ValueError(f"unknown translator {backend.translator}")
        return self._add("backends", backend.name, backend)

    def with_strategy(self, name, propose, *, version="1", applicable=None, enabled_by_default=False):
        from veriplanner.tactics.domain import DomainTactic, builtin_domain_tactics

        _name(name, version)
        if name in builtin_domain_tactics():
            raise ValueError(f"duplicate domain tactic {name}")
        if not callable(propose) or applicable is not None and not callable(applicable):
            raise TypeError("invalid strategy hooks")
        return self._add(
            "strategies", name, DomainTactic(name, version, propose, applicable, enabled_by_default)
        )

    def with_recipe(self, tool, name, steps, *, version="1", applicable=None, lemma=None, profile=None):
        from veriplanner.tactics import Recipe, registered_recipes

        backend = self.backend(tool)
        family = backend.tactic_family
        if not family or isinstance(steps, str) or (applicable is not None and not callable(applicable)):
            raise ValueError("invalid tactic family, steps or applicability predicate")
        if (family, name) in registered_recipes():
            raise ValueError(f"duplicate recipe {family}/{name}")
        recipe = Recipe(name, version, tuple(steps), lemma, profile=profile).validate(family)
        return self._add("recipes", (family, name), (recipe, applicable))

    def backend(self, name):
        try:
            return self.backends[name]
        except KeyError as exc:
            raise Unsupported(f"unknown verifier {name}") from exc

    def translate(self, goal, tool, **options):
        backend = self.backend(tool)
        return self.translators[backend.translator].lower(goal, Options(tool, **options))

    def manifest(self, tool):
        b = self.backend(tool)
        t = self.translators[b.translator]
        return {
            "backend": b.name,
            "version": b.version,
            "checker": b.checker,
            "checker_version": self.checkers[b.checker].version,
            "translator": t.name,
            "translator_version": t.version,
        }

    @contextmanager
    def activate(self):
        builtin = default_catalog()
        for attr in ("translators", "checkers", "backends"):
            if any(getattr(self, attr).get(k) is not v for k, v in getattr(builtin, attr).items()):
                raise ValueError("cannot replace a built-in translation or audit binding")
        token = _current.set(self)
        try:
            yield self
        finally:
            _current.reset(token)


_current: ContextVar[Catalog | None] = ContextVar("veriplanner_catalog", default=None)


@lru_cache(maxsize=1)
def default_catalog():
    from veriplanner.backends.builtin import install

    return install(Catalog())


def current_catalog():
    return _current.get() or default_catalog()


def load_extension(catalog, path):
    """Execute an explicitly selected trusted local Python file, never a JSON field."""
    import runpy

    path = Path(path).resolve(strict=True)
    if path.suffix != ".py" or not path.is_file():
        raise ValueError("expected a local Python extension file")
    factory = runpy.run_path(str(path)).get("extend")
    if not callable(factory):
        raise ValueError(f"{path.name} must export extend(catalog)")
    extended = factory(catalog)
    if not isinstance(extended, Catalog):
        raise TypeError("extend() must return a Catalog")
    return extended
