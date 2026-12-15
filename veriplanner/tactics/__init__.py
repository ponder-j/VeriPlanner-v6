"""Register goal-specific proof strategies without giving them control over theorem text.

Registration is local to this Python process. Only the proof recipes are serialized,
never Python callbacks. A replay checks a recipe against a closed set of primitives.
"""

import re
from collections.abc import Callable
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, replace
from threading import RLock
from types import MappingProxyType

from .domain import Application as Application
from .domain import available_domain_tactics as available_domain_tactics
from .domain import register_domain_tactic as register_domain_tactic
from .lean_lemmas import template

_REAL = {
    "assumption",
    "rfl",
    "ring",
    "ring_nf",
    "linarith",
    "nlinarith",
    "positivity",
    "grind",
    "aesop",
    "omega",
    "simp",
    "norm_num",
    "decide",
}
_PRIMITIVES = {
    "lean4-real": _REAL,
    "lean4-scaling": _REAL,
    "lean4-asymptotic": _REAL,
    "lean4-bv": {"bv_decide", "decide", "rfl", "simp", "assumption", "grind"},
    "coq-interval": {
        "assumption",
        "reflexivity",
        "lra",
        "nra",
        "ring",
        "field",
        "interval",
        "interval with (i_prec 130)",
        "auto",
        "tauto",
        "easy",
    },
}
# Stable public names. The Coq renderer owns each version's numerical settings.
_COQ_PROFILES = ("fast", "light", "taylor", "bisect", "deep")
_REAL = frozenset(_REAL)
_PRIMITIVES = MappingProxyType({k: frozenset(v) for k,v in _PRIMITIVES.items()})
_selected = ContextVar("current_tactic", default=MappingProxyType({}))
_lock = RLock()


def _canonical(tool):
    return "lean4-real" if tool == "lean4" else tool


@dataclass(frozen=True)
class Recipe:
    """Ordered alternatives. Every branch must close the entire goal."""

    name: str
    version: str
    steps: tuple[str, ...]
    lemma: str | None = None
    applications: tuple = ()
    profile: str | None = None

    def validate(self, tool):
        if (
            type(self.name) is not str
            or self.name == "default"
            or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]{0,63}", self.name)
            or type(self.version) is not str
            or not re.fullmatch(r"[0-9][A-Za-z0-9_.-]{0,31}", self.version)
        ):
            raise ValueError("invalid tactic name or version")
        if self.profile is not None:
            if (
                tool != "coq-interval"
                or type(self.profile) is not str
                or self.profile not in _COQ_PROFILES
                or self.name != f"profile_{self.profile}"
                or self.version != "1"
                or self.steps
                or self.lemma is not None
                or self.applications
            ):
                raise ValueError("invalid CoqInterval profile or version")
            return self
        allowed = _PRIMITIVES.get(_canonical(tool), ())
        if not 1 <= len(self.steps) <= 16 or any(
            type(s) is not str or s not in allowed for s in self.steps
        ):
            raise ValueError(f"invalid tactic primitive for {tool}")
        if self.lemma is not None:
            template(_canonical(tool), self.lemma, self.version)
            if self.steps != ("bv_decide",):
                raise ValueError("a Lean BV lemma must finish with bv_decide")
        elif self.applications:
            raise ValueError("unexpected lemma arguments")
        return self

    def bind(self, tool, statement):
        """Materialize argument positions for this particular translated obligation."""
        if self.lemma is None:
            return self
        from veriplanner.support._c_source import Unsupported

        applications = template(_canonical(tool), self.lemma, self.version).discover(statement)
        if not applications:
            raise Unsupported(f"tactic {self.name} is inapplicable to this bit-vector statement")
        return replace(self, applications=applications)

    def manifest(self):
        data = {"name": self.name, "version": self.version, "steps": list(self.steps)}
        if self.profile is not None:
            data["profile"] = self.profile
        if self.lemma is not None:
            if not self.applications:
                raise ValueError("bind the lemma to a goal before recording it")
            data.update(lemma=self.lemma, applications=[a.manifest() for a in self.applications])
        return data

    @property
    def stamp(self):
        return f"tactic {self.name} v{self.version}"


_registry: dict[tuple[str, str], tuple[Recipe, Callable | None]] = {}


def register_tactic(tool, name, steps, *, version="1", applicable=None, lemma=None, profile=None):
    """Add an ordered portfolio of existing tactics, optionally scoped to certain goals.

    The optional applicable(goal) hook only guides search. It never supplies a proof.
    A lemma selects a reviewed, versioned template. Its arguments are inferred from
    the translator output, with no user-provided Lean text or argument overrides.
    An explicit Coq profile selects a single canonical script instead of a list of steps.
    """
    tool = _canonical(tool)
    if isinstance(steps, str) or (applicable is not None and not callable(applicable)):
        raise ValueError("expected a sequence of tactic names and an optional predicate")
    plan = Recipe(name, version, tuple(steps), lemma, profile=profile).validate(tool)
    with _lock:
        if (tool, name) in _registry:
            raise ValueError(f"duplicate tactic {tool}/{name}")
        _registry[tool, name] = plan, applicable
    return plan


def registered_recipes():
    with _lock:
        return dict(_registry)


def _recipes():
    from veriplanner.extensions import current_catalog
    return {**registered_recipes(), **current_catalog().recipes}


def available_tactics(tool, goal=None):
    """Return strategies for this backend, filtering out unsupported translations."""
    tool = _canonical(tool)
    if tool not in _PRIMITIVES:
        return ()
    if goal is not None:
        from veriplanner.support._c_source import Unsupported
        from veriplanner.translators import translate

        try:
            statement = translate(goal, tool)
        except Unsupported:
            return ()
    entries = tuple(_recipes().items())
    names = ["default"]
    for (backend, name), (recipe, applies) in entries:
        if backend != tool:
            continue
        if goal is not None:
            if applies is not None and not applies(goal):
                continue
            try:
                recipe.bind(tool, statement)
            except Unsupported:
                continue
        names.append(name)
    return tuple(names)


def selected_tactic(tool):
    return _selected.get().get(_canonical(tool), "default")


@contextmanager
def use_tactic(tool, name):
    """Bind one strategy inside the executing worker, restoring it even on failure."""
    tool = _canonical(tool)
    if name != "default" and (tool, name) not in _recipes():
        raise ValueError(f"unknown tactic {tool}/{name}")
    token = _selected.set(MappingProxyType({**_selected.get(), tool:name}))
    try:
        yield
    finally:
        _selected.reset(token)


def recipe_for(tool, goal, *, statement=None):
    from veriplanner.support._c_source import Unsupported

    name = selected_tactic(tool)
    if name == "default":
        return None
    recipe, applies = _recipes()[_canonical(tool), name]
    if applies is not None and not applies(goal):
        raise Unsupported(f"tactic {name} is inapplicable")
    if recipe.lemma is not None:
        from veriplanner.translators import translate

        return recipe.bind(tool, statement if statement is not None else translate(goal, tool))
    return recipe


def recorded_recipe(tool, log):
    """Replay offline without importing any tactic plugin or trusting its predicate."""
    if "tactic" not in log:
        return None
    value = log["tactic"]
    basic = {"name", "version", "steps"}
    if (
        not isinstance(value, dict)
        or set(value) not in (basic, basic | {"lemma", "applications"}, basic | {"profile"})
        or ("profile" in value and type(value["profile"]) is not str)
        or not isinstance(value["steps"], list)
    ):
        raise ValueError("invalid tactic receipt")
    recipe = Recipe(
        value["name"],
        value["version"],
        tuple(value["steps"]),
        value.get("lemma"),
        profile=value.get("profile"),
    ).validate(tool)
    if "lemma" in value:
        scheme = template(_canonical(tool), recipe.lemma, recipe.version)
        if not isinstance(value["applications"], list) or not value["applications"]:
            raise ValueError("invalid Lean lemma applications")
        recipe = replace(recipe, applications=tuple(scheme.read(a) for a in value["applications"]))
    return recipe


for _tool in ("lean4-real", "lean4-scaling", "lean4-asymptotic"):
    register_tactic(_tool, "algebra", ("assumption", "rfl", "ring", "linarith", "nlinarith"))
register_tactic("lean4-bv", "bv_decide", ("bv_decide",))
register_tactic("lean4-bv", "mul_shift_div", ("bv_decide",), lemma="u32_mul_shift_div", version="1")
register_tactic("coq-interval", "arithmetic", ("assumption", "lra", "nra", "ring"))
register_tactic("coq-interval", "interval", ("interval", "interval with (i_prec 130)"))
for _profile in _COQ_PROFILES:
    register_tactic("coq-interval", f"profile_{_profile}", (), profile=_profile)


# An imported plugin can opt in by name but cannot extend the public web pool.
_BUILTIN_RECIPES = tuple(_registry)


def bundled_recipes(tool):
    backend = _canonical(tool)
    names = [name for key, name in _BUILTIN_RECIPES if key == backend]
    return ("default", *names) if names else ()
