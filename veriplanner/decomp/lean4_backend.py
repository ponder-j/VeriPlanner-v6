"""Deterministic Lean certificates for pure logic and fixed-width C fragments."""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass

from veriplanner.support._c_source import Unsupported
from veriplanner.tactics import Recipe, recipe_for, recorded_recipe
from veriplanner.tactics.lean import render_lean
from veriplanner.translators import translate

from .lean4_worker import MODES, SCOPE, binding, command, trust_profile

HEADER = "import VeriPlannerPrelude\n\n"
FORBIDDEN = re.compile(r"\b(?:sorry|axiom|opaque|unsafe|extern|implemented_by|admit)\b")
ORDINARY = frozenset({"propext", "Classical.choice", "Quot.sound"})
NATIVE_AX = re.compile(r"certificate\._native\.bv_decide\.ax_[1-9][0-9]*")


@dataclass(frozen=True)
class LeanTask:
    mode: str
    source: str
    recipe: Recipe | None = None

    def __post_init__(self):
        if (
            self.mode not in MODES.values()
            or FORBIDDEN.search(self.source)
            or not self.source.startswith(HEADER)
        ):
            raise Unsupported("invalid Lean certificate or forbidden keyword")

    @property
    def body(self):
        return self.source.removeprefix(HEADER)


def _build_task(goal, tool, recipe):
    if tool not in MODES:
        raise Unsupported(f"unknown Lean tool {tool}")
    mode = MODES[tool]
    statement = translate(goal, tool)
    return LeanTask(mode, HEADER + render_lean(statement, goal, mode, recipe), recipe)


def lower_lean4(goal, tool="lean4"):
    return _build_task(goal, tool, recipe_for(tool, goal))


def _axioms_ok(mode, axioms, verified_lrat=None):
    """A name cannot authorize native reflection. Require the pinned worker's
    explicit recheck for exactly the certificate's native dependencies."""
    if (
        not isinstance(axioms, list)
        or not all(isinstance(a, str) for a in axioms)
        or len(axioms) != len(set(axioms))
    ):
        return False
    extra = [a for a in axioms if a not in ORDINARY]
    if not extra:
        return verified_lrat is None or verified_lrat == []
    return mode == "bv" and verified_lrat == extra and all(NATIVE_AX.fullmatch(a) for a in extra)


def execute_lean4(task, directory, pool, limit, *, cancel_event=None):
    directory.mkdir()
    (directory / "Goal.lean").write_bytes(task.source.encode())
    log = dict(
        mode=task.mode,
        kernel_scope=SCOPE,
        image=None,
        image_tag=None,
        worker_version=None,
        verdict="ERROR",
        wall_ms=0,
        command=[],
        axioms=[],
        diagnostic="",
    )
    try:
        params = {"cancel_event": cancel_event} if cancel_event is not None else {}
        result = pool.query(task.mode, task.body, max(1, int(limit * 1000)), **params)
        log.update(result)
        if log["verdict"] == "PROVED" and not _axioms_ok(
            task.mode, log["axioms"], log.get("verified_lrat")
        ):
            log.update(verdict="UNCLOSED", diagnostic="unapproved Lean axiom")
    except (TimeoutError, subprocess.TimeoutExpired) as exc:
        log.update(getattr(exc, "lean_execution", {}), verdict="TIMEOUT", diagnostic=str(exc))
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        log.update(getattr(exc, "lean_execution", {}), verdict="ERROR", diagnostic=str(exc))
    if task.recipe:
        log["tactic"] = task.recipe.manifest()
    (directory / "execution.json").write_bytes(json.dumps(log, indent=2).encode())
    return log["verdict"], log["diagnostic"]


def audit_lean4(goal, directory, log, tool=None):
    mode = log.get("mode")
    if mode not in MODES.values() or tool is not None and mode != MODES.get(tool):
        raise ValueError("Lean receipt mode mismatch")
    recorded = (directory / "Goal.lean").read_bytes()
    backend = "lean4-" + mode
    expected = _build_task(goal, backend, recorded_recipe(backend, log))
    if FORBIDDEN.search(recorded.decode()) or recorded != expected.source.encode():
        raise ValueError("Lean certificate differs from the source goal")
    spec, lock = binding()
    archived = lock.get("previous_worker")
    old = bool(archived and log.get("image") == archived["image_id"])
    expected_image = archived if old else lock
    if (
        log.get("verdict") != "PROVED"
        or log.get("kernel_scope") != SCOPE
        or log.get("image_tag") != expected_image.get("tag", spec["image"])
        or log.get("image") != expected_image["image_id"]
        or log.get("worker_version") != "VeriPlannerLeanWorker " + lock["toolchain"].split(":v")[1]
        or type(log.get("wall_ms")) is not int
        or log["wall_ms"] < 0
    ):
        raise ValueError("invalid Lean execution or image pin")
    if old and "verified_lrat" in log:
        raise ValueError("historical Lean image cannot recheck native reflection")
    if not _axioms_ok(mode, log.get("axioms"), log.get("verified_lrat")):
        raise ValueError("unapproved Lean axiom")
    if ("verified_lrat" in log or "trust_base" in log) and (
        log.get("trust_base") != trust_profile(spec, mode, log.get("verified_lrat"))
    ):
        raise ValueError("inconsistent Lean trust profile")
    argv = log.get("command")
    if not isinstance(argv, list) or "--name" not in argv or argv.index("--name") + 1 >= len(argv):
        raise ValueError("invalid Lean worker invocation")
    name = argv[argv.index("--name") + 1]
    if not isinstance(name, str) or not re.fullmatch(r"veriplanner-lean4-[0-9a-f]{32}", name):
        raise ValueError("invalid Lean worker name")
    if old:
        expected_argv = [
            "docker",
            "run",
            "--rm",
            "--init",
            "-i",
            "--network",
            "none",
            "--name",
            name,
            "--entrypoint",
            spec["bin"],
            archived["image_id"],
        ]
    else:
        expected_argv = command("docker", name, spec, lock["image_id"])
    if argv != expected_argv:
        raise ValueError("invalid Lean worker invocation")
