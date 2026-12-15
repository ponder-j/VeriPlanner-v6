"""Build, execute and audit Coq tasks. Translation and tactic selection are independent."""
from __future__ import annotations

import json
import re
from copy import copy
from dataclasses import dataclass
from time import monotonic

from veriplanner.decomp.musl_prep import tools_config
from veriplanner.ir import sha256_bytes
from veriplanner.kernel.coq import dependencies, monitored
from veriplanner.kernel.docker import check_invocation, pinned_image
from veriplanner.runtime.docker_runner import MountSpec
from veriplanner.support._c_source import Unsupported
from veriplanner.tactics import Recipe, recipe_for, recorded_recipe
from veriplanner.tactics.coq import _ADAPTIVE_PROFILES, prefer_bisection, render_coq
from veriplanner.translators.coq import normalize_interval_goal, translate_coq

TOOL = "coq-interval"


@dataclass(frozen=True)
class CoqTask:
    source: str
    attempts: tuple["CoqTask", ...] = ()
    profile: str | None = None
    recipe: Recipe | None = None

    def __post_init__(self):
        selected = getattr(self.recipe, "profile", None)
        if selected is not None and (self.profile != selected or self.attempts):
            raise ValueError("explicit CoqInterval profile requires exactly one matching task")
        if re.search(r"\b(?:admit\w*|axiom\w*|variables?|context|parameter\w*|hypothes[ie]s|conjecture\w*|"
                     r"declare\s+ml\s+module|load)\b",self.source,re.I):
            raise Unsupported("external proof directives are forbidden in generated Coq tasks")


# A fraction of the original timeout, not a failure to be charged
# against the next candidate. The final generic script gets the remainder.
_PROFILE_SHARES = {"fast": .11, "light": .22, "taylor": .48, "bisect": .36, "deep": 1.0}


def lower_coq_interval(goal, *, legacy_tactics=False, bisect_reduced=False, split_midpoint=True,
                       profile=None, analytic_extensions=True):
    return _lower_coq_interval(goal, legacy_tactics=legacy_tactics, bisect_reduced=bisect_reduced,
                               split_midpoint=split_midpoint, profile=profile,
                               analytic_extensions=analytic_extensions, recipe=recipe_for(TOOL, goal))


def _lower_coq_interval(goal, *, recipe=None, **options):
    statement = translate_coq(goal)
    return _render_task(statement, recipe, bisect_first=prefer_bisection(goal, statement), **options)


def _render_task(statement, recipe=None, *, bisect_first=False, **options):
    source, profiles = render_coq(statement, recipe, bisect_first=bisect_first, **options)
    attempts = tuple(
        CoqTask(render_coq(statement, profile=p, bisect_first=bisect_first,
                           analytic_extensions=options.get("analytic_extensions", True))[0],
                profile=p)
        for p in profiles
    )
    profile = getattr(recipe, "profile", None) or options.get("profile")
    return CoqTask(source, attempts, profile, recipe)


def execute_coq_interval(task, directory, runner, limit):
    start = monotonic()
    directory.mkdir()
    source = directory/"IntervalGoal.v"
    source.write_bytes(task.source.encode())
    spec = tools_config()["tools"][TOOL]
    image = pinned_image(spec["image"])
    active = copy(runner)
    if hasattr(active,"tools"):
        active.tools = {**active.tools,TOOL:{**active.tools[TOOL],"image":image},
                        "coqchk":{**active.tools["coqchk"],"image":image}}
    binary = directory/"IntervalGoal.vo"

    def run(name, args, seconds):
        began = monotonic()
        r = active.run(name,args,mounts=[MountSpec(directory,"/work",False)],timeout_s=seconds)
        for stream in ("stdout","stderr"):
            (directory/f"{name}.{stream}.log").write_bytes(getattr(r,stream).encode())
        return dict(tool=name, command=list(r.command), returncode=r.returncode, timed_out=r.timed_out,
                    wall_s=monotonic()-began, profile=candidate.profile or "default",
                    cancelled=r.cancelled, termination_confirmed=r.termination_confirmed)

    def succeeded(run):
        return (run["returncode"] == 0 and not run["timed_out"] and not run["cancelled"]
                and run["termination_confirmed"])

    def remaining():
        return limit - (monotonic() - start)

    attempts = task.attempts
    preferred = getattr(getattr(runner, "budget", None), "preferred_coq", ())
    history_first = False
    if preferred and len(attempts) > 1:
        ranked = sorted(attempts, key=lambda c: sha256_bytes(c.source.encode()) not in preferred)
        history_first = ranked[0] is not attempts[0]
        attempts = ranked
    candidates = (*attempts, task)
    failed, runs, assumptions = [], [], None
    for i, candidate in enumerate(candidates):
        if remaining() <= 0:
            break
        source.write_bytes(monitored(candidate.source).encode())
        binary.unlink(missing_ok=True)
        seconds = remaining()
        if task.attempts:
            # Leave time for coqchk. Keep a slow early tactic from consuming
            # the time available for the higher-degree profiles.
            seconds -= min(5, limit / 4)
            if i < len(candidates) - 1:
                share = _PROFILE_SHARES.get(candidate.profile, 1 / len(task.attempts))
                seconds = min(seconds, max(3, limit * share))
        if seconds <= 0:
            break
        checked = run(TOOL, ["-Q","/work","","/work/IntervalGoal.v"], seconds)
        runs = [checked]
        if succeeded(checked):
            try:
                if not monitored(candidate.source).endswith(".\n") or "Print Assumptions" not in monitored(candidate.source):
                    raise ValueError("missing theorem declaration")
                assumptions = dependencies((directory / "coq-interval.stdout.log").read_text(encoding="utf-8"))
            except ValueError as exc:
                (directory / "execution.json").write_text(json.dumps(dict(verdict="ERROR",runs=runs,diagnostic=str(exc))),encoding="utf-8")
                return "ERROR", str(exc)
            if binary.is_file() and remaining() > 0:
                runs.append(run("coqchk", ["-silent","-Q","/work","","-norec","IntervalGoal"], remaining()))
            break
        if checked["cancelled"] or not checked["termination_confirmed"] or i == len(candidates) - 1:
            break
        failed.append(checked)
        (directory/f"attempt-{i}.v").write_bytes(source.read_bytes())
        for stream in ("stdout", "stderr"):
            previous = directory/f"{TOOL}.{stream}.log"
            (directory/f"attempt-{i}.{stream}.log").write_bytes(previous.read_bytes())

    proved = len(runs) == 2 and all(succeeded(r) for r in runs) and binary.is_file()
    verdict = ("PROVED" if proved else "TIMEOUT"
               if not runs or runs[-1]["timed_out"] or remaining() <= 0 else "UNCLOSED")
    (directory/"execution.json").write_text(json.dumps(dict(verdict=verdict,runs=runs,image=image,
        image_tag=spec["image"],assumptions=assumptions,kernel_scope="target-module-with-pinned-imports",attempts=failed,
        history_first=history_first, wall_s=monotonic()-start,
        **({"tactic": task.recipe.manifest()} if task.recipe else {})),
        indent=2),encoding="utf-8")
    return verdict, "" if proved or not runs else (directory/f"{runs[-1]['tool']}.stderr.log").read_text(encoding="utf-8")[-3000:]


def audit_coq_interval(goal, directory, log):
    recorded = (directory/"IntervalGoal.v").read_bytes()
    recipe = recorded_recipe(TOOL, log)
    if recipe:
        audit_coq_task(_lower_coq_interval(goal, recipe=recipe), directory, log)
        return
    profiles = (
        *({"profile": p} for p in _ADAPTIVE_PROFILES),
        {},
        {"bisect_reduced": True},
        {"bisect_reduced": True, "split_midpoint": False},
        {"legacy_tactics": True},
    )
    variants = (*profiles, *(p | {"analytic_extensions": False} for p in profiles))
    normalized = normalize_interval_goal(goal)
    for target in (goal,) if normalized == goal else (normalized, goal):
        try:
            statement = translate_coq(target, normalize=False)
        except Unsupported:
            continue
        # Rebuild from the source under the selected proof strategy, never the
        # context of a concurrent verifier. Old scripts may omit the fast path.
        variants_to_check = [False]
        if target == normalized and prefer_bisection(goal, statement):
            variants_to_check.insert(0, True)
        for first in variants_to_check:
            for options in (*variants, *(p | {"archived_exp": True} for p in variants)):
                try:
                    expected = _render_task(statement, bisect_first=first, **options)
                except Unsupported:
                    continue
                if recorded == monitored(expected.source).encode():
                    audit_coq_task(expected, directory, log)
                    return
    raise ValueError("CoqInterval proof does not match any lowering of the source implication")


def audit_coq_task(expected, directory, log):
    binary = directory/"IntervalGoal.vo"
    if recorded_recipe(TOOL, log) != expected.recipe:
        raise ValueError("CoqInterval tactic receipt mismatch")
    if (log.get("verdict")!="PROVED" or (directory/"IntervalGoal.v").read_bytes()!=monitored(expected.source).encode()
            or not binary.is_file() or not binary.stat().st_size):
        raise ValueError("CoqInterval proof does not match the source implication")
    if [r["tool"] for r in log["runs"]] != [TOOL,"coqchk"]:
        raise ValueError("incomplete CoqInterval kernel-check chain")
    profile = getattr(expected.recipe, "profile", None)
    if profile is not None and (
        log.get("attempts") != [] or log.get("history_first") is not False
        or any(run.get("profile") != profile for run in log["runs"])
    ):
        raise ValueError("CoqInterval profile does not match its execution record")
    tools = tools_config()["tools"]
    if (log.get("image_tag")!=tools[TOOL]["image"] or
            log.get("image") != pinned_image(tools[TOOL]["image"]) or
            log.get("kernel_scope")!="target-module-with-pinned-imports"):
        raise ValueError("CoqInterval dependency image or kernel scope is not pinned")
    for r,args in zip(log["runs"], (["-Q","/work","","/work/IntervalGoal.v"],
                                    ["-silent","-Q","/work","","-norec","IntervalGoal"])):
        if (r["returncode"] != 0 or r["timed_out"] is not False or r["cancelled"] is not False
                or r["termination_confirmed"] is not True):
            raise ValueError("CoqInterval audited invocation mismatch")
        check_invocation(r["command"],directory,tool=r["tool"],args=args,image_tool=TOOL)
    if (monitored(expected.source) == expected.source or
            dependencies((directory/"coq-interval.stdout.log").read_text(encoding="utf-8")) != log.get("assumptions")):
        raise ValueError("Coq assumption receipt mismatch")
