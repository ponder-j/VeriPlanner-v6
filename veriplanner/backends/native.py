"""Drive isolated WP, BMC and Gappa tools over translated inputs."""

from __future__ import annotations

import csv
import io
import json
import re
from copy import copy

from pycparser import c_ast as C

from veriplanner.decomp.musl_prep import walk
from veriplanner.extensions import Result
from veriplanner.kernel.coq import dependencies, monitored
from veriplanner.runtime.docker_runner import MountSpec
from veriplanner.runtime.qualifier import _check_properties, _wp_verdict
from veriplanner.support._c_source import (
    Unsupported,
    check_helper_call,
    contracted_helpers,
    fp_contract_pragmas,
    parse_units,
    standard_math_calls,
)
from veriplanner.translators.gappa import _bisection_hint

BMC = ("esbmc-bitwuzla", "esbmc-z3", "cbmc")
ROUTES = ("framac-wp", *BMC, "gappa")
GAPPA_BISECTIONS = (0, 8, 16)
GAPPA_UNSATISFIED = "some properties were not satisfied"


def wp_verdict(run, task, directory):
    output = run.stdout + "\n" + run.stderr
    if run.returncode in (125, 126, 127):
        return "ERROR"
    for line_text in output.splitlines():
        if (
            re.search(
                r"(?:warning|error):[^\n]*(?:unsupported|not supported|ignored annotation|unsound)",
                line_text,
                re.I,
            )
            and "Skipped RTE guards: unaligned pointers" not in line_text
            and "Skipped RTE guards: invalid function pointer calls" not in line_text
        ):
            return "UNSUPPORTED"
    if run.returncode:
        return "ERROR"
    summary = re.findall(r"^\[wp\]\s*Proved goals:\s*(\d+)\s*/\s*(\d+)\s*$", output, re.M)
    if len(summary) != 1:
        return "ERROR"
    goals = json.loads((directory / "goals.json").read_text(encoding="utf-8"))
    if not isinstance(goals, list) or not goals:
        return "ERROR"
    table = (directory / "properties.tsv").read_text(encoding="utf-8")
    for goal in goals:
        if (
            not isinstance(goal, dict)
            or goal.get("function") != task.name
            or type(goal.get("passed")) is not bool
            or type(goal.get("smoke")) is not bool
        ):
            return "ERROR"
        if goal.get("verdict") == "invalid" and not goal["smoke"]:
            return "ERROR"
    if task.target == "ensures":
        return _wp_verdict(goals, run.stdout, table, target=task.name).name
    # A fragment can finish at an assertion instead of an ensures clause.
    # Check the WP and kernel reports against every generated exit assertion.
    raw = [g for g in goals if not g["smoke"]]
    lines = {
        str(task.code.count("\n", 0, m.start()) + 1)
        for m in re.finditer(r"/\*@ assert vp_(?:normal|return|label_[A-Za-z_]\w*)_goal:", task.code)
    }
    if not lines or not raw:
        return "ERROR"
    for g in goals:
        if not g["passed"] or not g["smoke"] and g.get("verdict") != "valid":
            return "TIMEOUT" if g.get("verdict") in ("timeout", "stepout") else "UNKNOWN"
    proved, total = map(int, summary[0])
    shortcuts = {
        k: int(v) for k, v in re.findall(r"(?m)^[ \t]*(Terminating|Unreachable):\s*(\d+)\s*$", output)
    }
    if proved != total or total != len(goals) + sum(shortcuts.values()):
        return "ERROR"
    _check_properties(table, raw, shortcuts.get("Terminating", 0), shortcuts.get("Unreachable", 0))
    rows = [
        r
        for r in csv.DictReader(io.StringIO(table), delimiter="\t")
        if r["function"] == task.name and r["property kind"] != "precondition"
    ]
    if not lines <= {r.get("line") for r in rows if r["property kind"] == "user assertion"}:
        return "ERROR"
    return "PROVED" if all(r["status"] == "Valid" for r in rows) else "UNKNOWN"


def bmc_verdict(run):
    output = run.stdout + "\n" + run.stderr
    if run.returncode in (125, 126, 127):
        return "ERROR"
    if re.search(r"^(?:Timed out|TIMEOUT|Time limit exceeded)[.!]?\s*$", output, re.M):
        return "TIMEOUT"
    markers = re.findall(r"^VERIFICATION (SUCCESSFUL|FAILED|UNKNOWN)\s*$", output, re.M)
    if re.search(
        r"^(?:ERROR|WARNING):[^\n]*(?:unsupported|not supported|ignoring|no body)", output, re.I | re.M
    ):
        return "UNSUPPORTED"
    if markers == ["SUCCESSFUL"] and run.returncode == 0:
        return "PROVED"
    if markers == ["UNKNOWN"]:
        return "UNKNOWN"
    if markers == ["FAILED"]:
        properties = re.findall(r"Violated property:[^\n]*\n[^\n]*\n[ \t]*([^\n]+)", output, re.I)
        if properties and all(p.lower().startswith("unwinding assertion") for p in properties):
            return "UNKNOWN"
    # A concrete counterexample must never earn new-closure credit.
    return "ERROR"


def wp_command(task, timeout, *, goal_timeout=None):
    if re.search(r"\bextern\b", task.code):
        units = parse_units(task.code)
        unit = next((u for u in units if u.function.name == task.name), None)
        if unit is None:
            raise Unsupported("missing standalone WP target")
        externs = {
            d.name
            for d in unit.tree.ext
            if isinstance(d, C.Decl) and isinstance(d.type, C.FuncDecl) and d.storage == ["extern"]
        }
        externs.difference_update(u.function.name for u in units)
        calls = [
            n
            for n in walk(unit.function.ast.body)
            if isinstance(n, C.FuncCall) and isinstance(n.name, C.ID) and n.name.name in externs
        ]
        if calls:
            helpers = contracted_helpers(unit)
            math_calls = standard_math_calls(unit, helpers)
            for call in calls:
                if call not in math_calls:
                    check_helper_call(call, helpers)
    split = ["-wp-split", "-wp-split-conj"] if goal_timeout is not None else []
    return [
        "/work/input.c",
        "-machdep",
        "x86_64",
        "-wp-fct",
        task.name,
        "-wp-rte",
        "-wp-status-all",
        "-wp-prover",
        "z3",
        "-wp-timeout",
        str(goal_timeout if goal_timeout is not None else max(1, int(timeout))),
        *split,
        "-wp-cache",
        "none",
        "-wp-no-filter",
        "-wp-no-filter-init",
        "-wp-no-parasite",
        "-wp-report-json",
        "/work/goals.json",
        "-then",
        "-report",
        "-report-untried",
        "-report-specialized",
        "-report-csv",
        "/work/properties.tsv",
    ]


def bmc_command(tool, task=None):
    flags = (
        ["--trace", "--unwinding-assertions", "--signed-overflow-check"]
        if tool == "cbmc"
        else ["--overflow-check"]
    )
    if (
        tool.startswith("esbmc-")
        and task is not None
        and not task.fp_contract
        and fp_contract_pragmas(task.code)
    ):
        flags.extend(("-f", "fp-contract=off"))
    return ["--64", "--unwind", "64", *flags, "/work/harness.c"]


def run_native(translated, invocation):
    tool, directory, runner, timeout = (
        invocation.tool,
        invocation.directory,
        invocation.runner,
        invocation.timeout_s,
    )
    wp_goal_timeout = invocation.wp_goal_timeout
    task = translated.source
    certify = True
    directory.mkdir()
    source = directory / "input.c"
    source.write_bytes(task.code.encode())
    runs = []
    assumptions = None
    diagnostic = ""
    elapsed = 0.0
    verdict = "ERROR"
    bisect = 0

    def invoke(binding, args, active_runner=runner):
        nonlocal elapsed
        if elapsed >= timeout:
            raise TimeoutError("obligation budget exhausted")
        result = active_runner.run(
            binding, args, mounts=[MountSpec(directory, "/work", False)], timeout_s=timeout - elapsed
        )
        for stream, content in (("stdout", result.stdout), ("stderr", result.stderr)):
            (directory / f"{binding}.{stream}.log").write_bytes(content.encode("utf-8"))
        runs.append(
            dict(
                tool=binding,
                command=list(result.command),
                returncode=result.returncode,
                timed_out=result.timed_out,
                cancelled=result.cancelled,
                termination_confirmed=result.termination_confirmed,
                stdout=result.stdout,
                stderr=result.stderr,
                wall_s=result.wall_s,
                stdout_log=f"{binding}.stdout.log",
                stderr_log=f"{binding}.stderr.log",
            )
        )
        elapsed += result.wall_s
        if not result.termination_confirmed:
            raise ValueError("container termination unconfirmed")
        if result.timed_out or result.cancelled:
            raise TimeoutError(f"{binding} timed out")
        return result

    try:
        if tool == "framac-wp":
            args = wp_command(task, timeout, goal_timeout=wp_goal_timeout)
            verdict = wp_verdict(invoke(tool, args), task, directory)
            if verdict in ("UNKNOWN", "TIMEOUT"):
                goals = json.loads((directory / "goals.json").read_text(encoding="utf-8"))
                diagnostic = "\n".join(
                    f"{g.get('goal', g['property'])} at line {g.get('line', '?')}: {g.get('verdict')}"
                    for g in goals
                    if not g["passed"]
                )
        elif tool in BMC:
            (directory / "harness.c").write_bytes(translated.harness.encode())
            verdict = bmc_verdict(invoke(tool, bmc_command(tool, task)))
        elif tool == "gappa":
            gappa_runner = runner
            if hasattr(runner, "tools") and "gappa" in runner.tools:
                gappa_runner = copy(runner)
                gappa_img = runner.tools["gappa"]["image"]
                gappa_runner.tools = runner.tools.copy()
                if certify:
                    for checker in ("coqc", "coqchk"):
                        gappa_runner.tools[checker] = {**runner.tools[checker], "image": gappa_img}
                else:
                    gappa_runner.tools["gappa"] = {**runner.tools["gappa"], "default_args": []}
            args = ["/work/goal.g"] if certify else ["-Bnull", "/work/goal.g"]
            formula, inputs = translated.formula, translated.inputs
            for next_bisect in GAPPA_BISECTIONS if 1 <= len(inputs) <= 2 else (0,):
                if next_bisect:
                    if elapsed >= timeout:
                        break
                    # Keep the unsuccessful transcript alongside the winning chain.
                    (directory / "goal.g").rename(directory / f"goal.{bisect}.g")
                    for stream in ("stdout", "stderr"):
                        key = stream + "_log"
                        name = f"gappa.{bisect}.{stream}.log"
                        (directory / runs[-1][key]).rename(directory / name)
                        runs[-1][key] = name
                bisect = next_bisect
                script = formula + _bisection_hint(inputs, bisect)
                (directory / "goal.g").write_text(script, encoding="ascii")
                proof = invoke("gappa", args, gappa_runner)
                if proof.returncode != 1 or GAPPA_UNSATISFIED not in proof.stderr.lower():
                    break
            if proof.returncode:
                verdict = (
                    "UNKNOWN"
                    if (
                        GAPPA_UNSATISFIED in proof.stderr.lower()
                        or "no contradiction was found" in proof.stderr.lower()
                    )
                    else "ERROR"
                )
            elif not certify:
                verdict = "PROVED"
            elif proof.stdout.strip() and not re.search(
                r"\b(?:admit\w*|axiom\w*)\b", proof.stdout, re.I
            ):
                (directory / "Certificate.v").write_bytes(monitored(proof.stdout, gappa=True).encode())
                compiled = invoke("coqc", ["-Q", "/work", "", "/work/Certificate.v"], gappa_runner)
                if compiled.returncode == 0 and (directory / "Certificate.vo").is_file():
                    assumptions = dependencies(compiled.stdout)
                    checked = invoke(
                        "coqchk", ["-silent", "-Q", "/work", "", "Certificate"], gappa_runner
                    )
                    verdict = "PROVED" if checked.returncode == 0 else "ERROR"
        else:
            raise Unsupported(f"no C obligation adapter for {tool}")
    except TimeoutError as exc:
        verdict, diagnostic = "TIMEOUT", str(exc)
    except Unsupported as exc:
        verdict, diagnostic = "ERROR" if tool == "gappa" and not certify else "UNSUPPORTED", str(exc)
    except (OSError, ValueError, KeyError, TypeError, csv.Error) as exc:
        diagnostic = str(exc)
    log = directory / "execution.json"
    options = {"bisect": bisect, "assumptions": assumptions} if tool == "gappa" else {}
    log.write_text(
        json.dumps(
            dict(runs=runs, verdict=verdict, diagnostic=diagnostic, certify=certify, **options),
            ensure_ascii=False,
            indent=2,
        ),
        encoding="utf-8",
    )
    if verdict != "PROVED":
        output = "\n".join(r["stdout"] + "\n" + r["stderr"] for r in runs)
        diagnostic = (diagnostic + "\n" + output[-3000:]).strip() or verdict
    return Result(verdict, diagnostic)


def check_native(evidence):
    from types import SimpleNamespace

    from veriplanner.kernel.goals import _FORBIDDEN
    from veriplanner.translators import native
    from veriplanner.translators.gappa import _bisection_hint

    node, folder, log, r = evidence.node, evidence.folder, evidence.log, evidence.receipt
    if r.tool not in ROUTES:
        raise ValueError("unknown native tool binding")
    from veriplanner.extensions import Options

    translated = (native.bmc if r.tool in BMC else native.gappa if r.tool == "gappa" else native.wp)(
        node.goal, Options(r.tool)
    )
    task = translated.source
    if (
        log.get("certify") is not True
        or log.get("verdict") != "PROVED"
        or (folder / "input.c").read_bytes() != task.code.encode()
    ):
        raise ValueError("native evidence does not match the lowered C task")
    retries = ()
    if r.tool == "gappa":
        bisect = log.get("bisect", 0)
        if type(bisect) is not int or bisect not in GAPPA_BISECTIONS:
            raise ValueError("invalid Gappa bisection setting")
        retries = GAPPA_BISECTIONS[: GAPPA_BISECTIONS.index(bisect)]
        script = (folder / "goal.g").read_text("ascii")
        formula, inputs = translated.formula, translated.inputs
        if script != formula + _bisection_hint(inputs, bisect):
            raise ValueError("Gappa kernel certificate mismatch")
        if retries and not 1 <= len(inputs) <= 2:
            raise ValueError("Gappa bisection requires one or two bounded double inputs")
        for prior in retries:
            if (folder / f"goal.{prior}.g").read_text("ascii") != formula + _bisection_hint(
                inputs, prior
            ):
                raise ValueError("Gappa retry input mismatch")
    chain = ["gappa"] * (1 + len(retries)) + ["coqc", "coqchk"] if r.tool == "gappa" else [r.tool]
    runs = log["runs"]
    if [run["tool"] for run in runs] != chain:
        raise ValueError("incomplete native verifier chain")
    commands = dict(
        coqc=["-Q", "/work", "", "/work/Certificate.v"],
        coqchk=["-silent", "-Q", "/work", "", "Certificate"],
        gappa=["/work/goal.g"],
    )
    if r.tool in BMC:
        commands[r.tool] = bmc_command(r.tool, task)
    elif r.tool == "framac-wp":
        commands[r.tool] = wp_command(task, r.timeout_s, goal_timeout=r.wp_goal_timeout)
    for i, run in enumerate(runs):
        retry = i < len(retries)
        if (
            run["returncode"] != (1 if retry else 0)
            or not run["command"]
            or run.get("timed_out") is not False
            or run.get("cancelled") is not False
            or run.get("termination_confirmed") is not True
        ):
            raise ValueError("unsuccessful native invocation")
        if retry and GAPPA_UNSATISFIED not in run["stderr"].lower():
            raise ValueError("invalid Gappa retry")
        binding, argv = run["tool"], run["command"]
        args = commands[binding]
        from veriplanner.kernel.docker import check_invocation

        check_invocation(
            argv, folder, tool=binding, args=args, image_tool="gappa" if r.tool == "gappa" else None
        )
        for stream in ("stdout", "stderr"):
            base = f"gappa.{retries[i]}" if retry else run["tool"]
            name = base + "." + stream + ".log"
            if run[stream + "_log"] != name or (folder / name).read_bytes() != run[stream].encode():
                raise ValueError("native stream does not match execution log")
    first = SimpleNamespace(**runs[len(retries)])
    if r.tool in BMC:
        harness = (folder / "harness.c").read_bytes()
        if bmc_verdict(first) != "PROVED" or harness != translated.harness.encode():
            raise ValueError("BMC harness or verdict mismatch")
    elif r.tool == "framac-wp":
        if wp_verdict(first, task, folder) != "PROVED":
            raise ValueError("WP report does not close every property")
    else:
        if (
            not first.stdout.strip()
            or (folder / "Certificate.v").read_bytes() != monitored(first.stdout, gappa=True).encode()
            or dependencies(runs[-2]["stdout"]) != log.get("assumptions")
            or _FORBIDDEN.search(first.stdout)
            or not (folder / "Certificate.vo").stat().st_size
        ):
            raise ValueError("Gappa kernel certificate mismatch")
    return True
