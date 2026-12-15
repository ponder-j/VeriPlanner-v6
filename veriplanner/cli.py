"""A thin CLI. Plans, runs and benchmarks call the same verification API."""

import argparse
import json
from pathlib import Path

from veriplanner.defaults import DEFAULT_RULES, DEFAULT_TOOLS
from veriplanner.engine import plan, replay, run, verify
from veriplanner.engine.benchmark import BENCHMARK_POLICIES, benchmark
from veriplanner.extensions import current_catalog, load_extension
from veriplanner.planner.portfolio import recipes
from veriplanner.scheduler.policy import POLICIES


def parser():
    cli = argparse.ArgumentParser(prog="veriplanner", description="Plan and replay C/ACSL verification")
    cli.add_argument(
        "--plugin",
        action="append",
        type=Path,
        default=[],
        help="explicitly load a trusted local Python extension before the command",
    )
    commands = cli.add_subparsers(dest="cmd", required=True)
    for name in ("verify", "plan", "run", "benchmark"):
        cmd = commands.add_parser(name)
        cmd.add_argument({"benchmark": "suite", "run": "candidate"}.get(name, "source"), type=Path)
        cmd.add_argument(
            "--out",
            type=Path,
            required=name == "plan",
            help="plan JSON file for plan, otherwise parent of a fresh run",
        )
        cmd.add_argument("--budget-s", type=float, default=60)
        cmd.add_argument("--max-slots", type=int, help="defaults to Docker logical CPUs")
        cmd.add_argument("--max-mem-mb", type=int, help="defaults to Docker memory in MiB")
        if name != "plan":
            cmd.add_argument(
                "--cost-profile",
                type=Path,
                help="held-out cost profile for calibrated scheduling policies",
            )
            cmd.add_argument("--family", help="program family for held-out validation")
            cmd.add_argument(
                "--speculate",
                action="store_true",
                help="try one bounded alternative immediately instead of waiting for a slow primary",
            )
            cmd.add_argument("--no-z3-first", action="store_false", dest="z3_first")
            cmd.add_argument("--max-points", type=int, default=1 << 25)
            if name == "benchmark":
                cmd.add_argument("--schedulers", choices=BENCHMARK_POLICIES, nargs="+", default=POLICIES)
                cmd.add_argument(
                    "--repeat",
                    type=int,
                    default=1,
                    help="rounds per case, rotating scheduler order on the same frozen plan",
                )
            else:
                cmd.add_argument(
                    "--scheduler",
                    choices=BENCHMARK_POLICIES,
                    help="default: auto (adaptive with a supplied cost profile or speculation)",
                )
        if name != "run":
            cmd.add_argument(
                "--tools",
                nargs="+",
                default=argparse.SUPPRESS,
                help="limit leaf backends (default: all public tools, independent of rules and tactics)",
            )
            cmd.add_argument("--rules", choices=DEFAULT_RULES, nargs="+", default=argparse.SUPPRESS)
            if name != "benchmark":
                cmd.add_argument(
                    "--all-tactics",
                    action="store_true",
                    help="offer every bundled recipe for the allowed tools and rules",
                )
            cmd.add_argument(
                "--tactic",
                action="append",
                metavar="TOOL=NAME",
                help="select a domain proposal or backend proof recipe, e.g. domain=error.rounding (repeatable)",
            )
        if name in ("verify", "plan"):
            cmd.add_argument(
                "--function",
                "--entry",
                dest="functions",
                action="append",
                default=[],
                help="can be repeated to request several roots",
            )
            cmd.add_argument("--cil", action="store_true")
            cmd.add_argument(
                "--extra-source", type=Path, dest="extra_sources", action="append", default=[]
            )
            cmd.add_argument(
                "--modular", action="store_true", help="verify callees before callers via CIL"
            )
            cmd.add_argument("--hints", type=Path)
    commands.add_parser("doctor", help="check all verifier images and executables")
    train = commands.add_parser("calibrate", help="fit a cost profile from frozen benchmark events")
    train.add_argument("batch", type=Path)
    train.add_argument("--family", required=True)
    train.add_argument(
        "--contextual", action="store_true", help="estimate costs on similar operation counts"
    )
    train.add_argument(
        "--failure-aware",
        action="store_true",
        help="include terminal failed search time in a contextual profile",
    )
    train.add_argument("--out", type=Path, required=True)
    commands.add_parser("tactics", help="list available domain strategies and backend tactics")
    audit = commands.add_parser("replay")
    audit.add_argument("--run-dir", type=Path, required=True)
    audit.add_argument("--source", type=Path)
    explain = commands.add_parser("explain", help="summarize a saved run as Markdown")
    explain.add_argument("--run-dir", type=Path, required=True)
    server = commands.add_parser("serve")
    server.add_argument("--port", type=int, default=8765)
    return cli


def main(argv=None):
    options = vars(parser().parse_args(argv))
    try:
        catalog = current_catalog()
        plugins = options.pop("plugin")
        if plugins and options["cmd"] == "serve":
            raise ValueError("the web service uses the built-in catalog only")
        for plugin in plugins:
            catalog = load_extension(catalog, plugin)
        with catalog.activate():
            return _command(options, argv)
    except (OSError, TypeError, ValueError, RuntimeError, ImportError) as exc:
        print(json.dumps({"audit_ok": False, "error": str(exc)}, ensure_ascii=False))
        return 2


def _command(options, argv):
    name = options.pop("cmd")
    try:
        if options.pop("all_tactics", False):
            if options.get("tactic"):
                raise ValueError("choose --all-tactics or specific --tactic options")
            options["tactics"] = recipes(
                options.get("tools", DEFAULT_TOOLS), options.get("rules", DEFAULT_RULES)
            )
        for value in options.pop("tactic", None) or []:
            tool, recipe = value.split("=", 1)
            options.setdefault("tactics", {}).setdefault(tool, []).append(recipe)
        if name == "calibrate":
            from veriplanner.planner.calibration import calibrate

            print(json.dumps(calibrate(**options), indent=2))
            return 0
        if name == "doctor":
            from veriplanner.runtime.docker_runner import DockerRunner

            status = DockerRunner().doctor()
            print(json.dumps(status, indent=2))
            return int(not status["ok"])
        if name == "tactics":
            from veriplanner.tactics import available_tactics
            from veriplanner.tactics.domain import domain_tactics

            result = {
                "portfolio": {
                    "tools": DEFAULT_TOOLS,
                    "rules": DEFAULT_RULES,
                    "recipes": recipes(),
                    "scheduler": "auto",
                },
                "domain": [
                    t.manifest() | {"enabled_by_default": t.enabled_by_default}
                    for t in domain_tactics().values()
                ],
                "backends": {
                    tool: available_tactics(tool) or ("default",) for tool in current_catalog().backends
                },
                "bindings": [current_catalog().manifest(tool) for tool in current_catalog().backends],
            }
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 0
        if name == "serve":
            import uvicorn

            uvicorn.run("veriplanner.web.server:create_app", factory=True, host="127.0.0.1", **options)
            return 0
        if name == "explain":
            import sys

            from veriplanner.engine.explain import explain

            if sys.platform == "win32" and argv is None and hasattr(sys.stdout, "reconfigure"):
                sys.stdout.reconfigure(encoding="utf-8")
            print(explain(options["run_dir"]))
            return 0
        if name == "plan":
            destination = options.pop("out")
            if destination.exists():
                raise FileExistsError(f"plan destination already exists: {destination}")
            graph = plan(out=destination.parent, **options)
            graph.save(destination)
            result = dict(
                plan=str(destination.resolve()),
                plan_id=graph.fingerprint(),
                roots=graph.roots,
                goals=len(graph.goals),
                routes=len(graph.routes),
                rejected=len(graph.rejected),
            )
        elif name == "replay":
            result = {"audit_ok": replay(options["run_dir"], source=options["source"])}
        elif name == "benchmark":
            result = benchmark(**options)
            failed = any(r["verdict"] != "PROVED" or not r["audit_ok"] for r in result.pop("rows"))
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return int(failed)
        else:
            result = (verify if name == "verify" else run)(**options)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return int(not result.get("audit_ok", True))
    except (OSError, ValueError, TypeError, KeyError, RuntimeError) as exc:
        print(json.dumps({"audit_ok": False, "error": str(exc)}, ensure_ascii=False))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
