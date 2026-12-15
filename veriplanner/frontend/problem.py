"""Freeze user inputs and reconstruct roots from original C or checked CIL."""

from pathlib import Path

from veriplanner.decomp.cil_frontend import canonicalize_with_cil, read_checked_cil
from veriplanner.defaults import DEFAULT_RULES, DEFAULT_TOOLS
from veriplanner.ir import sha256_file
from veriplanner.ir.proof import VerificationProblem, read_json
from veriplanner.kernel.goals import DualExitGoal
from veriplanner.planner.portfolio import recipes
from veriplanner.rules.structural import validate_hints


def problem(
    source,
    *,
    functions=(),
    hints=None,
    tools=None,
    rules=None,
    tactics=None,
    cil=False,
    modular=False,
    extra_sources=(),
):
    # An unrestricted request also enables all bundled recipes.
    if tools is None and rules is None and tactics is None:
        tactics = recipes()
    tools = DEFAULT_TOOLS if tools is None else tools
    rules = DEFAULT_RULES if rules is None else rules
    source = Path(source).resolve(strict=True)
    extra = tuple(Path(p).resolve(strict=True) for p in extra_sources)
    if len(set((source, *extra))) != 1 + len(extra):
        raise ValueError("duplicate translation unit")
    if isinstance(hints, (str, Path)):
        hints = read_json(hints)
    if hints is None:
        hints = {}
    validate_hints(hints)
    functions = tuple(functions) or ((hints["function"],) if hints.get("function") else ())
    if len(functions) != len(set(functions)) or any(not f for f in functions):
        raise ValueError("expected distinct function names")
    if modular and len(functions) != 1:
        raise ValueError("select one modular entry function")
    if hints and len(functions) > 1 and "function" not in hints:
        raise ValueError("specify which function owns the hints")
    if hints.get("function") and hints["function"] not in functions:
        raise ValueError("hints belong to another function")
    frontend = "modular" if modular else ("cil" if cil or extra else "source")
    hashes = {str(p): sha256_file(p) for p in (source, *extra)}
    return VerificationProblem(
        str(source), hashes, functions, hints, tuple(tools), tuple(rules), tactics or {}, frontend
    )


def check_inputs(spec):
    if spec.source not in spec.sources or spec.frontend not in ("source", "cil", "modular"):
        raise ValueError("invalid verification input")
    if spec.frontend == "modular" and len(spec.functions) != 1:
        raise ValueError("select one modular entry function")
    for path, expected in spec.sources.items():
        if sha256_file(path) != expected:
            raise ValueError(f"source changed since planning: {path}")
    return Path(spec.source), tuple(sorted(Path(p) for p in spec.sources if p != spec.source))


def prepare(spec, directory, runner, timeout_s):
    source, extra = check_inputs(spec)
    if spec.frontend == "source":
        return {}
    if spec.frontend == "modular":
        from .modules import prepare as prepare_modules

        return prepare_modules(source, spec.functions[0], extra, directory, runner, timeout_s)
    records = {}
    for fn in spec.functions or (None,):
        artifact = canonicalize_with_cil(
            source,
            fn,
            extra_sources=extra,
            include_dirs=[source.parent],
            discover_sources=False,
            helper_mode="inline" if extra else None,
            runner=runner,
            log_dir=directory,
            timeout_s=timeout_s,
        )
        records[artifact.function_name] = {
            "directory": str(Path(artifact.directory).resolve()),
            "sha256": artifact.files["cil_meta.json"],
        }
    return records


def recover(spec, records):
    source, extra = check_inputs(spec)
    if spec.frontend == "modular":
        from .modules import recover as recover_modules

        return recover_modules(records, source, spec.functions[0], extra)
    roots = {}
    if spec.frontend == "source":
        if records or extra:
            raise ValueError("unexpected frontend inputs")
        text = source.read_bytes().decode("utf-8-sig")
        for fn in spec.functions or (None,):
            goal = DualExitGoal.from_source(text, fn)
            roots[goal._source_unit.function.name] = goal
    else:
        for fn, entry in records.items():
            folder = Path(entry["directory"])
            if sha256_file(folder / "cil_meta.json") != entry["sha256"]:
                raise ValueError("changed CIL metadata")
            cil = read_checked_cil(folder, checked_source=(source, spec.sources[spec.source]))
            m = cil.metadata
            if (
                m["function_name"] != fn
                or m["source_path"] != str(source)
                or m["contract_override"] is not None
                or m["returncode"] != 0
                or m["timed_out"]
                or m.get("helper_mode") != ("inline" if extra else None)
                or m.get("modular_calls")
                or (not extra and m["inline_calls"])
                or [p["path"] for p in m.get("extra_sources", [])] != list(map(str, extra))
            ):
                raise ValueError("unexpected CIL input, function or contract")
            roots[fn] = DualExitGoal.from_source(cil.canonical, fn)
    if (
        not roots
        or (spec.functions and set(roots) != set(spec.functions))
        or (not spec.functions and len(roots) != 1)
    ):
        raise ValueError("wrong set of proof roots")
    return roots, {}
