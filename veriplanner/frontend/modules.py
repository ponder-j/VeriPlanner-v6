"""Prepare source-bound CIL modules before scheduling any proof attempts."""
from __future__ import annotations

import json
from math import inf, isfinite
from pathlib import Path
from time import perf_counter

from veriplanner.decomp.call_dag import (
    CallDAG,
    ModularCertificate,
    ModularProof,
    _Calls,
    _helper_contract,
    _helper_declaration,
    audit_modular_certificate,
)
from veriplanner.decomp.cil_frontend import (
    CILArtifact,
    _extract,
    _prepare,
    canonicalize_with_cil,
    read_checked_cil,
)
from veriplanner.ir import sha256_bytes
from veriplanner.kernel.goals import DualExitGoal
from veriplanner.kernel.proof import ProofTree
from veriplanner.support._c_source import contracted_helpers


def _inputs(source, function, extra_sources):
    source = Path(source).resolve(strict=True)
    extra = sorted(Path(p).resolve(strict=True) for p in extra_sources)
    if not function or len({source, *extra}) != 1 + len(extra):
        raise ValueError("expected an entry function and distinct translation units")
    return dict(source=str(source), function=function, extra_sources=list(map(str, extra)))


def _layout(program):
    """Stop at contracted callees, traversing through concrete inline helpers."""
    entry = program.function_name
    dag = CallDAG.from_cil(program.raw_cil_c, entry)
    order = dag.bottom_up(entry)
    selected = {name for name in order if name == entry or _helper_contract(dag.nodes[name]) is not None}
    layout = {}
    for name in order:
        if name in selected:
            body = dag.bottom_up(name, stop_at=selected)
            needs = tuple(n for n in body if n in selected and n != name)
            inline = [n for n in body if n not in selected]
            layout[name] = (needs, inline)
    return layout


def _location(artifact):
    return dict(directory=artifact.directory, metadata_sha256=artifact.files["cil_meta.json"])


def prepare(source: Path, function: str, extra_sources: tuple[Path, ...],
            directory: Path, runner, timeout_s: float) -> dict:
    """Elaborate the program and every proof obligation using only its own contracts."""
    if not isfinite(timeout_s) or timeout_s <= 0:
        raise ValueError("expected a positive finite CIL budget")
    deadline = min(perf_counter() + timeout_s, getattr(runner, "deadline", inf),
                   getattr(getattr(runner, "budget", None), "deadline", inf))
    inputs = _inputs(source, function, extra_sources)

    def elaborate(name, mode, stubs=None):
        remaining = deadline - perf_counter()
        if remaining <= 0:
            raise TimeoutError("CIL module preparation exhausted the shared budget")
        return canonicalize_with_cil(
            Path(inputs["source"]), name, extra_sources=inputs["extra_sources"],
            discover_sources=False, helper_mode=mode, helper_stubs=stubs,
            log_dir=Path(directory) / mode, runner=runner, timeout_s=remaining,
        )

    program = elaborate(function, "bundle")
    modules, declarations = {}, {}
    for name, (needs, _) in _layout(program).items():
        artifact = elaborate(name, "inline", {n: declarations[n] for n in needs})
        goal = DualExitGoal.from_source(artifact.canonical_c, name)
        if name != function:
            declarations[name] = _helper_declaration(name, goal)
        modules[name] = _location(artifact)
    if perf_counter() >= deadline:
        raise TimeoutError("CIL module preparation exhausted the shared budget")
    return dict(**inputs, program=_location(program), modules=modules)


def _load(location, inputs, name, mode):
    folder = Path(location["directory"])
    raw_meta = (folder / "cil_meta.json").read_bytes()
    digest = sha256_bytes(raw_meta)
    if digest != location["metadata_sha256"]:
        raise ValueError("changed modular CIL metadata")
    checked = read_checked_cil(folder)
    meta = checked.metadata
    if (meta != json.loads(raw_meta) or meta["function_name"] != name
            or meta["source_path"] != inputs["source"]
            or [p["path"] for p in meta.get("extra_sources", ())] != inputs["extra_sources"]
            or meta["helper_mode"] != mode or meta["contract_override"] is not None
            or meta["returncode"] != 0 or meta["timed_out"]):
        raise ValueError(f"unexpected CIL input, function or contract for {name}")
    artifact = CILArtifact(
        name, checked.canonical, checked.raw, meta["raw_source_sha256"],
        meta["canonical_sha256"], meta["raw_cil_sha256"], meta["de_folded_returns"],
        meta["frama_c_command"], str(folder), meta["files"] | {"cil_meta.json": digest}, meta["warnings"],
    )
    return artifact, meta


def _recover(records, inputs):
    if any(records[k] != v for k, v in inputs.items()):
        raise ValueError("modular inputs differ from the requested source files or function")
    program, original = _load(records["program"], inputs, inputs["function"], "bundle")
    layout = _layout(program)
    if set(records["modules"]) != set(layout):
        raise ValueError("missing or unexpected modular proof obligations")

    goals, dependencies, artifacts, declarations = {}, {}, {}, {}
    for name, (needs, inline) in layout.items():
        artifact, meta = _load(records["modules"][name], inputs, name, "inline")
        if (artifact.raw_source_sha256 != program.raw_source_sha256
                or meta.get("extra_sources") != original.get("extra_sources")
                or meta.get("build_inputs") != original.get("build_inputs")
                or artifact.files.get("cil_before_inline.c") != program.raw_cil_sha256
                or meta["inline_calls"] != inline or meta["modular_calls"] != sorted(needs)
                or not inline and artifact.raw_cil_sha256 != program.raw_cil_sha256):
            raise ValueError(f"module does not match the original call graph for {name}")
        expected, _, _, contract = _extract(
            artifact.raw_cil_c, name, True, inlined=bool(inline), retain_cil_returns=True,
            stubs={n: declarations[n] for n in needs},
        )
        if expected != artifact.canonical_c:
            raise ValueError(f"changed module implementation or helper contract for {name}")
        if inline and contract != _prepare(program.raw_cil_c, name, True, defold_only=True)[2]:
            raise ValueError(f"inlining changed the contract of {name}")
        goal = DualExitGoal.from_source(expected, name)
        calls = _Calls(goal._unit.function)
        if calls.indirect or calls.names != set(needs) or set(contracted_helpers(goal._unit)) != set(needs):
            raise ValueError(f"unbound modular call in {name}")
        goals[name], dependencies[name], artifacts[name] = goal, needs, artifact
        if name != inputs["function"]:
            declarations[name] = _helper_declaration(name, goal)
    return goals, dependencies, program, artifacts


def recover(
    records: dict, source: Path, function: str, extra_sources: tuple[Path, ...],
) -> tuple[dict[str, DualExitGoal], dict[str, tuple[str, ...]]]:
    """Rebuild the callee-first goal map and direct proof dependencies from disk."""
    goals, dependencies, _, _ = _recover(records, _inputs(source, function, extra_sources))
    return goals, dependencies


def audit(records: dict, trees: dict[str, ProofTree]) -> bool:
    """Check the complete modular certificate, including every helper's proof."""
    inputs = _inputs(records["source"], records["function"], records["extra_sources"])
    goals, _, program, artifacts = _recover(records, inputs)
    if set(trees) != set(goals) or any(trees[name].root.goal != goal for name, goal in goals.items()):
        raise ValueError("modular proof trees do not match their source obligations")
    proofs = tuple(ModularProof(name, artifacts[name], trees[name]) for name in goals)
    certificate = ModularCertificate(program, proofs)
    return audit_modular_certificate(certificate, expected_root=goals[inputs["function"]])
