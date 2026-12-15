"""Source-preserving CIL normalization for finite-domain proofs."""
from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path
from uuid import uuid4

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import reference_children
from veriplanner.decomp.musl_prep import walk
from veriplanner.ir import sha256_file
from veriplanner.support._c_source import (
    Unsupported,
    annotation,
    value_type,
)
from veriplanner.support._c_source import digest as _digest
from veriplanner.support._predicate import _BUILTINS
from veriplanner.translators.domains import _LOCAL_SCALARS, _LONG_LONG


def _called_symbols(code):
    code = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"', " ", code, flags=re.S)
    return set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", code))


def _normalize_cil_scalars(source):
    """Normalize scoped locals, constant branches and LP64 return storage."""
    from veriplanner.decomp.cil_frontend import _units

    unit, = _units(source)
    body = unit.function.ast.body
    typedefs = unit.function.typedefs
    statements = tuple(walk(body))
    locals_ = Counter(n.name for n in statements if isinstance(n, C.Decl) and n.name)
    formals = {n: value_type(t, typedefs) for n, t in unit.function.parameters.items()}
    global_names = {n.name for n in unit.tree.ext if isinstance(n, C.Decl)}
    jumps = [(unit.token_index(n), n.name) for n in statements if isinstance(n, C.Goto)]
    has_annotations = any(annotation(m) and unit.opening < m.start() < unit.closing for m in unit.comments)
    names = {t[0] for t in unit.tokens if t.lastgroup == "id"}
    edits = []
    renamed = removed = 0
    sizes = {"float": 4, "double": 8, "long double": 16}

    def sizeof_type(n, scope):
        if not isinstance(n, C.UnaryOp) or n.op != "sizeof":
            return None
        if isinstance(n.expr, C.Typename):
            return value_type(n.expr.type, typedefs)
        if isinstance(n.expr, C.ID):
            return scope.get(n.expr.name)
        return None

    def constant_condition(n, scope):
        if isinstance(n, C.Constant) and n.type == "int" and n.value in ("0", "1"):
            return n.value == "1"
        if isinstance(n, C.BinaryOp) and n.op in ("==", "!="):
            left, right = sizeof_type(n.left, scope), sizeof_type(n.right, scope)
            if left == right and left in _LOCAL_SCALARS:
                return n.op == "=="
            if left in sizes and right in sizes:
                return (sizes[left] == sizes[right]) == (n.op == "==")
        return None

    def span(n):
        begin = unit.token_index(n)
        return unit.tokens[begin].start(), unit.tokens[unit.end_statement(begin) - 1].end()

    def prunable(n, scope):
        if isinstance(n, C.If) and (condition := constant_condition(n.cond, scope)) is not None:
            live, dead = (n.iftrue, n.iffalse) if condition else (n.iffalse, n.iftrue)
            if dead is not None and (live is None or isinstance(live, C.Compound)):
                inner = tuple(walk(dead))
                labels = {child.name for child in inner if isinstance(child, C.Label)}
                lo, hi = span(dead)
                if not any(isinstance(child, (C.Case, C.Default)) for child in inner) and not any(
                        label in labels and not lo <= unit.tokens[i].start() < hi for i, label in jumps):
                    return live, dead
        return None

    return_decl = unit.function.ast.decl.type.type
    return_type = value_type(return_decl, typedefs)
    bridge = _LONG_LONG.get(return_type)
    if bridge:
        decl_type = unit.tokens[unit.token_index(return_decl.type)]
        declarator = unit.tokens[unit.token_index(unit.function.ast.decl)]
        edits.append((decl_type.start(), declarator.start(), bridge + " "))

    def edit_id(n, name):
        token = unit.tokens[unit.token_index(n)]
        if token[0] != n.name:
            raise Unsupported("cannot locate the exact CIL identifier token")
        edits.append((token.start(), token.end(), name))

    def visit(n, scope, substitutions):
        nonlocal renamed, removed
        if isinstance(n, (C.Compound, C.For)):
            scope, substitutions = scope.copy(), substitutions.copy()
        if isinstance(n, C.Decl):
            if isinstance(n.type, C.ArrayDecl):
                for extent in walk(n.type):
                    if isinstance(extent, C.ArrayDecl) and extent.dim is not None:
                        visit(extent.dim, scope, substitutions)
            if not has_annotations and (locals_[n.name] > 1 or n.name in formals or n.name in global_names):
                fresh = f"cil_local_{renamed}"
                while fresh in names:
                    fresh += "_"
                names.add(fresh)
                edit_id(n, fresh)
                substitutions[n.name] = fresh
                renamed += 1
            scope[n.name] = value_type(n.type, typedefs)
            if n.init is not None:
                visit(n.init, scope, substitutions)
            return
        if isinstance(n, (C.TypeDecl, C.Struct, C.Union, C.Enum)):
            return
        if isinstance(n, C.ID) and n.name in substitutions:
            edit_id(n, substitutions[n.name])
        if bridge and isinstance(n, C.Return):
            first = unit.token_index(n)
            tail = unit.tokens[unit.end_statement(first) - 1]
            head = unit.tokens[first]
            edits.extend(((head.end(), head.end(), f" ({return_type})("), (tail.start(), tail.start(), ")")))
        if not has_annotations and (branch := prunable(n, scope)) is not None:
            live, _ = branch
            lo, hi = span(n)
            removed += 1
            if live is None:
                edits.append((lo, hi, "{}"))
                return
            begin, end = span(live)
            edits.extend(((lo, begin, ""), (end, hi, "")))
            visit(live, scope, substitutions)
            return
        for child in reference_children(n, unit):
            visit(child, scope, substitutions)

    visit(body, formals.copy(), {})
    for begin, end, replacement in sorted(edits, reverse=True):
        source = source[:begin] + replacement + source[end:]
    return source, dict(constant_arms_removed=removed, local_bindings_renamed=renamed,
                        original_return_type=return_type if bridge else None)


def _store_cil_normalization(raw_file, function, canonical, original_spec, details, *, defolded):
    from veriplanner.decomp.cil_frontend import (
        CILArtifact,
        _audit_cil_inputs,
        _check_preservation,
        audit_cil_artifact,
    )
    from veriplanner.kernel.goals import DualExitGoal

    DualExitGoal.from_source(canonical, function)

    folder = raw_file.parent
    metadata = folder / "cil_meta.json"
    meta = json.loads(metadata.read_bytes())
    original, spec, texts = _audit_cil_inputs(folder, meta)
    raw = texts["cil_raw.c"]
    _check_preservation(original, canonical, function, spec, meta.get("contract_override"))
    (folder / "canonical.c").write_bytes(canonical.encode())
    meta["files"]["canonical.c"] = _digest(canonical)
    meta.update(function_name=function, canonical_sha256=meta["files"]["canonical.c"],
                raw_cil_sha256=meta["files"]["cil_raw.c"],
                de_folded_returns=defolded, original_printed_contract=original_spec, **details)
    if "error" in meta:
        meta["ingress_diagnostic"] = meta.pop("error")
    metadata.write_text(json.dumps(meta, indent=2), encoding="utf-8")
    files = meta["files"] | {metadata.name: sha256_file(metadata)}
    artifact = CILArtifact(function, canonical, raw, meta["raw_source_sha256"],
                           meta["canonical_sha256"], meta["raw_cil_sha256"],
                           defolded, tuple(meta["frama_c_command"]), str(folder), files, tuple(meta["warnings"]))
    audit_cil_artifact(artifact)
    return artifact


def _recover_cil_print(raw_file, function, override):
    """Retain printed returns and permit mathematical logic names in the contract."""
    from veriplanner.decomp.cil_frontend import (
        _dependency_context,
        _input_spec,
        _place_fp_pragma,
        _recover_spec,
        _standalone,
    )

    original = raw_file.with_name("input.c").read_bytes().decode("utf-8")
    raw = _recover_spec(original, raw_file.read_bytes().decode("utf-8"), _input_spec(original, function))
    logical_builtins = {name[1:] for name in _BUILTINS if name.startswith("\\")}
    target, original_spec, spec, definition, providers, refs = _standalone(
        raw, function, override, False, allowed_definitions=logical_builtins)
    headers, selected = _dependency_context(providers, refs, True)
    _place_fp_pragma(raw, target.start, selected)
    prefix = [f"#include <{h}.h>" for h in sorted(headers)]
    prefix.extend(selected[k] for k in sorted(selected))
    source = "\n".join([*prefix, *([spec] if spec else []), definition, ""])
    canonical, details = _normalize_cil_scalars(source)
    return _store_cil_normalization(raw_file, function, canonical, original_spec, details, defolded=0)


def canonicalize_oracle_source(source, function, *, log_dir, source_dirs=(), **cil_options):
    """Elaborate a C TU and automatically inline the reachable CIL definitions.

    AUX sources in the supplied directories are candidates by filename stem.
    The original files are read-only. The returned CIL artifact binds sources
    and elaborated code, and the oracle separately validates the inlined body.
    """
    from veriplanner.decomp.cil_frontend import _externals, _printed_view, canonicalize_with_cil
    from veriplanner.kernel.goals import DualExitGoal

    candidates = {}
    for directory in source_dirs:
        for path in sorted(Path(directory).resolve(strict=True).glob("*.c")):
            if path.stem in candidates and candidates[path.stem] != path:
                raise Unsupported(f"ambiguous C source candidate for {path.stem}")
            candidates[path.stem] = path
    log_dir = Path(log_dir) / ("ingress-" + uuid4().hex)
    sources, inline = set(), set()
    for attempt in range(5):
        folder = log_dir / str(attempt)
        try:
            artifact = canonicalize_with_cil(source, function, log_dir=folder, source_dirs=source_dirs,
                                             extra_sources=sorted(sources), inline_calls=sorted(inline), **cil_options)
            canonical, details = _normalize_cil_scalars(artifact.canonical_c)
            DualExitGoal.from_source(canonical, function)
            if canonical == artifact.canonical_c:
                return artifact
            raw_file = Path(artifact.directory) / "cil_raw.c"
            metadata = json.loads(raw_file.with_name("cil_meta.json").read_bytes())
            return _store_cil_normalization(raw_file, function, canonical, metadata.get("original_printed_contract"),
                                            details, defolded=artifact.de_folded_returns)
        except Unsupported as exc:
            raw = next(folder.rglob("cil_raw.c"), None)
            if raw is None:
                raise
            view = _printed_view(raw.read_text(encoding="utf-8"))
            definitions = {e.definition: view[e.start:e.stop] for e in _externals(view) if e.definition}
            pending, found, imports = [function], set(), set()
            while pending:
                name = pending.pop()
                if name in found:
                    continue
                found.add(name)
                if name in definitions:
                    pending.extend(_called_symbols(definitions[name]))
                elif name in candidates and name != function:
                    dependency = candidates[name]
                    imports.add(dependency)
                    pending.extend(_called_symbols(dependency.read_text(encoding="utf-8")))
            helpers = found.intersection(definitions) - {function}
            if imports <= sources and helpers <= inline:
                try:
                    return _recover_cil_print(raw, function, cil_options.get("contract_override"))
                except Unsupported as recovery_error:
                    if str(recovery_error) != str(exc):
                        raise Unsupported(f"{exc}. Printed C recovery also failed with {recovery_error}") from recovery_error
                raise
            sources.update(imports)
            inline.update(helpers)
    raise Unsupported("CIL dependency discovery did not converge")
