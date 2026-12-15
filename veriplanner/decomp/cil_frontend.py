"""Frama-C 33 elaboration and source-preserving recovery of structured returns."""
from __future__ import annotations

import json
import re
import shlex
import tempfile
from bisect import bisect_left
from copy import copy
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from pycparser import c_ast as C
from pycparser import c_parser

from veriplanner.frontend.clang_c import (
    extract_abi_typedefs,
    parse_standalone_c,
    standalone_dependencies,
    standalone_function_abi,
)
from veriplanner.ir import sha256_bytes, sha256_file
from veriplanner.runtime.docker_runner import MountSpec, NativeDockerRunner
from veriplanner.runtime.evidence import cil_input_path
from veriplanner.support._c_source import (
    FP_CONTRACT_OFF,
    STANDARD,
    Unsupported,
    annotation,
    annotation_body,
    check_bindings,
    contracted_helpers,
    digest,
    fp_contract_pragmas,
    lex,
    output_path,
    parse_units,
    readonly_object_candidate,
    readonly_objects,
    resolve_type,
    uncontracted_externs,
)
from veriplanner.support.cut_point_extractor import _local_decls

from ._cil_database import stage_database
from ._cil_sources import auxiliary_candidates, builtin_profile, resolve_readonly_sources
from .acsl_slicer import parse_contract, reference_children, walk_references
from .musl_prep import generate_headers, render, walk


class CILPrintError(Unsupported):
    """Frama-C exited without an elaborated unit. No proof was attempted."""


class _Hashes(dict):
    """JSON-compatible read-only evidence manifest."""
    def _readonly(self, *args, **kwargs):
        raise TypeError("CIL evidence hashes are immutable")

    __setitem__ = __delitem__ = clear = pop = popitem = setdefault = update = __ior__ = _readonly

    def __deepcopy__(self, memo):
        return self


@dataclass(frozen=True)
class CILArtifact:
    function_name: str
    canonical_c: str
    raw_cil_c: str
    raw_source_sha256: str
    canonical_sha256: str
    raw_cil_sha256: str
    de_folded_returns: int
    frama_c_command: tuple[str, ...]
    directory: str | None
    files: dict[str, str]
    warnings: tuple[str, ...]

    @property
    def detached_input_sha256(self):
        return self.files.get("cil_detached_input.c")

    def __post_init__(self):
        object.__setattr__(self, "files", _Hashes(self.files))
        object.__setattr__(self, "frama_c_command", tuple(self.frama_c_command))
        object.__setattr__(self, "warnings", tuple(self.warnings))


def _units(source):
    try:
        return parse_units(source)
    except c_parser.ParseError as exc:
        raise Unsupported(f"cannot parse standalone C: {exc}") from exc


def defold_cil_returns(source: str, function: str) -> tuple[str, int]:
    """Restore paired CIL assignments and transfers after checking every use.

    Counts each restored jump and the terminal epilogue. Edits address tokens
    in the original string, so unrelated functions, labels and ACSL survive.
    """
    matches = [u for u in _units(source) if u.function.name == function]
    if len(matches) != 1:
        raise Unsupported(f"expected one definition of {function}")
    restored, count = _defold(matches[0])
    if count:
        _units(restored)
    return restored, count


def _defold(unit):
    source = unit.source
    ast = unit.function.ast
    items = ast.body.block_items or []
    nodes = list(walk_references(ast.body, unit))
    terminal = items[-1] if items else None
    temps = [n for n in _local_decls(ast.body) if n.name == "__retres"]
    label = terminal.name if isinstance(terminal, C.Label) else None
    ret = terminal.stmt if label else terminal
    if not isinstance(ret, C.Return):
        if temps:
            raise Unsupported("__retres needs a unique terminal labelled return")
        return source, 0
    # Arsenic also emits assignment + bare return for a single exit. No jump
    # is rewritten in that form, and the same temporary-use checks apply.
    jumps = [n for n in nodes if isinstance(n, C.Goto) and n.name == label]
    if not temps and (ret.expr is not None or not jumps or
                      not re.fullmatch(r"return_label(?:_?\d+)?", label)):
        return source, 0
    labels = [n.name for n in nodes if isinstance(n, C.Label)]
    if len(labels) != len(set(labels)) or any(isinstance(n, C.Goto) and n.name not in labels for n in nodes):
        raise Unsupported("missing or ambiguous goto target")
    if any(isinstance(n, C.ID) and n.name in ("asm", "__asm", "__asm__") for n in nodes):
        raise Unsupported("cannot establish label uses inside inline assembly")
    tokens = unit.tokens
    edits = []

    def words(start, stop):
        return [m[0] for m in tokens[start:stop]]

    def erase(start, stop):
        a, b = tokens[start].start(), tokens[stop-1].end()
        if any(annotation(m) and a <= m.start() < b for m in unit.comments):
            raise Unsupported("cannot detach an annotation inside a removed statement")
        line = source.rfind("\n", 0, a) + 1
        newline = source.find("\n", b)
        if newline >= 0 and not source[line:a].strip() and not source[b:newline].strip():
            a, b = line, newline + 1
        edits.append((a, b, ""))

    # A jump would bypass an assertion between the assignment and label.
    # Conversely, returning at the assignment would skip one before a goto.
    def check_gap(first, last):
        if any(annotation(m) and first <= m.start() < last for m in unit.comments):
            raise Unsupported("cannot move a return across an ACSL annotation")

    for m in unit.comments:
        if not annotation(m) or not unit.start <= m.start() < unit.closing:
            continue
        if {label, "__retres"} & set(re.findall(r"\b\w+\b", annotation_body(m))):
            raise Unsupported("ACSL references the eliminated label or __retres")
        if m.start() > unit.opening:
            # Changing a goto into a return can change the exit kind observed
            # by an enclosing ACSL statement contract.
            if any(c.kind not in ("loop", "assert") for c in parse_contract(annotation_body(m))):
                raise Unsupported("cannot de-fold across an ACSL statement contract")
    li = unit.token_index(terminal)
    end = unit.end_statement(li)
    result_type, _ = resolve_type(ast.decl.type.type, unit.function.typedefs)
    void = isinstance(result_type, C.TypeDecl) and render(result_type.type) == "void"
    expected = [*([label, ":"] if label else []), "return", *([] if void else ["__retres"]), ";"]
    if words(li, end) != expected:
        raise Unsupported("unexpected terminal return")
    if void:
        if temps:
            raise Unsupported("void return with __retres")
        check_gap(tokens[li+1].end(), tokens[li+2].start())
        for jump in jumps:
            i = unit.token_index(jump)
            check_gap(tokens[i].end(), tokens[i+2].start())
            edits.append((tokens[i].start(), tokens[i+1].end(), "return"))
        erase(li, li+2)
    else:
        if len(temps) != 1 or temps[0] not in items or "__retres" in unit.function.parameters:
            raise Unsupported("__retres must be one top-level local")
        decl, = temps
        if (decl.init is not None or decl.storage or decl.quals or decl.align or
                _primitive(decl.type, unit.function.typedefs) !=
                _primitive(ast.decl.type.type, unit.function.typedefs)):
            raise Unsupported("__retres must be an ordinary local of the return type")
        offset = next(p for p, n in unit.statements if n is decl)
        if sum(p == offset for p, _ in unit.statements) != 1:
            raise Unsupported("__retres must have its own declaration")
        di = bisect_left(tokens, offset, key=lambda m: m.start())
        check_gap(offset, tokens[di].start())
        erase(di, unit.end_statement(di))

        allowed = {ret.expr}
        paired = set()

        def exits(node):
            if isinstance(node, C.Compound):
                return bool(node.block_items) and exits(node.block_items[-1])
            if isinstance(node, C.If):
                return node.iffalse is not None and exits(node.iftrue) and exits(node.iffalse)
            if isinstance(node, C.Switch) and isinstance(node.stmt, C.Compound):
                items = node.stmt.block_items or ()
                first_case = next((i for i, item in enumerate(items) if isinstance(item, (C.Case, C.Default))),
                                  len(items))
                if any(not isinstance(item, C.Decl) or item.init is not None or item.storage
                       for item in items[:first_case]):
                    return False
                arms = items[first_case:]
                return (any(isinstance(arm, C.Default) for arm in arms)
                        and all(isinstance(arm, (C.Case, C.Default)) and arm.stmts and exits(arm.stmts[-1])
                                for arm in arms)
                        and not any(isinstance(stmt, C.Break) for stmt in walk(node.stmt)))
            return isinstance(node, C.Return) or isinstance(node, C.Goto) and node.name == label

        # CIL can send both arms of the last conditional directly to the
        # labelled return. There is then no fallthrough assignment to rewrite.
        if label and jumps and len(items) > 1 and exits(items[-2]):
            check_gap(tokens[li].start(), tokens[end-1].end())
            erase(li, end)
            paired.add(terminal)
        for block in nodes:
            if isinstance(block, C.Compound):
                siblings = block.block_items or []
            elif isinstance(block, (C.Case, C.Default)):
                siblings = block.stmts or []
            else:
                continue
            for j, target in enumerate(siblings):
                if target in paired or target is not terminal and target not in jumps:
                    continue
                assignment = siblings[j-1] if j else None
                if not (isinstance(assignment, C.Assignment) and assignment.op == "=" and
                        isinstance(assignment.lvalue, C.ID) and assignment.lvalue.name == "__retres"):
                    raise Unsupported("return transfer needs an immediately preceding __retres assignment")
                ai = unit.token_index(assignment.lvalue)
                ti = unit.token_index(target)
                if ai < di:
                    raise Unsupported("assignment precedes the local __retres declaration")
                if words(ai, ai+2) != ["__retres", "="] or unit.end_statement(ai) != ti:
                    raise Unsupported("unexpected return assignment syntax")
                check_gap(tokens[ti-1].end(), tokens[ti].start())
                allowed.add(assignment.lvalue)
                paired.add(target)
                check_gap(tokens[ai].end(), tokens[ai+1].start())
                space = "" if source[tokens[ai+1].end()].isspace() else " "
                edits.append((tokens[ai].start(), tokens[ai+1].end(), "return" + space))
                erase(ti, unit.end_statement(ti))
        if paired != {*jumps, terminal}:
            raise Unsupported("return transfer is not paired in a statement block")
        if any(isinstance(n, C.ID) and n.name == "__retres" and n not in allowed for n in nodes):
            raise Unsupported("__retres is read, address-taken, or written outside a return pair")
    for a, b, replacement in sorted(edits, reverse=True):
        source = source[:a] + replacement + source[b:]
    return source, len(jumps) + 1


@dataclass(frozen=True)
class _External:
    start: int
    stop: int
    definition: str | None
    specs: tuple


_LOGIC = re.compile(r"\s*(?:logic|predicate|inductive|lemma|axiomatic|type|global\s+invariant)\b")
_STDINT = re.compile(r"u?int(?:8|16|32|64|ptr|max)_t")
_MATH = {"float_t", "double_t", "fabs", "fabsf", "copysign", "copysignf", "isfinite", "isnan", "isinf", "floor", "floorf",
         "sqrt", "sqrtf", "fma", "fmaf", "scalbn", "scalbnf", "INFINITY", "NAN", "HUGE_VAL"}
_STANDARD_ROUNDED = {"fabs":("double",r"\abs(x)",("x",)), "fabsf":("float",r"\abs(x)",("x",)),
                     "fma":("double","x*y+z",("x","y","z")), "fmaf":("float","x*y+z",("x","y","z"))}


def _math_prototype(name):
    typ, expression, params = _STANDARD_ROUNDED[name]
    requires = " && ".join(rf"\is_finite({p})" for p in params)
    if name in {"fma", "fmaf"}:
        # Bound the exact real sum, not the intermediate product. The explicit
        # single rounding must never produce an unmodelled infinity.
        largest = "0x1.fffffep+127" if typ == "float" else "0x1.fffffffffffffp+1023"
        requires += rf" && \abs({expression}) <= {largest}"
    signature = ", ".join(f"{typ} {p}" for p in params)
    return (rf"/*@ requires {requires}; assigns \nothing; "
            rf"ensures \result == \round_{typ}(\NearestEven, {expression}); */"
            f"\n{typ} {name}({signature});")


def _externals(source):
    """Find top-level boundaries before parsing, including around GNU libc noise.

    A brace after a parameter list starts a function. Aggregate definitions
    and braced initializers instead end at the enclosing declaration's ';'.
    """
    result, specs, stack, head = [], [], [], []
    start = name = None
    pragmas = {source.index("#", m.start(), m.end()): m.end() for m in fp_contract_pragmas(source)}
    directive_end = 0
    for m in lex(source):
        if m.start() < directive_end:
            continue
        word = m[0]
        if m.lastgroup == "comment":
            if start is None and annotation(m) and not _LOGIC.match(annotation_body(m)):
                specs.append(m)
            continue
        if word == "#":
            if start is None and m.start() in pragmas:
                directive_end = pragmas[m.start()]
                continue
            raise Unsupported("unexpected preprocessor directive in CIL printer output")
        if start is None:
            start = m.start()
        if not stack:
            if word == "{" and head and head[-1] == ")" and "=" not in head:
                name = next((a for a, b in zip(head, head[1:]) if b == "(" and
                             a not in ("__attribute__", "__attribute", "__typeof__", "__typeof", "typeof", "_Alignas")), None)
            head.append(word)
        if word in ("(", "[", "{"):
            stack.append(word)
        elif word in (")", "]", "}"):
            if not stack or stack.pop() != {")": "(", "]": "[", "}": "{"}[word]:
                raise Unsupported("unbalanced CIL printer output")
            if not stack:
                head.append(word)
        if not stack and (word == ";" or name and word == "}"):
            result.append(_External(start, m.end(), name, tuple(specs)))
            start = name = None
            head, specs = [], []
    if stack or start is not None:
        raise Unsupported("incomplete CIL external declaration")
    return result


def _tag(node):
    return type(node).__name__.lower() + " " + node.name


def _references(node, unit=None, bound=frozenset()):
    """Object, typedef and tag names used by this AST (exclude member names)."""
    if isinstance(node, C.ID):
        return {node.name} - bound
    if isinstance(node, C.IdentifierType):
        return set(node.names)
    if isinstance(node, C.FuncDef):
        return _references(node.decl, unit) | _references(node.body, unit, set(unit.function.parameters))
    if isinstance(node, (C.Compound, C.For, C.DeclList)):
        scope = set(bound)
        refs = set()
        for _, child in node.children():
            declarations = child.decls if isinstance(child, C.DeclList) else [child]
            for d in declarations:
                if isinstance(d, C.Decl):
                    scope.add(d.name)
                    scope.update(_tag(t) for t in walk(d.type) if isinstance(t, (C.Struct, C.Union))
                                 and t.name and t.decls is not None)
            refs.update(_references(child, unit, scope))
        return refs
    if isinstance(node, (C.Struct, C.Union)) and node.name:
        if node.decls is None:
            return {_tag(node)} - bound
        bound = bound | {_tag(node)}
    return set().union(*(_references(n, unit, bound) for n in reference_children(node, unit)))


def _printed_view(source):
    # Explicit standard includes can also appear in small/offline printer
    # fixtures. Mask them at their original offsets. Never discard macros.
    hashes = {m.start() for m in lex(source) if m[0] == "#"}

    def blank(m):
        if m.start(1) in hashes and m[2] in STANDARD:
            return " " * len(m[0])
        return m[0]

    return re.sub(r'(?m)^[ \t]*(#)[ \t]*include[ \t]*[<"](\w+)\.h[>"][ \t]*\r?$', blank, source)


@lru_cache(maxsize=1)
def _abi_typedefs():
    return extract_abi_typedefs()


def _primitive(typ, aliases):
    typ, quals = resolve_type(typ, aliases)
    if quals or not isinstance(typ, C.TypeDecl) or not isinstance(typ.type, C.IdentifierType):
        raise Unsupported("expected an unqualified scalar type")
    words = typ.type.names.copy()
    if set(words) & {"short", "long", "int", "unsigned", "signed"} and "char" not in words:
        words = [w for w in words if w not in ("signed", "int")] or ["int"]
    return sorted(words)


def _standalone(raw, function, override, defold_only, *, allowed_definitions=(), stubs=None,
                unresolved_objects=None):
    view = _printed_view(raw)
    externals = _externals(view)
    targets = [e for e in externals if e.definition and function in (None, e.definition)]
    if len(targets) != 1:
        raise Unsupported(f"expected one CIL function definition for {function!r}")
    target, = targets
    function = target.definition
    # Bind references against the elaborated TU, including real typedefs,
    # prototypes, aggregate layouts and initializer dependencies. Associate
    # each declaration with its printed extent via the original coordinates.
    units = _units(raw)
    matches = [u for u in units if u.function.name == function]
    if len(matches) != 1:
        raise Unsupported("CIL lexical and semantic function indexes disagree")
    unit, = matches
    starts = [e.start for e in externals]
    declarations = {}
    for d in unit.tree.ext:
        if isinstance(d, C.FuncDef) or d.coord.file == "types.h":
            continue
        offset = unit.offsets[d.coord.line - 1] + d.coord.column - 1
        i = bisect_left(starts, offset + 1) - 1
        if i < 0 or offset >= externals[i].stop or externals[i].definition:
            raise Unsupported("cannot associate CIL declaration with printed source")
        declarations.setdefault(starts[i], []).append(d)
    providers = {}
    spec_blocks = []
    for e in externals:
        if e == target:
            spec_blocks.extend(m[0] for m in e.specs)
        if e.definition:
            continue
        code = raw[e.start:e.stop]
        possible_spec = e.specs
        decls = declarations.get(e.start, [])
        if possible_spec and not decls:
            raise Unsupported(f"cannot resolve annotated declaration of {function}")
        for index, d in enumerate(decls):
            is_prototype = isinstance(d, C.Decl) and isinstance(d.type, C.FuncDecl)
            if (unresolved_objects is not None and isinstance(d, C.Decl) and d.name
                    and not is_prototype and d.init is None and "const" in d.quals):
                unresolved_objects.add(d.name)
            if is_prototype and possible_spec and d.name == function:
                spec_blocks.extend(m[0] for m in e.specs)
            if is_prototype and d.name != function and not possible_spec and d.name in _STANDARD_ROUNDED:
                typ, _, params = _STANDARD_ROUNDED[d.name]
                signature = d.type
                args = signature.args.params if signature.args else ()
                if (len(args)==len(params) and _primitive(signature.type,{}) == [typ]
                        and all(_primitive(a.type,{}) == [typ] for a in args)):
                    # Keep the IEEE operation only for the actual typed standard
                    # declaration; an in-TU definition is handled by the normal
                    # dependency rules, never by this contract.
                    providers[d.name] = ((e.start,index), _math_prototype(d.name), d)
                    continue
            if is_prototype and (d.name == function or not possible_spec and d.storage not in ([], ["extern"])):
                continue
            if not isinstance(d, (C.Typedef, C.Decl)):
                continue
            is_tag = d.name is None and isinstance(d.type, (C.Struct, C.Union)) and d.type.name
            if isinstance(d, C.Decl) and not (is_prototype or is_tag):
                if not readonly_object_candidate(d) or d.init is None and d.storage != ["static"]:
                    continue
            key = d.name or type(d.type).__name__.lower() + " " + d.type.name
            keys = [key]
            for tag in walk(d.type):
                if isinstance(tag, (C.Struct, C.Union)) and tag.decls and tag.name:
                    keys.append(type(tag).__name__.lower() + " " + tag.name)
            emitted = code if len(decls) == 1 else render(d) + ";"
            if is_prototype:
                emitted = "\n".join([*(m[0] for m in e.specs), emitted])
            entry = ((e.start, index), emitted, d)
            for k in keys:
                if k in providers and providers[k][2] is not d:
                    previous = providers[k][2]
                    before = previous.type
                    if (isinstance(previous,C.Decl) and isinstance(d,C.Decl)
                            and readonly_object_candidate(previous) and readonly_object_candidate(d)
                            and render(before)==render(d.type) and previous.init is None and d.init is not None):
                        providers[k] = entry
                        continue
                    if not isinstance(before, (C.Struct, C.Union)) or before.decls is not None:
                        raise Unsupported(f"ambiguous CIL declaration for {k}")
                providers[k] = entry

    original_spec = "\n".join(spec_blocks)
    for name, declaration in (stubs or {}).items():
        clean = " ".join(m[0] for m in lex(declaration) if m.lastgroup != "comment")
        try:
            parsed, = [d for d in parse_standalone_c(clean).ext if d.coord.file != "types.h"]
        except (c_parser.ParseError, ValueError) as exc:
            raise Unsupported(f"invalid helper declaration for {name}") from exc
        if not isinstance(parsed, C.Decl) or not isinstance(parsed.type, C.FuncDecl) or parsed.name != name:
            raise Unsupported(f"invalid helper declaration for {name}")
        providers[name] = ((target.start, len(providers)), declaration, parsed)
    if override is not None:
        spec = override.strip()
        if not spec.startswith("/*@"):
            spec = "/*@ " + spec + " */"
        tokens = lex(spec)
        if len(tokens) != 1 or not annotation(tokens[0]) or not spec.endswith("*/"):
            raise Unsupported("contract_override must be one ACSL annotation")
    else:
        spec = original_spec
    definition = raw[target.start:target.stop]
    refs = _references(unit.function.ast, unit)
    if "typeof" in raw:
        refs.update(standalone_dependencies(raw, function))
    logic = spec + "\n" + "\n".join(m[0] for m in lex(definition) if annotation(m))
    logic_ids = set(re.findall(r"\b[A-Za-z_]\w*\b", logic)) - unit.function.parameters.keys()
    refs.update(logic_ids)
    if defold_only:
        # The single-function view used to inspect a call graph still needs
        # the signatures of concrete callees and declarations of extern data.
        for other in units:
            decl = other.function.ast.decl
            if decl.name != function and decl.name not in providers:
                providers[decl.name] = ((other.start, 0), render(decl) + ";", decl)
        for start, decls in declarations.items():
            for i, d in enumerate(decls):
                if (isinstance(d, C.Decl) and d.name and d.init is None
                        and "const" in d.quals and not isinstance(d.type, C.FuncDecl)):
                    if unresolved_objects is None:
                        providers.setdefault(d.name, ((start, i), render(d) + ";", d))
        return target, original_spec, spec, definition, providers, refs
    for e in externals:
        if e != target and e.definition in refs and e.definition not in allowed_definitions:
            raise Unsupported(f"standalone C needs an inlined definition of {e.definition}")
    # A canonical standalone theorem cannot silently lose a logic dependency.
    for m in lex(raw):
        if annotation(m) and _LOGIC.match(annotation_body(m)):
            names = re.findall(r"\b(?:predicate|logic\s+[\w *]+?)\s+(\w+)\s*[(\{=;]", m[0])
            if logic_ids.intersection(names):
                raise Unsupported("referenced file-scope logic requires elaboration: " +
                                  ", ".join(sorted(logic_ids.intersection(names))))
    return target, original_spec, spec, definition, providers, refs


def _dependency_context(providers, refs, include_math):
    abi = _abi_typedefs()
    aliases = {**abi, **{k: v[2].type for k, v in providers.items() if isinstance(v[2], C.Typedef)}}
    pending = list(refs)
    seen, selected, headers = set(), {}, set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        entry = providers.get(key)
        if _STDINT.fullmatch(key) or include_math and key in _MATH and (
                entry is None or isinstance(entry[2], C.Typedef)):
            if key in abi and _primitive(aliases[key], aliases) != _primitive(abi[key], abi):
                raise Unsupported("CIL typedef differs from x86_64 standard header: " + key)
            headers.add("stdint" if _STDINT.fullmatch(key) else "math")
            continue
        if entry is None:
            if key.startswith(("struct ", "union ")):
                raise Unsupported("missing or unsupported CIL type definition: " + key)
            if key in {"size_t", "ptrdiff_t", "wchar_t"}:
                headers.add("stddef")
            elif key == "bool":
                headers.add("stdbool")
            elif key in {"float_t", "double_t"} and not include_math:
                selected[-1, key] = "typedef " + render(abi[key]) + " " + key + ";"
            elif key in abi:
                raise Unsupported("missing printed typedef definition: " + key)
            continue
        order, code, d = entry
        selected[order] = code
        pending.extend(_references(d) - seen)
    return headers, selected


def _prepare(raw, function, include_math, override=None, *, defold_only=False, stubs=None):
    target, old_spec, spec, definition, providers, refs = _standalone(
        raw, function, override, defold_only, allowed_definitions=stubs or (), stubs=stubs)
    headers, selected = _dependency_context(providers, refs, include_math)
    context = [f"#include <{h}.h>" for h in sorted(headers)]
    _place_fp_pragma(raw, target.start, selected)
    context.extend(selected[k] for k in sorted(selected))
    prefix = "".join(s + "\n" for s in [*context, *([spec] if spec else [])])
    return prefix + definition + "\n", target, old_spec, len(prefix)


def _place_fp_pragma(raw, target_start, context):
    pragmas = fp_contract_pragmas(raw)
    if not pragmas:
        return
    off = pragmas[0].start()
    if off < target_start:
        context[off, -1] = FP_CONTRACT_OFF
    elif any(offset > off for offset, _ in context):
        raise Unsupported("cannot move a dependency across FP_CONTRACT OFF")


def _extract(raw, function, include_math, override=None, *, inlined=False, retain_cil_returns=False,
             stubs=None):
    canonical, target, old_spec, _ = _prepare(raw, function, include_math, override, stubs=stubs)
    unit, = _units(canonical)
    body = unit.function.ast.body
    temps = [n for n in _local_decls(body) if n.name == "__retres"]
    if inlined and temps and all(n not in (body.block_items or ()) for n in temps):
        # These temporaries belong to inner scopes introduced at call sites.
        # Preserve the complete printed control flow, including its final return.
        count = 0
    else:
        try:
            canonical, count = _defold(unit)
        except Unsupported:
            if not retain_cil_returns:
                raise
            # The printed CIL control flow is still a complete C function.
            # Keep it when source-style early returns have no safe reconstruction.
            count = 0
    unit, = _units(canonical)
    constants = readonly_objects(unit)
    helpers = contracted_helpers(unit)
    check_bindings(unit.function.ast.body, set(unit.function.parameters) | set(constants) |
                   set(helpers) | set(uncontracted_externs(unit)) |
                   (_MATH if "#include <math.h>" in canonical else set()), unit=unit)
    declared = set()
    for name, decl in constants.items():
        declared.add(name)
        check_bindings(decl.init, declared, unit=unit)
    return canonical, count, target.definition, old_spec


def extract_standalone_cil(raw_cil_c: str, function: str, *, include_math: bool = True) -> tuple[str, int]:
    """Select the target, its contract and transitive stateless C context."""
    canonical, count, _, _ = _extract(raw_cil_c, function, include_math)
    return canonical, count


@dataclass(frozen=True)
class _InputSpec:
    function: str | None
    fp_off: bool = False
    contracts: tuple[str, ...] = ()
    masked: str | None = None


def _input_spec(source, function):
    """Identify only contract comments attached to the selected definition.

    Use the same validated token boundaries as the cut planner. In particular,
    a string containing ACSL, an assertion, or a loop annotation cannot become
    a mask range. Never edit the input from which the receipt is computed.
    """
    from veriplanner.support._predicate import _ORACLE_TERMS
    from veriplanner.translators.domains import _MATH as oracle_math

    extensions = _ORACLE_TERMS | oracle_math.keys()

    def extended(text):
        return bool(extensions.intersection(re.findall(r"\\[A-Za-z_]\w*", text)))

    off = fp_contract_pragmas(source)
    if not off and (not extended(source) or not any(annotation(m) and extended(m[0]) for m in lex(source))):
        return _InputSpec(function)
    units = _units(source)
    candidates = [u for u in units if function in (None, u.function.name)]
    if len(candidates) > 1 and function is None:
        candidates = [u for u in candidates if "static" not in u.function.ast.decl.storage]
    if len(candidates) != 1:
        raise Unsupported("cannot determine the target for ACSL or FP_CONTRACT preservation")
    unit, = candidates
    name = unit.function.name
    fp_off = any(m.start() < unit.opening for m in off)
    # A function-level spec may precede either the definition or its
    # prototype. Never transfer a prototype contract to different formals.
    specs = [m for m in unit.comments if unit.start <= m.start() < unit.opening and annotation(m)]
    if "\n".join(annotation_body(m) for m in specs) != unit.function.contract:
        raise Unsupported("ambiguous ACSL attachment in target declaration")
    prototypes = []
    for d in unit.tree.ext:
        if not (isinstance(d, C.Decl) and d.name == name and isinstance(d.type, C.FuncDecl)):
            continue
        i = unit.token_index(d)
        while i and unit.tokens[i - 1][0] not in (";", "}"):
            i -= 1
        prior = unit.tokens[i - 1].end() if i else 0
        attached = [m for m in unit.comments if prior <= m.start() < unit.tokens[i].start() and annotation(m)]
        if attached:
            prototypes.append((d, i))
            specs.extend(attached)
    if not any(extended(m[0]) for m in specs):
        return _InputSpec(name, fp_off)
    for d, start in prototypes:
        params = d.type.args.params if d.type.args else ()
        if [p.name for p in params if isinstance(p, C.Decl)] != list(unit.function.parameters):
            raise Unsupported("detached prototype parameter names differ from definition")
        index = unit.token_index(d)
        if (any(t[0] == "," for t in unit.tokens[start:index])
                or unit.tokens[index + 1][0] != "(" or unit.tokens[unit.pairs[index + 1] + 1][0] != ";"):
            raise Unsupported("ambiguous annotated prototype for detached contract")
    specs.sort(key=lambda m: m.start())
    for m in specs:
        if not re.match(r"[\s@]*(?:requires|ensures|assigns|behavior|terminates|decreases|allocates|frees|"
                        r"complete|disjoint|assumes|exits)\b", annotation_body(m)):
            raise Unsupported("cannot detach a non-contract annotation")
    masked = source
    for m in reversed(specs):
        blank = re.sub(r"[^\r\n]", " ", m[0])
        masked = masked[:m.start()] + blank + masked[m.end():]
    return _InputSpec(name, fp_off, tuple(m[0] for m in specs), masked)


def _check_signature(original, elaborated, function):
    try:
        before = standalone_function_abi(original, function)
        after = standalone_function_abi(elaborated, function)
    except c_parser.ParseError as exc:
        raise Unsupported(f"cannot check CIL signature for {function}: {exc}") from exc
    if before != after:
        raise Unsupported(f"CIL signature mismatch for {function}: {before} vs {after}")


def _printed_target(source, function):
    matches = [e for e in _externals(_printed_view(source)) if e.definition == function]
    if len(matches) != 1:
        raise Unsupported(f"expected one printed definition of {function}")
    return matches[0]


def _recover_spec(original, printed, spec):
    """Return a working view. The raw CIL evidence remains byte-for-byte intact."""
    if not spec.contracts and not spec.fp_off:
        return printed
    target = _printed_target(printed, spec.function)
    if spec.contracts:
        _check_signature(original, printed, spec.function)
        if target.specs:
            raise Unsupported("unexpected printed contract on detached CIL definition")
    prefix = []
    if spec.fp_off and not any(m.start() < target.start for m in fp_contract_pragmas(printed)):
        prefix.append(FP_CONTRACT_OFF)
    prefix.extend(spec.contracts)
    if not prefix:
        return printed
    return printed[:target.start] + "\n" + "\n".join(prefix) + "\n" + printed[target.start:]


def _check_preservation(original, canonical, function, spec, override):
    if spec.fp_off or fp_contract_pragmas(canonical):
        target = _printed_target(canonical, function)
        if any(m.start() < target.start for m in fp_contract_pragmas(canonical)) != spec.fp_off:
            raise Unsupported("CIL FP_CONTRACT OFF mismatch")
    if spec.contracts:
        _check_signature(original, canonical, function)
        target = _printed_target(canonical, function)
        expected = spec.contracts
        if override is not None:
            text = override.strip()
            expected = (text if text.startswith("/*@") else "/*@ " + text + " */",)
        if tuple(m[0] for m in target.specs) != expected:
            raise Unsupported("CIL detached contract mismatch")


@dataclass(frozen=True)
class CheckedCIL:
    metadata: dict
    canonical: str
    raw: str


def read_checked_cil(artifact: CILArtifact | Path, *, checked_source: tuple[Path, str] | None = None) -> CheckedCIL:
    """Return the same code that passed the manifest and contract checks."""
    expected = artifact if isinstance(artifact, CILArtifact) else None
    folder = Path(expected.directory if expected else artifact).resolve()
    raw_meta = (folder / "cil_meta.json").read_bytes()
    meta = json.loads(raw_meta)
    if expected:
        files = meta["files"] | {"cil_meta.json": sha256_bytes(raw_meta)}
        if expected.files != files:
            raise ValueError("CIL manifest or metadata SHA256 mismatch")
        if expected.frama_c_command != tuple(meta["frama_c_command"]):
            raise ValueError("CIL command mismatch")

    original, spec, texts = _audit_cil_inputs(folder, meta, checked_source=checked_source)
    for name, field in (("cil_raw.c", "raw_cil_sha256"), ("canonical.c", "canonical_sha256")):
        if not meta.get(field) or meta["files"].get(name) != meta[field]:
            raise ValueError(f"CIL manifest SHA256 mismatch: {name}")

    canonical, raw = texts["canonical.c"], texts["cil_raw.c"]
    if expected and (expected.function_name != meta["function_name"]
                     or expected.raw_source_sha256 != meta["raw_source_sha256"]
                     or expected.canonical_sha256 != meta["canonical_sha256"]
                     or expected.raw_cil_sha256 != meta["raw_cil_sha256"]
                     or expected.canonical_c != canonical or expected.raw_cil_c != raw):
        raise ValueError("CIL artifact content mismatch")
    _check_preservation(original, canonical, meta["function_name"], spec, meta.get("contract_override"))
    return CheckedCIL(meta, canonical, raw)


def audit_cil_artifact(artifact):
    read_checked_cil(artifact)
    return True


def _read_cil_files(folder, files):
    """Keep just the text needed for replay. Stream the other evidence files."""
    folder = folder.resolve()
    texts = {}
    for name, expected in files.items():
        path = (folder / name).resolve()
        if not path.is_relative_to(folder) or not path.is_file():
            raise ValueError(f"invalid CIL artifact path: {name}")
        keep = name in {"input.c", "cil_raw.c", "canonical.c", "cil_detached_input.c"}
        data = path.read_bytes() if keep else None
        actual = sha256_bytes(data) if keep else sha256_file(path)
        if actual != expected:
            raise ValueError(f"CIL artifact SHA256 mismatch: {name}")
        if keep:
            texts[name] = data.decode()
    return texts


def _audit_cil_inputs(folder, metadata, *, checked_source=None):
    """Check printer inputs and output, including runs awaiting oracle normalization."""
    files = metadata["files"]
    texts = _read_cil_files(folder, files)
    if files.get("input.c") != metadata["raw_source_sha256"] or "cil_raw.c" not in files:
        raise ValueError("CIL input or raw output missing from manifest")
    if checked_source and checked_source[1] != files["input.c"]:
        raise ValueError("source differs from CIL input")
    if original_path := metadata.get("source_path"):
        path = cil_input_path(original_path)
        if (path, files["input.c"]) != checked_source and sha256_file(path) != files["input.c"]:
            raise ValueError("CIL input SHA256 mismatch")
    original = texts["input.c"]
    function = metadata["function_name"]
    spec = _input_spec(original, function)
    detached = "cil_detached_input.c"
    recorded = metadata.get("detached_input_sha256")
    used = "/work/" + detached in metadata["frama_c_command"]
    if spec.masked is not None:
        if not recorded or recorded != files.get(detached) or not used:
            raise ValueError("CIL detached input SHA256 or command mismatch")
        if texts[detached] != spec.masked:
            raise ValueError("CIL detached input differs outside function-contract whitespace masking")
        _check_signature(original, texts["cil_raw.c"], function)
    elif recorded is not None or (folder / detached).exists() or used:
        raise ValueError("unexpected detached CIL input")
    for extra in metadata.get("extra_sources", []):
        if sha256_file(cil_input_path(extra["path"])) != extra["sha256"]:
            raise ValueError("CIL auxiliary input SHA256 mismatch: " + extra["path"])
    for path, expected in metadata.get("build_inputs", {}).items():
        if sha256_file(cil_input_path(path)) != expected:
            raise ValueError("CIL build input SHA256 mismatch: " + path)
    return original, spec, texts


def _inspect_cil_calls(raw, function):
    from .call_dag import CallDAG, _Calls

    view = _printed_view(raw)
    definitions = {e.definition for e in _externals(view) if e.definition}
    units, edges, missing, objects = {}, set(), set(), set()
    pending = [function]
    while pending:
        name = pending.pop()
        if name in units:
            continue
        external_objects = set()
        _, _, _, _, providers, refs = _standalone(raw, name, None, True, unresolved_objects=external_objects)
        code, *_ = _prepare(raw, name, True, defold_only=True)
        unit, = _units(code)
        calls = _Calls(unit.function)
        if calls.indirect:
            raise Unsupported(f"indirect call in {name}")
        units[name] = unit
        for callee in calls.names:
            if callee in definitions:
                edges.add((name, callee))
                pending.append(callee)
            else:
                missing.add(callee)
        # Initializers and object types can reference further file-scope names.
        needed, seen = list(refs), set()
        while needed:
            ref = needed.pop()
            if ref in seen:
                continue
            seen.add(ref)
            if ref in providers:
                needed.extend(_references(providers[ref][2]) - seen)
            elif ref in external_objects:
                objects.add(ref)
    dag = CallDAG({name: u.function for name, u in units.items()}, frozenset(edges))
    dag.bottom_up(function)
    return dag, missing, objects


def _index_function_sources(candidates):
    """Shortlist source files. CIL decides which definitions actually exist."""
    index = {}
    for path in candidates:
        source = path.read_text(encoding="utf-8-sig", errors="replace")
        source = re.sub(r"(?m)^[ \t]*#(?:\\\r?\n|[^\n])*", "", source)
        try:
            externals = _externals(source)
        except Unsupported:
            # Attribute syntax or mutually exclusive preprocessor branches
            # can make the raw source unparseable. Use an overinclusive
            # shortlist and demand a definition in the elaborated TU.
            names = re.findall(r"\b([A-Za-z_]\w*)\s*\([^;{}]*\)\s*\{", source)
        else:
            names = [e.definition for e in externals if e.definition and "static" not in {
                m[0] for m in lex(source[e.start:e.stop].split("{", 1)[0]) if m.lastgroup == "id"}]
        for name in set(names):
            index.setdefault(name, set()).add(path)
    return index


def _check_helper_effects(unit, dag, *, scalar=False, modular=False):
    """Check a helper's footprint relative to its caller's automatic storage."""
    from veriplanner.support._c_source import value_type

    function = unit.function
    body = function.ast.body
    nodes = tuple(walk(body))
    params = function.parameters
    arrays = {n.name for n in nodes if isinstance(n, C.Decl) and isinstance(n.type, C.ArrayDecl)}
    locals_ = set(params) | {n.name for n in nodes if isinstance(n, C.Decl) and n.name}
    pointers = {n for n, t in params.items() if isinstance(resolve_type(t, function.typedefs)[0], C.PtrDecl)}
    callee_names = dag.callees(function.name)
    objects = readonly_objects(unit)
    check_bindings(body, set(params) | set(objects) | set(callee_names), unit=unit)

    def owner(n):
        if isinstance(n, C.ID) and n.name in locals_ - pointers:
            return n.name
        if isinstance(n, C.ArrayRef):
            return pointed(n.name)
        if isinstance(n, C.StructRef) and n.type == ".":
            return owner(n.name)
        if isinstance(n, C.UnaryOp) and n.op == "*":
            return pointed(n.expr)
        return None

    def pointed(n):
        if isinstance(n, C.ID) and n.name in arrays | pointers:
            return n.name
        if isinstance(n, C.UnaryOp) and n.op == "&":
            return owner(n.expr)
        if isinstance(n, C.BinaryOp) and n.op in ("+", "-"):
            return pointed(n.left) or (pointed(n.right) if n.op == "+" else None)
        return None

    ret = function.ast.decl.type.type
    if (isinstance(resolve_type(ret, function.typedefs)[0], C.PtrDecl)
            or scalar and (pointers or value_type(ret, function.typedefs) == "void")):
        raise Unsupported(f"helper {function.name} requires a scalar return and scalar contract inputs")
    if modular and any({"volatile", "_Atomic"} & resolve_type(t, function.typedefs)[1]
                       for t in params.values()):
        raise Unsupported(f"volatile parameter in modular helper {function.name}")
    for name in pointers:
        typ, quals = resolve_type(params[name], function.typedefs)
        base, pointee_quals = resolve_type(typ.type, function.typedefs)
        if not isinstance(base, C.TypeDecl) or not isinstance(base.type, C.IdentifierType) or (
                {"volatile", "_Atomic"} & (quals | pointee_quals)):
            raise Unsupported(f"unmodelled pointer footprint of {function.name}")
    def declared_types(node):
        base, quals = resolve_type(node, function.typedefs)
        yield base, quals
        for _, nested in base.children():
            yield from declared_types(nested)

    for node in nodes:
        if isinstance(node, C.Decl):
            resolved = tuple(declared_types(node.type))
            if node.storage or any(isinstance(t, (C.FuncDecl, C.PtrDecl)) for t, _ in resolved):
                raise Unsupported(f"nonautomatic or aliased local in {function.name}: {node.name}")
            if modular and any({"volatile", "_Atomic"} & (quals | set(getattr(t, "quals", ()) or ()))
                               for t, quals in resolved):
                raise Unsupported(f"volatile evaluation in modular helper {function.name}")
        if isinstance(node, C.UnaryOp) and node.op == "*" and pointed(node.expr) is None:
            raise Unsupported(f"nonlocal pointer read in {function.name}")
        if isinstance(node, C.Assignment) or isinstance(node, C.UnaryOp) and node.op in ("++", "--", "p++", "p--"):
            target = node.lvalue if isinstance(node, C.Assignment) else node.expr
            if owner(target) is None:
                raise Unsupported(f"nonlocal write in {function.name}")
        if isinstance(node, C.FuncCall):
            callee = dag.nodes[node.name.name]
            args = node.args.exprs if node.args else ()
            if len(args) != len(callee.parameters):
                raise Unsupported(f"unmodelled call signature of {callee.name}")
            for arg, typ in zip(args, callee.parameters.values()):
                if isinstance(resolve_type(typ, callee.typedefs)[0], C.PtrDecl) and pointed(arg) is None:
                    raise Unsupported(f"nonlocal pointer argument to {callee.name}")


def _bundle_cil(raw, function, dag, override):
    headers, context, definitions, declarations = set(), {}, [], []
    off = fp_contract_pragmas(raw)
    positions = []
    for name in dag.bottom_up(function):
        target, _, spec, code, providers, refs = _standalone(
            raw, name, override if name == function else None, False, allowed_definitions=dag.nodes)
        needed, selected = _dependency_context(providers, refs - dag.nodes.keys(), True)
        positions.append(target.start)
        headers.update(needed)
        context.update(selected)
        definitions.append("\n".join(filter(None, (spec, code))))
        source, *_ = _prepare(raw, name, True, defold_only=True)
        unit, = _units(source)
        if name != function:
            _check_helper_effects(unit, dag)
        else:
            check_bindings(unit.function.ast.body, set(unit.function.parameters) | set(readonly_objects(unit))
                           | set(dag.callees(name)), unit=unit)
            # A pointer output of a helper must be rooted in storage visible
            # to the caller, including at the outermost call boundary.
            if any(isinstance(resolve_type(t, dag.nodes[n].typedefs)[0], C.PtrDecl)
                   for n in dag.callees(name) for t in dag.nodes[n].parameters.values()):
                _check_helper_effects(unit, dag)
        declarations.append(render(unit.function.ast.decl) + ";")
    if off and min(positions) < off[0].start() < max(positions):
        raise Unsupported("cannot reorder CIL definitions with different FP_CONTRACT settings")
    _place_fp_pragma(raw, min(positions), context)
    return "\n".join([*(f"#include <{h}.h>" for h in sorted(headers)),
                      *(context[k] for k in sorted(context)), *declarations, *definitions, ""])


def _discover_static_helpers(raw, function):
    """Inspect reachable definitions in the elaborated TU, including nested callees."""
    definitions = {e.definition: e for e in _externals(_printed_view(raw)) if e.definition}
    if function in definitions and len(definitions) == 1:
        return []
    pragmas = fp_contract_pragmas(raw)
    off = {name for name, entry in definitions.items() if any(m.start() < entry.start for m in pragmas)}

    @lru_cache(maxsize=None)
    def unit(name):
        source, *_ = _prepare(raw, name, True, defold_only=True)
        parsed, = _units(source)
        return parsed

    def callees(nodes):
        return {n.name.name for n in nodes if isinstance(n, C.FuncCall) and isinstance(n.name, C.ID)}

    def statement_count(stmt):
        if isinstance(stmt, C.Compound):
            return sum(map(statement_count, stmt.block_items or ()))
        if isinstance(stmt, (C.Case, C.Default)):
            return sum(map(statement_count, stmt.stmts or ()))
        if isinstance(stmt, C.If):
            return 1 + sum(statement_count(arm) for arm in (stmt.iftrue, stmt.iffalse) if arm is not None)
        if isinstance(stmt, C.Switch):
            return 1 + statement_count(stmt.stmt)
        return 1

    def eligible(name, visiting):
        if name not in definitions or name in visiting or (name in off) != (function in off):
            return None
        try:
            u = unit(name)
        except Unsupported:
            return None
        ast = u.function.ast
        if "static" not in ast.decl.storage:
            return None
        if any(isinstance(n, C.Goto) for n in walk(ast.body)):
            try:
                restored, _ = _defold(u)
                u, = _units(restored)
                ast = u.function.ast
            except Unsupported:
                return None
        nodes = list(walk(ast.body))
        calls = callees(nodes)
        try:
            # Bind identifiers at their actual program points. A same-named
            # local in a different scope cannot hide a file-scope dependency.
            check_bindings(ast.body, set(u.function.parameters) | calls, unit=u)
        except Unsupported:
            return None
        if any(isinstance(n, (C.For, C.DoWhile, C.While, C.Goto, C.Label, C.ArrayRef, C.PtrDecl,
                              C.ArrayDecl, C.CompoundLiteral)) or
               isinstance(n, C.UnaryOp) and n.op in ("&", "*") or
               isinstance(n, C.FuncCall) and not isinstance(n.name, C.ID) or
               isinstance(n, C.Decl) and n.storage for n in nodes):
            return None
        interface = [ast.decl.type.type, *u.function.parameters.values()]
        if any(not isinstance(t := resolve_type(typ, u.function.typedefs)[0], C.TypeDecl)
               or not isinstance(t.type, C.IdentifierType) for typ in interface):
            return None
        tags = {(type(t), t.name): t for d in u.tree.ext if isinstance(d, (C.Decl, C.Typedef))
                for t in walk(d.type) if isinstance(t, (C.Struct, C.Union)) and t.name and t.decls}

        def local_value(typ, seen=frozenset()):
            base, quals = resolve_type(typ, u.function.typedefs)
            if not isinstance(base, C.TypeDecl) or quals - {"const"}:
                return False
            if isinstance(base.type, C.IdentifierType):
                return True
            key = (type(base.type), getattr(base.type, "name", None))
            aggregate = base.type if getattr(base.type, "decls", None) else tags.get(key)
            return bool(aggregate and key not in seen and all(
                local_value(field.type, seen | {key}) for field in aggregate.decls))

        if any(not local_value(n.type) for n in nodes if isinstance(n, (C.Decl, C.Typename))):
            return None
        if statement_count(ast.body) > 15:
            return None
        closure = {name}
        for callee in sorted(calls):
            nested = eligible(callee, visiting | {name})
            if nested is None:
                return None
            closure.update(nested)
        return closure

    found = set()
    for name in sorted(callees(walk(unit(function).function.ast.body))):
        found.update(eligible(name, {function}) or ())
    return sorted(found)


_PRINT_OPTIONS = ("-machdep", "x86_64", "-keep-logical-operators", "-no-unicode", "-no-collapse-call-cast")


def _print_runner(runner):
    runner = runner if runner is not None else NativeDockerRunner()
    if hasattr(runner, "tools"):
        runner = copy(runner)
        binding = dict(runner.tools["framac-wp"], default_args=[])
        runner.tools = {**runner.tools, "framac-wp": binding}
    return runner


def reprint_cil(source, function, *, inline_static_helpers=False, runner=None, log_dir=None, timeout_s=30.0):
    """Reprint an elaborated TU in ASCII and optionally inline its pure local helpers."""
    inline = _discover_static_helpers(source, function) if inline_static_helpers else []
    folder = output_path(log_dir if log_dir is not None else tempfile.gettempdir())
    folder.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="cil-reprint-", dir=folder))
    (directory / "input.c").write_bytes(source.encode("utf-8"))
    command = [*_PRINT_OPTIONS, "-print", "-ocode", "/work/printed.c"]
    if inline:
        command.extend(["-inline-calls", ",".join(inline)])
    run = _print_runner(runner).run("framac-wp", [*command, "/work/input.c"],
                                     mounts=[MountSpec(directory, "/work", False)], timeout_s=timeout_s)
    for stream in ("stdout", "stderr"):
        (directory / f"frama-c.{stream}.log").write_text(getattr(run, stream), encoding="utf-8")
    if run.timed_out:
        raise TimeoutError(f"Frama-C reprint timed out; see {directory}")
    if run.returncode or run.cancelled or not run.termination_confirmed:
        raise Unsupported(f"Frama-C reprint failed (exit {run.returncode}); see {directory}")
    return (directory / "printed.c").read_text(encoding="utf-8"), tuple(inline)


def canonicalize_with_cil(source: str | Path, function: str | None = None, *,
                          include_dirs=(), defines=(), extra_cpp_args=(), inline_calls=(),
                          inline_static_helpers: bool = False,
                          compile_db: str | Path | None = None, no_frama_c_stdlib: bool = False, print_libc=False,
                          compilation_db: str | Path | None = None, extra_sources=(), source_dirs=(),
                          discover_sources: bool = True,
                          musl_root: str | Path | None = None, contract_override: str | None = None,
                          helper_mode: str | None = None, helper_stubs=None,
                          runner=None, log_dir=None, timeout_s=60.0) -> CILArtifact:
    """Elaborate C, then bind detached ACSL or an explicit override to the printed target.

    Each invocation owns a new evidence directory, including failed invocations.
    The metadata hashes its inputs and outputs. The returned manifest additionally
    hashes the metadata itself (a file cannot contain its own SHA256).
    Use helper_mode="bundle" to retain the reachable definitions in one TU, or
    "inline" to elaborate the same graph and inline its concrete calls.
    Set discover_sources=False to restrict translation units to source and
    extra_sources, including when a missing symbol has a nearby definition.
    """
    if type(discover_sources) is not bool:
        raise ValueError("discover_sources must be a boolean")
    if helper_mode not in (None, "bundle", "inline"):
        raise ValueError("expected helper_mode 'bundle' or 'inline'")
    if helper_mode and (inline_calls or inline_static_helpers or not function):
        raise ValueError("helper discovery requires a function and selects its own inline calls")
    if helper_stubs and helper_mode != "inline":
        raise ValueError("helper stubs require helper_mode='inline'")
    path = source if isinstance(source, Path) else None
    if path is None and "\n" not in source and not any(c in source for c in "{};"):
        if Path(source).is_file():
            path = Path(source)
    path = path.resolve(strict=True) if path is not None else None
    root = Path(musl_root).resolve(strict=True) if musl_root is not None else None
    base = output_path(log_dir if log_dir is not None else tempfile.gettempdir())
    if root is not None and base.is_relative_to(root):
        raise ValueError("CIL evidence directory overlaps read-only musl source")
    base.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="cil-", dir=base))
    raw = path.read_bytes() if path else source.encode("utf-8")
    (directory / "input.c").write_bytes(raw)
    raw_hash = sha256_file(directory / "input.c")
    mounts = [MountSpec(directory, "/work", False)]
    if compile_db is not None and compilation_db is not None:
        raise ValueError("pass one compilation database")
    database = compile_db if compile_db is not None else compilation_db
    db = Path(database).resolve(strict=True) if database is not None else None
    db_dir = db.parent if db and db.is_file() else db
    input_path = "/work/input.c"
    if path and root and path.is_relative_to(root):
        input_path = "/musl/" + path.relative_to(root).as_posix()
    elif path and db_dir and path.is_relative_to(db_dir):
        input_path = "/compile_db/" + path.relative_to(db_dir).as_posix()
    elif path:
        mounts.append(MountSpec(path.parent, "/src"))
        input_path = "/src/" + path.name
    original_source = raw.decode("utf-8")
    spec = _input_spec(original_source, function)
    function = spec.function
    args = [*_PRINT_OPTIONS, "-print", "-ocode", "/work/cil_raw.c"]
    cpp = []
    inline = list(inline_calls)
    if root or no_frama_c_stdlib:
        args.append("-no-frama-c-stdlib")
    if print_libc:
        args.append("-print-libc")
    for i, inc in enumerate(include_dirs):
        dest = f"/inc{i}"
        mounts.append(MountSpec(Path(inc).resolve(strict=True), dest))
        cpp.append("-I" + dest)
    cpp.extend(s if s.startswith("-D") else "-D" + s for s in defines)
    if root:
        mounts.append(MountSpec(root, "/musl"))
        cpp.extend(["-Dhidden=", "-I/gen_inc", "-I/musl/src/internal", "-I/musl/src/include",
                    "-I/musl/arch/x86_64", "-I/musl/arch/generic", "-I/musl/include"])
        # FORCE_EVAL dispatches on sizeof. The printer retains even the
        # unreachable arms, which still need definitions in standalone C.
        family = ("fp_force_evalf", "fp_force_eval", "fp_force_evall")
        if set(inline).intersection(family) and re.search(rb"\bFORCE_EVAL\s*\(", raw):
            inline.extend(n for n in family if n not in inline)
    if spec.masked is not None:
        if path:
            cpp.extend(("-iquote", str(Path(input_path).parent.as_posix())))
        input_path = "/work/cil_detached_input.c"
        (directory / "cil_detached_input.c").write_bytes(spec.masked.encode())
    cpp.extend(extra_cpp_args)
    cpp_index = len(args)
    if cpp:
        args.append("-cpp-extra-args=" + shlex.join(cpp))
    if inline and not inline_static_helpers:
        args.extend(("-inline-calls", ",".join(inline)))
    if db is not None:
        mounts.append(MountSpec(db_dir, "/compile_db"))
        args.extend(("-compilation-db", "/work/compile_commands.json"))
    sources = {}
    active_inline = None
    builtins = False
    build_inputs, scanned_mounts = {}, set()

    def register(paths):
        for entry in paths:
            extra = Path(entry).resolve(strict=True)
            if extra == path or extra in sources:
                continue
            if not extra.is_file() or extra.suffix != ".c":
                raise ValueError("auxiliary inputs must be C source files")
            mount = next((m for m in mounts if m.read_only and extra.is_relative_to(Path(m.host_path))),None)
            if mount is None:
                mount = MountSpec(extra.parent,f"/tu{len(sources)}")
                mounts.append(mount)
            target = mount.container_path + "/" + extra.relative_to(mount.host_path).as_posix()
            sources[extra] = (target, sha256_file(extra))

    register(extra_sources)
    runner = _print_runner(runner)

    meta = dict(source_path=str(path) if path else None, raw_source_sha256=raw_hash,
                contract_override=contract_override, function_name=function,
                musl_root=str(root) if root else None, inline_calls=inline)

    if spec.masked is not None:
        meta["detached_input_sha256"] = digest(spec.masked)

    def elaborate():
        command = list(args)
        if builtins:
            updated = "-cpp-extra-args=" + shlex.join([*cpp,"-include","/work/c11_builtins.h"])
            command[cpp_index:cpp_index + int(bool(cpp))] = [updated]
        if active_inline:
            command.extend(["-inline-calls", ",".join(active_inline)])
        command.extend([input_path, *(target for target,_ in sources.values())])
        if db is not None:
            stage_database(db, directory, mounts, path, input_path,
                           extra_inputs=((extra,target) for extra,(target,_) in sources.items()))
        if helper_mode:
            # Pin headers on each mounted source/include search path and the
            # original compilation database before accepting the CIL output.
            for mount in mounts:
                if not mount.read_only or Path(mount.host_path).is_relative_to(directory):
                    continue
                mounted = Path(mount.host_path)
                if mounted in scanned_mounts:
                    continue
                scanned_mounts.add(mounted)
                inputs = (mounted,) if mounted.is_file() else (
                    p for p in mounted.rglob("*") if p.suffix in {".h", ".inc", ".inl"} and p.is_file()
                    and not p.is_relative_to(base))
                for item in inputs:
                    key = str(item.resolve())
                    if key not in build_inputs:
                        build_inputs[key] = sha256_file(item)
            if db is not None:
                key = str(db / "compile_commands.json" if db.is_dir() else db)
                if key not in build_inputs:
                    build_inputs[key] = sha256_file(Path(key))
            meta["build_inputs"] = build_inputs
        if sources:
            meta["extra_sources"] = [{"path":str(extra),"input":target,"sha256":digest}
                                     for extra,(target,digest) in sources.items()]
        run = runner.run("framac-wp", command, mounts=mounts, timeout_s=timeout_s)
        for stream in ("stdout", "stderr"):
            (directory / f"frama-c.{stream}.log").write_bytes(getattr(run, stream).encode())
        output = run.stdout + "\n" + run.stderr
        warnings = tuple(line.strip() for line in output.splitlines()
                         if "warning:" in line.lower())
        meta.update(frama_c_command=tuple(run.command), wall_s=run.wall_s, returncode=run.returncode,
                    timed_out=run.timed_out, warnings=warnings)
        if run.timed_out or run.cancelled or not run.termination_confirmed:
            raise Unsupported(f"Frama-C elaboration failed (exit {run.returncode}); see {directory}")
        if helper_mode and re.search(r"\b(?:incompatible|conflicting|multiple definitions|redefinition)\b",
                                     output, re.I):
            raise Unsupported(f"incompatible CIL linkage; see {directory}")
        if (spec.masked is not None and
                sha256_file(directory / "cil_detached_input.c") != meta["detached_input_sha256"]):
            raise Unsupported("detached input changed during CIL elaboration")
        if sha256_file(directory / "input.c") != raw_hash or path and sha256_file(path) != raw_hash:
            raise Unsupported("source changed during CIL elaboration")
        if any(sha256_file(p) != digest for p,(_,digest) in sources.items()):
            raise Unsupported("auxiliary C source changed during elaboration")
        if any(sha256_file(Path(p)) != expected for p, expected in build_inputs.items()):
            raise Unsupported("build input changed during CIL elaboration")
        if run.returncode:
            raise CILPrintError(f"Frama-C elaboration failed (exit {run.returncode}); see {directory}")
        return (directory / "cil_raw.c").read_bytes().decode("utf-8")

    try:
        if root:
            gen = generate_headers(root, directory / "gen_inc", output_root=directory)
            mounts.append(MountSpec(gen, "/gen_inc"))
        try:
            raw_cil = elaborate()
        except Unsupported:
            raise
        except ValueError as exc:
            raise Unsupported(str(exc)) from exc
        builtin_header = builtin_profile(raw_cil)
        if builtin_header:
            (directory/"c11_builtins.h").write_bytes(builtin_header.encode())
            builtins = True
            raw_cil = elaborate()
        if function is None:
            names = {e.definition for e in _externals(_printed_view(raw_cil)) if e.definition}
            if path and path.stem in names:
                function = path.stem
            elif len(names) > 1:
                # Headers may have added inline definitions. Only infer from
                # the caller's translation unit when there is one match.
                hints = re.sub(r"(?m)^[ \t]*#[^\n]*", "", raw.decode("utf-8-sig"))
                try:
                    candidates = names & {e.definition for e in _externals(hints)}
                except Unsupported:
                    candidates = set()
                if len(candidates) == 1:
                    function, = candidates
                elif inline_static_helpers:
                    public = [e.definition for e in _externals(_printed_view(raw_cil))
                              if e.definition in candidates and "static" not in {
                                  m[0] for m in lex(raw_cil[e.start:e.stop].split("{", 1)[0])}]
                    if len(public) == 1:
                        function, = public
        bundled = None
        if helper_mode:
            dirs = source_dirs or ((path.parent,) if db is None and path else ())
            candidates = auxiliary_candidates(dirs, db) if discover_sources else ()
            index = _index_function_sources(candidates)
            while True:
                dag, missing, objects = _inspect_cil_calls(raw_cil, function)
                if not missing and not objects:
                    break
                selected = set(resolve_readonly_sources(objects, candidates, {path, *sources}))
                for name in sorted(missing):
                    providers = index.get(name, set()) - {path, *sources}
                    if len(providers) > 1:
                        raise Unsupported(f"ambiguous definition of helper {name}")
                    selected.update(providers)
                if not selected and missing:
                    # Macros and included implementation files can introduce
                    # definitions with no literal declarator in the source.
                    selected.update(set(candidates) - {path, *sources})
                if not selected:
                    raise Unsupported("missing definitions: " + ", ".join(sorted(missing | objects)))
                register(sorted(selected))
                raw_cil = elaborate()
                # Newly reached sources can use the same compiler builtin
                # profile as the original translation unit.
                profile = builtin_profile(raw_cil)
                if profile and profile != builtin_header:
                    builtin_header = "".join(dict.fromkeys((builtin_header + profile).splitlines(keepends=True)))
                    (directory / "c11_builtins.h").write_bytes(builtin_header.encode())
                    builtins = True
                    raw_cil = elaborate()
            bundled = _bundle_cil(_recover_spec(original_source, raw_cil, spec), function, dag, contract_override)
            meta.update(helper_mode=helper_mode, call_edges=sorted(dag.edges))
            if helper_mode == "inline":
                order = dag.bottom_up(function, stop_at=helper_stubs or ())
                frontier = set(order) & (helper_stubs or {}).keys()
                if frontier != set(helper_stubs or ()):
                    raise Unsupported("helper stubs must match a reachable modular call boundary")
                active_inline = [name for name in order if name != function and name not in frontier]
                meta.update(inline_calls=active_inline, modular_calls=sorted(frontier))
                (directory / "cil_before_inline.c").write_bytes(raw_cil.encode())
                if active_inline:
                    raw_cil = elaborate()
        elif discover_sources and (source_dirs or db is not None):
            _, _, _, _, providers, refs = _standalone(raw_cil, function, contract_override, True)
            view = _printed_view(raw_cil)
            missing = set()
            for entry in _externals(view):
                if not entry.definition:
                    tokens = {m[0] for m in lex(view[entry.start:entry.stop])}
                    if "const" in tokens and "=" not in tokens and "(" not in tokens:
                        missing.update((refs & tokens) - providers.keys())
            if missing:
                selected = resolve_readonly_sources(missing, auxiliary_candidates(source_dirs, db), {path, *sources})
                if selected:
                    register(selected)
                    raw_cil = elaborate()
        if inline_static_helpers:
            discovered = _discover_static_helpers(raw_cil, function)
            meta.update(auto_inline_calls=discovered, discovery_command=meta["frama_c_command"])
            inline = list(dict.fromkeys([*inline, *discovered]))
            meta["inline_calls"] = inline
            if inline:
                (directory / "cil_raw.c").rename(directory / "cil_before_inline.c")
                for stream in ("stdout", "stderr"):
                    (directory / f"frama-c.{stream}.log").rename(directory / f"discovery.{stream}.log")
                active_inline = inline
                raw_cil = elaborate()
        command, warnings = meta["frama_c_command"], meta["warnings"]
        if helper_mode == "bundle":
            canonical, count, name, original = bundled, 0, function, None
        else:
            canonical, count, name, original = _extract(
                _recover_spec(original_source, raw_cil, spec), function, True, contract_override,
                inlined=inline_static_helpers and bool(inline) or bool(active_inline),
                retain_cil_returns=bool(sources and inline) or helper_mode == "inline", stubs=helper_stubs)
        _check_preservation(original_source, canonical, name, spec, contract_override)
        (directory / "canonical.c").write_bytes(canonical.encode())
        meta.update(function_name=name, canonical_sha256=digest(canonical), raw_cil_sha256=digest(raw_cil),
                    de_folded_returns=count)
        if contract_override is not None:
            meta.update(original_printed_contract=original, override_stage="printed target contract")
    except Exception as exc:
        meta["error"] = str(exc)
        raise
    finally:
        files = {p.relative_to(directory).as_posix(): sha256_file(p)
                 for p in sorted(directory.rglob("*")) if p.is_file()}
        metadata = directory / "cil_meta.json"
        metadata.write_bytes(json.dumps(dict(meta, files=files), indent=2, ensure_ascii=False).encode())
        files[metadata.name] = sha256_file(metadata)
    return CILArtifact(name, canonical, raw_cil, raw_hash, meta["canonical_sha256"], meta["raw_cil_sha256"],
                       count, command, str(directory), files, warnings)
