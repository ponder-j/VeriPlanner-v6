"""C/ACSL source-bound goals and binding invariants."""
from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache, reduce
from types import MappingProxyType

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import parse_contract
from veriplanner.decomp.musl_prep import walk
from veriplanner.frontend.clang_c import ClangParseError
from veriplanner.support._c_source import (
    _ALL_BMC_TYPES,
    FP_CONTRACT_OFF,
    OPAQUE_POINTERS,
    Unsupported,
    annotation,
    annotation_body,
    check_helper_call,
    check_unused_opaque,
    contracted_helpers,
    declare,
    fp_contract_pragmas,
    normalize_math_types,
    parameter_type,
    parse_units,
    preprocessing_directives,
    readonly_objects,
    source_text,
    standard_math_calls,
    statement_refs,
    uncontracted_externs,
    value_type,
)
from veriplanner.support._c_source import check_bindings as _check_bindings
from veriplanner.support._predicate import Expr, check_scope, parse, pre_expr, rename_free

_TRUE, _FALSE = r"\true", r"\false"
_LOOPS = (C.While, C.For, C.DoWhile)
_MEMORY = {r"\valid", r"\valid_read", r"\initialized", r"\separated"}
_FORBIDDEN = re.compile(r"\b(?:admit\w*|axiom\w*|assume\s+\\false)\b", re.I)


def _conjunction(parts):
    return reduce(lambda a, b: Expr("&&", (a, b)), map(parse, parts)).text if parts else _TRUE


def _conjuncts(expr):
    if expr.op == "&&":
        for child in expr.args:
            yield from _conjuncts(child)
    else:
        yield expr


def _input_type(text):
    typ = " ".join(normalize_math_types(text).split())
    if typ.replace(" *", "*") in {"void*", "const void*"}:
        return typ.replace(" *", "*").replace("*", " *")
    if typ not in _ALL_BMC_TYPES:
        words = typ.removesuffix("*").split()
        base = " ".join(word for word in words if word != "const")
        if not typ.endswith("*") or base not in _ALL_BMC_TYPES:
            raise Unsupported("expected a scalar or single-level scalar pointer")
        return ("const " if "const" in words else "") + base + " *"
    return typ


def _signature(typ, name, params):
    args = ", ".join(declare(t, n) for n, t in params) or "void"
    return f"{typ} {name}({args})"


@lru_cache(maxsize=128)
def _snapshots(formals):
    return MappingProxyType({n: "vp_pre_" + n for n, _ in formals})


def _structure(body, external_labels=()):
    labels, jumps = [], set()

    def visit(n, brk=False, cont=False, switch=False):
        if isinstance(n, C.Goto):
            jumps.add(n.name)
        if isinstance(n, C.Label):
            labels.append(n.name)
        if (isinstance(n, C.Break) and not brk or isinstance(n, C.Continue) and not cont
                or isinstance(n, (C.Case, C.Default)) and not switch):
            raise Unsupported("control transfer crosses the fragment boundary")
        loop = isinstance(n, _LOOPS)
        dispatch = isinstance(n, C.Switch)
        for _, child in n.children():
            visit(child, brk or loop or dispatch, cont or loop, switch or dispatch)
    visit(body)
    if (jumps.difference(labels, external_labels) or len(labels) != len(set(labels))
            or set(labels).intersection(external_labels)):
        raise Unsupported("goto crosses the fragment boundary or label is ambiguous")


@lru_cache(maxsize=128)
def _unit(context, return_type, parameters, body, external_labels):
    code = context + "\n" + _signature(return_type, "vp_block", parameters) + " {\n" + body + "\n}"
    try:
        units = parse_units(code, external_labels=external_labels)
    except ClangParseError as exc:
        raise Unsupported(f"invalid fragment or goto boundary: {exc}") from exc
    if len(units) != 1 or units[0].function.name != "vp_block" or units[0].closing != len(code)-1:
        raise Unsupported("fragment must form one standalone function")
    unit, = units
    readonly_objects(unit)
    return unit


def _scalar_type(typ, typedefs=None):
    if isinstance(typ, C.TypeDecl) and isinstance(typ.type, C.IdentifierType):
        value = value_type(typ, typedefs)
        if value in _ALL_BMC_TYPES:
            return value
    return None


def _top_decls(unit):
    """Locals that the scalar proof interface can bind."""
    return {n.name: t for _, n in unit.statements if isinstance(n, C.Decl)
            and (t := _scalar_type(n.type, unit.function.typedefs))}


def _names(text):
    return set(re.findall(r"\b[A-Za-z_]\w*\b", text))


def _pointer_names(goal):
    return {n for n, t in goal.parameters if t.endswith("*")} | {
        goal.entry_snapshots[n] for n, t in goal.formals if t.endswith("*")}


def _fragment_refs(goal):
    unit = goal._unit
    refs = statement_refs(unit, unit.opening, unit.closing)
    return refs | _names(" ".join((goal.normal_post, goal.return_post, *_jump_posts(goal).values())))


def _uses_pointer(goal):
    pointers = _pointer_names(goal)
    return bool(pointers and pointers & _fragment_refs(goal))


def _jump_posts(goal):
    if not goal.label_posts:
        return {}
    targets = {n.name for n in walk(goal._unit.function.ast.body) if isinstance(n, C.Goto)}
    return {label: pred for label, pred in goal.label_posts if label in targets}


def _label_map(posts):
    keywords = ("auto break case char const continue default do double else enum extern float for goto if "
                "inline int long register restrict return short signed sizeof static struct switch typedef union "
                "unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Complex _Generic _Imaginary "
                "_Noreturn _Static_assert _Thread_local").split()
    labels = {}
    for name, pred in posts.items() if isinstance(posts, Mapping) else posts:
        if (not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name)
                or name.startswith("vp_") or name in keywords):
            raise Unsupported("invalid external label name")
        if name in labels and parse(labels[name]) != parse(pred):
            raise Unsupported("ambiguous external label postcondition")
        labels[name] = pred
    return labels


def _locals_at_jumps(unit, label):
    locals_ = {}
    for _, stmt in unit.statements:
        if any(isinstance(n, C.Goto) and n.name == label for n in walk(stmt)):
            break
        if isinstance(stmt, C.Decl) and (typ := _scalar_type(stmt.type, unit.function.typedefs)):
            locals_[stmt.name] = typ
    return locals_


def _weaken_pointer_pre(pre, pointers, used):
    unused = pointers - used
    if not unused:
        return pre
    parts = [c.text for c in _conjuncts(parse(pre))
             if not (refs := _names(c.text)) & unused or refs & pointers & used]
    return _conjunction(parts)


def _preserved_memory(left):
    """Frame entry memory facts across purely local updates on the normal exit."""
    pointers = _pointer_names(left)
    if not pointers:
        return []
    written = set()
    for n in walk(left._unit.function.ast.body):
        if isinstance(n, C.FuncCall) or isinstance(n, C.UnaryOp) and n.op == "&":
            return []
        dest = n.lvalue if isinstance(n, C.Assignment) else (
            n.expr if isinstance(n, C.UnaryOp) and n.op in ("++", "--", "p++", "p--") else None)
        if dest is not None:
            while isinstance(dest, C.StructRef) and dest.type == ".":
                dest = dest.name
            if not isinstance(dest, C.ID):
                return []
            written.add(dest.name)
    already = set(_conjuncts(parse(left.normal_post)))
    return [c.text for c in _conjuncts(parse(left.pre)) if c not in already
            and _names(c.text) & pointers and not _names(c.text) & written
            and not re.search(r"(?<!&)&(?!&)", c.text)]


def _parts(unit):
    starts = list(dict.fromkeys(offset for offset, _ in unit.statements))
    return tuple(unit.source[a:b].strip() for a, b in zip(starts, starts[1:] + [unit.closing]))


def _loop_properties(unit):
    """Lines and kinds required in a direct WP report, never planner hints."""
    for comment in unit.comments:
        if not (unit.opening < comment.start() < unit.closing and annotation(comment)):
            continue
        offsets = []
        clauses = parse_contract(annotation_body(comment), lines=offsets)
        for clause, delta in zip(clauses, offsets, strict=True):
            if clause.kind == "loop":
                kind, *_ = clause.text.split(maxsplit=1) or [""]
                yield unit.line(comment.start()) + delta, kind


@lru_cache(maxsize=512)
def _has_loop_annotations(goal):
    return "loop" in goal.body and any(_loop_properties(goal._unit))


def _relocate_annotation(m, bindings):
    """Move scalar entry references without changing a source assertion's location."""
    clauses = parse_contract(annotation_body(m))
    if not clauses or any(c.behavior or c.kind not in ("assert", "loop") for c in clauses):
        raise Unsupported("unmodelled source annotation")
    if not re.search(r"\\(?:at|old)\b|\{\s*Pre\s*\}", m[0]):
        return m[0]
    lines = []
    for c in clauses:
        prefix, text = c.kind, c.text
        if c.name:
            prefix += " " + c.name + ":"
        if c.kind == "loop":
            match = re.fullmatch(r"(invariant|variant)\s+(.+)", text, re.S)
            if not match:
                if re.search(r"\\(?:at|old)\b|\{\s*Pre\s*\}", text):
                    raise Unsupported("cannot relocate an entry memory footprint")
                lines.append("loop " + text + ";")
                continue
            prefix, text = "loop " + match[1], match[2]
            if match[1] == "invariant" and (named := re.match(r"(\w+)\s*:(?!:)\s*", text)):
                prefix += " " + named[1] + ":"
                text = text[named.end():]
        lines.append(f"{prefix} {pre_expr(parse(text), bindings).text};")
    return "/*@ " + "\n".join(lines) + " */"


def _check_calls(unit, helpers, externs, *, before=None, leaf=False):
    math_calls = standard_math_calls(unit, helpers)
    for node in walk(unit.function.ast.body):
        if not isinstance(node, C.FuncCall):
            continue
        name = node.name.name if isinstance(node.name, C.ID) else None
        if node in math_calls:
            offset = unit.headers["math"]
        elif name in externs and name not in helpers:
            if leaf:
                raise Unsupported(f"uncontracted extern call in proof leaf: {name}")
            arity, offset = externs[name]
            if len(node.args.exprs if node.args else ()) != arity:
                raise Unsupported(f"extern call has mismatched arity: {name}")
        else:
            offset = check_helper_call(node, helpers).stop
        if before is not None and offset > before:
            raise Unsupported(f"helper prototype must precede its caller: {name}")
    return set(math_calls.values())


def _automatic_objects(parameters, nodes):
    return dict(parameters).keys() | {n.name for n in nodes if isinstance(n, C.Decl)
                                     and not set(n.storage) - {"auto", "register"}}


def _check_empty_frame(unit, automatic):
    """Only writes to objects with automatic storage can satisfy this frame."""
    for node in walk(unit.function.ast.body):
        if isinstance(node, C.Assignment):
            target = node.lvalue
        elif isinstance(node, C.UnaryOp) and node.op in ("++", "--", "p++", "p--"):
            target = node.expr
        else:
            continue
        while isinstance(target, C.StructRef) and target.type == ".":
            target = target.name
        if not isinstance(target, C.ID) or target.name not in automatic:
            raise Unsupported(r"assigns \nothing forbids writes through pointers or to nonlocal objects")


def _select_function(source, function):
    units = parse_units(source)
    matches = [u for u in units if function in (None, u.function.name)]
    if len(matches) != 1:
        raise Unsupported("expected one standalone source function")
    unit, = matches
    clauses = parse_contract(unit.function.contract)
    frames = [c for c in clauses if c.kind == "assigns"]
    if any(c.text != r"\nothing" for c in frames):
        raise Unsupported(r"stateful assigns clause is unsupported; expected assigns \nothing")
    if len(frames) > 1 or any(c.kind not in ("requires", "ensures", "assigns") or c.behavior for c in clauses):
        raise Unsupported("only unpartitioned requires, ensures and a single empty write frame are supported")
    siblings = [u for u in units if u is not unit]
    if not siblings:
        return source, unit, clauses, bool(frames)
    readonly_objects(unit)
    from veriplanner.decomp.cil_frontend import _references

    needed = _references(unit.function.ast, unit)
    pragmas = fp_contract_pragmas(source)
    for sibling in siblings:
        if sibling.function.name in needed:
            raise Unsupported(f"standalone C needs an inlined definition of {sibling.function.name}")
    for sibling in reversed(siblings):
        kept = "".join(FP_CONTRACT_OFF + "\n" for m in pragmas if sibling.start <= m.start() < sibling.opening)
        source = source[:sibling.start] + "\n" + kept + source[sibling.closing+1:]
    selected, = parse_units(source)
    return source, selected, clauses, bool(frames)


@dataclass(frozen=True)
class DualExitGoal:
    body: str
    pre: str
    normal_post: str
    return_post: str
    parameters: tuple[tuple[str, str], ...] = ()
    return_type: str = "int"
    context: str = ""
    formals: tuple[tuple[str, str], ...] = ()
    at_entry: bool = True
    label_posts: tuple[tuple[str, str], ...] = ()
    fp_contract: bool = True
    assigns_nothing: bool = False

    def __post_init__(self):
        if type(self.fp_contract) is not bool:
            raise ValueError("expected a Boolean C floating contraction setting")
        if type(self.assigns_nothing) is not bool:
            raise ValueError("expected a Boolean empty write frame setting")
        for attr in ("body", "context", "return_type"):
            object.__setattr__(self, attr, normalize_math_types(getattr(self, attr)))
        for attr in ("parameters", "formals"):
            supplied = getattr(self, attr)
            pairs = tuple((n, _input_type(t)) for n, t in (
                supplied.items() if isinstance(supplied, Mapping) else supplied))
            if len(dict(pairs)) != len(pairs) or any(not re.fullmatch(r"[A-Za-z_]\w*", n)
                                                     or n.startswith("vp_") and n != "vp_value"
                                                     for n, t in pairs):
                raise Unsupported("fragment inputs must have distinct, unreserved names")
            object.__setattr__(self, attr, pairs)
        if self.at_entry and not self.formals:
            object.__setattr__(self, "formals", self.parameters)
        if self.at_entry and not set(self.formals) <= set(self.parameters):
            raise Unsupported("missing original entry binding")
        if self.return_type not in _ALL_BMC_TYPES | {"void"}:
            raise Unsupported("expected a scalar or void result")
        labels = _label_map(self.label_posts)
        if _FORBIDDEN.search("\n".join((self.context, self.body, self.pre, self.normal_post, self.return_post,
                                        *labels.values()))):
            raise Unsupported("forbidden proof directive")
        pragmas = {m.start() for m in fp_contract_pragmas(self.context)}
        if any(m.start() not in pragmas and not re.match(r"#\s*include\b", m[0].strip())
               for m in preprocessing_directives(self.context)) or "#" in self.body:
            raise Unsupported("only standard includes and FP_CONTRACT OFF may precede a fragment")
        if pragmas:
            object.__setattr__(self, "fp_contract", False)
        unit = self._unit
        _structure(unit.function.ast.body, labels)
        if re.search(r"\bvp_\w+", self.body + self.context):
            raise Unsupported("reserved proof binding in source")
        nodes = tuple(walk(unit.function.ast.body))
        opaque = {n for n, t in (*self.parameters, *self.formals) if t in OPAQUE_POINTERS}
        check_unused_opaque(unit, opaque | {self.entry_snapshots[n] for n in opaque if n in self.entry_snapshots},
                            self.pre, self.normal_post, self.return_post, *labels.values())
        automatic = _automatic_objects(self.parameters, nodes)
        if self.assigns_nothing:
            _check_empty_frame(unit, automatic)
        constants = readonly_objects(unit)
        helpers = contracted_helpers(unit)
        externs = uncontracted_externs(unit)
        callees = helpers.keys() | externs.keys()
        if callees & dict(self.parameters).keys():
            raise Unsupported("helper shadowed by a parameter")
        callees |= _check_calls(unit, helpers, externs)
        _check_bindings(unit.function.ast.body, set(dict(self.parameters)) | set(constants) | callees, unit=unit)
        contracts = {offset for h in helpers.values() for offset in h.annotations}
        bindings = {n: n for n in constants} | dict(self.entry_snapshots)
        for m in unit.comments:
            if annotation(m):
                if m.start() in contracts:
                    continue
                if m.start() < unit.opening:
                    raise Unsupported("unmodelled file-scope annotation")
                _relocate_annotation(m, bindings)
        for n in nodes:
            if (isinstance(n, C.Decl) and (set(n.storage) - {"auto", "register"} or isinstance(n.type, C.FuncDecl))
                    or isinstance(n, C.Typedef)):
                raise Unsupported("fragment needs automatic storage and a standalone body")
            if isinstance(n, C.Return) and ((n.expr is None) != (self.return_type == "void")):
                raise Unsupported("return value does not match the function type")
        names = set(dict(self.parameters)) | set(constants) | set(self.entry_snapshots.values())
        def predicate(text, locals_=(), *, result=False):
            if re.search(r"\\(?:forall|exists)\b[^;]*\bvp_\w+", text):
                raise Unsupported("quantifier captures a reserved proof binding")
            node = pre_expr(parse(text), bindings)
            checked = rename_free(node, {r"\result": "0"}) if result else node
            check_scope(checked, names.union(locals_), set(self.entry_snapshots))
            return node.text

        object.__setattr__(self, "pre", predicate(self.pre))
        object.__setattr__(self, "normal_post", predicate(self.normal_post, _top_decls(unit)))
        object.__setattr__(self, "return_post", predicate(self.return_post, result=self.return_type != "void"))
        try:
            normalized = tuple((k, predicate(labels[k], _locals_at_jumps(unit, k))) for k in sorted(labels))
        except ValueError as exc:
            raise Unsupported(str(exc)) from exc
        object.__setattr__(self, "label_posts", normalized)

    @property
    def _unit(self):
        return _unit(self.context, self.return_type, self.parameters, self.body, tuple(sorted(dict(self.label_posts))))

    @property
    def entry_snapshots(self):
        return _snapshots(self.formals)

    @property
    def statements(self):
        return _parts(self._unit)

    @classmethod
    def from_source(cls, source, function=None, *, normal_post=_FALSE):
        src = source_text(source)
        try:
            src, u, clauses, assigns_nothing = _select_function(src, function)
        except ClangParseError as exc:
            raise Unsupported(f"invalid standalone C: {exc}") from exc
        if re.search(r"\bvp_\w+", src):
            raise Unsupported("vp_* names are reserved for proof bindings")
        f = u.function
        # Inspect the original declarators before C's array parameter adjustment:
        # a side effect in a VLA extent would otherwise disappear.
        original_params = f.ast.decl.type.args
        params = []
        for p in original_params.params if original_params else ():
            if isinstance(p, C.Typename) and value_type(p.type) == "void":
                continue
            if not isinstance(p, C.Decl) or not p.name:
                raise Unsupported("expected named, non-variadic function parameters")
            params.append((p.name, parameter_type(p.type, f.typedefs)))
        params = tuple(params)
        if any(isinstance(n, C.FuncCall) and isinstance(n.name, C.ID) and n.name.name == f.name
               for n in walk(f.ast.body)):
            raise Unsupported("recursive call requires a separate contract proof")
        _check_calls(u, contracted_helpers(u), uncontracted_externs(u), before=u.start)
        if assigns_nothing:
            nodes = walk(f.ast.body)
            _check_empty_frame(u, _automatic_objects(params, nodes))
        post = [c.text for c in clauses if c.kind == "ensures"]
        if not post:
            raise Unsupported("missing original ensures")
        snaps = {n: "vp_pre_" + n for n, _ in params}
        bindings = {n: n for n in readonly_objects(u)} | snaps
        q = rename_free(pre_expr(parse(_conjunction(post)), bindings), snaps)
        prefix, suffix = src[:u.start], src[u.closing+1:]
        # Moving the suffix before the lowered function must not change its
        # contraction mode. Preserve an OFF in front of this definition.
        off = fp_contract_pragmas(src)
        for pragma in reversed(off):
            if pragma.start() > u.closing:
                suffix = suffix[:pragma.start()-u.closing-1] + suffix[pragma.end()-u.closing-1:]
        if any(u.start <= pragma.start() < u.opening for pragma in off):
            prefix += "\n" + FP_CONTRACT_OFF + "\n"
        goal = cls(src[u.opening+1:u.closing].strip(),
                   _conjunction([c.text for c in clauses if c.kind == "requires"]),
                   normal_post, q.text, params, value_type(f.ast.decl.type.type, f.typedefs),
                   prefix + "\n" + suffix, params, assigns_nothing=assigns_nothing)
        # Presentation provenance only. A replaced/split goal gets its own coordinates.
        # Rule replay and serialized proof identity depend solely on dataclass fields.
        object.__setattr__(goal, "_source_unit", u)
        return goal
