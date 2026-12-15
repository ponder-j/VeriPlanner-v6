"""Coordinate-preserving standalone C front end. No filesystem preprocessor."""
from __future__ import annotations

import hashlib
import re
from bisect import bisect_right
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cached_property, lru_cache
from pathlib import Path

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import _ids, initializer_indices, parse_contract, reference_children
from veriplanner.decomp.musl_prep import Function, render, tools_config, walk
from veriplanner.frontend.clang_c import parse_standalone_c

STANDARD = frozenset(("assert complex ctype errno fenv float inttypes iso646 limits locale "
                      "math setjmp signal stdalign stdarg stdatomic stdbool stddef stdint "
                      "stdio stdlib stdnoreturn string tgmath threads time uchar wchar wctype").split())
_LEX = re.compile(r'''(?P<space>\s+)|(?P<comment>/\*[\s\S]*?\*/|//[^\n]*)|'''
                  r'''(?P<literal>(?:u8|[LuU])?"(?:\\.|[^"\\\n])*"|[LuU]?'(?:\\.|[^'\\\n])*')|'''
                  r'''(?P<id>[A-Za-z_]\w*)|(?P<num>(?:\d|\.\d)(?:[eEpP][+-]|[\w.])*)|'''
                  r'''(?P<op>%:%:|>>=|<<=|\.\.\.|->|\+\+|--|&&|\|\||[+\-*/%&^|!=<>]=|<<|>>|##|<:|:>|<%|%>|%:|.)''')
_INCLUDE = re.compile(r'#[ \t]*include[ \t]*(?:<([a-z0-9]+)\.h>|"([a-z0-9]+)\.h")[ \t]*')
FP_CONTRACT_OFF = "#pragma STDC FP_CONTRACT OFF"
_FP_CONTRACT_OFF = re.compile(r'#[ \t]*pragma[ \t]+STDC[ \t]+FP_CONTRACT[ \t]+OFF')
_DIRECTIVE = re.compile(r'(?m)^[ \t]*#[^\n]*')
_NUMERIC_DEFINE = re.compile(r'#[ \t]*define[ \t]+[A-Z][A-Z_0-9]*[ \t]+\(?[+-]?'
                             r'(?:0[xX][a-fA-F0-9]+|\d+(?:\.\d*)?(?:[Ee][+-]?\d+)?)'
                             r'[uUlLfF]*\)?[ \t]*')


class Unsupported(ValueError):
    """Source or predicate has no faithful lowering in this backend."""


def source_text(source):
    if isinstance(source, Path):
        return source.read_bytes().decode("utf-8")
    if "\n" not in source and not any(c in source for c in "{};"):
        path = Path(source)
        if path.is_file():
            return source_text(path)
    return source


def digest(source):
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


def _read_only_roots():
    # An unset optional asset expands to "". Path("") would protect the cwd.
    assets = tools_config()["assets"].values()
    return tuple(Path(path).resolve() for asset in assets
                 if asset["read_only"] and (path := str(asset["path"]).strip()))


def output_path(path):
    path = Path(path).resolve()
    if any(path.is_relative_to(asset) for asset in _read_only_roots()):
        raise ValueError(f"output overlaps a configured read-only asset: {path}")
    return path


def lex(source):
    return [m for m in _LEX.finditer(source) if m.lastgroup != "space"]


def annotation(m):
    return m.lastgroup == "comment" and m[0].startswith(("/*@", "//@"))


def annotation_body(m):
    return m[0][3:-2] if m[0].startswith("/*") else m[0][3:]


def statement_refs(unit, start, end):
    """C references and ACSL names in a range of complete source statements."""
    refs = set().union(*(_ids(n, unit) for p, n in unit.statements if start <= p < end))
    for m in unit.comments:
        if start <= m.start() < end and annotation(m):
            refs.update(re.findall(r"\b[A-Za-z_]\w*\b", annotation_body(m)))
    return refs


def _blank(text):
    return re.sub(r'[^\n]', ' ', text)


def preprocessing_directives(source):
    if "#" not in source:
        return ()
    masked = _LEX.sub(lambda m: _blank(m[0]) if m.lastgroup == "comment" else m[0], source)
    if masked.startswith("\ufeff"):
        masked = " " + masked[1:]
    return tuple(_DIRECTIVE.finditer(masked))


def fp_contract_pragmas(source):
    return tuple(m for m in preprocessing_directives(source) if _FP_CONTRACT_OFF.fullmatch(m[0].strip()))


def _end_statement(tokens, pairs, i):
    """First token after a complete C statement, including a dangling else."""
    word = tokens[i][0]
    if word in ("case", "default"):
        depth = 0
        while tokens[i][0] != ":" or depth:
            depth += (tokens[i][0] == "?") - (tokens[i][0] == ":")
            i = pairs.get(i, i) + 1
        return _end_statement(tokens, pairs, i+1)
    if tokens[i].lastgroup == "id" and tokens[i + 1][0] == ":":
        return _end_statement(tokens, pairs, i + 2)
    if word == "{":
        return pairs[i] + 1
    if word in ("for", "while", "switch", "if"):
        end = _end_statement(tokens, pairs, pairs[i + 1] + 1)
        if word == "if" and tokens[end][0] == "else":
            end = _end_statement(tokens, pairs, end + 1)
        return end
    if word == "do":
        end = _end_statement(tokens, pairs, i + 1)
        return pairs[end + 1] + 2
    while tokens[i][0] != ";":
        if tokens[i][0] == "}":
            raise Unsupported("unrecognized statement boundary")
        i = pairs.get(i, i) + 1
    return i + 1


@dataclass
class Unit:
    source: str
    function: Function
    tree: C.FileAST
    start: int
    opening: int
    closing: int
    statements: list  # (first attached annotation or token offset, AST node)
    offsets: list
    comments: list
    tokens: list = field(default_factory=list, repr=False, compare=False)
    pairs: dict = field(default_factory=dict, repr=False, compare=False)
    by_offset: dict = field(default_factory=dict, repr=False, compare=False)
    headers: dict = field(default_factory=dict, repr=False, compare=False)

    def token_index(self, node):
        coord = node.coord
        return self.by_offset[self.offsets[coord.line - 1] + coord.column - 1]

    def end_statement(self, index):
        return _end_statement(self.tokens, self.pairs, index)

    def line(self, offset):
        return bisect_right(self.offsets, offset)

    @cached_property
    def _formal_effects(self):
        function = self.function
        formals = function.parameters
        aggregates = {name for name, declarator in formals.items()
                      if isinstance(typ := resolve_type(declarator, function.typedefs)[0], C.TypeDecl)
                      and isinstance(typ.type, (C.Struct, C.Union))}

        def object_names(node, through_array=False):
            # A dot or an inline array subscript may designate a subobject of
            # the formal. Dereference and arrow designate pointed-to storage.
            while isinstance(node, (C.StructRef, C.ArrayRef)):
                if isinstance(node, C.StructRef) and node.type != ".":
                    return
                through_array |= isinstance(node, C.ArrayRef)
                node = node.name
            if isinstance(node, C.ID) and (not through_array or node.name in aggregates):
                yield node.name
            elif isinstance(node, C.GenericSelection):
                for alternative in node.associations:
                    yield from object_names(alternative.expr, through_array)

        def writes(nodes):
            for node in nodes:
                if isinstance(node, C.Assignment):
                    yield from object_names(node.lvalue)
                elif isinstance(node, C.UnaryOp) and node.op in ("++", "--", "p++", "p--"):
                    yield from object_names(node.expr)

        # An array member can decay to a pointer without an explicit '&'.
        # Check same-tag definitions conservatively, including nested members.
        definitions = {}
        for node in walk(self.tree):
            if isinstance(node, (C.Struct, C.Union)) and node.name and node.decls is not None:
                definitions.setdefault((type(node), node.name), []).append(node.decls)

        def aliased_or_volatile(typ, active=frozenset()):
            typ, quals = resolve_type(typ, function.typedefs)
            if "volatile" in quals or "volatile" in getattr(typ, "quals", ()):
                return True
            if isinstance(typ, C.ArrayDecl):
                return True
            # Anonymous aggregate members have no declarator wrapper.
            tag = typ.type if isinstance(typ, C.TypeDecl) else typ
            if isinstance(tag, (C.Struct, C.Union)):
                key = type(tag), tag.name
                members = [tag.decls] if tag.decls is not None else definitions.get(key, ())
                return id(tag) in active or not members or any(
                    aliased_or_volatile(decl.type, active | {id(tag)}) for decls in members for decl in decls)
            return False

        declarators = tuple(walk(function.ast.decl))
        body = tuple(walk(function.ast.body))
        excluded = {name for name, typ in formals.items() if aliased_or_volatile(typ)}
        excluded.update(writes(declarators))
        excluded.update(name for n in (*declarators, *body)
                        if isinstance(n, C.UnaryOp) and n.op == "&" for name in object_names(n.expr))
        starts, first_writes, labels, gotos = set(), {}, {}, []
        for pos, statement in self.statements:
            starts.add(pos)
            nodes = tuple(walk(statement))
            for name in set(writes(nodes)) & formals.keys():
                first_writes.setdefault(name, pos)
            for node in nodes:
                if isinstance(node, C.Label):
                    labels[node.name] = pos
                elif isinstance(node, C.Goto):
                    gotos.append((pos, node.name))
        back_edges = [(labels[name], pos) for pos, name in gotos if name in labels and labels[name] <= pos]
        nonlocal_jump = any(t.lastgroup == "id" and t[0] == "setjmp" for t in self.tokens)
        return frozenset(formals.keys() - excluded), starts, first_writes, back_edges, nonlocal_jump


def readonly_formals_before(unit: Unit, offset: int) -> frozenset[str]:
    """Prove that formal values still equal their entry values at a top-level cut."""
    formals, starts, first_writes, back_edges, nonlocal_jump = unit._formal_effects
    if offset != unit.closing and offset not in starts:
        return frozenset()
    # Nested loops and branches run entirely within a top-level statement.
    # A jump from the suffix can re-enter the prefix or the boundary label.
    if nonlocal_jump or any(target <= offset <= origin for target, origin in back_edges):
        return formals.difference(first_writes)
    return formals.difference(name for name, pos in first_writes.items() if pos < offset)


def parse_units(source, *, external_labels=()):
    if re.search(r'\\[ \t]*\r?\n|\?\?|<%|%>|<:|:>|%:', source):
        raise Unsupported("continued lines or alternate punctuators")
    matches = lex(source)
    comments = [m for m in matches if m.lastgroup == "comment"]
    masked = _LEX.sub(lambda m: _blank(m[0]) if m.lastgroup == "comment" else m[0], source)
    masked = masked.replace("\r", " ")
    if masked.startswith("\ufeff"):
        masked = " " + masked[1:]
    headers = {}
    pragmas = []

    def directive(m):
        body = m[0].strip()
        if _NUMERIC_DEFINE.fullmatch(body):
            return _blank(m[0])
        if _FP_CONTRACT_OFF.fullmatch(body):
            pragmas.append(m.start())
            return _blank(m[0])
        inc = _INCLUDE.fullmatch(body)
        if not inc or (inc[1] or inc[2]) not in STANDARD:
            raise Unsupported(f"unsupported standalone directive: {m[0].strip()}")
        headers.setdefault(inc[1] or inc[2], m.start())
        return _blank(m[0])

    clean = _DIRECTIVE.sub(directive, masked)
    # Keep numeric definitions for Clang, but not in the statement token map.
    semantic = _DIRECTIVE.sub(lambda m: m[0] if _NUMERIC_DEFINE.fullmatch(m[0].strip())
                              else _blank(m[0]), masked)
    if external_labels:
        # A cut can have explicit jump exits. Give only those labels a sink
        # for semantic checking, then remove the synthetic nodes before CFG
        # construction. No original token or coordinate is shifted.
        if not semantic.endswith("}") or any(not re.fullmatch(r"[A-Za-z_]\w*", k) for k in external_labels):
            raise Unsupported("invalid external label interface")
        semantic = semantic[:-1] + " ".join(k + ": ;" for k in external_labels) + "}"
    tree = parse_standalone_c(semantic, headers=headers)
    if external_labels:
        defs = [d for d in tree.ext if isinstance(d, C.FuncDef)]
        if len(defs) != 1:
            raise Unsupported("jump exits require one fragment")
        items = defs[0].body.block_items
        sinks = items[-len(external_labels):]
        if [n.name for n in sinks if isinstance(n, C.Label) and isinstance(n.stmt, C.EmptyStatement)] != list(external_labels):
            raise Unsupported("cannot map external labels")
        del items[-len(external_labels):]
    offsets = [0, *(m.end() for m in re.finditer("\n", source))]
    tokens = [m for m in matches if m.lastgroup != "comment" and not clean[m.start()].isspace()]
    pairs, stack = {}, []
    pragma = iter(pragmas)
    offset = next(pragma, None)
    for i, m in enumerate(tokens):
        while offset is not None and offset < m.start():
            if stack or i and tokens[i-1][0] not in (";", "}"):
                raise Unsupported("FP_CONTRACT OFF must appear between file-scope declarations")
            offset = next(pragma, None)
        if m[0] in ("{", "(", "["):
            stack.append(i)
        if m[0] in ("}", ")", "]"):
            pairs[stack.pop()] = i
    by_offset = {m.start(): i for i, m in enumerate(tokens)}
    typedefs = {d.name: d.type for d in tree.ext if isinstance(d, C.Typedef)}
    result = []
    for ast in tree.ext:
        if not isinstance(ast, C.FuncDef):
            continue
        pos = ast.body.coord
        opening = by_offset[offsets[pos.line - 1] + pos.column - 1]
        closing = pairs[opening]
        i = opening - 1
        while i >= 0 and tokens[i][0] not in (";", "}"):
            i -= 1
        signature = tokens[i + 1].start()
        prior = tokens[i].end() if i >= 0 else 0
        specs = [m for m in comments if prior <= m.start() < signature and annotation(m)]
        contract = "\n".join(annotation_body(m) for m in specs)
        function = Function(ast.decl.name, ast, "input.c", digest(source), "portable",
                            contract, typedefs, {})
        items = ast.body.block_items or []
        statements = []
        cursor = opening + 1
        for node in items:
            coord = offsets[node.coord.line - 1] + node.coord.column - 1
            # pycparser splits 'int x, y;' into multiple AST declarations sharing
            # a single source statement. Only its first declarator is a cut point.
            if (statements and isinstance(node, C.Decl) and coord < tokens[cursor-1].end()
                    and isinstance(statements[-1][1], C.Decl)):
                statements.append((statements[-1][0], node))
                continue
            if cursor >= closing:
                raise Unsupported("missing source statement")
            end = _end_statement(tokens, pairs, cursor)
            if not tokens[cursor].start() <= coord < tokens[end - 1].end():
                raise Unsupported("cannot map AST statement to source")
            attached = next((m.start() for m in comments if annotation(m) and
                             tokens[cursor-1].end() <= m.start() < tokens[cursor].start()), None)
            statements.append((tokens[cursor].start() if attached is None else attached, node))
            cursor = end
        if cursor != closing:
            raise Unsupported("incomplete statement map")
        result.append(Unit(source, function, tree, specs[0].start() if specs else signature,
                           tokens[opening].start(), tokens[closing].start(), statements, offsets, comments,
                           tokens, pairs, by_offset, headers))
    return result


def declare(ctype, name):
    """Insert a name into a simple or array abstract declarator."""
    if "(*)" in ctype:
        return ctype.replace("(*)", f"(*{name})", 1)
    base, bracket, dims = ctype.partition("[")
    if base.rstrip().endswith("*"):
        return f"{base.rstrip()}{name}{bracket}{dims}"
    return f"{base.rstrip()} {name}{bracket}{dims}"


def type_name(node):
    return normalize_math_types(render(node).strip())


def resolve_type(node, typedefs, *, keep_standard=False):
    """Follow typedef chains without losing qualifiers applied to an alias."""
    quals = set()
    seen = set()
    while isinstance(node, C.TypeDecl):
        quals.update(node.quals)
        if not typedefs or not isinstance(node.type, C.IdentifierType):
            break
        alias = " ".join(node.type.names)
        target = typedefs.get(alias)
        if target is None or keep_standard and target.coord.file == "types.h":
            break
        if alias in seen:
            raise Unsupported("cyclic scalar typedef: " + alias)
        seen.add(alias)
        node = target
    return node, quals


def value_type(node, typedefs=None):
    """Resolve source scalar aliases; keep the standalone ABI's standard names."""
    node, quals = resolve_type(node, typedefs, keep_standard=True)
    if not isinstance(node, C.TypeDecl):
        return type_name(node)
    return " ".join((*sorted(quals - {"const"}), type_name(node.type)))


_TYPES = {
    "int": (-(2**31), 2**31-1), "unsigned": (0, 2**32-1), "unsigned int": (0, 2**32-1),
    "short": (-32768, 32767), "unsigned short": (0, 65535), "signed char": (-128, 127),
    "char": (-128, 127),  # x86_64 LP64, matching the native C backends.
    "unsigned char": (0, 255), "_Bool": (0, 1), "bool": (0, 1),
    "long": (-(2**63), 2**63-1), "long int": (-(2**63), 2**63-1), "int64_t": (-(2**63), 2**63-1),
    "ptrdiff_t": (-(2**63), 2**63-1),
    "unsigned long": (0, 2**64-1), "unsigned long int": (0, 2**64-1), "uint64_t": (0, 2**64-1),
    "size_t": (0, 2**64-1),
    "long long": (-(2**63), 2**63-1), "unsigned long long": (0, 2**64-1),
}
for _bits in (8, 16, 32):
    _TYPES[f"int{_bits}_t"] = (-(2**(_bits-1)), 2**(_bits-1)-1)
    _TYPES[f"uint{_bits}_t"] = (0, 2**_bits-1)
_FLOAT_TYPES = {"double", "float"}
_ALL_BMC_TYPES = _TYPES.keys() | _FLOAT_TYPES


def parameter_type(node, typedefs):
    """C parameter adjustment, preserving the qualifiers of the pointed-to object."""
    typ, quals = resolve_type(node, typedefs, keep_standard=True)
    element_quals = set()
    if isinstance(typ, C.ArrayDecl):
        if typ.dim_quals or typ.dim is not None and not isinstance(typ.dim, C.Constant):
            raise Unsupported("unmodelled array parameter bound")
        element_quals = quals
        typ = C.PtrDecl([], typ.type)
    if not isinstance(typ, C.PtrDecl):
        return value_type(node, typedefs)
    base, pointee_quals = resolve_type(typ.type, typedefs, keep_standard=True)
    pointee_quals |= element_quals
    if (set(typ.quals) | quals) - {"const"} or not isinstance(base, C.TypeDecl) or not isinstance(
            base.type, C.IdentifierType) or pointee_quals - {"const"}:
        raise Unsupported("expected a single-level pointer to a scalar")
    return ("const " if pointee_quals else "") + type_name(base.type) + " *"


OPAQUE_POINTERS = frozenset({"void *", "const void *"})


def check_unused_opaque(unit, names, *predicates):
    if not names:
        return
    refs = _ids(unit.function.ast, unit)
    specs = [m[0] for m in unit.comments if unit.start <= m.start() < unit.closing and annotation(m)]
    refs.update(re.findall(r"\b[A-Za-z_]\w*\b", " ".join((*specs, *predicates))))
    if names & refs:
        raise Unsupported("opaque void pointer formal must be unused in C and ACSL")


def immutable_type(typ):
    return typ + " const" if typ.endswith("*") else "const " + typ


def normalize_math_types(source):
    aliases = {"double_t": "double", "float_t": "float"}
    if "typedef" in source:
        tokens = [m for m in lex(source) if m.lastgroup != "comment"]
        for i in reversed(range(len(tokens)-3)):
            name = tokens[i+2][0]
            if ([m[0] for m in tokens[i:i+4]] == ["typedef", aliases.get(name), name, ";"]
                    and name in aliases):
                a, b = tokens[i].start(), tokens[i+3].end()
                source = source[:a] + _blank(source[a:b]) + source[b:]
    return _LEX.sub(lambda m: aliases.get(m[0], m[0]) if m.lastgroup == "id" else m[0], source)


def literal_fraction(literal):
    """Exact C/ACSL numeric value, including leading-zero octal integers."""
    spelling = literal.lstrip("+-")
    if len(literal) > 4096:
        raise Unsupported("oversized exact literal")
    if len(spelling) > 1 and spelling.startswith("0") and spelling.isdecimal():
        if not re.fullmatch(r"0[0-7]+", spelling):
            raise Unsupported("invalid octal integer literal")
        return Fraction(int(literal, 8))
    marker = "[pP]" if spelling.lower().startswith("0x") else "[eE]"
    power = re.search(marker + r"([+-]?\d+)$", literal)
    if power and abs(int(power[1])) > 4096:
        raise Unsupported("oversized exact literal")
    if spelling.lower().startswith("0x"):
        mantissa, _, power = spelling[2:].lower().partition("p")
        a, _, b = mantissa.partition(".")
        value = Fraction(int(a+b, 16), 16**len(b)) * Fraction(2)**int(power or "0")
        return -value if literal.startswith("-") else value
    return Fraction(literal)


def is_scalar_constant(decl):
    return (isinstance(decl.type, C.TypeDecl) and isinstance(decl.type.type, C.IdentifierType)
            and set(decl.quals) == {"const"} and decl.storage in ([], ["static"]))


def readonly_object_candidate(decl):
    """Recognize a definition to select before full typedef/tag resolution."""
    return (is_scalar_constant(decl) or
            (set(decl.quals) == {"const"} and decl.init is not None
             and decl.storage in ([], ["static"], ["extern"])
             and not isinstance(decl.type, (C.FuncDecl, C.PtrDecl))))


def _internal_value_candidate(decl):
    return (decl.storage == ["static"] and not decl.quals and decl.init is not None
            and not isinstance(decl.type, (C.FuncDecl, C.PtrDecl)))


def _check_internal_reads(tree, objects, typedefs, tags):
    """Check every use, including uses in definitions that slicing may discard."""
    parents = {child: parent for parent in walk(tree) for child in reference_children(parent)}
    for use, parent in parents.items():
        if not isinstance(use, C.ID) or use.name not in objects:
            continue
        typ = objects[use.name].type
        node = use
        while True:
            parent = parents.get(node)
            base, _ = resolve_type(typ, typedefs)
            if isinstance(parent, C.ArrayRef) and parent.name is node and isinstance(base, C.ArrayDecl):
                typ = base.type
            elif (isinstance(parent, C.StructRef) and parent.name is node and parent.type == "."
                  and isinstance(base, C.TypeDecl) and isinstance(base.type, (C.Struct, C.Union))):
                tag = base.type
                definition = tag if tag.decls else tags.get((type(tag), tag.name))
                field = next((f for f in (definition.decls if definition else ())
                              if f.name == parent.field.name), None)
                if field is None:
                    raise Unsupported("cannot identify a static value subobject")
                typ = field.type
            else:
                break
            node = parent
        if (isinstance(base, C.ArrayDecl)
                or isinstance(parent, C.Assignment) and parent.lvalue is node
                or isinstance(parent, C.UnaryOp) and parent.op in ("&", "++", "--", "p++", "p--")
                or isinstance(parent, C.ExprList) and isinstance(parents.get(parent), C.FuncCall)
                or isinstance(parent, C.GenericAssociation)
                or isinstance(parent, C.StructRef) and parent.name is node):
            raise Unsupported("static global is written, escapes, or is used outside a direct value read: "
                              + use.name)


@lru_cache(maxsize=128)
def _readonly_definitions(tree, typedef_items):
    typedefs = dict(typedef_items)
    objects = {}
    internal = {}
    tags = {(type(n), n.name): n for d in tree.ext if isinstance(d, (C.Decl, C.Typedef))
            for n in walk(d.type) if isinstance(n, (C.Struct, C.Union)) and n.name and n.decls}

    def constant_extent(expr):
        # CIL may preserve an integer constant expression such as 1 << 5.
        # No object reads, variable lengths, or calls can enter through it.
        return expr is not None and all(
            isinstance(n, (C.Constant, C.BinaryOp, C.UnaryOp)) and
            (not isinstance(n, C.Constant) or "int" in n.type) and
            (not isinstance(n, C.UnaryOp) or n.op in ("+", "-", "~")) and
            (not isinstance(n, C.BinaryOp) or n.op in ("+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"))
            for n in walk(expr))

    def value_only(typ, seen=frozenset(), *, infer_extent=False):
        base, quals = resolve_type(typ, typedefs)
        if quals - {"const"}:
            return False
        if isinstance(base, C.ArrayDecl):
            return ((constant_extent(base.dim) or infer_extent and base.dim is None) and not base.dim_quals
                    and value_only(base.type, seen))
        if not isinstance(base, C.TypeDecl):
            return False
        base = base.type
        if isinstance(base, C.IdentifierType):
            return "void" not in base.names and "_Atomic" not in base.names
        if not isinstance(base, (C.Struct, C.Union)):
            return False
        key = (type(base), base.name)
        aggregate = base if base.decls else tags.get(key)
        return bool(aggregate and key not in seen and all(
            value_only(field.type, seen | {key}) for field in aggregate.decls))

    for decl in tree.ext:
        if not isinstance(decl, C.Decl) or isinstance(decl.type, C.FuncDecl):
            continue
        if decl.name is None and isinstance(decl.type, (C.Struct, C.Union)):
            continue
        effective = _internal_value_candidate(decl)
        if (not (readonly_object_candidate(decl) or effective)
                or not value_only(decl.type, infer_extent=effective) or decl.name in objects):
            raise Unsupported("only read-only value global definitions are supported")
        objects[decl.name] = decl
        if effective:
            internal[decl.name] = decl
    if internal:
        _check_internal_reads(tree, internal, typedefs, tags)
    return objects


def readonly_objects(unit):
    """Read-only value objects shared by the fragments of one translation unit."""
    return dict(_readonly_definitions(unit.tree, tuple(unit.function.typedefs.items())))


def scalar_constants(unit):
    """Read-only objects representable as scalar values in a numeric backend."""
    result = {}
    for name, decl in readonly_objects(unit).items():
        base, _ = resolve_type(decl.type, unit.function.typedefs)
        if isinstance(base, C.TypeDecl) and isinstance(base.type, C.IdentifierType):
            result[name] = decl
    return result


def source_int_constant(node):
    """Evaluate the int32 constant-expression fragment used in static C indices."""
    if isinstance(node, C.Constant) and node.type == "int" and re.fullmatch(
            r"0|[1-9]\d{0,9}|0[xX][\da-fA-F]{1,8}",node.value):
        value = int(node.value, 0)
    elif isinstance(node,C.UnaryOp) and node.op in ("+","-"):
        value = source_int_constant(node.expr)
        value = -value if node.op == "-" else value
    elif isinstance(node,C.BinaryOp) and node.op in ("+","-","*","<<"):
        a,b = source_int_constant(node.left),source_int_constant(node.right)
        if node.op == "<<":
            if a < 0 or not 0 <= b < 31:
                raise Unsupported("static index shift is outside int32")
            value = a << b
        elif node.op == "*":
            value = a*b
        else:
            value = a+b if node.op == "+" else a-b
    else:
        raise Unsupported("unsupported static index expression")
    if not -(1 << 31) <= value < 1 << 31:
        raise Unsupported("static index arithmetic exceeds int32")
    return value


def readonly_subobject(unit, root, selectors, objects=None):
    """Locate one explicitly initialized subobject in a const value definition."""
    decl = (readonly_objects(unit) if objects is None else objects).get(root)
    if decl is None:
        raise Unsupported("subobject must belong to a read-only definition")
    typedefs = unit.function.typedefs
    typ, init = decl.type, decl.init
    for selector in selectors:
        base, _ = resolve_type(typ, typedefs)
        if not isinstance(init, C.InitList):
            raise Unsupported("read-only subobject needs an explicit initializer")
        if type(selector) is int:
            if (not isinstance(base,C.ArrayDecl) or not 0 <= selector < source_int_constant(base.dim)
                    or selector >= len(init.exprs) or any(isinstance(e,C.NamedInitializer) for e in init.exprs)):
                raise Unsupported("invalid or nonpositional read-only array index")
            typ,init = base.type,init.exprs[selector]
            continue
        if not isinstance(base,C.TypeDecl) or not isinstance(base.type,C.Struct):
            raise Unsupported("read-only field must be selected in a struct")
        struct = base.type
        if struct.decls is None:
            tags = [d.type for d in unit.tree.ext if isinstance(d,C.Decl) and isinstance(d.type,C.Struct)
                    and d.type.name==struct.name and d.type.decls]
            if len(tags)!=1:
                raise Unsupported("read-only struct must have a unique definition")
            struct = tags[0]
        fields = [d for d in struct.decls if d.name==selector]
        values = [e.expr for e in init.exprs if isinstance(e,C.NamedInitializer) and len(e.name)==1
                  and isinstance(e.name[0],C.ID) and e.name[0].name==selector]
        if len(fields)!=1 or len(values)!=1 or any(
                not isinstance(e,C.NamedInitializer) or len(e.name)!=1 for e in init.exprs):
            raise Unsupported("read-only field needs an unambiguous designated initializer")
        typ,init = fields[0].type,values[0]
    return typ,init


def readonly_scalar_reads(unit):
    """Resolve fixed reads of initialized scalar struct members in function code."""
    fun = unit.function
    nodes = tuple(walk(fun.ast.body))
    shadowed = set(fun.parameters) | {n.name for n in nodes if isinstance(n,C.Decl)}
    consts = {k:v for k,v in readonly_objects(unit).items() if k not in shadowed}
    resolved = {}
    for read in nodes:
        if not isinstance(read,(C.StructRef,C.ArrayRef)):
            continue
        selectors, node = [],read
        try:
            while isinstance(node,(C.StructRef,C.ArrayRef)):
                if isinstance(node,C.StructRef):
                    if node.type!="." or not isinstance(node.field,C.ID):
                        raise Unsupported("read-only member needs direct field access")
                    selectors.append(node.field.name)
                else:
                    selectors.append(source_int_constant(node.subscript))
                node = node.name
            if not isinstance(node,C.ID) or not any(isinstance(a,str) for a in selectors) or node.name not in consts:
                continue
            typ, init = readonly_subobject(unit,node.name,reversed(selectors),consts)
            if isinstance(init,C.Constant):
                resolved[read] = (value_type(typ,fun.typedefs),init)
        except Unsupported:
            continue
    return resolved


@dataclass(frozen=True)
class HelperContract:
    name: str
    return_type: str
    parameters: tuple[tuple[str, str], ...]
    requires: tuple[str, ...]
    ensures: tuple[str, ...]
    start: int
    stop: int
    annotations: tuple[int, ...]


def contracted_helpers(unit) -> dict[str, HelperContract]:
    """Bind each contract to one complete, file-scope prototype by source position."""
    from ._predicate import check_scope, parse, rename_free

    helpers = {}
    prototypes = [d for d in unit.tree.ext if isinstance(d, C.Decl) and isinstance(d.type, C.FuncDecl)]
    for d in prototypes:
        i = unit.token_index(d)
        start = i
        while start and unit.tokens[start-1][0] not in (";", "}"):
            start -= 1
        prior = unit.tokens[start-1].end() if start else 0
        begin = unit.tokens[start].start()
        specs = [m for m in unit.comments if prior <= m.start() < begin and annotation(m)]
        if not specs:
            continue
        end = unit.end_statement(start) - 1
        if (d.name == unit.function.name or sum(p.name == d.name for p in prototypes) != 1
                or unit.tokens[i+1][0] != "(" or unit.pairs[i+1]+1 != end
                or any(unit.tokens[j][0] == "," for j in range(start, i))
                or d.storage not in ([], ["extern"], ["static"]) or d.funcspec or d.init):
            raise Unsupported("ambiguous or unsupported contracted prototype")
        if re.search(r"(?m)^\s*#", unit.source[specs[0].end():unit.tokens[end].end()]):
            raise Unsupported("cannot replace a prototype spanning a preprocessing directive")
        if d.name == "main" or d.name.startswith(("__", "vp_")):
            raise Unsupported("reserved helper name")
        typedefs = unit.function.typedefs
        ret = value_type(d.type.type, typedefs)
        args = d.type.args
        if not args or ret not in _ALL_BMC_TYPES:
            raise Unsupported("helper needs a scalar result and a parameter prototype")
        params = args.params
        if len(params) == 1 and isinstance(params[0], C.Typename) and value_type(params[0].type) == "void":
            params = []
        if any(not isinstance(p, C.Decl) or not p.name or p.name.startswith(("vp_", "__"))
               or value_type(p.type, typedefs) not in _ALL_BMC_TYPES for p in params):
            raise Unsupported("helper needs named scalar parameters")
        pairs = tuple((p.name, value_type(p.type, typedefs)) for p in params)
        if len(dict(pairs)) != len(pairs):
            raise Unsupported("duplicate helper parameter")
        try:
            contract = "\n".join(annotation_body(m) for m in specs)
            if re.search(r"\bbehavior\s+\w+\s*:", contract):
                raise Unsupported("named helper behavior")
            clauses = parse_contract(contract)
            requires = tuple(c.text for c in clauses if c.kind == "requires")
            ensures = tuple(c.text for c in clauses if c.kind == "ensures")
            if (not ensures or [c.text for c in clauses if c.kind == "assigns"] != [r"\nothing"]
                    or any(c.behavior or c.kind not in ("requires", "ensures", "assigns") for c in clauses)):
                raise Unsupported("helper needs unpartitioned ensures and assigns \\nothing")
            names = set(dict(pairs)) | set(scalar_constants(unit))
            for clause in clauses:
                if clause.kind != "assigns":
                    pred = parse(clause.text)
                    if clause.kind == "ensures":
                        pred = rename_free(pred, {r"\result": "0"})
                    check_scope(pred, names, names)
        except ValueError as exc:
            raise Unsupported(f"invalid contract for {d.name}: {exc}") from exc
        helpers[d.name] = HelperContract(d.name, ret, pairs, requires, ensures, specs[0].start(),
                                         unit.tokens[end].end(), tuple(m.start() for m in specs))
    return helpers


def check_helper_call(call, helpers):
    helper = helpers.get(call.name.name) if isinstance(call.name, C.ID) else None
    if helper is None or len(call.args.exprs if call.args else ()) != len(helper.parameters):
        raise Unsupported("expected a direct contracted helper call with matching arity")
    return helper


_EXACT_MATH = {"fabs": ("double", 1), "fabsf": ("float", 1),
               "copysign": ("double", 2), "copysignf": ("float", 2)}


def standard_math_calls(unit, helpers):
    """Recognize direct calls to the typed C library declarations in math.h."""
    header = unit.headers.get("math")
    if header is None:
        return {}
    f = unit.function
    nodes = tuple(walk(f.ast.body))
    candidates = {n.name.name for n in nodes if isinstance(n, C.FuncCall) and isinstance(n.name, C.ID)}
    names = (candidates & _EXACT_MATH.keys()) - helpers.keys()
    if not names:
        return {}
    typedefs = f.typedefs
    globals_ = {}
    for entry in unit.tree.ext:
        decl = entry.decl if isinstance(entry, C.FuncDef) else entry
        if isinstance(decl, C.Decl) and decl.name:
            globals_[decl.name] = decl.type
        if getattr(decl, "name", None) not in names:
            continue
        typ, arity = _EXACT_MATH[decl.name]
        if (not isinstance(entry, C.Decl) or not isinstance(decl.type, C.FuncDecl)
                or decl.storage not in ([], ["extern"]) or not decl.type.args
                or value_type(decl.type.type, typedefs) != typ
                or len(decl.type.args.params) != arity
                or any(not isinstance(p, (C.Decl, C.Typename)) or value_type(p.type, typedefs) != typ
                       for p in decl.type.args.params)):
            raise Unsupported(f"conflicting declaration of standard math function {decl.name}")
    if header >= unit.opening:
        raise Unsupported("math.h must precede the standard math call")

    tags = {(type(n), n.name): n for d in unit.tree.ext if isinstance(d, (C.Decl, C.Typedef))
            for n in walk(d.type) if isinstance(n, (C.Struct, C.Union)) and n.name and n.decls}
    # Only the arithmetic types needed to validate library arguments are inferred.
    # C still performs its usual promotions and the prototype's argument conversion.
    def declaration(node, scope):
        if isinstance(node, C.ID):
            return scope.get(node.name, globals_.get(node.name))
        if isinstance(node, C.Cast):
            return node.to_type.type
        if isinstance(node, C.ArrayRef) or isinstance(node, C.UnaryOp) and node.op == "*":
            operand = node.name if isinstance(node, C.ArrayRef) else node.expr
            base, _ = resolve_type(declaration(operand, scope), typedefs)
            return base.type if isinstance(base, (C.PtrDecl, C.ArrayDecl)) else None
        if isinstance(node, C.StructRef):
            base, _ = resolve_type(declaration(node.name, scope), typedefs)
            if node.type == "->" and isinstance(base, C.PtrDecl):
                base, _ = resolve_type(base.type, typedefs)
            tag = base.type if isinstance(base, C.TypeDecl) else None
            if isinstance(tag, (C.Struct, C.Union)):
                definition = tag if tag.decls else tags.get((type(tag), tag.name))
                return next((d.type for d in (definition.decls if definition else ())
                             if d.name == node.field.name), None)
        return None

    def arithmetic(node, scope):
        decl = declaration(node, scope)
        if decl is not None:
            base, _ = resolve_type(decl, typedefs)
            if isinstance(base, C.TypeDecl) and isinstance(base.type, C.IdentifierType):
                return type_name(base.type)
        if isinstance(node, C.Constant):
            return "int" if node.type == "char" else node.type
        if isinstance(node, C.FuncCall) and isinstance(node.name, C.ID):
            name = node.name.name
            if name in names:
                return _EXACT_MATH[name][0]
            if name in helpers:
                return helpers[name].return_type
        if isinstance(node, C.UnaryOp) and node.op in ("+", "-", "++", "--", "p++", "p--"):
            return arithmetic(node.expr, scope)
        if isinstance(node, C.Assignment):
            return arithmetic(node.lvalue, scope)
        if isinstance(node, C.ExprList):
            return arithmetic(node.exprs[-1], scope)
        if isinstance(node, C.BinaryOp) and node.op in ("+", "-", "*", "/"):
            operands = node.left, node.right
        elif isinstance(node, C.TernaryOp):
            operands = node.iftrue, node.iffalse
        else:
            return None
        types = {arithmetic(operand, scope) for operand in operands}
        if types <= (_ALL_BMC_TYPES | {"long double", "long long int", "unsigned long long int"}):
            return next((t for t in ("long double", "double", "float") if t in types), "int")
        return None

    calls = {}

    def visit(node, scope):
        if isinstance(node, (C.Compound, C.For)):
            scope = scope.copy()
        if isinstance(node, C.Decl) and node.name:
            scope[node.name] = node.type
        if isinstance(node, C.FuncCall) and isinstance(node.name, C.ID) and node.name.name in names:
            name = node.name.name
            _, arity = _EXACT_MATH[name]
            args = node.args.exprs if node.args else ()
            if name in scope or len(args) != arity or any(arithmetic(a, scope) not in _FLOAT_TYPES for a in args):
                raise Unsupported(f"{name} requires a direct standard math call with {arity} float/double operands")
            calls[node] = name
        for _, child in node.children():
            visit(child, scope)

    visit(f.ast.body, dict(f.parameters))
    return calls


def uncontracted_externs(unit):
    """Index fixed-arity external prototypes for fragments that may be infeasible."""
    declarations = {}
    for d in unit.tree.ext:
        if not isinstance(d, C.Decl) or not isinstance(d.type, C.FuncDecl):
            continue
        if d.name in declarations:
            declarations[d.name] = None
            continue
        declarations[d.name] = None
        if d.storage != ["extern"] or d.funcspec or not d.type.args:
            continue
        params = d.type.args.params
        if any(isinstance(p, (C.ID, C.EllipsisParam)) for p in params):
            continue
        arity = len(params)
        if arity == 1 and isinstance(params[0], C.Typename) and value_type(
                params[0].type, unit.function.typedefs) == "void":
            arity = 0
        declarations[d.name] = (arity, unit.tokens[unit.token_index(d)].start())
    return {name: entry for name, entry in declarations.items() if entry is not None}


def rounded_helper_expression(helper):
    """Return the mathematical operand of a nearest-even result equation."""
    from ._predicate import Expr, parse

    if len(helper.ensures) != 1:
        raise Unsupported("helper needs one exact rounded-result equation")
    eq = parse(helper.ensures[0])
    builtin = {"float": r"\round_float", "double": r"\round_double"}.get(helper.return_type)
    if eq.op != "==" or len(eq.args) != 2:
        raise Unsupported("helper needs one exact rounded-result equation")
    lhs, rhs = eq.args
    if rhs == Expr(r"\result"):
        lhs, rhs = rhs, lhs
    if (lhs != Expr(r"\result") or rhs.op != builtin or len(rhs.args) != 2
            or rhs.args[0] != Expr(r"\NearestEven")):
        raise Unsupported("helper needs a nearest-even rounded-result contract")
    return rhs.args[1]


def check_bindings(node, scope, *, require_bound=True, unit=None):
    """Reject overlapping bindings, allowing names to be reused in disjoint C scopes."""
    if isinstance(node, (C.Compound, C.For)):
        scope = scope.copy()
    if isinstance(node, C.Decl):
        if node.name and node.name in scope:
            raise Unsupported(f"shadowed binding at fragment boundary: {node.name}")
        scope.add(node.name)
        check_bindings(node.init, scope, require_bound=require_bound, unit=unit)
        return
    if isinstance(node, C.ID) and require_bound and node.name not in scope:
        raise Unsupported(f"unbound C identifier {node.name}")
    if isinstance(node, C.StructRef):
        check_bindings(node.name, scope, require_bound=require_bound, unit=unit)
        return
    if isinstance(node, C.NamedInitializer):
        for index in initializer_indices(node, unit):
            check_bindings(index, scope, require_bound=require_bound, unit=unit)
        check_bindings(node.expr, scope, require_bound=require_bound, unit=unit)
        return
    if node is not None:
        for _, child in node.children():
            check_bindings(child, scope, require_bound=require_bound, unit=unit)
