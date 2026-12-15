"""Linux LP64 C semantics, lowered to the tree vocabulary used by the proof tools.

Each parse owns its index, translation unit and source buffers. No cursors escape
into the Python AST. Only immutable ABI answers are cached across invocations.
"""
from __future__ import annotations

import json
import re
import shlex
from collections.abc import Mapping
from ctypes import (
    CFUNCTYPE,
    POINTER,
    byref,
    c_int,
    c_longlong,
    c_size_t,
    c_uint,
    c_ulonglong,
    c_void_p,
    string_at,
)
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from clang import cindex as ci
from clang.cindex import CursorKind as K
from clang.cindex import TypeKind as T
from pycparser import c_ast as C
from pycparser import c_generator
from pycparser.c_parser import Coord, ParseError


class ClangParseError(ParseError):
    """Invalid C or a construct without a faithful lowering."""


TARGET = "x86_64-linux-gnu"
FLAGS = ("-x", "c", "-std=gnu11", "--target=" + TARGET)

# Standalone sources have a closed header vocabulary. Derive the actual C
# types from the target compiler, independently of the Python host ABI.
ABI_PREAMBLE = """
typedef __SIZE_TYPE__ size_t;
typedef __PTRDIFF_TYPE__ ptrdiff_t, ssize_t;
typedef __INTPTR_TYPE__ intptr_t;
typedef __UINTPTR_TYPE__ uintptr_t;
typedef __INTMAX_TYPE__ intmax_t;
typedef __UINTMAX_TYPE__ uintmax_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef __WINT_TYPE__ wint_t;
typedef struct __locale_struct *locale_t;
typedef unsigned long wctype_t;
typedef double double_t;
typedef float float_t;
typedef _Bool bool;
""" + "".join(
    f"typedef __{prefix.upper()}INT{bits}_TYPE__ {prefix}int{bits}_t;\n"
    for bits in (8, 16, 32, 64) for prefix in ("", "u")
)

# These libclang 18 APIs aren't wrapped by the bundled Python bindings.
# Use private function prototypes, never mutate cindex's shared signatures.
def _native(name, result, *args):
    return CFUNCTYPE(result, *args)((name, ci.conf.lib))


_binary_kind = _native("clang_getCursorBinaryOperatorKind", c_int, ci.Cursor)
_unary_kind = _native("clang_getCursorUnaryOperatorKind", c_int, ci.Cursor)
_binary_spelling = _native("clang_getBinaryOperatorKindSpelling", ci._CXString, c_int)
_unary_spelling = _native("clang_getUnaryOperatorKindSpelling", ci._CXString, c_int)
_initializer = _native("clang_Cursor_getVarDeclInitializer", ci.Cursor, ci.Cursor)
_inlined = _native("clang_Cursor_isFunctionInlined", c_uint, ci.Cursor)
_presumed = _native("clang_getPresumedLocation", None, ci.SourceLocation,
                    POINTER(ci._CXString), POINTER(c_uint), POINTER(c_uint))


_contents = _native("clang_getFileContents", c_void_p, ci.TranslationUnit, ci.File, POINTER(c_size_t))
_evaluate = _native("clang_Cursor_Evaluate", c_void_p, ci.Cursor)
_eval_kind = _native("clang_EvalResult_getKind", c_int, c_void_p)
_eval_signed = _native("clang_EvalResult_getAsLongLong", c_longlong, c_void_p)
_eval_unsigned = _native("clang_EvalResult_getAsUnsigned", c_ulonglong, c_void_p)
_eval_dispose = _native("clang_EvalResult_dispose", None, c_void_p)


def _location(loc):
    name, line, column = ci._CXString(), c_uint(), c_uint()
    _presumed(loc, byref(name), byref(line), byref(column))
    return ci._CXString.from_result(name), line.value, column.value


def _diagnostic(d):
    file, line, column = _location(d.location)
    message = f"{file}:{line}:{column}: {d.spelling}" if file else d.spelling
    return "\n".join([message, *(_diagnostic(child) for child in d.children)])


def _database_flags(database, filename):
    db = Path(database).resolve(strict=True)
    if db.is_dir():
        db /= "compile_commands.json"
    rows = []
    for row in json.loads(db.read_bytes()):
        base = (db.parent / row["directory"]).resolve()
        if (base / row["file"]).resolve() == Path(filename).resolve():
            rows.append((base, row))
    if len(rows) != 1:
        raise ClangParseError(f"expected one compilation database entry for {filename}")
    base, row = rows[0]
    args = row.get("arguments")
    if args is None:
        command = re.sub(r'[A-Za-z]:\\[^"\s]*', lambda m: m[0].replace("\\", "/"), row["command"])
        args = shlex.split(command)
    result = []
    if not args:
        raise ClangParseError("empty compilation database command")
    it = iter(args[1:])
    for arg in it:
        if arg in ("-o", "-MF", "-MT", "-MQ", "-MJ"):
            next(it)
        elif arg in ("-c", "-MD", "-MMD", "-MP") or arg.startswith("-o"):
            continue
        elif arg.startswith(("-I", "-isystem", "-iquote", "-idirafter", "-include", "-imacros")):
            flag = next(f for f in ("-I", "-isystem", "-iquote", "-idirafter", "-include", "-imacros")
                        if arg.startswith(f))
            operand = arg[len(flag):] or next(it)
            result.extend((flag, str((base / operand).resolve())))
        elif arg.startswith("-") or (base / arg).resolve() != Path(filename).resolve():
            result.append(arg)
    return result


def parse_translation_unit(source=None, *, filename="input.c", unsaved_files=(),
                           include_dirs=(), defines=(), extra_args=(), compile_db=None):
    """Parse a Path, a source buffer, or a filename with unsaved overlays."""
    if isinstance(source, Path):
        filename, source = str(source.resolve()), None
    elif isinstance(source, str) and source.endswith(".c") and "\n" not in source and Path(source).is_file():
        filename, source = str(Path(source).resolve()), None
    filename = str(filename)
    files = unsaved_files.items() if isinstance(unsaved_files, Mapping) else unsaved_files
    buffers = {str(k): v.read() if hasattr(v, "read") else v for k, v in files}
    if source is not None:
        buffers[filename] = source
    try:
        args = _database_flags(compile_db, filename) if compile_db is not None else []
    except (KeyError, TypeError, ValueError, StopIteration, OSError) as exc:
        raise ClangParseError(f"invalid compilation database for {filename}: {exc}") from exc
    args.extend("-I" + str(p) for p in include_dirs)
    if isinstance(defines, Mapping):
        defines = [k if v is None else f"{k}={v}" for k, v in defines.items()]
    args.extend(d if d.startswith("-D") else "-D" + d for d in defines)
    args.extend(extra_args)
    # ABI-changing flags must never silently change a proof's machine model.
    for i, arg in enumerate(args):
        if (arg in ("-m32", "-mx32", "-funsigned-char", "-fshort-enums", "-fshort-wchar")
                or arg in ("--target", "-target") and args[i+1:i+2] != [TARGET]
                or arg.startswith(("--target=", "-target=")) and arg.split("=", 1)[1] != TARGET):
            raise ClangParseError(f"incompatible Linux LP64 option {arg}")
    if "-nostdinc" not in args:
        # The libclang wheel has no resource headers on some hosts. Supply
        # minimal target headers after all user and toolchain search paths.
        virtual = Path(__file__).resolve().parent / "_virtual"
        args.extend(("-idirafter", str(virtual)))
        for name, text in _VIRTUAL_HEADERS.items():
            buffers.setdefault(str(virtual / name), text)
    try:
        tu = ci.Index.create().parse(filename, args=[*args, *FLAGS], unsaved_files=list(buffers.items()))
    except ci.TranslationUnitLoadError as exc:
        raise ClangParseError(f"cannot load C translation unit {filename}") from exc
    errors = [_diagnostic(d) for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if errors:
        raise ClangParseError("\n".join(errors))
    return tu


@dataclass(frozen=True, slots=True)
class ClangTypeInfo:
    kind: str
    bits: int
    signed: bool
    floating: bool
    qualifiers: frozenset[str]
    canonical_spelling: str

    @property
    def const(self):
        return "const" in self.qualifiers

    @property
    def volatile(self):
        return "volatile" in self.qualifiers

    @property
    def restrict(self):
        return "restrict" in self.qualifiers


_ARRAYS = {T.CONSTANTARRAY, T.INCOMPLETEARRAY, T.VARIABLEARRAY}
_FUNCTIONS = {T.FUNCTIONPROTO, T.FUNCTIONNOPROTO}
_SIGNED = {T.CHAR_S, T.SCHAR, T.SHORT, T.INT, T.LONG, T.LONGLONG, T.INT128}
_UNSIGNED = {T.CHAR_U, T.UCHAR, T.USHORT, T.UINT, T.ULONG, T.ULONGLONG, T.UINT128, T.BOOL}
_FLOATS = {T.FLOAT, T.DOUBLE, T.LONGDOUBLE, T.FLOAT128, T.HALF}
_TAGS = {K.STRUCT_DECL: C.Struct, K.UNION_DECL: C.Union, K.ENUM_DECL: C.Enum}


def _quals(t):
    return [q for q, yes in (("const", t.is_const_qualified()), ("volatile", t.is_volatile_qualified()),
                             ("restrict", t.is_restrict_qualified())) if yes]


def _info(t):
    t = t.get_canonical()
    k = t.kind
    if k == T.ENUM:
        k = t.get_declaration().enum_type.kind
    if k in _SIGNED | _UNSIGNED:
        kind = "int"
    elif k in _FLOATS:
        kind = "float"
    elif k in _ARRAYS:
        kind = "array"
    elif k in _FUNCTIONS:
        kind = "function"
    elif k == T.RECORD:
        kind = "union" if t.get_declaration().kind == K.UNION_DECL else "struct"
    elif k in (T.POINTER, T.VOID):
        kind = "pointer" if k == T.POINTER else "void"
    else:
        raise ClangParseError(f"unsupported ABI type {t.spelling}")
    size = 0 if kind in ("function", "void") else max(0, t.get_size())
    return ClangTypeInfo(kind, 8 * size, k in _SIGNED, k in _FLOATS, frozenset(_quals(t)), t.spelling)


@lru_cache(maxsize=512)
def _resolve(spelling, declarations):
    # A type-name operand accepts abstract declarators (including function
    # pointers and arrays) without splicing a name into a declarator string.
    code = ABI_PREAMBLE + declarations + f"\ntypedef __typeof__({spelling}) __vp_abi_query;"
    tu = parse_translation_unit(code, extra_args=("-nostdinc",))
    query = list(tu.cursor.get_children())[-1]
    if query.kind != K.TYPEDEF_DECL or query.spelling != "__vp_abi_query":
        raise ClangParseError("expected a single C type name")
    return _info(query.underlying_typedef_type)


def resolve_abi_type(typ, typedefs=None):
    """Resolve a clang Type or a C type name with optional typedef declarations."""
    if isinstance(typ, ci.Type):
        return _info(typ)
    if isinstance(typedefs, Mapping):
        gen = c_generator.CGenerator()
        typedefs = "\n".join(f"typedef {v} {k};" if isinstance(v, str) else
                             gen.visit(C.Typedef(k, [], ["typedef"], v)) + ";"
                             for k, v in typedefs.items() if k.isidentifier())
    if isinstance(typ, C.Node):
        typ = c_generator.CGenerator().visit(typ)
    if not isinstance(typ, str) or not typ.strip() or any(ch in typ for ch in "#;{}"):
        raise ClangParseError("expected a C type name")
    return _resolve(typ, typedefs or "")


def _tokens(cursor):
    return [t for t in cursor.get_tokens() if t.kind != ci.TokenKind.COMMENT]


def _words(cursor):
    return [t.spelling for t in _tokens(cursor)]


def _tag_name(c):
    # For "typedef struct {...} T" Clang borrows T as a display name.
    # The tag is still anonymous in the C tag namespace.
    if c.is_anonymous() or c.location.offset == c.extent.start.offset:
        return None
    return c.spelling


def _abstract(words, coord):
    """Type operands for expressions where CIndex exposes no operand Type.

    Clang has already checked this type name. Keep its typedef/tag references
    visible for dependency analysis. Reject declarators we cannot represent.
    """
    words = [w.replace("__restrict__", "restrict").replace("__restrict", "restrict") for w in words]
    groups = [[]]
    for word in words:
        if word == "*":
            groups.append([])
        elif word.isidentifier():
            groups[-1].append(word)
        else:
            raise ClangParseError(f"{coord}: unsupported abstract type operand")
    qualifiers = {"const", "volatile", "restrict"}
    quals = [w for w in groups[0] if w in qualifiers]
    names = [w for w in groups[0] if w not in qualifiers]
    if not names:
        raise ClangParseError(f"{coord}: missing type operand")
    if names[0] in ("struct", "union", "enum"):
        if len(names) != 2:
            raise ClangParseError(f"{coord}: unsupported tag operand")
        base = (C.Enum(names[1], None, None, coord) if names[0] == "enum" else
                (C.Struct if names[0] == "struct" else C.Union)(names[1], None, coord))
    else:
        base = C.IdentifierType(names, coord)
    typ = C.TypeDecl(None, quals, None, base, coord)
    for group in groups[1:]:
        if set(group) - qualifiers:
            raise ClangParseError(f"{coord}: unsupported pointer qualifiers")
        typ = C.PtrDecl(group, typ, coord)
    return C.Typename(None, quals, None, typ, coord)


class _Lowerer:
    def __init__(self, tu, opaque_asm):
        self.tu = tu
        self.opaque_asm = opaque_asm
        self.buffers = {}
        self.non_ascii = set()

    def buffer(self, file):
        # Read Clang's immutable parse buffer, including unsaved overlays,
        # even if another thread subsequently writes the file on disk.
        if file.name not in self.buffers:
            length = c_size_t()
            ptr = _contents(self.tu, file, byref(length))
            data = string_at(ptr, length.value) if ptr else b""
            self.buffers[file.name] = data
            if not data.isascii():
                self.non_ascii.add(file.name)
        return self.buffers[file.name]

    def coord(self, loc):
        name, line, col = _location(loc)
        if loc.file is None:
            return Coord(name or "", line, col)
        file = loc.file.name
        buf = self.buffers[file] if file in self.buffers else self.buffer(loc.file)
        if file in self.non_ascii:
            # libclang columns count UTF-8 bytes. Unit offsets count Python
            # characters, including any Unicode text inside comments.
            col = 1 + len(buf[loc.offset - loc.column + 1:loc.offset].decode())
        return Coord(name or file, line, col)

    def tag(self, cur, definition):
        pos = self.coord(cur.location)
        name = _tag_name(cur)
        fields = None
        # A type attribute changes every instance, including nested records and
        # array strides. C.Alignas on a particular declarator is not equivalent.
        children = list(cur.get_children())
        if any(n.kind in (K.ALIGNED_ATTR, K.PACKED_ATTR) for n in children):
            raise ClangParseError(f"{pos}: explicit tag alignment or packed layout cannot be preserved")
        if definition and cur.is_definition():
            if cur.kind == K.ENUM_DECL:
                values = []
                for item in children:
                    if item.kind == K.ENUM_CONSTANT_DECL:
                        expr = next((n for n in item.get_children() if n.kind.is_expression()), None)
                        values.append(C.Enumerator(item.spelling, self.node(expr), self.coord(item.location)))
                fields = C.EnumeratorList(values, pos)
            else:
                fields = self.declarations(children)
        if cur.kind == K.ENUM_DECL:
            return C.Enum(name, fields, None, pos)
        return _TAGS[cur.kind](name, fields, pos)

    def type_node(self, t, name, pos, *, tags=(), dims=None, params=None):
        """Rebuild the declarator inside-out, retaining ordinary typedef uses."""
        if t.kind == T.UNEXPOSED:
            t = t.get_canonical()  # typeof, __auto_type
            if t.kind in _ARRAYS:
                # The child of typeof(array) is the operand, not a bound.
                dims = None
        quals = _quals(t)
        k = t.kind
        if k == T.ELABORATED:
            t = t.get_named_type()
            k = t.kind
        if k == T.POINTER:
            inner = self.type_node(t.get_pointee(), name, pos, tags=tags, dims=dims, params=params)
            return C.PtrDecl(quals, inner, pos)
        if k in _ARRAYS:
            # CIndex returns bound expressions innermost first. Preserve the
            # expression, especially updates in a parameter's VLA extent.
            dim = self.node(dims.pop()) if dims and k != T.INCOMPLETEARRAY else None
            if dim is None and k == T.VARIABLEARRAY:
                raise ClangParseError(f"{pos}: missing variable array bound")
            if dim is None and k == T.CONSTANTARRAY and dims is None:
                dim = C.Constant("int", str(t.element_count), pos)
            bracket = re.search(r"\[([^\]]*)\]", t.spelling)
            dim_quals = re.findall(r"\b(?:static|const|volatile|restrict)\b", bracket[1]) if bracket else []
            inner = self.type_node(t.element_type, name, pos, tags=tags, dims=dims)
            return C.ArrayDecl(inner, dim, dim_quals, pos)
        if k in _FUNCTIONS:
            args = None
            if k == T.FUNCTIONPROTO:
                if params is None:
                    params = [self.typename(a, pos) for a in t.argument_types()]
                if t.is_function_variadic():
                    params.append(C.EllipsisParam(pos))
                if not params:
                    params = [_abstract(["void"], pos)]
                args = C.ParamList(params, params[0].coord)
            return C.FuncDecl(args, self.type_node(t.get_result(), name, pos, tags=tags), pos)
        if k in (T.RECORD, T.ENUM):
            tag = t.get_declaration()
            embedded = next((n for n in tags if n == tag), None)
            if embedded is None and _tag_name(tag) is None:
                raise ClangParseError(f"{pos}: anonymous type without its definition")
            base = self.tag(embedded or tag, embedded is not None)
        elif k == T.TYPEDEF:
            base = C.IdentifierType([t.get_declaration().spelling], pos)
        elif k in _SIGNED | _UNSIGNED | _FLOATS | {T.VOID}:
            words = [w for w in t.spelling.split() if w not in quals]
            base = C.IdentifierType(words, pos)
        else:
            raise ClangParseError(f"{pos}: unsupported C type {t.spelling}")
        return C.TypeDecl(name, quals, None, base, pos)

    def typename(self, t, pos, **kwargs):
        return C.Typename(None, _quals(t), None, self.type_node(t, None, pos, **kwargs), pos)

    def declarations(self, cursors):
        # An inline tag appears twice in libclang, once as a sibling and
        # once as a child of its declarator. Emit exactly one definition.
        tags = {c.hash for c in cursors if c.kind in _TAGS}
        owned = {n.hash for c in cursors if tags and c.kind in (K.FIELD_DECL, K.VAR_DECL, K.TYPEDEF_DECL)
                 for n in c.get_children() if n.kind in _TAGS}
        result = []
        for c in cursors:
            if c.kind.is_attribute():
                if c.kind == K.PACKED_ATTR:
                    raise ClangParseError("packed layout cannot be represented in the proof AST")
                continue
            if c.kind in _TAGS and c.hash in owned:
                continue
            result.append(self.node(c))
        return result

    def decl(self, c, children):
        pos = self.coord(c.location)
        name = c.spelling or None
        if c.kind in _TAGS:
            return C.Decl(None, [], [], [], [], self.tag(c, True), None, None, pos)
        if c.kind == K.TYPEDEF_DECL and any(n.kind == K.ALIGNED_ATTR for n in children):
            raise ClangParseError(f"{pos}: explicit typedef alignment cannot be preserved")
        if not self.opaque_asm and any(n.kind == K.ASM_LABEL_ATTR for n in children):
            raise ClangParseError(f"{pos}: assembly linkage has unmodelled effects")
        t = c.underlying_typedef_type if c.kind == K.TYPEDEF_DECL else c.type
        tags = [n for n in children if n.kind in _TAGS]
        exprs = [n for n in children if n.kind.is_expression()]
        init = bits = None
        if c.kind == K.VAR_DECL:
            initializer = _initializer(c)
            if initializer != ci.conf.lib.clang_getNullCursor():
                initializer._tu = self.tu
                init = self.node(initializer)
                exprs = [n for n in exprs if n != initializer]
        elif c.kind == K.FIELD_DECL and c.is_bitfield():
            bits = self.node(exprs.pop())
        if t.kind in _ARRAYS or t.kind == T.POINTER:
            # In a[][3] = {{...}}, Clang completes the outer type to a
            # constant array but exposes only the inner extent cursor. Align
            # explicit bounds from the inside, including pointer-to-array types.
            layer = t
            slots = 0
            while layer.kind in _ARRAYS or layer.kind == T.POINTER:
                if layer.kind == T.POINTER:
                    layer = layer.get_pointee()
                else:
                    slots += layer.kind != T.INCOMPLETEARRAY
                    layer = layer.element_type
            if slots > len(exprs):
                exprs.extend([None] * (slots - len(exprs)))
        params = None
        if c.kind == K.FUNCTION_DECL:
            if t.kind == T.FUNCTIONPROTO:
                params = [self.node(n) for n in children if n.kind == K.PARM_DECL]
                if len(params) != len(t.argument_types()):
                    params = None  # typeof(function) has no parameter cursors
        typ = self.type_node(t, name, pos, tags=tags, dims=exprs, params=params)
        base = typ
        while not isinstance(base, C.TypeDecl):
            base = base.type
        # IdentifierType marks the type specifier, while Decl and TypeDecl
        # mark the identifier. The distinction matters to source edits that
        # replace a return type without touching its storage or function name.
        if isinstance(base.type, C.IdentifierType) and c.location.offset != c.extent.start.offset:
            names = set(base.type.names) | {"signed", "typeof", "__typeof", "__typeof__", "__auto_type"}
            for token in c.get_tokens():
                if token.location.offset >= c.location.offset:
                    break
                if token.spelling in names:
                    base.type.coord = self.coord(token.location)
                    break
        quals = base.quals
        if c.kind == K.TYPEDEF_DECL:
            return C.Typedef(name, quals, ["typedef"], typ, pos)
        if c.kind == K.PARM_DECL and not name:
            return C.Typename(None, quals, None, typ, pos)
        align = []
        for attr in children:
            if attr.kind == K.ALIGNED_ATTR:
                # Clang shares alignment attributes across declarators, even
                # when the second cursor starts at its identifier.
                start = attr.extent.start
                words = [t.spelling for t in self.tu.get_tokens(
                    extent=ci.SourceRange.from_locations(start, c.extent.end)) if t.kind != ci.TokenKind.COMMENT]
                if "_Alignas" in words:
                    i = words.index("_Alignas") + 2
                    operand = words[i:words.index(")", i)]
                    where = self.coord(attr.location)
                    a = (C.Constant("int", operand[0], where) if len(operand) == 1 and operand[0].isdigit()
                         else _abstract(operand, where))
                    align.append(C.Alignas(a, where))
                elif words and words[0] in ("aligned", "__aligned__") and len(words) > 3 and words[2].isdigit():
                    align.append(C.Alignas(C.Constant("int", words[2], pos), pos))
                else:
                    raise ClangParseError(f"{pos}: unsupported GNU alignment attribute")
            if attr.kind == K.UNEXPOSED_ATTR and set(_words(attr)) & {
                    "cleanup", "__cleanup__", "mode", "__mode__", "vector_size", "__vector_size__"}:
                raise ClangParseError(f"{pos}: unsupported semantic attribute")
        storage = []
        if c.kind in (K.VAR_DECL, K.PARM_DECL, K.FUNCTION_DECL):
            sc = c.storage_class
            if sc != ci.StorageClass.NONE:
                storage.append(sc.name.lower())
        if c.kind == K.VAR_DECL and c.tls_kind != ci.TLSKind.NONE:
            storage.append("_Thread_local")
        funcspec = ["inline"] if c.kind == K.FUNCTION_DECL and _inlined(c) else []
        decl = C.Decl(name, quals, align, storage, funcspec, typ, init, bits, pos)
        body = next((n for n in children if n.kind == K.COMPOUND_STMT), None)
        return C.FuncDef(decl, None, self.node(body), pos) if body else decl

    def compound(self, children, pos):
        items = []
        for child in children:
            if child.kind == K.DECL_STMT:
                items.extend(self.declarations(list(child.get_children())))
            else:
                items.append(self.node(child))
        return C.Compound(items or None, pos)

    def switch_body(self, stmt):
        # CIndex attaches only the first statement to a case. The CFG and
        # de-folder expect each arm to own all statements up to the next case.
        if isinstance(stmt, C.Compound):
            items, arm = [], None
            for n in stmt.block_items or ():
                while isinstance(n, (C.Case, C.Default)):
                    items.append(n)
                    arm, n = n, n.stmts.pop()
                (arm.stmts if arm else items).append(n)
            stmt.block_items = items
        return stmt

    def for_loop(self, c, children, pos):
        slots = [None, None, None]
        if len(children) == 4:
            slots = list(map(self.node, children[:-1]))
        elif len(children) > 1:
            depth, index = 0, 0
            pending = iter(children[:-1])
            cur = next(pending, None)
            for t in _tokens(c):
                word = t.spelling
                if cur and t.location.offset == cur.extent.start.offset:
                    slots[index] = self.node(cur)
                    cur = next(pending, None)
                if word == ";" and depth == 1:
                    index += 1
                if word == ")" and depth == 1:
                    break
                depth += (word in ("(", "{", "[")) - (word in (")", "}", "]"))
            if cur:
                raise ClangParseError(f"{pos}: cannot locate for-loop operands")
        return C.For(*slots, self.node(children[-1]), pos)

    def generic(self, c, children, pos):
        exprs = [n for n in children if n.kind.is_expression()]
        associations = []
        tokens = _tokens(c)
        for left, right in zip(exprs, exprs[1:]):
            gap = [t for t in tokens if left.extent.end.offset <= t.location.offset < right.extent.start.offset]
            if len(gap) < 3 or gap[0].spelling != "," or gap[-1].spelling != ":":
                raise ClangParseError(f"{pos}: cannot map generic association")
            where = self.coord(gap[1].location)
            words = [t.spelling for t in gap[1:-1]]
            typ = None if words == ["default"] else _abstract(words, where)
            associations.append(C.GenericAssociation(typ, self.node(right), where))
        return C.GenericSelection(self.node(exprs[0]), associations, pos)

    def type_trait(self, c, children, pos):
        tokens = _tokens(c)
        if not tokens:
            # A header macro can hide the entire sizeof/alignof token range.
            # Only fold when Clang proves an integer constant.
            return _expanded_literal(c, pos)
        words = [t.spelling for t in tokens]
        if words[0] not in ("sizeof", "_Alignof", "__alignof__", "__alignof"):
            raise ClangParseError(f"{pos}: unsupported unary type trait")
        exprs = [n for n in children if n.kind.is_expression()]
        if len(exprs) == 1 and (words[1] != "(" or exprs[0].kind == K.PAREN_EXPR
                               and exprs[0].extent.start.offset == tokens[1].location.offset):
            arg = self.node(exprs[0])
        elif words[1] == "(":
            # In sizeof(int[n]) the operand cursor is the array bound, not
            # the argument to sizeof. A VLA bound can appear twice in CIndex.
            end = next((i for i in range(2, len(words)) if words[i] in ("[", ")")), None)
            if end is None:
                raise ClangParseError(f"{pos}: unsupported type operand")
            arg = _abstract(words[2:end], self.coord(tokens[2].location))
            bounds = {n.extent.start.offset: n for n in exprs}
            if words[end] == "[":
                if not bounds or len(bounds) != words[end:words.index(")", end)].count("["):
                    raise ClangParseError(f"{pos}: ambiguous array type operand")
                for offset in sorted(bounds, reverse=True):
                    dim = self.node(bounds[offset])
                    arg.type = C.ArrayDecl(arg.type, dim, [], dim.coord)
            elif bounds:
                raise ClangParseError(f"{pos}: cannot preserve type operand expressions")
        else:
            raise ClangParseError(f"{pos}: unsupported type trait operand")
        return C.UnaryOp(words[0], arg, pos)

    def designated(self, children, pos):
        names = []
        for item in children[:-1]:
            if item.kind == K.MEMBER_REF:
                if item.spelling:  # skip Clang's implicit anonymous-member path
                    names.append(C.ID(item.spelling, self.coord(item.location)))
            else:
                index = self.node(item)
                names.append(C.ArrayDesignator(index, index.coord))
        if not names:
            raise ClangParseError(f"{pos}: missing initializer designator")
        return C.NamedInitializer(names, self.node(children[-1]), pos if pos.line else names[0].coord)


    def node(self, c):
        if c is None:
            return None
        k = c.kind
        children = list(c.get_children())
        if k in _TAGS or k in (K.FUNCTION_DECL, K.TYPEDEF_DECL, K.FIELD_DECL, K.VAR_DECL, K.PARM_DECL):
            return self.decl(c, children)
        if (k in (K.UNEXPOSED_EXPR, K.PAREN_EXPR) and len(children) == 1
                and children[0].kind.is_expression()):
            return self.node(children[0])
        pos = self.coord(c.extent.start)
        if k == K.STATIC_ASSERT:
            return C.StaticAssert(self.node(children[0]), self.node(children[1]) if len(children) > 1 else None, pos)
        if k == K.COMPOUND_STMT:
            return self.compound(children, pos)
        if k == K.DECL_STMT:
            return C.DeclList(self.declarations(children), pos)
        if k == K.NULL_STMT:
            return C.EmptyStatement(pos)
        if k == K.IF_STMT:
            return C.If(self.node(children[0]), self.node(children[1]),
                        self.node(children[2]) if len(children) == 3 else None, pos)
        if k == K.WHILE_STMT:
            return C.While(*map(self.node, children), pos)
        if k == K.DO_STMT:
            return C.DoWhile(*map(self.node, reversed(children)), pos)
        if k == K.FOR_STMT:
            return self.for_loop(c, children, pos)
        if k == K.SWITCH_STMT:
            return C.Switch(self.node(children[0]), self.switch_body(self.node(children[1])), pos)
        if k == K.CASE_STMT and len(children) == 2:
            return C.Case(self.node(children[0]), [self.node(children[1])], pos)
        if k == K.DEFAULT_STMT:
            return C.Default([self.node(children[0])], pos)
        if k == K.BREAK_STMT:
            return C.Break(pos)
        if k == K.CONTINUE_STMT:
            return C.Continue(pos)
        if k == K.LABEL_STMT:
            return C.Label(c.spelling, self.node(children[0]), pos)
        if k == K.GOTO_STMT:
            return C.Goto(children[0].spelling, pos)
        if k == K.RETURN_STMT:
            return C.Return(self.node(children[0]) if children else None, pos)
        if k == K.ASM_STMT:
            if not self.opaque_asm:
                raise ClangParseError(f"{pos}: inline assembly has unmodelled effects")
            return C.FuncCall(C.ID("__vp_opaque_asm", pos), None, pos)
        if k == K.DECL_REF_EXPR:
            return C.ID(c.spelling, pos)
        if k in (K.INTEGER_LITERAL, K.FLOATING_LITERAL, K.CHARACTER_LITERAL, K.STRING_LITERAL):
            if k == K.STRING_LITERAL:
                return C.Constant("string", c.spelling, pos)
            token = next(c.get_tokens(), None)
            if token is None or token.kind != ci.TokenKind.LITERAL:
                return _expanded_literal(c, pos)
            typ = "char" if k == K.CHARACTER_LITERAL else c.type.get_canonical().spelling
            if k == K.INTEGER_LITERAL and typ.endswith("long"):
                typ += " int"  # c_ast integer literal convention (e.g. 42ULL)
            return C.Constant(typ, token.spelling, pos)
        if k == K.UNARY_OPERATOR:
            code = _unary_kind(c)
            op = ci._CXString.from_result(_unary_spelling(code))
            arg = self.node(children[0])
            if op == "__extension__":
                return arg
            if op in ("++", "--", "+", "-", "~", "!", "*", "&"):
                # CXUnaryOperator_PostInc / PostDec
                return C.UnaryOp("p" + op if code in (1, 2) else op, arg, pos)
        if k == K.CXX_UNARY_EXPR:
            return self.type_trait(c, children, pos)
        if k in (K.BINARY_OPERATOR, K.COMPOUND_ASSIGNMENT_OPERATOR):
            op = ci._CXString.from_result(_binary_spelling(_binary_kind(c)))
            left, right = map(self.node, children)
            if not op:
                raise ClangParseError(f"{pos}: unknown binary operator")
            if op == ",":
                return C.ExprList([left, right], pos)
            cls = C.Assignment if op == "=" or k == K.COMPOUND_ASSIGNMENT_OPERATOR else C.BinaryOp
            return cls(op, left, right, pos)
        if k == K.CONDITIONAL_OPERATOR and len(children) == 3:
            return C.TernaryOp(*map(self.node, children), pos)
        if k == K.CALL_EXPR and children:
            args = list(map(self.node, children[1:]))
            return C.FuncCall(self.node(children[0]), C.ExprList(args, args[0].coord) if args else None, pos)
        if k == K.MEMBER_REF_EXPR:
            op = "->" if children[0].type.get_canonical().kind == T.POINTER else "."
            return C.StructRef(self.node(children[0]), op, C.ID(c.spelling, self.coord(c.location)), pos)
        if k == K.ARRAY_SUBSCRIPT_EXPR:
            return C.ArrayRef(*map(self.node, children), pos)
        if k == K.INIT_LIST_EXPR:
            return C.InitList(list(map(self.node, children)), pos)
        if k == K.UNEXPOSED_EXPR and c.type.kind == T.VOID and len(children) >= 2:
            if "..." in _words(c):
                raise ClangParseError(f"{pos}: GNU range designator cannot be represented")
            return self.designated(children, pos)
        if k in (K.COMPOUND_LITERAL_EXPR, K.CSTYLE_CAST_EXPR):
            tags = [n for n in children if n.kind in _TAGS]
            typ = self.typename(c.type, pos, tags=tags)
            if k == K.COMPOUND_LITERAL_EXPR:
                return C.CompoundLiteral(typ, self.node(children[-1]), [], pos)
            return C.Cast(typ, self.node(children[-1]), pos)
        if k == K.GENERIC_SELECTION_EXPR:
            return self.generic(c, children, pos)
        raise ClangParseError(f"{pos}: unsupported libclang cursor {k.name} {c.spelling}")

    def tree(self, *, header_types=False):
        cursors = []
        for c in self.tu.cursor.get_children():
            if not c.location.file:
                continue
            main = Path(c.location.file.name) == Path(self.tu.spelling)
            if main or header_types and (c.kind == K.TYPEDEF_DECL or c.kind in _TAGS):
                cursors.append(c)
        result = self.declarations(cursors)
        source = self.buffer(self.tu.get_file(self.tu.spelling))
        if b"#pragma" in source or b"# pragma" in source:
            # Preprocessor directives have no ordinary CIndex statement cursor.
            for token in self.tu.cursor.get_tokens():
                if token.spelling != "#":
                    continue
                loc = token.location
                line = source[loc.offset:].split(b"\n", 1)[0]
                match = re.fullmatch(rb"#[ \t]*pragma[ \t]+(.+)", line)
                if match:
                    where = self.coord(loc)
                    if any(c.extent.start.offset < loc.offset < c.extent.end.offset
                           for c in cursors if c.location.file.name == self.tu.spelling):
                        raise ClangParseError(f"{where}: nested pragma cannot be relocated")
                    index = next((i for i, node in enumerate(result) if node.coord.file == where.file
                                  and node.coord.line > where.line), len(result))
                    result.insert(index, C.Pragma(match[1].decode().strip(), where))
        return C.FileAST(result)


def _expanded_literal(cursor, coord):
    """Command-line macro literals can have no source token in the TU."""
    result = _evaluate(cursor)
    if not result:
        raise ClangParseError(f"{coord}: unavailable macro expansion")
    try:
        if _eval_kind(result) == 1:
            info = _info(cursor.type)
            if info.bits <= 64:
                n = _eval_signed(result) if info.signed else _eval_unsigned(result)
                suffix = ("L" * info.canonical_spelling.count("long")) + ("" if info.signed else "U")
                return C.Constant(info.canonical_spelling, str(n) + suffix, coord)
        raise ClangParseError(f"{coord}: unsupported expanded literal")
    finally:
        _eval_dispose(result)


def parse_c_to_ast(source=None, *, opaque_asm=False, header_types=False, **kwargs):
    """Lower the main file of a checked TU, optionally retaining header types."""
    tu = source if isinstance(source, ci.TranslationUnit) else parse_translation_unit(source, **kwargs)
    return _Lowerer(tu, opaque_asm).tree(header_types=header_types)


def extract_abi_typedefs(source=ABI_PREAMBLE, **kwargs):
    """Return fresh c_ast declarators, suitable for the shared typedef map."""
    tree = parse_c_to_ast(source, **kwargs)
    return {d.name: d.type for d in tree.ext if isinstance(d, C.Typedef)}


def _header_declarations(headers):
    declarations = ABI_PREAMBLE
    for backend in ("__ESBMC", "__CPROVER"):
        declarations += f"void {backend}_assume(_Bool); void {backend}_assert(_Bool, const char *);\n"
    if "string" in headers:
        declarations += """
void *memcpy(void *restrict, const void *restrict, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);
size_t strlen(const char *);
"""
    if "strings" in headers:
        declarations += "int strncasecmp(const char *, const char *, size_t);\n"
    if "stdio" in headers:
        declarations += "typedef struct vp_stream FILE;\n"
    if "time" in headers:
        declarations += "typedef long time_t, clock_t;\n"
    if "stdbool" in headers:
        declarations += "#define true 1\n#define false 0\n"
    if "math" in headers:
        declarations += """
extern const float INFINITY, NAN;
extern const double HUGE_VAL;
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)
"""
        for name in ("fabs", "sqrt", "floor", "ceil", "trunc", "exp", "log", "sin", "cos", "tanh",
                     "log1p", "cbrt", "expm1", "atan", "round", "copysign", "fma", "scalbn"):
            for typ, suffix in (("float", "f"), ("double", "")):
                args = {"copysign": [typ, typ], "fma": [typ]*3, "scalbn": [typ, "int"]}.get(name, [typ])
                declarations += f"{typ} {name}{suffix}({', '.join(args)});\n"
    return declarations


_VIRTUAL_HEADERS = {
    "stdint.h": "\n".join(line for line in ABI_PREAMBLE.splitlines() if "INT" in line and "WINT" not in line),
    "stddef.h": "typedef __SIZE_TYPE__ size_t; typedef __PTRDIFF_TYPE__ ptrdiff_t; "
                "typedef __WCHAR_TYPE__ wchar_t;\n#define NULL ((void *)0)\n",
    "stdbool.h": "#define bool _Bool\n#define true 1\n#define false 0\n",
}


def standalone_translation_unit(source, *, filename="input.c", headers=(), extra_args=(), **kwargs):
    """Use virtual ABI declarations, never the workstation's libc headers."""
    headers = set(headers)

    def include(m):
        headers.add(m[1])
        return " " * len(m[0])
    source = re.sub(r'(?m)^[ \t]*#[ \t]*include[ \t]*[<"](\w+)\.h[>"][ \t]*\r?$', include, source)
    code = '#line 1 "types.h"\n' + _header_declarations(headers)
    for name in sorted(set(re.findall(r"\bFrama_C_show_each_vp_\w+(?=\s*\()", source))):
        code += f"void {name}();\n"
    code += f'#line 1 "{Path(filename).as_posix()}"\n' + source
    return parse_translation_unit(code, filename=filename, extra_args=("-nostdinc", *extra_args), **kwargs)


def parse_standalone_c(source, *, opaque_asm=False, **kwargs):
    """Parse a standalone source with ABI typedefs at virtual types.h coordinates."""
    tu = standalone_translation_unit(source, **kwargs)
    tree = parse_c_to_ast(tu, opaque_asm=opaque_asm)
    tree.ext = [d for d in tree.ext if d.coord.file != "types.h" or isinstance(d, C.Typedef)]
    return tree


def _abi_shape(t, seen=frozenset()):
    """Include record layout, even through pointers to recursive structs."""
    t = t.get_canonical()
    info = _info(t)
    if t.kind == T.POINTER:
        return info, _abi_shape(t.get_pointee(), seen)
    if t.kind in _ARRAYS:
        return info, _abi_shape(t.element_type, seen)
    if t.kind == T.RECORD:
        tag = t.get_declaration()
        if tag.hash not in seen:
            members = tuple((field.spelling, field.get_field_offsetof(),
                             field.get_bitfield_width() if field.is_bitfield() else None,
                             _abi_shape(field.type, seen | {tag.hash})) for field in t.get_fields())
            return info, t.get_align(), members
    return info


def standalone_function_abi(source, function):
    """Signature used to bind a detached contract to its elaborated definition."""
    tu = standalone_translation_unit(source)
    matches = [cur for cur in tu.cursor.get_children() if cur.kind == K.FUNCTION_DECL
               and cur.spelling == function and cur.is_definition()]
    if len(matches) != 1:
        raise ClangParseError(f"expected one definition of {function} for ABI comparison")
    fn, = matches
    params = tuple((arg.spelling, _abi_shape(arg.type)) for arg in fn.get_arguments())
    if any(not name for name, _ in params):
        raise ClangParseError(f"unnamed parameter in {function}")
    variadic = fn.type.kind == T.FUNCTIONPROTO and fn.type.is_function_variadic()
    return _abi_shape(fn.result_type), params, variadic


def standalone_dependencies(source, function):
    """File-scope references hidden by type canonicalization (e.g. typeof)."""
    tu = standalone_translation_unit(source)
    pending = [n for n in tu.cursor.get_children() if n.kind == K.FUNCTION_DECL
               and n.spelling == function and n.is_definition()]
    seen, refs = set(), set()
    while pending:
        decl = pending.pop()
        if decl.hash in seen:
            continue
        seen.add(decl.hash)
        for n in decl.walk_preorder():
            if n.kind not in (K.DECL_REF_EXPR, K.TYPE_REF):
                continue
            target = n.referenced
            if not target or not target.semantic_parent or target.semantic_parent.kind != K.TRANSLATION_UNIT:
                continue
            if target.kind in _TAGS:
                refs.add(n.spelling)
            else:
                refs.add(target.spelling)
            if target.kind != K.FUNCTION_DECL:
                pending.append(target)
    return refs
