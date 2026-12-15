"""Read-only source discovery and typed builtin compatibility for CIL."""
from __future__ import annotations

import json
import re
from pathlib import Path

from veriplanner.support._c_source import Unsupported, lex

_FP_CONSTANTS = {
    "__builtin_inff": ("float", "unsigned int", "0x7f800000U"),
    "__builtin_huge_valf": ("float", "unsigned int", "0x7f800000U"),
    "__builtin_inf": ("double", "unsigned long long", "0x7ff0000000000000ULL"),
    "__builtin_huge_val": ("double", "unsigned long long", "0x7ff0000000000000ULL"),
    "__builtin_nanf": ("float", "unsigned int", "0x7fc00000U"),
    "__builtin_nan": ("double", "unsigned long long", "0x7ff8000000000000ULL"),
}


def builtin_profile(printed):
    """Repair missing GCC prototypes before CIL infers an integer result."""
    words = [m[0] for m in lex(printed) if m.lastgroup != "comment"]
    selected = set(words).intersection(_FP_CONSTANTS)
    lines = []
    for name in sorted(selected):
        fp, ui, bits = _FP_CONSTANTS[name]
        cast = f"((union {{ {ui} i; {fp} f; }}){{.i={bits}}}).f"
        if "_nan" in name:
            if any(words[i+2:i+4] != ['""',")"] for i in range(len(words)-1)
                   if words[i:i+2] == [name,"("]):
                raise Unsupported("CIL NaN builtin requires the empty literal payload")
            lines.append(f"#define {name}(payload) ({cast})")
        else:
            lines.append(f"#define {name}() ({cast})")
    for name, std in (("__builtin_fabsf","fabsf"),("__builtin_fabs","fabs")):
        if name in words:
            typ = "float" if std == "fabsf" else "double"
            lines.append(f"extern {typ} {std}({typ});")
            lines.append(f"#define {name}(value) {std}(value)")
    for name, std in (("__builtin_fmaf","fmaf"),("__builtin_fma","fma")):
        if name in words:
            typ = "float" if std == "fmaf" else "double"
            lines.append(f"extern {typ} {std}({typ},{typ},{typ});")
            lines.append(f"#define {name}(x,y,z) {std}(x,y,z)")
    if "__builtin_expect" in words:
        for i in range(len(words)-1):
            if words[i:i+2] != ["__builtin_expect","("]:
                continue
            depth, comma = 1, None
            for j in range(i+2,len(words)):
                w = words[j]
                if w == "(":
                    depth += 1
                elif w == ")":
                    depth -= 1
                    if not depth:
                        break
                elif w == "," and depth == 1:
                    comma = j
            hint = "".join(words[comma+1:j]) if comma is not None else ""
            if not re.fullmatch(r"(?:\((?:int|long|unsigned(?:int|long)?)\))*[01][uUlL]*",hint):
                raise Unsupported("branch prediction builtin needs a constant 0/1 hint")
        lines.append("#define __builtin_expect(value,hint) ((long)(value))")
    return "\n".join(lines) + ("\n" if lines else "")


def auxiliary_candidates(source_dirs, db):
    candidates = set()
    for root in source_dirs:
        candidates.update(p.resolve() for p in Path(root).resolve(strict=True).rglob("*.c") if p.is_file())
    if db is not None:
        dbfile = db/"compile_commands.json" if db.is_dir() else db
        for row in json.loads(dbfile.read_bytes()):
            src = (dbfile.parent / row["directory"] / row["file"]).resolve()
            if src.suffix==".c" and src.is_file():
                candidates.add(src)
    return tuple(sorted(candidates))


def _declaration_words(source):
    """Top-level declarations for the bounded read-only discovery pass."""
    source = re.sub(r"(?m)^[ \t]*#[^\n]*(?:\\\n[^\n]*)*", "", source)
    stack, head = [], []
    body = False
    for token in lex(source):
        if token.lastgroup == "comment":
            continue
        word = token[0]
        if word in ("(", "[", "{"):
            if word == "{" and not stack:
                body = bool(head and head[-1] == ")" and "=" not in head)
            stack.append(word)
        elif word in (")", "]", "}"):
            if stack:
                stack.pop()
            if not stack and word == "}" and body:
                head, body = [], False
                continue
        if not body:
            if word == ";" and not stack:
                yield tuple(head)
                head = []
            else:
                head.append(word)


def resolve_readonly_sources(names, candidates, excluded):
    if not names:
        return ()
    providers = {}
    for path in candidates:
        if path in excluded:
            continue
        defines = set()
        unsafe = False
        for words in _declaration_words(path.read_text(encoding="utf-8", errors="replace")):
            if not words:
                continue
            unsafe |= any(a == "(" and b == "*" for a, b in zip(words,words[1:]))
            if words[0] in ("typedef", "_Static_assert"):
                continue
            init = words.index("=") if "=" in words else len(words)
            prefix = words[:init]
            ref = {n for n in names.intersection(prefix) if prefix.index(n)+1 == len(prefix)
                   or prefix[prefix.index(n)+1] == "["}
            if ref and init < len(words) and "const" in prefix and "volatile" not in prefix and "*" not in prefix:
                defines.update(ref)
            type_decl = ("struct" in prefix or "union" in prefix or "enum" in prefix) and (
                len(prefix)<=2 or prefix[-1] == "}")
            prototype = bool(prefix and prefix[-1] == ")" and init == len(words))
            if not type_decl and not prototype and "extern" not in prefix and "const" not in prefix:
                unsafe = True
        if defines and unsafe:
            raise Unsupported(f"read-only table source also defines mutable state or a function pointer: {path}")
        for name in defines:
            if name in providers:
                raise Unsupported(f"ambiguous source definition of read-only object {name}")
            providers[name] = path
    return tuple(sorted(set(providers.values())))
