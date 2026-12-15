"""Parse ACSL clauses and collect C identifier references and memory effects."""

from __future__ import annotations

import re
from dataclasses import dataclass

from pycparser import c_ast as C

from ._cfg import memory_ops
from .musl_prep import walk


@dataclass(frozen=True)
class Clause:
    kind: str
    text: str
    name: str | None = None
    behavior: str | None = None


def parse_contract(text, *, lines=None):
    """Clause terminators exclude quantifier binders and nested logic expressions."""
    text = text.removeprefix("/*@").removesuffix("*/")
    text = re.sub(r"(?m)^[ \t]*@[ \t]?", " ", text)
    tokens = re.finditer(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\\(?:forall|exists|lambda|let)\b|[()[\]{};]''', text)
    start = depth = binders = 0
    behavior = None
    clauses = []
    for m in tokens:
        token = m[0]
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            depth -= 1
        elif token.startswith("\\"):
            binders += 1
        elif token == ";" and binders:
            binders -= 1
        elif token == ";" and depth == 0:
            raw = text[start:m.start()]
            part = raw.strip()
            if lines is not None:
                clause_line = text.count("\n", 0, start + len(raw) - len(raw.lstrip()))
            start = m.end()
            if behavior_decl := re.match(r"behavior\s+(\w+)\s*:\s*", part):
                behavior = behavior_decl[1]
                part = part[behavior_decl.end():]
            if not part:
                continue
            match = re.fullmatch(r"([\w]+)\s*(.*)", part, re.S)
            if not match:
                raise ValueError(f"invalid ACSL clause: {part}")
            kind, body = match.groups()
            if kind in ("complete", "disjoint"):
                behavior = None
            name = None
            if named := re.match(r"(\w+)\s*:(?!:)\s*", body):
                name, body = named[1], body[named.end():]
            clauses.append(Clause(kind, body.strip(), name, behavior))
            if lines is not None:
                lines.append(clause_line)
    if depth or binders or text[start:].strip():
        raise ValueError("unbalanced or unterminated ACSL clause")
    return tuple(clauses)


MEMORY, ALLOCATION, RESULT = "$memory", "$allocation", r"\result"


def initializer_indices(node, unit=None):
    """Index expressions in a (possibly chained) initializer designator."""
    for d in node.name:
        if not isinstance(d, C.ID):
            yield d
        elif not hasattr(C, "ArrayDesignator"):
            # Older parsers also used a bare ID for [index]. If source
            # coordinates are unavailable, conservatively keep that read.
            if unit is None or unit.tokens[unit.token_index(d)-1][0] != ".":
                yield d


def reference_children(node, unit=None):
    """AST children excluding identifiers in the struct/union member namespace."""
    if isinstance(node, C.StructRef):
        yield node.name
    elif isinstance(node, C.NamedInitializer):
        yield node.expr
        yield from initializer_indices(node, unit)
    else:
        yield from (child for _, child in node.children())


def walk_references(node, unit=None):
    if node is not None:
        yield node
        for child in reference_children(node, unit):
            yield from walk_references(child, unit)


def _ids(node, unit=None):
    return {n.name for n in walk_references(node, unit) if isinstance(n, C.ID)}


def _effects(node, escaped):
    """Strong updates for local scalars, weak updates for potentially aliased memory."""
    uses, defs, strong = _ids(node), set(), set()
    if memory_ops(node):
        uses.add(MEMORY)
    if isinstance(node, C.Return):
        defs.add(RESULT)
        strong.add(RESULT)
    for n in walk(node):
        if isinstance(n, C.Decl) and n.name:
            defs.add(n.name)
            if n is node:
                strong.add(n.name)
        elif isinstance(n, C.Assignment):
            if isinstance(n.lvalue, C.ID):
                defs.add(n.lvalue.name)
                if n is node:
                    strong.add(n.lvalue.name)
                if n is node and n.op == "=":
                    uses = _ids(n.rvalue) | (uses & {MEMORY})
            else:
                defs.add(MEMORY)
                if isinstance(n.lvalue, C.StructRef) and n.lvalue.type == ".":
                    defs.update(_ids(n.lvalue.name))
        elif isinstance(n, C.UnaryOp) and n.op in ("++", "--", "p++", "p--"):
            defs.update({n.expr.name} if isinstance(n.expr, C.ID) else {MEMORY})
        elif isinstance(n, C.FuncCall):
            defs.update((MEMORY, ALLOCATION))
            uses.update((MEMORY, ALLOCATION))
            # Treat by-address arguments as potential scalar writes.
            for a in walk(n.args):
                if isinstance(a, C.UnaryOp) and a.op == "&":
                    defs.update(_ids(a.expr))
    if uses & escaped:
        uses.add(MEMORY)
    if defs & escaped:
        defs.add(MEMORY)
    return defs, uses, strong
