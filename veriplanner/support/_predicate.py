"""A positive ACSL expression grammar shared by scope checking and harness lowering."""
from __future__ import annotations

import re
from dataclasses import dataclass
from functools import cached_property

from ._c_source import _TYPES, Unsupported

_NUMBER = r'(?:0[xX](?:[0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?|\.[0-9a-fA-F]+)(?:[pP][+-]?\d+)?|(?:\d+\.(?!\.)\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?)'
_INT_SUFFIX = r'(?:[uU](?:ll|LL|l|L)?|(?:ll|LL|l|L)[uU]?)'
_SUFFIXED_INT = re.compile(r'(0[xX][0-9a-fA-F]+|\d+)' + _INT_SUFFIX)
_CAST_LITERAL = re.compile(r'(0[xX][0-9a-fA-F]+|0|[1-9][0-9]*)' + _INT_SUFFIX + '?')
_TOKEN = re.compile(r'\s+|\\?[A-Za-z_]\w*|' + _SUFFIXED_INT.pattern + r'\b|' + _NUMBER +
                    r'|<==>|==>|&&|\|\||<=|>=|!=|==|<<|>>|\.\.|[=?:.,();\[\]+*/%!~&|^<>-]')
_LEVELS = ("<==>", "==>", "||", "&&", "|", "^", "&", "== != < <= > >=",
           "..", "<< >>", "+ -", "* / %")
_PREC = {op: i for i, level in enumerate(_LEVELS, 2) for op in level.split()}
_BUILTINS = set(r"\abs \min \max \sqrt \pow \valid \valid_read \initialized \separated \length \block_length \offset \base_addr \is_finite \is_nan \is_infinite \round_float \round_double \exact \model \sign \floor \ceil".split())
_BUILTINS.update(r"\cbrt \exp \exp2 \expm1 \log \log2 \log10 \log1p \sin \cos \tan \asin \acos \atan \atan2 \sinh \cosh \tanh".split())
_ROUNDING_MODES = set(r"\NearestEven \NearestAway \Up \Down \ToZero".split())
_BUILTINS.update(r"\is_NaN \is_plus_infinity \is_minus_infinity".split())
_PURE_REAL = set(r"\abs \min \max \sqrt \pow \floor \ceil \cbrt \exp \exp2 \expm1 \log \log2 \log10 \log1p \sin \cos \tan \asin \acos \atan \atan2 \sinh \cosh \tanh \round_float \round_double \is_finite".split())
_BUILTINS.update(r"\acosh \asinh \atanh \erf \erfc \exp10 \tgamma \lgamma \j0 \j1 \trunc \round \rint \logb \nextafter".split())
_PURE_REAL.update(r"\acosh \asinh \atanh \erf \erfc \exp10 \tgamma \lgamma \j0 \j1 \trunc \round \rint \logb \nextafter".split())
# Register the shared syntax at parser initialization. Backend support and
# semantics remain separate checks, independent of module import order.
_ORACLE_TERMS = frozenset(r"\ulp \ulp32 \bits32 \bits64 \copysign \trunc".split())
_BUILTINS.update(_ORACLE_TERMS)
_PURE_REAL.update(_ORACLE_TERMS)
_IDENT = re.compile(r'[A-Za-z_]\w*\Z')
_CMP = {"==", "!=", "<", "<=", ">", ">="}

# Use the LP64 ranges, keyed by multisets so C specifier order is immaterial.
_CAST_RANGES = {
    tuple(sorted(name.split())): _TYPES[base]
    for base, names in (
        ("_Bool", ("_Bool",)),
        ("int8_t", ("int8_t", "signed char")),
        ("uint8_t", ("uint8_t", "unsigned char")),
        ("int16_t", ("int16_t", "short", "short int", "signed short", "signed short int")),
        ("uint16_t", ("uint16_t", "unsigned short", "unsigned short int")),
        ("int32_t", ("int32_t", "int", "signed", "signed int")),
        ("uint32_t", ("uint32_t", "unsigned", "unsigned int")),
        ("int64_t", ("int64_t", "ssize_t", "intptr_t", "ptrdiff_t", "long", "long int",
                     "signed long", "signed long int", "long long", "long long int",
                     "signed long long", "signed long long int")),
        ("uint64_t", ("uint64_t", "size_t", "uintptr_t", "unsigned long", "unsigned long int",
                      "unsigned long long", "unsigned long long int")),
    )
    for name in names
}
_CAST_RANGES[("char",)] = (0, 127)  # Exact for both signed and unsigned plain char.
_CAST_WORDS = {word for words in _CAST_RANGES for word in words}
_TYPE_KEYWORDS = set("void char short int long float double signed unsigned _Bool _Complex "
                     "_Imaginary struct union enum _Atomic".split())
_QUANTIFIERS = {r"\forall", r"\exists"}
_STATE_OPS = {r"\at", r"\old"}
_LET_KEYWORDS = _TYPE_KEYWORDS | set(
    "auto break case const continue default do else enum extern for goto if inline register restrict "
    "return sizeof static switch typedef volatile while _Alignas _Alignof _Generic _Noreturn "
    "_Static_assert _Thread_local boolean integer real".split())
# These tokens can follow a grouped identifier but cannot begin a cast operand.
_GROUP_FOLLOW = (_PREC.keys() - {"+", "-", "*", "&"}) | {"", ")", "]", ",", ";", "[", ".", "?", ":"}


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()

    @cached_property
    def text(self):
        a = self.args
        if not a:
            return self.op
        if self.op in (r"\exists", r"\forall"):
            return f"({self.op} {a[0]} {', '.join(a[1])}; {a[2].text})"
        if self.op == "[]":
            return f"{a[0].text}[{a[1].text}]"
        if self.op == ".":
            return f"{a[0].text}.{a[1].text}"
        if self.op == "?:":
            return f"({a[0].text} ? {a[1].text} : {a[2].text})"
        if self.op == "(real)":
            return f"((real){a[0].text})"
        if self.op.startswith("\\"):
            return f"{self.op}({', '.join(n.text for n in a)})"
        if len(a) == 1:
            return f"({self.op}{a[0].text})"
        return f"({a[0].text} {self.op} {a[1].text})"


def _expanded_names(node):
    """Check expanded tree size (including shared nodes) and collect free names."""
    pending = [(node, frozenset(), 0)]
    names = set()
    visited = size = 0
    while pending:
        part, bound, depth = pending.pop()
        visited += 1
        size += len(part.op) + 4
        if visited > 16384 or depth > 160 or size > 262144:
            raise ValueError("ACSL let expansion exceeds the predicate size limit")
        if part.op in _QUANTIFIERS:
            size += sum(len(name) + 2 for name in part.args[1])
            pending.append((part.args[2], bound.union(part.args[1]), depth + 1))
        elif part.args:
            children = part.args[:1] if part.op in (".", r"\at") else part.args
            pending.extend((child, bound, depth + 1) for child in children)
        elif _IDENT.fullmatch(part.op) and part.op not in bound:
            names.add(part.op)
    return frozenset(names)


@dataclass(frozen=True)
class _LetBinding:
    value: Expr
    free_names: frozenset[str]
    state_depth: int


class Parser:
    def __init__(self, text):
        if not text.strip() or any(s in text for s in ("/*", "*/", "//", "??")):
            raise ValueError("empty predicate or comment delimiter")
        self.tokens = []
        pos = 0
        while pos < len(text):
            m = _TOKEN.match(text, pos)
            if not m:
                raise ValueError(f"invalid predicate token near {text[pos:pos+20]!r}")
            if not m[0].isspace():
                self.tokens.append(m[0])
            pos = m.end()
        self.tokens.append("")
        self.i = 0
        self.bindings = {}
        self.pending_lets = set()
        self.state_depth = 0
        self.occupied = set(self.tokens)
        self.has_let = r"\let" in self.occupied

    def fresh_name(self, name):
        fresh = name + "_acsl"
        while fresh in self.occupied:
            fresh += "_"
        self.occupied.add(fresh)
        return fresh

    def body(self, bindings):
        outer = self.bindings
        self.bindings = outer | bindings
        try:
            return self.expression()
        finally:
            self.bindings = outer

    def let(self):
        name = self.pop()
        if (not _IDENT.fullmatch(name) or not name.isascii() or name in _LET_KEYWORDS
                or name.startswith("vp_")):
            raise ValueError(f"invalid or reserved ACSL let binding {name!r}")
        self.pop("=")
        pending = self.pending_lets
        if name not in self.bindings:
            self.pending_lets = pending | {name}
        try:
            value = self.expression()
        finally:
            self.pending_lets = pending
        self.pop(";")
        return self.body({name: _LetBinding(value, _expanded_names(value), self.state_depth)})

    def operand(self, word):
        binding = self.bindings.get(word)
        if isinstance(binding, _LetBinding):
            if binding.state_depth != self.state_depth:
                raise Unsupported("ACSL let reference crosses a logic state label")
            return binding.value
        if binding is not None:
            return binding
        if word in self.pending_lets:
            raise ValueError(f"self-reference in ACSL let initializer: {word}")
        return Expr(word)

    def label(self):
        word = self.pop()
        if not _IDENT.fullmatch(word):
            raise ValueError(f"invalid logic state label {word!r}")
        return Expr(word)

    @property
    def next(self):
        return self.tokens[self.i]

    def pop(self, expected=None):
        value = self.next
        if not value or expected is not None and value != expected:
            raise ValueError(f"expected {expected or 'expression'}, found {value!r}")
        self.i += 1
        return value

    def integer_literal_cast(self):
        end = self.i
        while self.tokens[end] in _CAST_WORDS:
            end += 1
        if end == self.i or self.tokens[end] != ")" or self.tokens[end + 1] in _GROUP_FOLLOW:
            return None
        bounds = _CAST_RANGES.get(tuple(sorted(self.tokens[self.i:end])))
        if bounds is None:
            return None
        self.i = end + 1
        sign = self.pop() if self.next in ("+", "-") else "+"
        literal = _CAST_LITERAL.fullmatch(self.pop())
        if literal is None or self.next in ("[", "."):
            raise ValueError("integer cast requires a single decimal or hexadecimal integer literal")
        # ACSL signs operate on mathematical integers, independently of the suffix.
        try:
            value = int(sign + literal[1], 0)
        except ValueError as exc:  # Python's decimal digit limit already exceeds LP64.
            raise ValueError("out-of-range integer literal cast") from exc
        lo, hi = bounds
        if not lo <= value <= hi:
            raise ValueError("out-of-range integer literal cast")
        return Expr(str(value)) if value >= 0 else Expr("-", (Expr(str(-value)),))

    def expression(self, minimum=1):
        word = self.pop()
        if word == "(":
            if self.next == "real" and self.tokens[self.i+1] == ")":
                self.pop("real")
                self.pop(")")
                left = Expr("(real)", (self.expression(14),))
            else:
                left = self.integer_literal_cast()
                if left is None:
                    left = self.expression()
                    self.pop(")")
        elif word in ("!", "~", "-", "+", "*", "&"):
            left = Expr(word, (self.expression(14),))
        elif word == r"\let":
            left = self.let()
        elif word in _QUANTIFIERS:
            typ = self.pop()
            if typ not in ("integer", "real", "int", "long", "short", "char", "boolean"):
                raise ValueError("unsupported quantifier type")
            names = [self.pop()]
            while self.next == ",":
                self.pop()
                names.append(self.pop())
            if (len(set(names)) != len(names)
                    or not all(_IDENT.fullmatch(n) and not n.startswith("vp_") for n in names)):
                raise ValueError("invalid quantifier binding")
            self.pop(";")
            free = set().union(*(b.free_names for b in self.bindings.values() if isinstance(b, _LetBinding)))
            scoped = {n: Expr(self.fresh_name(n) if n in free else n) for n in names}
            left = Expr(word, (typ, tuple(b.op for b in scoped.values()), self.body(scoped)))
        elif word in _BUILTINS | _STATE_OPS:
            self.pop("(")
            if word in _STATE_OPS:
                self.state_depth += 1
            try:
                args = [self.expression()]
            finally:
                if word in _STATE_OPS:
                    self.state_depth -= 1
            while self.next == ",":
                self.pop()
                args.append(self.label() if word == r"\at" else self.expression())
            self.pop(")")
            left = Expr(word, tuple(args))
        elif (m := _SUFFIXED_INT.fullmatch(word)):
            left = Expr(m[1])
        elif (_IDENT.fullmatch(word) and word not in _TYPE_KEYWORDS) or re.fullmatch(_NUMBER, word) or word in (
                r"\true", r"\false", r"\null", r"\result", r"\pi") or word in _ROUNDING_MODES:
            left = self.operand(word)
        else:
            raise ValueError(f"invalid operand {word!r}")
        while self.next in ("[", "."):
            if self.pop() == "[":
                left = Expr("[]", (left, self.expression()))
                self.pop("]")
            else:
                field = self.pop()
                if not _IDENT.fullmatch(field):
                    raise ValueError(f"invalid member identifier {field!r}")
                left = Expr(".", (left, Expr(field)))
        previous = None
        directions = set()
        while _PREC.get(self.next, 0) >= minimum:
            op = self.pop()
            right = self.expression(_PREC[op] + (op != "==>"))
            if op in _CMP and previous is not None:
                directions.add(op[0])
                if "!" in directions or {"<", ">"} <= directions:
                    raise ValueError("inconsistent ACSL comparison chain")
                left = Expr("&&", (left, Expr(op, (previous, right))))
            else:
                left = Expr(op, (left, right))
                directions = {op[0]}
            previous = right if op in _CMP else None
        if minimum == 1 and self.next == "?":
            self.pop("?")
            yes = self.expression()
            self.pop(":")
            left = Expr("?:", (left, yes, self.expression()))
        return left


def parse(text):
    parser = Parser(text)
    try:
        result = parser.expression()
    except RecursionError as exc:
        raise ValueError("predicate nesting exceeds the parser limit") from exc
    if parser.next:
        raise ValueError(f"unexpected token {parser.next!r} after predicate")
    if parser.has_let:
        _expanded_names(result)
    return result


def pre_expr(node, mapping):
    """Relocate original scalar entry values. Old heap states need a separate model."""
    if node.op in (r"\old", r"\at"):
        if node.op == r"\at" and (len(node.args) != 2 or node.args[1] != Expr("Pre")):
            raise Unsupported("only the original Pre label can cross a cut")
        if node.op == r"\old" and len(node.args) != 1:
            raise ValueError("invalid old expression")
        return relocate(node.args[0], mapping)
    if node.op in (r"\forall", r"\exists"):
        mapping = mapping | {name: name for name in node.args[1]}
    return map_children(node, lambda child: pre_expr(child, mapping))


def map_children(node, fn):
    if node.op in (r"\forall", r"\exists"):
        return Expr(node.op, (*node.args[:2], fn(node.args[2])))
    if node.op in (".", r"\at") and len(node.args) == 2:
        return Expr(node.op, (fn(node.args[0]), node.args[1]))
    return Expr(node.op, tuple(fn(child) for child in node.args))


def rename_free(node, names):
    occupied = set()

    def rename(part, mapping):
        if not part.args:
            return Expr(mapping.get(part.op, part.op))
        if part.op in _QUANTIFIERS:
            typ, bound, body = part.args
            inner = {k: v for k, v in mapping.items() if k not in bound}
            changed = {}
            for name in bound:
                if name in inner.values():
                    if not occupied:
                        occupied.update(re.findall(r"[A-Za-z_]\w*", node.text))
                        occupied.update(names.values())
                    fresh = name + "_acsl"
                    while fresh in occupied:
                        fresh += "_"
                    occupied.add(fresh)
                    changed[name] = fresh
            return Expr(part.op, (typ, tuple(changed.get(n, n) for n in bound), rename(body, inner | changed)))
        return map_children(part, lambda n: rename(n, mapping))

    return rename(node, names)


def relocate(node, mapping):
    if not node.args:
        if node.op in mapping:
            return Expr(mapping[node.op])
        if re.fullmatch(_NUMBER, node.op) or node.op in _ROUNDING_MODES | {r"\pi"}:
            return node
    elif node.op in (_PREC.keys() | {"!", "~", "?:", "(real)", r"\is_NaN", r"\is_nan",
                                     r"\is_infinite", r"\is_plus_infinity", r"\is_minus_infinity"}
                     | _PURE_REAL) and not (
            node.op in ("*", "&") and len(node.args) == 1):
        return map_children(node, lambda n: relocate(n, mapping))
    raise Unsupported(f"cannot relocate entry-state expression {node.text}")


def check_scope(node, names, params, bound=frozenset()):
    if node.op in (r"\forall", r"\exists"):
        check_scope(node.args[2], names, params, bound | set(node.args[1]))
    elif node.op in (r"\at", r"\old"):
        if node.op == r"\at" and (len(node.args) != 2 or node.args[1] != Expr("Pre")):
            raise ValueError("expected a Pre label")
        if node.op == r"\old" and len(node.args) != 1:
            raise ValueError("expected one old expression")
        check_scope(node.args[0], params, params, bound)
    elif node.op == ".":
        check_scope(node.args[0], names, params, bound)
    elif node.args:
        for child in node.args:
            check_scope(child, names, params, bound)
    elif (_IDENT.fullmatch(node.op) and node.op not in names | bound or node.op == r"\result"):
        raise ValueError(f"out-of-scope identifier {node.op}")
