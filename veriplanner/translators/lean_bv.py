"""Symbolic execution of the scalar LP64 fragment. All exits and C definedness
conditions are conclusions of the certificate. ACSL arithmetic widens before
each operation, independently of the wrapping conversions in C expressions.
"""
import re
from dataclasses import dataclass, replace

from pycparser import c_ast as C

from veriplanner.frontend.clang_c import ClangParseError, resolve_abi_type
from veriplanner.support._c_source import Unsupported, annotation, literal_fraction, value_type
from veriplanner.support._predicate import parse


@dataclass(frozen=True)
class Word:
    term: str
    width: int
    signed: bool = False
    floating: bool = False

    @property
    def numeral(self):
        m = re.fullmatch(r"\((\d+)#\d+\)", self.term)
        return int(m[1]) if m else None

    def resize(self, width, signed=False):
        if self.floating:
            raise Unsupported("numeric conversion of a floating bit pattern")
        if width > 256:
            raise Unsupported("ACSL integer expression exceeds the bit-blasting budget")
        if self.width == width:
            return replace(self, signed=signed)
        if (n := self.numeral) is not None:
            if self.signed and n >= 1 << (self.width-1):
                n -= 1 << self.width
            return literal(n, width, signed)
        op = "signExtend" if self.signed and width > self.width else "setWidth"
        return Word(f"({self.term}.{op} {width})", width, signed)


@dataclass(frozen=True)
class Union:
    fields: dict
    bits: Word | None = None

    def member(self, name):
        if name not in self.fields:
            raise Unsupported("unknown union member")
        return typed(self.bits.term if self.bits else "", self.fields[name])


def typed(term, typ, typedefs=None):
    try:
        info = resolve_abi_type(typ, typedefs)
    except ClangParseError as exc:
        raise Unsupported(f"unsupported Lean bit-vector type {typ}") from exc
    # Narrow integer promotions and non-IEEE formats are outside this proof rule.
    if (info.kind not in ("int", "float") or info.bits not in (32, 64)
            or info.qualifiers - {"const"} or info.canonical_spelling.startswith("enum ")):
        raise Unsupported(f"unsupported Lean bit-vector type {typ}")
    return Word(term, info.bits, info.signed, info.floating)


def literal(n, width, signed=False):
    return Word(f"({n % (1 << width)}#{width})", width, signed)


def convert(v, target):
    if v.floating or target.floating:
        if v.floating == target.floating and v.width == target.width:
            return v
        raise Unsupported("floating arithmetic or numeric cast")
    return v.resize(target.width, target.signed)


def common(a, b, *, mathematical=False):
    if a.floating or b.floating:
        raise Unsupported("expected integer operands")
    width = max(a.width, b.width)
    if mathematical:
        signed = a.signed or b.signed
        width = max(v.width + int(signed and not v.signed) for v in (a, b))
    else:
        signed = all(v.signed for v in (a, b) if v.width == width)
    return a.resize(width, signed), b.resize(width, signed)


def relation(op, a, b):
    if op in ("==", "!="):
        return f"({a.term} {'=' if op == '==' else '≠'} {b.term})"
    if op in (">", ">="):
        return relation("<" if op == ">" else "<=", b, a)
    if a.signed:
        return f"({a.term}.{'slt' if op == '<' else 'sle'} {b.term} = true)"
    return f"({a.term} {'<' if op == '<' else '≤'} {b.term})"


_CMP = {"==", "!=", "<", "<=", ">", ">="}
_BITS = {"&": "&&&", "|": "|||", "^": "^^^"}


@dataclass(frozen=True)
class BVStatement:
    declaration: str
    locals: tuple[str, ...]
    fields: tuple[str, ...]
    inputs: tuple[Word, ...]
    operations: tuple[tuple[str, Word, Word, Word], ...]
    divisions: tuple[tuple[str, Word, Word, Word], ...]


class Compiler:
    def __init__(self, goal):
        self.goal = goal
        self.binders = []
        self.lets = []
        self.claims = []
        self.operations = []
        self.divisions = []
        self.fields = []
        self.inputs = []
        self.types = goal._unit.function.typedefs

    def let(self, v):
        name = f"t{len(self.lets)}"
        self.lets.append(f"let {name} : BitVec {v.width} := {v.term}")
        return replace(v, term=name)

    def claim(self, guards, prop):
        if len(self.claims) >= 512:
            raise Unsupported("too many paths in Lean bit-vector fragment")
        self.claims.append("(" + " → ".join([*guards, prop]) + ")")

    @staticmethod
    def lookup(env, name):
        if not isinstance(v := env.get(name), Word) or not v.term:
            raise Unsupported(f"uninitialized or unsupported bit-vector input {name}")
        return v

    def c_value(self, node, env, guards):
        if isinstance(node, C.ID):
            return self.lookup(env, node.name)
        if isinstance(node, C.Constant):
            m = re.fullmatch(r"(0[xX][a-fA-F0-9]+|0[0-7]*|[1-9][0-9]*)([uUlL]*)", node.value)
            if not m:
                raise Unsupported("expected C integer constant")
            s, suffix = m[1], m[2].lower()
            decimal = not s.startswith("0") or s == "0"
            n = int(s, 8 if s.startswith("0") and not s.lower().startswith("0x") else 0)
            for width in ((64,) if "l" in suffix else (32, 64)):
                for signed in ((False,) if "u" in suffix else (True,) if decimal else (True, False)):
                    if n < 1 << (width - signed):
                        return literal(n, width, signed)
            raise Unsupported("integer literal exceeds LP64")
        if isinstance(node, C.Cast):
            return convert(self.c_value(node.expr, env, guards), typed("", value_type(node.to_type.type, self.types)))
        if isinstance(node, C.StructRef):
            if node.type == "." and isinstance(node.name, C.ID):
                obj = env.get(node.name.name)
                if isinstance(obj, Union) and obj.bits is not None:
                    return obj.member(node.field.name)
            raise Unsupported("expected a scalar union bit reinterpretation")
        if isinstance(node, C.UnaryOp) and node.op in ("+", "-", "~", "!"):
            a = self.c_value(node.expr, env, guards)
            if a.floating:
                raise Unsupported("floating unary operation")
            if node.op == "+":
                return a
            if node.op == "!":
                return Word(f"(if {a.term} = 0 then 1#32 else 0#32)", 32, True)
            if node.op == "-" and a.signed:
                self.claim(guards, f"({a.term} ≠ {1 << (a.width-1)}#{a.width})")
            return self.let(replace(a, term=f"({'-' if node.op == '-' else '~~~'}{a.term})"))
        if not isinstance(node, C.BinaryOp):
            raise Unsupported(f"unsupported bit-vector operation {type(node).__name__}")
        a = self.c_value(node.left, env, guards)
        b = self.c_value(node.right, env, guards)
        return self.c_binary(node.op, a, b, guards)

    def c_binary(self, op, a, b, guards):
        if a.floating or b.floating:
            raise Unsupported("floating arithmetic in bit-vector fragment")
        if op in ("<<", ">>"):
            self.claim(guards, f"({b.term} < {a.width}#{b.width})")
            if op == "<<" and a.signed:
                self.claim(guards, f"({a.term}.msb = false)")
                wide = a.resize(2*a.width)
                self.claim(guards, f"(({wide.term} <<< {b.term}) < {1 << (a.width-1)}#{wide.width})")
            term = (f"({a.term}.sshiftRight' {b.resize(a.width).term})" if a.signed and op == ">>"
                    else f"({a.term} {'<<<' if op == '<<' else '>>>'} {b.term})")
            result = self.let(replace(a, term=term))
            self.operations.append((op, a, b, result))
            return result
        a, b = common(a, b)
        if op in _CMP:
            return self.let(Word(f"(if {relation(op, a, b)} then 1#32 else 0#32)", 32, True))
        if op not in (*_BITS, "+", "-", "*", "/", "%"):
            raise Unsupported(f"unsupported C binary operator {op}")
        if op in ("/", "%"):
            self.claim(guards, f"({b.term} ≠ 0)")
            if a.signed:
                self.claim(guards, f"(¬ ({a.term} = {1 << (a.width-1)}#{a.width} ∧ {b.term} = -1))")
                return self.let(replace(a, term=f"({a.term}.{'sdiv' if op == '/' else 'srem'} {b.term})"))
        result = self.let(replace(a, term=f"({a.term} {_BITS.get(op, op)} {b.term})"))
        self.operations.append((op, a, b, result))
        if a.signed and op in ("+", "-", "*"):
            width = 2*a.width if op == "*" else a.width+1
            self.claim(guards, f"({result.resize(width).term} = "
                       f"{a.resize(width).term} {op} {b.resize(width).term})")
        return result

    def math_value(self, e, env):
        op, args = e.op, e.args
        if not args:
            if op in env:
                return self.lookup(env, op)
            if re.fullmatch(r"0[xX][a-fA-F0-9]+|0[0-7]*|[1-9][0-9]*", op):
                n = int(literal_fraction(op))
                if n.bit_length() <= 128:
                    return literal(n, max(1, n.bit_length()))
            raise Unsupported(f"unsupported integer predicate atom {op}")
        if len(args) == 1 and op in ("+", "-", "~"):
            a = self.math_value(args[0], env)
            if op == "+":
                return a
            a = a.resize(a.width + 1, True)
            return replace(a, term=f"({'-' if op == '-' else '~~~'}{a.term})")
        if len(args) != 2 or op not in (*_BITS, "+", "-", "*", "/", "%", "<<", ">>"):
            raise Unsupported(f"unsupported integer predicate {e.text}")
        a, b = (self.math_value(arg, env) for arg in args)
        if op in ("<<", ">>"):
            if args[1].args or not args[1].op.isdecimal() or (k := b.numeral) is None or k > 128:
                raise Unsupported("logical shifts require a constant count")
            a = a.resize(a.width + (k if op == "<<" else 0), a.signed)
            term = (f"({a.term}.sshiftRight {k})" if op == ">>" and a.signed else
                    f"({a.term} {'<<<' if op == '<<' else '>>>'} {k})")
            return replace(a, term=term)
        a, b = common(a, b, mathematical=True)
        if op in ("+", "-", "*"):
            width = a.width * 2 if op == "*" else a.width + 1
            signed = a.signed or op == "-"
            a, b = a.resize(width, signed), b.resize(width, signed)
        if op in ("/", "%"):
            if (args[1].args or not re.fullmatch(r"0[xX][a-fA-F0-9]+|[0-9]+", args[1].op)
                    or not literal_fraction(args[1].op)):
                raise Unsupported("logic division requires a positive integer literal divisor")
            if a.signed:
                return replace(a, term=f"({a.term}.{'sdiv' if op == '/' else 'srem'} {b.term})")
        return replace(a, term=f"({a.term} {_BITS.get(op, op)} {b.term})")

    def prop(self, e, env):
        op, args = e.op, e.args
        if op in (r"\true", r"\false") or not args and op in ("1", "0"):
            return "True" if op in (r"\true", "1") else "False"
        if op in _CMP and len(args) == 2:
            lhs, rhs = common(*(self.math_value(a, env) for a in args), mathematical=True)
            prop = relation(op, lhs, rhs)
            if op == "==" and args[1].op == "/":
                num, den = (self.math_value(a, env) for a in args[1].args)
                self.divisions.append((prop, lhs, num, den))
            return prop
        logical = {"&&": "∧", "||": "∨", "==>": "→", "<==>": "↔"}
        if op in logical and len(args) == 2:
            return f"({self.prop(args[0], env)} {logical[op]} {self.prop(args[1], env)})"
        if op == "!" and len(args) == 1:
            return f"(¬ {self.prop(args[0], env)})"
        if len(args) == 1 and op in (r"\is_finite", r"\is_NaN", r"\is_nan", r"\is_infinite",
                                     r"\is_plus_infinity", r"\is_minus_infinity"):
            a = self.math_value(args[0], env)
            if not a.floating:
                raise Unsupported("expected an IEEE floating input")
            w = a.width
            fraction_bits = 52 if w == 64 else 23
            exponent_mask = ((1 << (w-1))-1) ^ ((1 << fraction_bits)-1)
            if op in (r"\is_plus_infinity", r"\is_minus_infinity"):
                val = exponent_mask if op == r"\is_plus_infinity" else exponent_mask | (1 << (w-1))
                return f"({a.term} = {val}#{w})"
            high = f"(({a.term} >>> 32#32).setWidth 32)" if w == 64 else a.term
            mask = exponent_mask >> (w-32)
            exceptional = f"(({high} &&& {mask}#32) = {mask}#32)"
            zero_fraction = f"(({a.term} &&& {(1 << fraction_bits)-1}#{w}) = 0)"
            self.fields.extend((exceptional, zero_fraction))
            if op == r"\is_finite":
                return f"(¬ {exceptional})"
            if op == r"\is_infinite":
                return f"({exceptional} ∧ {zero_fraction})"
            return f"({exceptional} ∧ ¬ {zero_fraction})"
        raise Unsupported(f"unsupported bit-vector proposition {e.text}")

    def statements(self, nodes, env, guards):
        while nodes:
            n, *nodes = nodes
            if isinstance(n, C.EmptyStatement):
                continue
            if isinstance(n, frozenset):
                env = {key: env[key] for key in n}
                continue
            if isinstance(n, C.Compound):
                nodes = [*(n.block_items or []), frozenset(env), *nodes]
            elif isinstance(n, C.If):
                v = self.c_value(n.cond, env, guards)
                if v.floating:
                    raise Unsupported("floating guard")
                self.statements([n.iftrue, *nodes], env.copy(), [*guards, f"({v.term} ≠ 0)"])
                nodes = ([n.iffalse] if n.iffalse else []) + nodes
                guards = [*guards, f"({v.term} = 0)"]
            elif isinstance(n, C.Decl):
                if n.name in env or n.quals and set(n.quals) - {"const"}:
                    raise Unsupported("shadowed or qualified C binding")
                if isinstance(n.type, C.TypeDecl) and isinstance(n.type.type, C.Union):
                    members = n.type.type.decls or []
                    if len(members) != 2 or any(m.bitsize or m.quals for m in members):
                        raise Unsupported("expected a two-field bit-cast union")
                    fields = {m.name: value_type(m.type, self.types) for m in members}
                    types = [typed("", t) for t in fields.values()]
                    if len({v.width for v in types}) != 1 or {v.floating for v in types} != {True, False}:
                        raise Unsupported("incompatible bit-cast union members")
                    obj = Union(fields)
                    if n.init is not None:
                        if not isinstance(n.init, C.InitList) or len(n.init.exprs) != 1:
                            raise Unsupported("expected a single union initializer")
                        initializer = n.init.exprs[0]
                        target = types[0]
                        if isinstance(initializer, C.NamedInitializer):
                            if len(initializer.name) != 1 or not isinstance(initializer.name[0], C.ID):
                                raise Unsupported("unsupported union designator")
                            target = obj.member(initializer.name[0].name)
                            initializer = initializer.expr
                        obj = replace(obj, bits=convert(self.c_value(initializer, env, guards), target))
                    env[n.name] = obj
                else:
                    v = typed("", value_type(n.type, self.types))
                    env[n.name] = (convert(self.c_value(n.init, env, guards), v) if n.init else
                                   replace(v, term=""))
            elif isinstance(n, C.Assignment):
                lhs = n.lvalue
                if isinstance(lhs, C.ID) and isinstance(env.get(lhs.name), Word):
                    key = lhs.name
                    target = env[key]
                elif (isinstance(lhs, C.StructRef) and lhs.type == "." and isinstance(lhs.name, C.ID)
                      and isinstance(env.get(lhs.name.name), Union)):
                    key = lhs.name.name
                    target = env[key].member(lhs.field.name)
                else:
                    raise Unsupported("unsupported bit-vector assignment")
                v = self.c_value(n.rvalue, env, guards)
                if n.op != "=":
                    v = self.c_binary(n.op[:-1], self.c_value(lhs, env, guards), v, guards)
                value = convert(v, target)
                env[key] = replace(env[key], bits=value) if isinstance(env[key], Union) else value
            elif isinstance(n, C.Return):
                if n.expr:
                    env[r"\result"] = convert(self.c_value(n.expr, env, guards), typed("", self.goal.return_type))
                self.claim(guards, self.prop(parse(self.goal.return_post), env))
                return
            else:
                raise Unsupported(f"unsupported bit-vector statement {type(n).__name__}")
        self.claim(guards, self.prop(parse(self.goal.normal_post), env))

    def compile(self):
        env = {}
        def bind(name, typ):
            v = typed(f"v{len(self.binders)}", typ)
            self.binders.append(f"({v.term} : BitVec {v.width})")
            self.inputs.append(v)
            env[name] = v
        for n, t in self.goal.parameters:
            bind(n, t)
        for n, t in self.goal.formals:
            snap = self.goal.entry_snapshots[n]
            if self.goal.at_entry:
                env[snap] = env[n]
            else:
                bind(snap, t)
        pre = self.prop(parse(self.goal.pre), env)
        self.statements(self.goal._unit.function.ast.body.block_items or [], env, [])
        claim = pre + " → " + " ∧ ".join(self.claims)
        declaration = ("theorem certificate " + " ".join(self.binders) + " :\n  " +
                       "\n  ".join([*self.lets, claim]))
        return BVStatement(declaration, tuple(f"t{i}" for i in range(len(self.lets))),
                           tuple(self.fields), tuple(self.inputs), tuple(self.operations),
                           tuple(self.divisions))


def translate_bv(goal):
    if any(annotation(m) and m.start() > goal._unit.opening for m in goal._unit.comments):
        raise Unsupported("annotated statements require their own proof obligations")
    return Compiler(goal).compile()
