"""Propose scalar input regions and verify that they cover the original contract."""
from __future__ import annotations

import re
import struct
from concurrent.futures import ThreadPoolExecutor
from contextvars import copy_context
from dataclasses import dataclass, field
from fractions import Fraction
from math import inf, isfinite, nextafter
from time import perf_counter

from pycparser import c_ast as C

from veriplanner.backends.dispatch import verify_goal
from veriplanner.decomp.musl_prep import walk
from veriplanner.kernel.audit import audit_proof_tree
from veriplanner.kernel.goals import DualExitGoal, _conjunction, _conjuncts
from veriplanner.kernel.proof import ProofNode, ProofTree
from veriplanner.kernel.rules import tactic_cases_pre, tactic_consequence
from veriplanner.support._c_source import Unsupported, resolve_type, source_int_constant
from veriplanner.support._predicate import Expr, parse
from veriplanner.translators.literals import _number

from .coq_error_compose import _c_constant, _literal


@dataclass(frozen=True)
class DomainBoundary:
    parameter: str
    value: Fraction
    source: str


def scalar_samples(lo, hi, *, left_open=False, right_open=False):
    """Probe representable endpoints and interior values of a binary64 box."""
    try:
        left, right = float(lo), float(hi)
    except OverflowError:
        return ()
    if not isfinite(left) or not isfinite(right):
        return ()
    if left < lo or left_open and left == lo:
        left = nextafter(left, inf)
    if right > hi or right_open and right == hi:
        right = nextafter(right, -inf)
    if left > right:
        return ()
    a, b = Fraction(left), Fraction(right)
    interior = (float(a + (b - a) * Fraction(i, 16)) for i in range(1, 16))
    return tuple(dict.fromkeys((left, nextafter(left, right), *interior,
                                nextafter(right, left), right)))


def _uncast(node):
    while isinstance(node,C.Cast):
        node=node.expr
    return node


def _word(node):
    node=_uncast(node)
    if isinstance(node,C.Constant) and "int" in node.type:
        text=node.value.rstrip("uUlL")
        if re.fullmatch(r"0|[1-9]\d{0,9}|0[xX][\da-fA-F]{1,8}",text):
            return int(text,0)
    return source_int_constant(node)


def _direct_literal(n):
    if isinstance(n,C.UnaryOp) and n.op in ("-","+"):
        number=_direct_literal(n.expr)
        return -number if n.op=="-" else number
    if isinstance(n,C.Constant):
        return _c_constant(n)
    raise Unsupported("comparison has no literal threshold")


def _within_box(goal, name, value):
    for atom in _conjuncts(parse(goal.pre)):
        if atom.op not in ("<","<=",">",">="):
            continue
        a,b=atom.args
        try:
            if a==Expr(name):
                limit=_number(b)
                if (atom.op=="<=" and value>limit or atom.op=="<" and value>=limit
                        or atom.op in (">",">=") and value<=limit):
                    return False
            if b==Expr(name):
                limit=_number(a)
                if (atom.op==">=" and value>limit or atom.op==">" and value>=limit
                        or atom.op in ("<","<=") and value<=limit):
                    return False
        except Unsupported:
            continue
    return True


def _successor(value, width):
    """Smallest representable value strictly greater than a representable cut."""
    v = float(value)
    if width == 64:
        v = nextafter(v, inf)
    else:
        bits, = struct.unpack(">I", struct.pack(">f", v))
        bits = 1 if not v else bits + (1 if v > 0 else -1)
        v, = struct.unpack(">f", struct.pack(">I", bits))
    return Fraction(v) if isfinite(v) else None


def suggest_domain_boundaries(goal, parameter, *, ieee_endpoints=False):
    """Find direct tests and IEEE union-word thresholds in C control guards."""
    typ=dict(goal.parameters).get(parameter)
    if typ not in {"float","double"} or not goal.at_entry:
        raise Unsupported("domain discovery requires a floating entry parameter")
    unit=goal._unit
    typedefs=unit.function.typedefs
    nodes=tuple(walk(unit.function.ast.body))
    width=64 if typ=="double" else 32
    exponent_shift={32:23,64:52}[width]
    exponent_mask={32:0xff,64:0x7ff}[width]
    unions={}
    aliases={}
    inputs={parameter}
    literals={}
    fixed_unions={}
    fixed_words={}
    guard_ids={n.name for stmt in nodes if isinstance(stmt,C.If)
               for n in walk(stmt.cond) if isinstance(n,C.ID)}

    def read_bit_word(node):
        node=_uncast(node)
        if isinstance(node,C.BinaryOp) and node.op=="&":
            value=read_bit_word(node.left)
            if value and _word(node.right) in {(1<<(width-value[0]-1))-1,exponent_mask}:
                if _word(node.right)==exponent_mask and value[0]!=exponent_shift:
                    return None
                return value[0],True
        shift=0
        if isinstance(node,C.BinaryOp) and node.op==">>":
            shift=source_int_constant(node.right)
            node=_uncast(node.left)
        if isinstance(node,C.StructRef) and node.type=="." and isinstance(node.name,C.ID):
            if (node.name.name in unions and node.field.name!=unions[node.name.name]
                    and shift in (0,32,exponent_shift) and shift<width):
                return shift,False
        if isinstance(node,C.ID) and shift==0:
            return aliases.get(node.name)
        return None

    def constant_word(node):
        node=_uncast(node)
        if isinstance(node,C.ID) and node.name in fixed_words:
            return fixed_words[node.name]
        if isinstance(node,C.StructRef) and node.type=="." and isinstance(node.name,C.ID):
            saved=fixed_unions.get(node.name.name)
            if saved and node.field.name!=saved[0]:
                return saved[1]
        if isinstance(node,C.BinaryOp) and node.op in (">>","-","&"):
            a,b=constant_word(node.left),constant_word(node.right)
            if node.op==">>":
                if not 0 <= b < 64:
                    raise Unsupported("invalid constant word shift")
                return a >> b
            return a-b if node.op=="-" else a&b
        return _word(node)

    suggestions={}

    def add(value, source):
        if _within_box(goal,parameter,value):
            suggestions.setdefault(value,DomainBoundary(parameter,value,source))

    comparisons = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}

    def add_comparisons(expr):
        for test in walk(expr):
            if not isinstance(test,C.BinaryOp) or test.op not in comparisons:
                continue
            for candidate,literal,op in ((test.left,test.right,test.op),
                                         (test.right,test.left,comparisons[test.op])):
                try:
                    if isinstance(candidate,C.ID) and candidate.name==parameter:
                        boundary = _direct_literal(literal)
                        if ieee_endpoints and op in ("<=", ">", "==", "!="):
                            # C promotes a float to double for a double guard.
                            # Shift only when the threshold belongs to the input format.
                            v = float(boundary)
                            if width == 32 and abs(v) <= float.fromhex("0x1.fffffep127"):
                                v, = struct.unpack(">f", struct.pack(">f", v))
                            if (width == 64 or abs(v) <= float.fromhex("0x1.fffffep127")) and v == boundary:
                                if op in ("==", "!="):
                                    add(boundary, "scalar comparison")
                                boundary = _successor(boundary, width)
                        if boundary is not None:
                            add(boundary,"scalar comparison")
                        continue
                    mask=False
                    value=read_bit_word(candidate)
                    offset=0
                    if value is None and isinstance(candidate,C.BinaryOp) and candidate.op=="<<":
                        mask=source_int_constant(candidate.right)==1
                        value=read_bit_word(candidate.left) if mask else None
                    if value is None and isinstance(candidate,C.BinaryOp) and candidate.op=="-":
                        value=read_bit_word(candidate.left)
                        if value is not None:
                            offset=constant_word(candidate.right)
                    if value is None:
                        continue
                    shift,absolute=value
                    threshold=(constant_word(literal) >> int(mask))+offset
                    # The word is constant over its full low-bit bucket.
                    # Inclusive upper comparisons change truth at the next word.
                    if op in ("==","!="):
                        words = [threshold, threshold + 1]
                    else:
                        words = [threshold + int(op in ("<=",">"))]
                    if offset:
                        words.append(offset)
                    for word in words:
                        bits=word << shift
                        if not 0 <= bits < 1 << width:
                            continue
                        decoded=struct.unpack(">d" if width==64 else ">f",bits.to_bytes(width//8,"big"))[0]
                        if isfinite(decoded):
                            add(Fraction.from_float(decoded),"IEEE word comparison")
                            if mask or absolute:
                                negative = -Fraction.from_float(decoded)
                                if ieee_endpoints:
                                    negative = _successor(negative, width)
                                if negative is not None:
                                    add(negative,"IEEE magnitude comparison")
                except Unsupported:
                    continue

    for node in nodes:
        if isinstance(node,C.Decl) and node.init is not None:
            if node.name in guard_ids and isinstance(node.init,C.BinaryOp) and node.init.op in comparisons:
                add_comparisons(node.init)
            base,_=resolve_type(node.type,typedefs)
            if (isinstance(base,C.TypeDecl) and isinstance(base.type,C.Union)
                    and isinstance(node.init,C.InitList) and len(node.init.exprs)==1):
                init=node.init.exprs[0]
                if isinstance(init,C.NamedInitializer) and len(init.name)==1 and isinstance(init.name[0],C.ID):
                    if isinstance(init.expr,C.ID) and init.expr.name in inputs:
                        unions[node.name]=init.name[0].name
                    try:
                        value=literals[init.expr.name] if isinstance(init.expr,C.ID) else _direct_literal(init.expr)
                        packed=struct.pack(">d" if width==64 else ">f",float(value))
                        fixed_unions[node.name]=(init.name[0].name,int.from_bytes(packed,"big"))
                    except (Unsupported,KeyError,OverflowError):
                        pass
            if isinstance(node.init,C.ID) and node.init.name in inputs:
                inputs.add(node.name)
            try:
                literals[node.name]=literals[node.init.name] if isinstance(node.init,C.ID) else _direct_literal(node.init)
            except (Unsupported,KeyError):
                pass
            try:
                shift=read_bit_word(node.init)
                if shift is not None:
                    aliases[node.name]=shift
            except Unsupported:
                pass
            try:
                fixed_words[node.name]=constant_word(node.init)
            except Unsupported:
                pass
        elif isinstance(node,C.Assignment) and isinstance(node.lvalue,C.ID):
            name=node.lvalue.name
            if (node.op=="=" and name in guard_ids and isinstance(node.rvalue,C.BinaryOp)
                    and node.rvalue.op in comparisons):
                add_comparisons(node.rvalue)
            old=aliases.pop(name,None)
            fixed_words.pop(name,None)
            inputs.discard(name)
            literals.pop(name,None)
            try:
                if node.op=="=":
                    word=read_bit_word(node.rvalue)
                    if word is not None:
                        aliases[name]=word
                if node.op=="&=" and old and _word(node.rvalue)==(1<<(width-old[0]-1))-1:
                    aliases[name]=old[0],True
            except Unsupported:
                pass
            if node.op=="=":
                try:
                    fixed_words[name]=constant_word(node.rvalue)
                except Unsupported:
                    pass
        elif isinstance(node,C.If):
            add_comparisons(node.cond)
    return tuple(suggestions[v] for v in sorted(suggestions))


def _finite_box(goal, parameter):
    """A finite classification alone gives neither a lower nor an upper cut."""
    names = {Expr(parameter)}
    if goal.at_entry and parameter in goal.entry_snapshots:
        names.add(Expr(goal.entry_snapshots[parameter]))

    def bounds(atom):
        if atom.op in ("&&", "||"):
            left, right = map(bounds, atom.args)
            return left | right if atom.op == "&&" else left & right
        if atom.op not in ("<", "<=", ">", ">=", "=="):
            return set()
        a, b = atom.args
        if atom.op in (">", ">="):
            a, b = b, a
        for term, endpoint, direction in ((a, b, "upper"), (b, a, "lower")):
            if term not in names:
                continue
            try:
                _number(endpoint)
            except Unsupported:
                continue
            return {"lower", "upper"} if atom.op == "==" else {direction}
        return set()

    return len(bounds(parse(goal.pre))) == 2


def _check_limits(maximum, max_workers):
    if type(maximum) is not int or not 1 <= maximum <= 64:
        raise ValueError("expected between one and 64 proposed boundaries")
    if type(max_workers) is not int or max_workers < 1:
        raise ValueError("expected a positive number of workers")


def _ranges(parameter, base, edges):
    # Keep large exact dyadics in floating syntax for the native FP harness.
    def cut(value):
        if value.denominator == 1 and abs(value) >= 2**53:
            return f"{'-' if value < 0 else ''}0x{abs(value.numerator):x}p0"
        return _literal(value)
    cuts = [cut(edge.value) for edge in edges]
    for left, right in zip([None, *cuts], [*cuts, None]):
        part = list(base)
        if left is not None:
            part.append(f"{left} <= {parameter}")
        if right is not None:
            part.append(f"{parameter} < {right}")
        yield _conjunction(part)


def _ordered_proofs(leaves, prove, max_workers, costs):
    """Dispatch long cases first, retaining one result per original position."""
    if costs is not None and any(type(v) not in (int, float) or not isfinite(v) or v < 0
                                 for v in costs.values()):
        raise ValueError("invalid historical case duration")
    order = sorted(range(len(leaves)), key=lambda i: -(costs or {}).get(leaves[i].pre, 0))
    nodes = [None] * len(leaves)
    if max_workers > 1 and len(leaves) > 1:
        with ThreadPoolExecutor(max_workers=min(max_workers, len(leaves))) as workers:
            pending = {i: workers.submit(copy_context().run, prove, leaves[i]) for i in order}
            for i, future in pending.items():
                nodes[i] = future.result()
    else:
        for i in order:
            nodes[i] = prove(leaves[i])
    return nodes


@dataclass(frozen=True)
class CasePlan:
    """One proposed split. Only its ordinary proof rules survive in the proof tree."""

    goal: DualExitGoal
    sides: tuple[DualExitGoal, ...]
    cells: tuple[DualExitGoal, ...]
    union: DualExitGoal | None = None
    branches: dict = field(default_factory=dict)
    edges: tuple[DomainBoundary, ...] = ()

    @property
    def action(self):
        return "guarded_return" if self.union is None else "partition_join"

    @property
    def arguments(self):
        if self.union is None:
            return {}
        return {"logic_count": len(self.sides), "predicates": [cell.pre for cell in self.cells]}

    @property
    def premises(self):
        return (*self.sides, *self.cells)

    def assemble(self, children):
        """Bind each child by position, including repeated or overlapping guards."""
        if len(children) != len(self.premises) or any(
            not isinstance(n, ProofNode)
            or n.goal != expected
            or (n.receipt is not None and n.verdict != "PROVED")
            for n, expected in zip(children, self.premises)
        ):
            raise ValueError("partition premises are missing, changed or out of order")
        if self.union is None:
            return ProofNode(self.goal, "guarded_return", tuple(children))

        logic = children[: len(self.sides)]
        cells = iter(children[len(self.sides) :])

        def build(g):
            if g not in self.branches:
                return next(cells)
            return ProofNode(g, "cases_pre", tuple(build(child) for child in self.branches[g]))

        return ProofNode(
            self.goal, "consequence", (*logic, build(self.union)), {"pre": self.union.pre}
        )


def split_cases(goal, predicates, edges=()):
    """Compile a disjunctive precondition to checked consequence and case splits.

    The first premise is coverage. The two exit implications of consequence
    are explicit obligations even when both postconditions are unchanged.
    """
    if not predicates or not all(isinstance(p, str) and p for p in predicates):
        raise ValueError("expected a nonempty sequence of case predicates")
    sides, union = tactic_consequence(goal, pre=" || ".join(f"({p})" for p in predicates))
    leaves, branches = [], {}

    def split(g):
        if g.pre in predicates:
            leaves.append(g)
        else:
            branches[g] = tactic_cases_pre(g)
            for child in branches[g]:
                split(child)

    split(union)
    if tuple(g.pre for g in leaves) != tuple(predicates):
        raise ValueError("case predicates do not reconstruct the proposed partition")
    return CasePlan(goal, sides, tuple(leaves), union, branches, tuple(edges))


def domain_cases(goal, parameter, *, full=False, maximum=16, tail_thresholds=(), candidates=None):
    """Propose C guard boundaries and optional IEEE exceptional cells without proving them."""
    _check_limits(maximum, 1)
    if candidates is None:
        candidates = suggest_domain_boundaries(goal, parameter, ieee_endpoints=full)
    if not full:
        edges = candidates[:maximum]
        if not edges:
            return None
        return split_cases(goal, tuple(_ranges(parameter, [goal.pre], edges)), edges)
    # Reserve space for the requested tail cuts before filling in interior guards.
    selected = {}
    for threshold in tail_thresholds:
        value = _number(parse(threshold)) if isinstance(threshold, str) else Fraction(threshold)
        if _within_box(goal, parameter, value):
            selected[value] = DomainBoundary(parameter, value, "tail threshold")
    for edge in candidates:
        selected.setdefault(edge.value, edge)
    edges = tuple(sorted(list(selected.values())[:maximum], key=lambda edge: edge.value))
    base = [] if goal.pre == r"\true" else [goal.pre]
    predicates = []
    if not _finite_box(goal, parameter):
        predicates.extend(
            _conjunction([*base, rf"\{kind}({parameter})"])
            for kind in ("is_NaN", "is_plus_infinity", "is_minus_infinity")
        )
        base.append(rf"\is_finite({parameter})")
    predicates.extend(_ranges(parameter, base, edges))
    return split_cases(goal, predicates, edges)


def _verify_cases(
    plan,
    prove,
    log_dir,
    prove_cover,
    max_workers,
    costs=None,
    on_split=None,
    *,
    proof_of=lambda outcome: outcome,
):
    """Compatibility executor for callers using a synchronous case callback."""
    if prove_cover is None:

        def prove_cover(g):
            return verify_goal(g, "z3", log_dir=log_dir, timeout_s=20)

    logic = tuple(prove_cover(g) for g in plan.sides)
    outcomes, results = [], []
    tree = None
    partition_audit_s = 0.0
    if all(n is not None and n.verdict == "PROVED" for n in logic):
        if on_split:
            roots = (plan.union,) if plan.union is not None else plan.cells
            on_split(plan.goal, logic, roots, plan.branches)
        results = _ordered_proofs(plan.cells, prove, max_workers, costs)
        nodes = [proof_of(outcome) for outcome in results]
        outcomes = [n is not None and (n.receipt is None or n.verdict == "PROVED") for n in nodes]
        if all(outcomes):
            tree = ProofTree(plan.assemble((*logic, *nodes)))
            audit_start = perf_counter()
            audit_proof_tree(tree, expected_root=plan.goal)
            partition_audit_s = perf_counter() - audit_start
    return {
        "verdict": "PROVED" if tree else "UNCLOSED",
        "proof_tree": tree,
        "boundaries": plan.edges,
        "partition_audit_s": partition_audit_s,
        "cover": logic[0],
        "subdomain_outcomes": outcomes,
        "subdomains": tuple(g.pre for g in plan.cells) if results else (),
    }, results


def verify_domain_partition(
    goal,
    parameter,
    prove,
    *,
    log_dir,
    maximum=16,
    prove_cover=None,
    max_workers=1,
    costs=None,
    on_split=None,
):
    """Verify the inferred case cover and combine independently proved branches."""
    _check_limits(maximum, max_workers)
    plan = domain_cases(goal, parameter, maximum=maximum)
    if plan is None:
        return {
            "verdict": "UNCLOSED",
            "reason": "no scalar boundaries",
            "proof_tree": None,
            "boundaries": (),
            "subdomain_outcomes": [],
            "cover": None,
        }
    return _verify_cases(plan, prove, log_dir, prove_cover, max_workers, costs, on_split)[0]


def verify_full_domain_partition(
    goal,
    parameter,
    prove,
    *,
    log_dir,
    maximum=16,
    max_workers=4,
    prove_cover=None,
    tail_thresholds=(),
    costs=None,
    on_split=None,
):
    """Certify an IEEE cover before scheduling leaves with optional historical costs."""
    _check_limits(maximum, max_workers)
    plan = domain_cases(
        goal, parameter, full=True, maximum=maximum, tail_thresholds=tail_thresholds
    )
    return _verify_cases(plan, prove, log_dir, prove_cover, max_workers, costs, on_split)[0]
