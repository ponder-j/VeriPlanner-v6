"""Intraprocedural statement CFG, maximal straight-line blocks and natural loops."""
from dataclasses import dataclass, field

from pycparser import c_ast as C


def memory_ops(node):
    if node is None:
        return 0
    if isinstance(node, C.UnaryOp):
        if node.op in ("sizeof", "_Alignof"):
            return 0
        if node.op == "&":
            return max(0, memory_ops(node.expr) - 1)
    direct = (isinstance(node, C.ArrayRef) or isinstance(node, C.UnaryOp) and node.op == "*"
              or isinstance(node, C.StructRef) and node.type == "->")
    extra = 0
    if isinstance(node, C.Assignment) and node.op != "=":
        extra = int(memory_ops(node.lvalue) > 0)
    if isinstance(node, C.UnaryOp) and node.op in ("++", "--", "p++", "p--"):
        extra = int(memory_ops(node.expr) > 0)
    return int(direct) + extra + sum(memory_ops(c) for _, c in node.children())


@dataclass
class Block:
    id: int
    kind: str
    statements: list
    # True/False for binary branches, case expression/default for dispatch.
    successors: list = field(default_factory=list)
    predecessors: set = field(default_factory=set)
    loop_depth: int = 0

    @property
    def mem_ops(self):
        return sum(map(memory_ops, self.statements))

    @property
    def weight(self):
        return (1 + 4 * self.loop_depth) * (1 + self.mem_ops)


def dominators(entry, incoming):
    all_nodes = set(incoming)
    dom = {i: ({i} if i == entry else all_nodes.copy()) for i in incoming}
    changed = True
    while changed:
        changed = False
        for i, preds in incoming.items():
            if i == entry or not preds:
                continue
            value = {i} | set.intersection(*(dom[p] for p in preds))
            if value != dom[i]:
                dom[i] = value
                changed = True
    return dom


class CFG:
    def __init__(self, function, *, external_labels=()):
        self.function = function
        self.blocks = {}
        self.loop_ast = {}
        self.test_exits = {}
        self.labels = {}
        self.gotos = []
        # Hold original block entries through straight-line compaction. The first
        # AST node of a merged-away block still identifies its exact program point.
        self.statement_entries = {}
        self.exit = self._new("exit")
        first = self._build(function.ast.body, self.exit)
        self.entry = self._new("entry", edges=[(None, first)])
        for origin, name in self.gotos:
            target = self.exit if name in external_labels else self.labels[name]
            self.blocks[origin].successors = [(None, target)]
        self._compact()
        self.dom = dominators(self.entry, {i: b.predecessors for i, b in self.blocks.items()})
        self.idom = {i: max(ds - {i}, key=lambda d: len(self.dom[d]), default=None)
                     for i, ds in self.dom.items()}
        self.loops = {}
        for tail, block in self.blocks.items():
            for _, head in block.successors:
                if head not in self.dom[tail]:
                    continue
                loop = self.loops.setdefault(head, {head})
                todo = [tail]
                while todo:
                    i = todo.pop()
                    if i not in loop:
                        loop.add(i)
                        todo.extend(self.blocks[i].predecessors)
        for loop in self.loops.values():
            for i in loop:
                self.blocks[i].loop_depth += 1

    @property
    def weight(self):
        return sum(b.weight for b in self.blocks.values())

    @property
    def pivots(self):
        targets = set(self.loops) | {i for i, b in self.blocks.items() if b.kind == "switch"}
        return {i for i, b in self.blocks.items() if b.kind in ("branch", "switch") and
                any(i != t and i in self.dom[t] for t in targets)}

    def _new(self, kind, stmt=None, edges=()):
        i = len(self.blocks)
        self.blocks[i] = Block(i, kind, [] if stmt is None else [stmt], list(edges))
        return i

    def _condition(self, expr, yes, no, *, first=None):
        """Lower C's sequence points before the right operand of && and ||."""
        i = first if first is not None else self._new("branch")
        if isinstance(expr, C.BinaryOp) and expr.op in ("&&", "||"):
            right = self._condition(expr.right, yes, no)
            return self._condition(expr.left, right if expr.op == "&&" else yes,
                                   no if expr.op == "&&" else right, first=i)
        if isinstance(expr, C.TernaryOp):
            left = self._condition(expr.iftrue, yes, no)
            right = self._condition(expr.iffalse, yes, no)
            return self._condition(expr.cond, left, right, first=i)
        self.blocks[i].statements = [expr] if expr is not None else []
        self.blocks[i].successors = [(True, yes)] + ([(False, no)] if expr is not None else [])
        return i

    def _build(self, stmt, after, brk=None, cont=None, cases=None):
        def body(node, target):
            return self._build(node, target, brk, cont, cases)
        if stmt is None or isinstance(stmt, C.EmptyStatement):
            return after
        if isinstance(stmt, C.Compound):
            first = after
            for child in reversed(stmt.block_items or []):
                first = body(child, first)
                if stmt is self.function.ast.body:
                    self.statement_entries[id(child)] = self.blocks[first]
            return first
        if isinstance(stmt, C.If):
            return self._condition(stmt.cond, body(stmt.iftrue, after), body(stmt.iffalse, after))
        if isinstance(stmt, (C.While, C.DoWhile, C.For)):
            header = self._new("branch", stmt.cond)
            self.loop_ast[header] = stmt
            latch = body(stmt.next, header) if isinstance(stmt, C.For) else header
            first = self._build(stmt.stmt, latch, after, latch, cases)
            prior = set(self.blocks) - {header}
            self._condition(stmt.cond, first, after, first=header)
            for i in self.blocks.keys() - prior:
                for label, target in self.blocks[i].successors:
                    if target == after:
                        self.test_exits[i, label] = header
            if isinstance(stmt, C.DoWhile):
                return first
            return body(stmt.init, header) if isinstance(stmt, C.For) else header
        if isinstance(stmt, C.Switch):
            edges = []
            self._build(stmt.stmt, after, after, cont, edges)
            if not any(label is None for label, _ in edges):
                edges.append((None, after))
            return self._new("switch", stmt.cond, reversed(edges))
        if isinstance(stmt, (C.Case, C.Default)):
            first = after
            for child in reversed(stmt.stmts or []):
                first = body(child, first)
            cases.append((getattr(stmt, "expr", None), first))
            return first
        if isinstance(stmt, C.Label):
            self.labels[stmt.name] = body(stmt.stmt, after)
            return self.labels[stmt.name]
        if isinstance(stmt, C.Goto):
            i = self._new("goto")
            self.gotos.append((i, stmt.name))
            return i
        if isinstance(stmt, C.Break):
            return brk
        if isinstance(stmt, C.Continue):
            return cont
        if isinstance(stmt, C.Return):
            return self._new("return", stmt, [(None, self.exit)])
        return self._new("plain", stmt, [(None, after)])

    def _compact(self):
        reachable, todo = set(), [self.entry]
        while todo:
            i = todo.pop()
            if i not in reachable:
                reachable.add(i)
                for _, j in self.blocks[i].successors:
                    self.blocks[j].predecessors.add(i)
                    todo.append(j)
        self.blocks = {i: b for i, b in self.blocks.items() if i in reachable}
        for i in sorted(self.blocks, reverse=True):
            if i not in self.blocks:
                continue
            block = self.blocks[i]
            while block.kind == "plain":
                j = block.successors[0][1]
                other = self.blocks[j]
                if other.kind != "plain" or other.predecessors != {i} or i == j:
                    break
                block.statements.extend(other.statements)
                block.successors = other.successors
                del self.blocks[j]
                for _, k in block.successors:
                    self.blocks[k].predecessors.discard(j)
                    self.blocks[k].predecessors.add(i)
