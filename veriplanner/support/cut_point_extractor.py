"""Dataflow facts for proof obligations."""
from __future__ import annotations

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import _effects


def live_variables(cfg, exit_uses=(), logic_before=None, *, return_uses=None):
    """Live-in for each statement (and each block entry), including loop backedges."""
    effects, transfer = {}, {}
    for i, block in cfg.blocks.items():
        uses, kills = set(), set()
        for node in block.statements:
            _, read, written = _effects(node, set())
            if logic_before:
                read |= logic_before.get(id(node), set())
            uses.update(read - kills)
            kills.update(written)
            effects[id(node)] = read, written
        transfer[i] = uses, kills
    incoming = {i: set() for i in cfg.blocks}
    changed = True
    while changed:
        changed = False
        for i, block in cfg.blocks.items():
            after = set().union(*(incoming[j] for _, j in block.successors))
            if block.kind == "return" and return_uses is not None:
                after = set(return_uses)
            uses, kills = transfer[i]
            before = (set(exit_uses) if i == cfg.exit else set()) | uses | (after - kills)
            if before != incoming[i]:
                changed = True
                incoming[i] = before
    points = {}
    for block in cfg.blocks.values():
        live = set().union(*(incoming[j] for _, j in block.successors))
        if block.kind == "return" and return_uses is not None:
            live = set(return_uses)
        for node in reversed(block.statements):
            uses, kills = effects[id(node)]
            live = uses | (live - kills)
            points[id(node)] = live
    return incoming, points


def _local_decls(node):
    # A member declaration is not a binding in the enclosing function.
    if isinstance(node, C.Decl):
        yield node
    else:
        for _, child in node.children():
            yield from _local_decls(child)
