"""Admit only the shared, finite WP model and emit C with ACSL obligations."""

from __future__ import annotations

from dataclasses import replace
from functools import lru_cache

from veriplanner.decomp._cfg import CFG
from veriplanner.kernel.goals import (
    _has_loop_annotations,
    _jump_posts,
    _names,
    _top_decls,
)
from veriplanner.support._c_source import (
    Unsupported,
    annotation,
    readonly_formals_before,
)
from veriplanner.support._predicate import Expr, parse
from veriplanner.support.finite import _bounded_floats, _floating_types

from .c import _lower_c


@lru_cache(maxsize=256)
def lower_wp(goal):
    # This WP binding does not implement IEEE equality on exceptional
    # operands. Restrict the shared fragment to proven finite operands.
    fp = _floating_types(goal) | _top_decls(goal._unit) | {r"\result": goal.return_type}
    floats = {n for n, t in fp.items() if t in ("float", "double")}
    if floats:
        pre = parse(goal.pre)
        known = _bounded_floats([pre], types=fp)
        if goal.at_entry:
            known.update(s for n, s in goal.entry_snapshots.items() if n in known)
        # Never send a C comparison over unconstrained IEEE inputs to a
        # real-valued WP model. Ordering, boolean casts and NaN-class
        # predicates all count, not only equality in a contract.
        # A cut may lift uninitialized temporaries that are overwritten
        # before their first read. Only live inputs constrain the WP model.
        from veriplanner.support.cut_point_extractor import live_variables

        cfg = CFG(goal._unit.function, external_labels=dict(goal.label_posts))
        exits = _names(" ".join((goal.normal_post, *_jump_posts(goal).values())))
        referenced = (
            _names(goal.pre)
            | live_variables(cfg, exits, return_uses=_names(goal.return_post))[0][cfg.entry]
        )
        for comment in goal._unit.comments:
            if annotation(comment) and comment.start() > goal._unit.opening:
                referenced.update(_names(comment[0]))
        inputs = set(_floating_types(goal))
        if (floats & inputs & referenced) - known:
            raise Unsupported("WP requires finite floating inputs for this fragment")
        post_known = known & (
            set(goal.entry_snapshots.values())
            | set(readonly_formals_before(goal._unit, goal._unit.closing))
        )
        for i, clause in enumerate(
            (goal.pre, goal.return_post, goal.normal_post, *_jump_posts(goal).values())
        ):
            remaining = floats - (known if i == 0 else post_known)
            pending = [parse(clause)]
            while pending:
                expr = pending.pop()
                if expr.op in ("==", "!=") and remaining & _names(expr.text):
                    raise Unsupported("WP comparison requires known finite floating operands")
                pending.extend(a for a in expr.args if isinstance(a, Expr))

    task = _lower_c(goal)
    # Frama-C's annotation lexer counts CR and LF separately in multiline
    # contracts. Normalize the generated WP input, never the bound source.
    if "\r\n" in task.code and _has_loop_annotations(goal):
        return replace(task, code=task.code.replace("\r\n", "\n"))
    return task
