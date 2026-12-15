"""Lower a source-bound Hoare goal to standalone C with ACSL exits."""

from __future__ import annotations

from dataclasses import dataclass

from pycparser import c_ast as C

from veriplanner.decomp._cfg import CFG
from veriplanner.decomp.acsl_slicer import _ids
from veriplanner.decomp.musl_prep import walk
from veriplanner.kernel.goals import (
    _check_calls,
    _fragment_refs,
    _jump_posts,
    _names,
    _pointer_names,
    _relocate_annotation,
    _signature,
    _weaken_pointer_pre,
)
from veriplanner.support._c_source import (
    OPAQUE_POINTERS,
    Unsupported,
    annotation,
    annotation_body,
    contracted_helpers,
    declare,
    fp_contract_pragmas,
    immutable_type,
    lex,
    parse_units,
    readonly_formals_before,
    readonly_objects,
    uncontracted_externs,
)
from veriplanner.support._predicate import parse, rename_free
from veriplanner.support.cut_point_extractor import live_variables


@dataclass(frozen=True)
class Task:
    code: str
    name: str
    target: str
    fp_contract: bool = True

    def __post_init__(self):
        if not self.fp_contract or "FP_CONTRACT" not in self.code:
            return
        if pragmas := fp_contract_pragmas(self.code):
            units = parse_units(self.code)
            if any(
                m.start() < u.opening for u in units if u.function.name == self.name for m in pragmas
            ):
                object.__setattr__(self, "fp_contract", False)


def _contract(requires, ensures, *, assigns_nothing=False):
    lines = [*(f"  requires {p};" for p in requires), *(f"  ensures {q};" for q in ensures)]
    if assigns_nothing:
        lines.append(r"  assigns \nothing;")
    return "/*@\n" + "\n".join(lines) + "\n*/\n" if lines else ""


def _lower_c(goal):
    unit = goal._unit
    _check_calls(unit, contracted_helpers(unit), uncontracted_externs(unit), leaf=True)
    jumps = _jump_posts(goal)
    cfg = CFG(unit.function, external_labels=jumps)
    exits = (
        {cfg.blocks[i].kind for i in cfg.blocks[cfg.exit].predecessors}
        if cfg.exit in cfg.blocks
        else set()
    )
    only_return = not jumps and exits == {"return"}
    ret = goal.return_type
    snapshot = dict(goal.entry_snapshots)
    entry_names = {s: n for n, s in snapshot.items()} if goal.at_entry else {}
    used = _fragment_refs(goal)
    # A source annotation can acquire an entry-snapshot name during relocation.
    for n, s in snapshot.items():
        if n in used or s in used:
            used.update((s, n))
    pre = _weaken_pointer_pre(rename_free(parse(goal.pre), entry_names).text, _pointer_names(goal), used)
    q = parse(goal.return_post)
    post = rename_free(q, entry_names).text if only_return else None
    code = unit.source[unit.opening + 1 : unit.closing]
    bindings = {n: n for n in readonly_objects(unit)} | snapshot
    edits = [
        (m.start(), m.end(), _relocate_annotation(m, bindings))
        for m in unit.comments
        if annotation(m) and unit.opening < m.start() < unit.closing
    ]
    if only_return:
        modified = unit.function.parameters.keys() - readonly_formals_before(unit, unit.closing)
        if modified & _names(q.text):
            raise Unsupported("ensures cannot bind the final value of a modified formal")
    else:
        for n in walk(unit.function.ast.body):
            if isinstance(n, C.Goto) and n.name in jumps:
                i = unit.token_index(n)
                end = unit.tokens[unit.end_statement(i) - 1]
                text = f"{{\n/*@ assert vp_label_{n.name}_goal: {jumps[n.name]}; */\nreturn;\n}}"
                if any(
                    annotation(m) and unit.tokens[i].end() <= m.start() < end.start()
                    for m in unit.comments
                ):
                    raise Unsupported("cannot relocate an annotation inside a goto")
                edits.append((unit.tokens[i].start(), end.end(), text))
            elif isinstance(n, C.Return):
                i = unit.token_index(n)
                end = unit.tokens[unit.end_statement(i) - 1]
                if any(
                    annotation(m) and unit.tokens[i].end() <= m.start() < end.start()
                    for m in unit.comments
                ):
                    raise Unsupported("cannot relocate an annotation inside a return")
                value = unit.source[unit.tokens[i].end() : end.start()].strip()
                temp = f"{ret} vp_ret = ({value});\n" if n.expr is not None else ""
                check = rename_free(q, {r"\result": "vp_ret"}).text
                text = "{\n" + temp + f"/*@ assert vp_return_goal: {check}; */\nreturn;\n}}"
                edits.append((unit.tokens[i].start(), end.end(), text))
    for a, b, text in sorted(edits, reverse=True):
        code = code[: a - unit.opening - 1] + text + code[b - unit.opening - 1 :]
    if not only_return:
        code += f"\n/*@ assert vp_normal_goal: {goal.normal_post}; */\nreturn;"

    # An entry snapshot is initialized once, or received as an independent
    # immutable cut input. Never initialize it from an intermediate x.
    refs = _ids(unit.function.ast.body, unit)
    for m in lex(code):
        if annotation(m):
            refs.update(_names(annotation_body(m)))
    declarations = []
    snapshots = []
    for n, t in goal.formals:
        s = snapshot[n]
        if goal.at_entry and s in refs:
            declarations.append(f"{declare(immutable_type(t), s)} = {n};")
        if not goal.at_entry and s in _names(code + " " + pre + " " + (post or "")):
            snapshots.append((s, immutable_type(t)))
    refs.update(_names(pre + " " + (post or "") + " " + "\n".join(declarations)))
    # A variable declared before the cut but definitely assigned before its
    # next read is a local, not an unconstrained Gappa/BMC input.
    logic_refs = _names(pre + " " + (post or goal.normal_post + " " + q.text))
    logic_refs.update(_names(" ".join(jumps.values())))
    for m in unit.comments:
        if annotation(m):
            logic_refs.update(_names(m[0]))
    live = live_variables(cfg)[0][cfg.entry] | logic_refs
    parameters = []
    for n, t in goal.parameters:
        if goal.at_entry and t in OPAQUE_POINTERS:
            parameters.append((n, t))
        elif n in refs:
            if n in live or goal.at_entry and snapshot.get(n) in refs:
                parameters.append((n, t))
            else:
                declarations.insert(0, declare(t, n) + ";")
    signature = _signature(ret if only_return else "void", "vp_block", parameters + snapshots)
    contract = _contract([pre], [post] if only_return else [], assigns_nothing=goal.assigns_nothing)
    body = "\n".join([*declarations, code.strip()])
    return Task(
        goal.context + "\n" + contract + signature + " {\n" + body + "\n}\n",
        "vp_block",
        "ensures" if only_return else "assert",
        goal.fp_contract,
    )
