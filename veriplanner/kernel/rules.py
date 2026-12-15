"""Trusted Hoare rules for normal, return and jump exits."""
from __future__ import annotations

import re
from bisect import bisect_left
from collections.abc import Mapping
from copy import copy
from dataclasses import replace
from fractions import Fraction
from functools import reduce

from pycparser import c_ast as C

from veriplanner.decomp._cfg import CFG
from veriplanner.decomp.acsl_slicer import _ids
from veriplanner.decomp.musl_prep import render, walk
from veriplanner.support._c_source import (
    _ALL_BMC_TYPES,
    _TYPES,
    Unsupported,
    annotation,
    lex,
    literal_fraction,
    readonly_formals_before,
    readonly_objects,
    scalar_constants,
    statement_refs,
    value_type,
)
from veriplanner.support._predicate import Expr, check_scope, parse, rename_free
from veriplanner.support.cut_point_extractor import live_variables
from veriplanner.support.finite import _bounded_floats

from .goals import (
    _FALSE,
    _LOOPS,
    _TRUE,
    _conjunction,
    _conjuncts,
    _input_type,
    _jump_posts,
    _label_map,
    _locals_at_jumps,
    _names,
    _pointer_names,
    _preserved_memory,
    _top_decls,
)


def _extend(goal, declarations, refs):
    params = dict(goal.parameters)
    params.update({n: t for n, t in declarations.items() if n in refs})
    return tuple(params.items())


def _tag_names(nodes, *, definitions=False):
    tags = set()
    for node in nodes:
        for t in walk(node):
            if isinstance(t, (C.Struct, C.Union, C.Enum)) and t.name:
                if not definitions or getattr(t, "decls", None) is not None or getattr(t, "values", None) is not None:
                    tags.add(t.name)
    return tags


def _overwritten_union(unit, decl, cut):
    """A fresh local suffices when the first suffix access replaces every byte."""
    typ = decl.type
    if not isinstance(typ, C.TypeDecl) or not isinstance(typ.type, C.Union) or decl.quals or decl.align:
        return False
    union = typ.type
    if union.name:
        # Resolve only file-scope tags with no local definition of that name.
        if union.name in _tag_names([unit.function.ast.body], definitions=True):
            return False
        union = next((d.type for d in unit.tree.ext if isinstance(d, C.Decl)
                      and isinstance(d.type, C.Union) and d.type.name == union.name and d.type.decls), None)
    # These fields have identical, padding-free, eight-byte representations
    # on the x86_64 ABI used by both native C checkers.
    if not union or not union.decls or any(
            f.bitsize or f.align or f.quals or value_type(f.type, unit.function.typedefs)
            not in {"double", "uint64_t", "int64_t"} for f in union.decls):
        return False
    suffix = [n for p, n in unit.statements if p >= cut]
    if any(isinstance(t, C.Goto) for n in suffix for t in walk(n)) or any(
            annotation(m) and m.start() >= cut and decl.name in _names(m[0]) for m in unit.comments):
        return False
    first = next((n for n in suffix if decl.name in _ids(n)), None)
    return (isinstance(first, C.Assignment) and first.op == "=" and decl.name not in _ids(first.rvalue)
            and isinstance(first.lvalue, C.StructRef) and first.lvalue.type == "."
            and isinstance(first.lvalue.name, C.ID) and first.lvalue.name.name == decl.name
            and first.lvalue.field.name in {f.name for f in union.decls})


def _check_cut_inputs(left, right, discharged):
    """A scalar cut parameter must not mask an indeterminate C local.

    Follow prefix CFG edges, including jumps over declarations. Only normal
    fallthrough and jumps to the discharged entry can reach the right child.
    """
    unit = left._unit
    locals_ = _top_decls(unit)
    cfg_right = CFG(right._unit.function, external_labels=dict(right.label_posts))
    uses = _names(" ".join((right.normal_post, *_jump_posts(right).values())))
    live = live_variables(cfg_right, uses, return_uses=_names(right.return_post))[0][cfg_right.entry]
    for m in right._unit.comments:
        if annotation(m) and m.start() > right._unit.opening:
            live.update(_names(m[0]))
    tracked = locals_.keys() & (live | _names(right.pre))
    if not tracked:
        return
    declarations = {n.name: n for _, n in unit.statements if isinstance(n, C.Decl) and n.name in tracked}
    # Strong writes must refer to the top-level declaration itself. Looking
    # only at token positions confuses inner block variables with the outer one.
    writes = set()

    def bindings(n, scope):
        if isinstance(n, (C.Compound, C.For)):
            scope = scope.copy()
        if isinstance(n, C.Decl):
            scope[n.name] = n
            if n.init is not None:
                bindings(n.init, scope)
            return  # aggregate member declarations are not lexical bindings
        if isinstance(n, C.Assignment) and n.op == "=" and isinstance(n.lvalue, C.ID):
            name = n.lvalue.name
            if (name in tracked and scope.get(name) is declarations[name]
                    and name not in _ids(n.rvalue, unit)):
                writes.add(id(n))
        for _, child in n.children():
            bindings(child, scope)

    bindings(unit.function.ast.body, {})
    cfg = CFG(unit.function, external_labels=dict(left.label_posts))
    if cfg.exit not in cfg.blocks:
        return
    # Forward may-analysis: union at merges, strong writes kill undefinedness.
    outgoing = {i: set() for i in cfg.blocks}
    changed = True
    while changed:
        changed = False
        for i, block in cfg.blocks.items():
            undefined = set(tracked) if i == cfg.entry else set().union(*(outgoing[p] for p in block.predecessors))
            for n in block.statements:
                if isinstance(n, C.Decl) and declarations.get(n.name) is n:
                    if n.init is None or n.name in _ids(n.init, unit):
                        undefined.add(n.name)
                    else:
                        undefined.discard(n.name)
                if id(n) in writes:
                    undefined.discard(n.lvalue.name)
            if undefined != outgoing[i]:
                outgoing[i] = undefined
                changed = True
    other_exits = {i for i, name in cfg.gotos if name in dict(left.label_posts) and name != discharged}
    for i in cfg.blocks[cfg.exit].predecessors - other_exits:
        if cfg.blocks[i].kind != "return" and outgoing[i]:
            raise Unsupported("cut can bypass initialization of " + ", ".join(sorted(outgoing[i])))


def tactic_seq(goal, split_index, R, *, label_posts=None):
    parts = goal.statements
    if type(split_index) is not int or not 0 < split_index < len(parts):
        raise ValueError("split_index must be an interior statement boundary")
    if any(isinstance(n, C.UnaryOp) and n.op == "&" for n in walk(goal._unit.function.ast.body)):
        raise Unsupported("escaped local addresses cannot cross a scalar cut")
    unit = goal._unit
    groups = {}
    for offset, node in unit.statements:
        groups.setdefault(offset, []).append(node)
    offsets = list(groups)
    cut = offsets[split_index]
    discharge = _label_map(label_posts) if label_posts is not None else {}
    suffix_parts = list(parts[split_index:])
    if label_posts is not None:
        entry = groups[cut][0]
        if (not isinstance(entry, C.Label) or set(discharge) != {entry.name}
                or entry.name in dict(goal.label_posts)):
            raise Unsupported("discharged label must be the entry of the suffix")
        if any(isinstance(t, C.Goto) and t.name == entry.name
               for p, stmt in unit.statements if p >= cut for t in walk(stmt)):
            raise Unsupported("cannot discharge a backward goto")
        first_jump = next((p for p, stmt in unit.statements if p < cut and any(
            isinstance(n, C.Goto) and n.name == entry.name for n in walk(stmt))), cut)
        for p, stmt in unit.statements:
            if first_jump < p < cut and isinstance(stmt, C.Decl) and any(
                    isinstance(t, C.ArrayDecl) and t.dim is not None and not isinstance(t.dim, C.Constant)
                    for t in walk(stmt.type)):
                raise Unsupported("jump may enter the scope of a variably modified type")
        i = unit.token_index(entry)
        end = offsets[split_index+1] if split_index+1 < len(offsets) else unit.closing
        # Delete only the identifier and colon, preserving all source annotations.
        label, colon = unit.tokens[i:i+2]
        suffix_parts[0] = (unit.source[cut:label.start()] + unit.source[label.end():colon.start()]
                           + unit.source[colon.end():end]).strip()

    labels = dict(goal.label_posts) | discharge
    exit_refs = _names(" ".join((R, goal.return_post, *labels.values())))
    prefix_refs = statement_refs(unit, unit.opening, cut) | exit_refs
    refs = statement_refs(unit, cut, unit.closing) | exit_refs | _names(goal.normal_post)
    scalars = _top_decls(unit)
    prefix, carried = [], []
    left_nodes, moved_nodes = [], []
    for i, part in enumerate(parts[:split_index]):
        nodes = groups[offsets[i]]
        crossing = [n for n in nodes if isinstance(n, C.Decl) and n.name not in scalars and n.name in refs]
        if not crossing:
            prefix.append(part)
            left_nodes.extend(nodes)
            continue
        if (len(nodes) == 1 and (nodes[0].init is not None or nodes[0].name in prefix_refs)
                and _overwritten_union(unit, nodes[0], cut)):
            # Preserve initialization and all prefix effects. Redeclare storage
            # alone on the right, whose first access is a full member store.
            prefix.append(part)
            left_nodes.extend(nodes)
            fresh = copy(nodes[0])
            fresh.init = None
            carried.append(render(fresh) + ";")
            moved_nodes.append(fresh)
            continue
        # Move a whole inert declaration only. A VLA extent may read mutable
        # state or have side effects, even when the array itself is untouched.
        if (any(not isinstance(n, C.Decl) or n.init is not None or n.name in prefix_refs
                for n in nodes) or any(isinstance(t, C.ArrayDecl) and not isinstance(t.dim, C.Constant)
                       for n in nodes for t in walk(n.type))):
            raise Unsupported("non-scalar binding crosses the cut: " + crossing[0].name)
        first = bisect_left(unit.tokens, offsets[i], key=lambda m: m.start())
        start = unit.tokens[first].start()
        end = unit.tokens[unit.end_statement(first)-1].end()
        declaration = unit.source[start:end]
        if any(annotation(m) for m in lex(declaration)):
            raise Unsupported("cannot detach an annotation inside a declaration")
        carried.append(declaration)
        moved_nodes.extend(nodes)
        # Keep surrounding annotations at their original program point.
        before, after = unit.source[offsets[i]:start], unit.source[end:offsets[i+1]]
        anchor = ";" if any(annotation(m) for m in lex(before + after)) else ""
        surrounding = (before + anchor + after).strip()
        if surrounding:
            prefix.append(surrounding)

    # A tag definition has its own lexical lifetime, independent of the value
    # declared with it. A surviving sizeof(union U) must see the same U.
    right_nodes = moved_nodes + [n for p in offsets[split_index:] for n in groups[p]]
    left_types = [n.type for n in left_nodes if isinstance(n, C.Decl)]
    if (_tag_names(left_types, definitions=True) & _tag_names(right_nodes)
            or _tag_names(moved_nodes, definitions=True) & _tag_names(left_nodes)):
        raise Unsupported("local type binding crosses the cut")

    # A prefix with no jump to an inherited exit can precede the declaration
    # of a variable in its predicate. Bind that unused exit parameter only
    # after checking R and every actually reachable syntax-level jump.
    targets = {n.name for stmt in left_nodes for n in walk(stmt) if isinstance(n, C.Goto)}
    required = {k: q for k, q in labels.items() if k in targets or k in discharge}
    left = replace(goal, body="\n".join(prefix), normal_post=R, label_posts=required)
    if required.keys() != labels.keys():
        later = {n: t for n, t in scalars.items() if n not in _top_decls(left._unit)}
        unused = _names(" ".join(labels.values())) & later.keys()
        if unused & _names(left.body):
            raise Unsupported("vacuous exit parameter conflicts with a prefix binding")
        left = replace(left, parameters=_extend(left, later, unused), label_posts=labels)
    suffix = "\n".join((*carried, *suffix_parts))
    if discharge:
        jump = parse(dict(left.label_posts)[entry.name])
        normal = parse(left.normal_post)
        pre = jump.text if normal.op == _FALSE else Expr("||", (normal, jump)).text
    else:
        frame = _preserved_memory(left)
        pre = _conjunction([left.normal_post, *frame]) if frame else left.normal_post
    right = replace(goal, body=suffix, parameters=_extend(goal, _top_decls(left._unit), refs),
                    pre=pre, at_entry=False)
    _check_cut_inputs(left, right, entry.name if discharge else None)
    return left, right


def _guard(expr, goal):
    """Translate side-effect-free tests with identical C and logic values.

    Accept integer masks and casts only where C promotions preserve the
    nonnegative values represented by the ACSL operations.
    """
    types = dict(goal.parameters) | {n: value_type(d.type, goal._unit.function.typedefs)
                                     for n, d in scalar_constants(goal._unit).items()}

    def term(n):
        if isinstance(n, C.ID) and types.get(n.name) in _ALL_BMC_TYPES:
            return Expr(n.name), types[n.name]
        if isinstance(n, C.Cast):
            expr, source = term(n.expr)
            target = value_type(n.to_type.type, goal._unit.function.typedefs)
            if source in _TYPES and target in _TYPES:
                lo, hi = bounds(expr, source)
                if _TYPES[target][0] <= lo <= hi <= _TYPES[target][1]:
                    return expr, target
        if isinstance(n, C.BinaryOp) and n.op in ("&", "|", "^"):
            (a, ta), (b, tb) = term(n.left), term(n.right)
            if ta in _TYPES and tb in _TYPES and min(bounds(a, ta)[0], bounds(b, tb)[0]) >= 0:
                # Use a common 64-bit unsigned range as an upper bound. On
                # nonnegative operands the C integer promotions add zero bits.
                return Expr(n.op, (a, b)), "uint64_t"
        sign = ""
        if isinstance(n, C.UnaryOp) and n.op in ("+", "-"):
            sign, n = n.op, n.expr
        if isinstance(n, C.Constant) and n.type in ("int", "double") and not re.match(r"0[0-9]", n.value):
            v = literal_fraction(n.value)
            if (n.type == "double" or v < 2**31) and Fraction.from_float(float(v)) == v:
                return parse(sign + n.value), n.type
        raise Unsupported("guard needs a pure, exactly representable scalar test")

    def bounds(expr, typ):
        if not expr.args and re.fullmatch(r"0|[1-9]\d*|0[xX][\da-fA-F]+", expr.op):
            v = int(expr.op, 0)
            return v, v
        if expr.op in types and types[expr.op] in _TYPES:
            return _TYPES[types[expr.op]]
        return _TYPES[typ]

    def comparison(op, x, y):
        # The C test is IEEE ordered (except for !=). Spell out the NaN
        # branch whenever the enclosing theorem does not exclude NaNs.
        raw = Expr(op, (x, y))
        finite = _bounded_floats([parse(goal.pre)], types=types)
        unknown = [t for t in dict.fromkeys((x, y)) if not t.args
                   and types.get(t.op) in ("float", "double") and t.op not in finite]
        if not unknown:
            return raw
        nan = reduce(lambda a, b: Expr("||", (a, b)),
                     (Expr(r"\is_NaN", (t,)) for t in unknown))
        if x == y and op in ("==", "!="):
            return nan if op == "!=" else Expr("!", (nan,))
        if op == "!=":
            return Expr("||", (nan, raw))
        return Expr("&&", (Expr("!", (nan,)), raw))

    def pred(n):
        if isinstance(n, C.UnaryOp) and n.op == "!":
            return Expr("!", (pred(n.expr),))
        if isinstance(n, C.BinaryOp):
            if n.op in ("&&", "||"):
                return Expr(n.op, (pred(n.left), pred(n.right)))
            if n.op in ("==", "!=", "<", "<=", ">", ">="):
                (x, tx), (y, ty) = term(n.left), term(n.right)
                if tx != ty:
                    # Nonnegative int literals keep their value under unsigned conversion.
                    const = y if isinstance(n.right, C.Constant) else x if isinstance(n.left, C.Constant) else None
                    if const is None or not const.op.isdecimal() or int(const.op) > 2**24:
                        raise Unsupported("guard needs an explicit C conversion proof")
                return comparison(n.op, x, y)
        x, _ = term(n)
        return comparison("!=", x, Expr("0"))
    return pred(expr)


def _inert_decl(node):
    """An uninitialized automatic declaration with no runtime array bounds."""
    return isinstance(node, C.Decl) and node.init is None and all(
        not isinstance(t, C.ArrayDecl) or t.dim is None or isinstance(t.dim, C.Constant)
        for t in walk(node.type))


def _control(goal, cls):
    unit = goal._unit
    nodes = [n for _, n in unit.statements]
    j = next((i for i, n in enumerate(nodes) if not _inert_decl(n)), len(nodes)) if cls is C.If else 0
    if j == len(nodes) or not isinstance(nodes[j], cls):
        raise Unsupported(f"expected one complete {cls.__name__} statement")
    node = nodes[j]
    tail = j + 1 < len(nodes)
    if tail and (cls is not C.If or node.iffalse is None):
        raise Unsupported("control rule requires a complete statement or a leading if-else")
    declarations = nodes[:j]
    bound = {n.name for n in declarations} | {
        t.name for n in declarations for t in walk(n.type) if isinstance(t, C.Enumerator)}
    if bound & _ids(node.cond):
        raise Unsupported("guard references a binding introduced by the declaration prefix")
    offsets = tuple(dict.fromkeys(pos for pos, _ in unit.statements))
    part = offsets.index(unit.statements[j][0])
    prefix = "\n".join(goal.statements[:part])
    i = unit.token_index(node)
    body = unit.pairs[i+1] + 1
    # The rule removes the control statement. Its attached ACSL obligations
    # cannot disappear with it.
    if any(annotation(m) and unit.opening < m.start() < unit.tokens[body].start() for m in unit.comments):
        raise Unsupported("annotated control header must stay atomic")
    def branch(start, ast):
        end = unit.end_statement(start)
        a, b = unit.tokens[start].start(), unit.tokens[end-1].end()
        if not tail and isinstance(ast, C.Compound):
            outside = bound | set(dict(goal.parameters)) | set(readonly_objects(unit))
            local = {n.name for n in ast.block_items or () if isinstance(n, C.Decl)}
            if not local & outside:
                a, b = a+1, b-1
        return unit.source[a:b].strip(), end
    text, end = branch(body, node.iftrue if cls is C.If else node.stmt)
    other = ""
    if unit.tokens[end][0] == "else":
        other, end = branch(end+1, node.iffalse)
    continuation = unit.source[unit.tokens[end-1].end():unit.closing] if tail else ""
    if tail and any(isinstance(n, (C.Label, C.Goto)) for n in walk(unit.function.ast.body)):
        raise Unsupported("a shared continuation with labels must stay atomic")
    if sum(len([m for m in lex(s) if annotation(m)]) for s in (text, other, continuation)) != sum(
            annotation(m) for m in unit.comments if unit.opening < m.start() < unit.closing):
        raise Unsupported("cannot detach a control-flow annotation")
    if prefix:
        # Keep local bindings in the branches that execute code or mention
        # them in an exit predicate. An absent else otherwise stays empty.
        text = prefix + "\n" + text
        if other or bound & _names(" ".join((goal.normal_post, *dict(goal.label_posts).values()))):
            other = prefix + "\n" + other
    return _guard(node.cond, goal), text + continuation, other + continuation


def tactic_conditional(goal):
    b, yes, no = _control(goal, C.If)
    return (replace(goal, pre=_conjunction([goal.pre, b.text]), body=yes),
            replace(goal, pre=_conjunction([goal.pre, Expr("!", (b,)).text]), body=no))


def _logic(goal, p, q, *, entry=False, declarations=None, result=False):
    label_refs = _names(" ".join(dict(goal.label_posts).values()))
    locals_ = {n: t for n, t in _top_decls(goal._unit).items() if n in label_refs}
    params = _extend(goal, locals_ | (declarations or {}), label_refs | _names(p + " " + q))
    if result and goal.return_type != "void":
        name = "vp_value"
        if name in dict(params):
            # A nested consequence may already carry an outer return value.
            name = "returned_value"
            occupied = dict(params).keys() | dict(goal.formals).keys() | _names(goal.context + goal.body)
            while name in occupied:
                name += "_"
        params += ((name, goal.return_type),)
        p, q = (rename_free(parse(s), {r"\result": name}).text for s in (p, q))
    return replace(goal, parameters=params, body="", pre=p, normal_post=q, return_post=_TRUE, at_entry=entry)


def tactic_while(goal, invariant):
    b, body, _ = _control(replace(goal, pre=invariant), C.While)
    return (_logic(goal, goal.pre, invariant, entry=goal.at_entry),
            replace(goal, body=body, at_entry=False, pre=_conjunction([invariant, b.text]), normal_post=invariant),
            _logic(goal, _conjunction([invariant, Expr("!", (b,)).text]), goal.normal_post))


def _loop_offsets(goal):
    unit = goal._unit
    return tuple(unit.tokens[unit.token_index(n)].start() - unit.opening - 2
                 for n in walk(unit.function.ast.body) if isinstance(n, _LOOPS))


def tactic_annotate_loops(goal, annotated_body):
    """Add only loop clauses. The premise must be certified by full WP."""
    from veriplanner.runtime.adapters.framac_wp import verify_annotation_safety

    if not isinstance(annotated_body, str) or annotated_body == goal.body:
        raise Unsupported("loop annotation requires an edited body")
    offsets = tuple(len(goal.body[:p].encode("utf-8")) for p in _loop_offsets(goal))
    verify_annotation_safety(goal.body.encode("utf-8"), annotated_body.encode("utf-8"), loop_offsets=offsets)
    return (replace(goal, body=annotated_body),)


def tactic_consequence(goal, pre=None, normal_post=None, return_post=None, label_posts=None):
    inner = replace(goal, pre=goal.pre if pre is None else pre,
                    normal_post=goal.normal_post if normal_post is None else normal_post,
                    return_post=goal.return_post if return_post is None else return_post,
                    label_posts=goal.label_posts if label_posts is None else label_posts)
    outer = dict(goal.label_posts)
    if dict(inner.label_posts).keys() != outer.keys():
        raise Unsupported("consequence requires the same exit labels")
    sides = tuple(_logic(goal, pred, outer[label], declarations=_locals_at_jumps(goal._unit, label))
                  for label, pred in inner.label_posts) if label_posts is not None else ()
    return ((_logic(goal, goal.pre, inner.pre, entry=goal.at_entry),
             _logic(goal, inner.normal_post, goal.normal_post, declarations=_top_decls(goal._unit)),
             _logic(goal, inner.return_post, goal.return_post, result=True), *sides), inner)


def _split(goal, attr, op):
    node = parse(getattr(goal, attr))
    if node.op != op:
        raise Unsupported(f"{attr} must have outer connective {op}")
    return tuple(replace(goal, **{attr: a.text}) for a in node.args)


def tactic_cases_pre(goal):
    return _split(goal, "pre", "||")


def tactic_infeasible(goal):
    """A verified empty input domain discharges every exit obligation."""
    return (_logic(goal, goal.pre, _FALSE, entry=goal.at_entry),)


def _check_frame(goal, frame):
    unit = goal._unit
    retained = readonly_formals_before(unit,unit.closing) - _pointer_names(goal)
    snapshots = set(goal.entry_snapshots.values()) - _pointer_names(goal)
    check_scope(frame,retained | snapshots,set())


def _project_frame_inputs(inner, parameters):
    if parameters is not None:
        requested = tuple((n,_input_type(t)) for n,t in
                          (parameters.items() if isinstance(parameters,Mapping) else parameters))
        names = {n for n,_ in set(requested).symmetric_difference(inner.parameters)}
        referenced = _names(" ".join((inner.body,inner.context,inner.pre,inner.normal_post,inner.return_post,
                                       *dict(inner.label_posts).values()))) | set(dict(inner.formals))
        if names & referenced:
            raise Unsupported("frame interface may change only unused parameters")
        inner = replace(inner,parameters=requested)
    return inner


def tactic_frame_normal(goal, *, pre, parameters=None):
    """Carry a scalar condition across C that preserves all its bindings."""
    post = parse(goal.normal_post)
    if post.op != "&&":
        raise Unsupported("normal frame requires an explicit right conjunct")
    normal, frame = post.args
    _check_frame(goal,frame)
    obligations = _conjunction([pre,frame.text])
    inner = _project_frame_inputs(replace(goal,pre=pre,normal_post=normal.text),parameters)
    return (_logic(goal,goal.pre,obligations,entry=goal.at_entry),
            inner)


def tactic_frame_return(goal, *, pre, facts, return_post, parameters=None):
    """Use preserved scalar preconditions when interpreting a return value."""
    _check_frame(goal,parse(facts))
    entry = _logic(goal,goal.pre,_conjunction([pre,facts]),entry=goal.at_entry)
    finish = _logic(goal,_conjunction([return_post,facts]),goal.return_post,result=True)
    inner = _project_frame_inputs(replace(goal,pre=pre,return_post=return_post),parameters)
    return entry,finish,inner


def tactic_observe_normal(goal, variable):
    """Return a scalar observation of a fragment that has only normal exit."""
    unit = goal._unit
    if goal.label_posts or any(isinstance(n,(C.Goto,C.Label,C.Return)) for n in walk(unit.function.ast.body)):
        raise Unsupported("normal observation requires a fragment with no early exit")
    typ = (dict(goal.parameters) | _top_decls(unit)).get(variable)
    if typ not in {"float","double"} or variable not in _names(goal.normal_post):
        raise Unsupported("normal observation needs a floating scalar used by the postcondition")
    post = rename_free(parse(goal.normal_post),{variable:r"\result"}).text
    return (replace(goal,body=goal.body+f"\nreturn {variable};",return_type=typ,
                    normal_post=_TRUE,return_post=post),)


def tactic_guarded_return(goal):
    """Prove a conjunction of return obligations guarded by initial inputs."""
    if not goal.at_entry or goal.return_type == "void":
        raise Unsupported("guarded return requires a value-returning entry goal")
    entry_names = {snap: name for name, snap in goal.entry_snapshots.items()
                   if "*" not in dict(goal.formals)[name]}
    clauses = tuple(_conjuncts(parse(goal.return_post)))
    guards, branches = [], []
    for clause in clauses:
        if clause.op != "==>":
            raise Unsupported("every return clause must be an implication")
        guard, post = clause.args
        check_scope(guard, set(entry_names), set())
        pending = [guard]
        while pending:
            part = pending.pop()
            if part.args:
                if part.op not in {"&&", "||", "!", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "(real)"}:
                    raise Unsupported("return guard must be a scalar entry predicate")
                pending.extend(part.args)
        start_guard = rename_free(guard, entry_names)
        guards.append(start_guard)
        branches.append(replace(goal, pre=_conjunction([goal.pre, start_guard.text]), return_post=post.text))
    cover = reduce(lambda a, b: Expr("||", (a, b)), guards)
    return (_logic(goal, goal.pre, cover.text, entry=True), *branches)


def tactic_split_post(goal, exit_kind=None):
    if exit_kind is None:
        exit_kind = "normal" if parse(goal.normal_post).op == "&&" else "return"
    if exit_kind not in ("normal", "return"):
        raise ValueError("expected normal or return")
    return _split(goal, exit_kind + "_post", "&&")


def _empty(goal):
    def skip(n):
        return isinstance(n, C.EmptyStatement) or isinstance(n, C.Compound) and all(
            skip(child) for child in n.block_items or ())
    return (skip(goal._unit.function.ast.body)
            and not any(annotation(m) and m.start() > goal._unit.opening for m in goal._unit.comments))
