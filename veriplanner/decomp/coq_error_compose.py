"""Replayable absolute, relative and hybrid error bounds for straight-line floating C."""
from __future__ import annotations

import json
import re
from concurrent.futures import ThreadPoolExecutor
from contextvars import copy_context
from dataclasses import replace
from fractions import Fraction
from math import isfinite, lcm
from pathlib import Path
from time import monotonic
from typing import TYPE_CHECKING
from uuid import uuid4

from pycparser import c_ast as C

from veriplanner.decomp.acsl_slicer import walk_references
from veriplanner.ir import sha256_file
from veriplanner.runtime.evidence import receipt_path
from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    check_helper_call,
    contracted_helpers,
    literal_fraction,
    readonly_formals_before,
    readonly_scalar_reads,
    resolve_type,
    rounded_helper_expression,
    scalar_constants,
    source_int_constant,
    value_type,
)
from veriplanner.support._predicate import Expr, check_scope, map_children, parse
from veriplanner.translators.coq import rational_coq
from veriplanner.translators.literals import _number

if TYPE_CHECKING:
    from veriplanner.kernel.goals import DualExitGoal
    from veriplanner.kernel.proof import ProofNode


def _literal(value):
    power = value.denominator.bit_length()-1
    if value.denominator == (1<<power):
        if not power:
            return str(value.numerator)
        sign = "-" if value<0 else ""
        return f"{sign}0x{abs(value.numerator):x}p-{power}"
    return f"({value.numerator}.0 / {value.denominator}.0)"


def _c_constant(n):
    if n.type in ("float", "double"):
        exact = literal_fraction(n.value.rstrip("fF") if n.type == "float" else n.value)
        if not exact:
            return exact
        precision, emin, emax = (24, -126, 127) if n.type == "float" else (53, -1022, 1023)
        magnitude = abs(exact)
        exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
        if magnitude < Fraction(2)**exponent:
            exponent -= 1
        quantum = Fraction(2)**(max(exponent, emin) - precision + 1)
        rounded = round(magnitude / quantum) * quantum
        if rounded >= Fraction(2)**(emax + 1):
            raise Unsupported("real extraction requires finite floating literals")
        return rounded if exact > 0 else -rounded
    if n.type == "int" and re.fullmatch(r"0|[1-9]\d*|0x[0-9a-fA-F]+",n.value) and int(n.value,0)<2**31:
        return Fraction(int(n.value,0))
    raise Unsupported("real extraction needs a scalar literal with known C representation")


def _index_bindings(pre, types):
    from veriplanner.kernel.goals import _conjuncts

    bindings = {}
    for clause in _conjuncts(parse(pre)):
        if clause.op != "==":
            continue
        for name, literal in (clause.args, clause.args[::-1]):
            if name.args or types.get(name.op) not in _TYPES:
                continue
            try:
                value = _number(literal)
            except Unsupported:
                continue
            if value.denominator == 1:
                bindings.setdefault(name.op, int(value))
    return bindings


def extract_real_expression(goal):
    """Replace each supported C floating operation by its mathematical operation."""
    from veriplanner.translators.gappa import _NumericLocals

    unit = goal._unit
    f = unit.function
    locals_ = _NumericLocals(unit)
    parameters = dict(goal.parameters)
    env = {name:Expr(goal.entry_snapshots[name] if goal.at_entry and name in goal.entry_snapshots else name)
           for name in parameters}
    types = dict(parameters)
    writable = {name for name, typ in f.parameters.items() if "const" not in resolve_type(typ, f.typedefs)[1]}
    floating = {"float","double"}
    permitted = floating | _TYPES.keys()
    helpers = contracted_helpers(unit)
    reads = readonly_scalar_reads(unit)
    index_bindings = _index_bindings(goal.pre, parameters)
    if goal.return_type not in floating:
        raise Unsupported("error extraction requires a floating return")

    def expression(node):
        if (element := locals_.element(node)) is not None:
            if element not in env:
                raise Unsupported("uninitialized local array element")
            return env[element].text, locals_.arrays[element[0]][0]
        if node in reads:
            typ, init = reads[node]
            if typ in floating and typ == init.type:
                return expression(init)
        if isinstance(node, C.ArrayRef):
            from .table_spec import scalar_table_entry

            if isinstance(node.name, C.ID) and node.name.name in types:
                raise Unsupported("table read needs a global read-only array")
            index = node.subscript
            if isinstance(index, C.ID) and types.get(index.name) in _TYPES and index.name in env:
                if index.name in index_bindings and env[index.name] == initial.get(index.name):
                    position = index_bindings[index.name]
                else:
                    value = _number(env[index.name])
                    if value.denominator != 1:
                        raise Unsupported("table index must be integral")
                    position = int(value)
            else:
                position = source_int_constant(index)
            value, typ = scalar_table_entry(unit, node, position)
            return _literal(value), typ
        if isinstance(node,C.Constant):
            return _literal(_c_constant(node)),node.type
        if isinstance(node,C.ID) and node.name in env:
            return env[node.name].text,types[node.name]
        if isinstance(node,C.UnaryOp) and node.op in ("+","-"):
            value,typ = expression(node.expr)
            return f"({node.op}{value})",typ
        if isinstance(node,C.Cast):
            typ = value_type(node.to_type.type,f.typedefs)
            if typ in floating:
                value,_ = expression(node.expr)
                return f"((real){value})",typ
        if isinstance(node,C.BinaryOp) and node.op in ("+","-","*","/"):
            lhs,a = expression(node.left)
            rhs,b = expression(node.right)
            if floating.intersection((a,b)):
                if node.op == "/":
                    lhs = f"((real){lhs})"
                return f"({lhs} {node.op} {rhs})", ("double" if "double" in (a,b) else "float")
        if isinstance(node, C.FuncCall):
            helper = check_helper_call(node, helpers)
            exact = rounded_helper_expression(helper)
            # A helper sees only its formals and file-scope constants. Do
            # not accidentally capture a same-named local in the caller.
            bindings = dict(helper_globals)
            for (name, typ), arg in zip(helper.parameters, node.args.exprs if node.args else ()):
                value, source_type = expression(arg)
                if typ not in floating or source_type not in floating | {"int"}:
                    raise Unsupported("nonfloating argument to rounded helper")
                bindings[name] = parse(value)

            try:
                check_scope(exact, set(bindings), set(bindings))
            except ValueError as exc:
                raise Unsupported("rounded helper refers outside its own arguments and constants") from exc

            def instantiate(term):
                if term.op == r"\old" or (term.op == r"\at" and len(term.args) == 2
                                          and term.args[1] == Expr("Pre")):
                    return instantiate(term.args[0])
                return bindings.get(term.op, term) if not term.args else map_children(term, instantiate)

            return instantiate(exact).text, helper.return_type
        raise Unsupported("the source expression has no straight-line floating real model")

    initial = env.copy()
    helper_globals = {}
    for name, decl in scalar_constants(unit).items():
        t = value_type(decl.type,f.typedefs)
        if t not in floating or decl.init is None:
            continue
        value, vt = expression(decl.init)
        if t != vt:
            raise Unsupported("real extraction needs matching scalar constant initializer type")
        env[name],types[name] = parse(value),t
        helper_globals[name] = env[name]
    def assigned(typ, rhs):
        value, source_type = expression(rhs)
        if typ not in floating and typ != source_type:
            raise Unsupported("integer alias needs matching C types")
        return parse(value)

    def statement(n, *, terminal=False):
        if isinstance(n,C.Decl) and not n.storage:
            typ = value_type(n.type,f.typedefs)
            if typ in permitted:
                mutable = "const" not in resolve_type(n.type, f.typedefs)[1]
                locals_.declare(n.name, typ, types, env, writable, mutable=mutable)
                if n.init is not None:
                    env[n.name] = assigned(typ, n.init)
            elif locals_.inert(n):
                if n.name is not None:
                    locals_.declare(n.name, typ, types, env, writable)
            elif (array := locals_.array(n, permitted)) is not None:
                locals_.declare(n.name, typ, types, env, writable)
                element_type, initializers = array
                initialized = [assigned(element_type, init) for init in initializers]
                env.update(((n, i), value) for i, value in enumerate(initialized))
            else:
                raise Unsupported("live nonscalar declaration in real expression")
        elif isinstance(n, C.Assignment):
            element = locals_.element(n.lvalue)
            if element is not None:
                typ, _, mutable = locals_.arrays[element[0]]
                name = element
            elif isinstance(n.lvalue, C.ID):
                name = n.lvalue.name
                typ, mutable = types.get(name), name in writable
            else:
                raise Unsupported("unsupported real assignment target")
            if not mutable or typ not in permitted or n.op not in ("=", "+=", "-=", "*=", "/="):
                raise Unsupported("unsupported real assignment")
            rhs = n.rvalue if n.op == "=" else C.BinaryOp(n.op[0],n.lvalue,n.rvalue)
            env[name] = assigned(typ, rhs)
        elif isinstance(n, C.Return) and terminal:
            return parse(expression(n.expr)[0]).text
        elif isinstance(n, C.If):
            if (selected := locals_.branch(n)) is not None:
                return statement(selected, terminal=terminal)
        elif isinstance(n, C.Compound):
            items = n.block_items or ()
            with locals_.block(types, env, writable):
                for i, child in enumerate(items):
                    result = statement(child, terminal=terminal and i == len(items)-1)
                    if result is not None:
                        return result
        elif not isinstance(n,C.EmptyStatement):
            raise Unsupported("real extraction requires straight-line C ending in one return")

    for i, (_, n) in enumerate(unit.statements):
        result = statement(n, terminal=i == len(unit.statements)-1)
        if result is not None:
            return result
    raise Unsupported("missing return in real expression")


def _error_target(post):
    from veriplanner.kernel.goals import _conjuncts
    target = None
    finite = []
    for clause in _conjuncts(parse(post)):
        if clause.op == r"\is_finite" and clause.args == (Expr(r"\result"),):
            finite.append(clause.text)
            continue
        if (target is not None or clause.op != "<=" or clause.args[0].op != r"\abs"
                or clause.args[0].args[0].op != "-"):
            raise Unsupported("error decomposition expects one absolute-error postcondition")
        a,b = clause.args[0].args[0].args
        if a.op == "(real)":
            a=a.args[0]
        if b.op == "(real)":
            b=b.args[0]
        ideal = b if a==Expr(r"\result") else a if b==Expr(r"\result") else None
        if ideal is None:
            raise Unsupported("absolute error must refer to the program result")
        target = ideal.text,_number(clause.args[1])
    if target is None:
        raise Unsupported("missing absolute-error bound")
    return target[0],target[1],finite


def _between(left,right,budget):
    return rf"\abs(({left}) - ({right})) <= {_literal(budget)}"


def _rel_error_target(post):
    """Return (ideal, absolute allowance, relative allowance, finiteness clauses)."""
    from veriplanner.kernel.goals import _conjuncts

    def uncast(term):
        return term.args[0] if term.op == "(real)" else term

    result = Expr(r"\result")
    finite = []
    target = None
    for clause in _conjuncts(parse(post)):
        if clause == Expr(r"\is_finite", (result,)):
            finite.append(clause.text)
            continue
        if target is not None or clause.op != "<=":
            raise Unsupported("expected one error bound on the program result")
        lhs, rhs = clause.args
        if lhs.op != r"\abs" or len(lhs.args) != 1:
            raise Unsupported("expected the magnitude of a difference")
        delta, = lhs.args
        if delta.op != "-" or len(delta.args) != 2:
            raise Unsupported("expected a difference from the ideal value")
        observed, ideal = delta.args
        if uncast(ideal) == result:
            observed, ideal = ideal, observed
        if uncast(observed) != result or r"\result" in ideal.text:
            raise Unsupported("error bound needs a result-independent ideal")

        absolute = relative = Fraction(0)
        terms = rhs.args if rhs.op == "+" and len(rhs.args) == 2 else (rhs,)
        for term in terms:
            if term.op != "*" or not any(arg.op == r"\abs" for arg in term.args):
                absolute += _number(term)
                continue
            coefficient, magnitude = term.args
            if coefficient.op == r"\abs":
                magnitude, coefficient = coefficient, magnitude
            if len(magnitude.args) != 1 or uncast(magnitude.args[0]) != uncast(ideal):
                raise Unsupported("relative error must scale the same ideal value")
            relative += _number(coefficient)
        target = ideal.text, absolute, relative
    if target is None:
        raise Unsupported("missing error bound")
    return *target, finite


def _rel_between(left, right, absolute, relative, *, constant_rhs=False):
    if not relative:
        return _between(left, right, absolute)
    delta = rf"\abs(({left}) - ({right}))"
    allowance = rf"{_literal(relative)} * \abs({right})"
    if constant_rhs:
        # CoqInterval encloses a real expression against a constant endpoint.
        return f"{delta} - {allowance} <= {_literal(absolute)}"
    if absolute:
        allowance = f"{_literal(absolute)} + {allowance}"
    return f"{delta} <= {allowance}"


def _rel_budget_goal(rnd, approx, red, target):
    from veriplanner.kernel.goals import DualExitGoal, _conjunction

    ra, rr = rnd
    pa, pr = approx
    da, dr = red
    ta, tr = target
    amounts = (*rnd, *approx, *red, *target)
    # Transfer each inner absolute offset through the outer relative scale.
    absolute = ra + (1 + rr) * (pa + (1 + pr) * da)
    relative = (1 + rr) * (1 + pr) * (1 + dr) - 1
    if min(amounts) < 0 or absolute > ta or relative > tr:
        raise ValueError("error budgets must be nonnegative and within the composed target")

    # Z3's empty-statement backend supports integer products. Clear the
    # common denominator cubed so it checks both polynomials independently.
    scale = lcm(*(n.denominator for n in amounts))
    numerators = tuple(int(n * scale) for n in amounts)
    ra, rr, pa, pr, da, dr, ta, tr = numerators
    outer = f"({scale} + {rr})"
    middle = f"({scale} + {pr})"
    square = f"({scale} * {scale})"
    clauses = [f"0 <= {n}" for n in numerators]
    clauses.extend((
        f"{ra} * {square} + {outer} * ({pa} * {scale} + {middle} * {da}) <= {ta} * {square}",
        f"{outer} * {middle} * ({scale} + {dr}) <= ({scale} + {tr}) * {square}",
    ))
    return DualExitGoal("", r"\true", _conjunction(clauses), r"\true", return_type="void")


def _check_stable_terms(goal, poly, ideal):
    """An empty analysis premise reads inputs before the rounding block executes."""
    from veriplanner.kernel.goals import _names

    unit = goal._unit
    modified = unit.function.parameters.keys() - readonly_formals_before(unit, unit.closing)
    if modified & _names(poly + " " + ideal):
        raise Unsupported("error terms shared across the C block must use stable input values")


def tactic_rel_error_decomp(goal, *, exact_poly_expr=None, ideal_red_expr=None,
                            eps_rnd_abs="0", eps_rnd_rel="0", eps_approx_abs="0",
                            eps_approx_rel="0", eps_red_abs="0", eps_red_rel="0"):
    """Split a hybrid bound along observed → polynomial → reduced → ideal."""
    from veriplanner.kernel.goals import _conjunction

    poly = extract_real_expression(goal)
    if exact_poly_expr is not None and poly != parse(exact_poly_expr).text:
        raise ValueError("supplied exact expression does not match the C source")
    ideal, total_abs, total_rel, finite = _rel_error_target(goal.return_post)
    _check_stable_terms(goal, poly, ideal)
    rnd, approx, red = (tuple(_number(parse(v)) for v in pair) for pair in (
        (eps_rnd_abs, eps_rnd_rel), (eps_approx_abs, eps_approx_rel), (eps_red_abs, eps_red_rel)))
    if ideal_red_expr is None and any(red):
        raise ValueError("reduction budget needs an ideal reduced expression")
    reduced = parse(ideal_red_expr).text if ideal_red_expr is not None else ideal
    budget = _rel_budget_goal(rnd, approx, red, (total_abs, total_rel))
    rounding = replace(goal, return_post=_conjunction([*finite, _rel_between(r"\result", poly, *rnd)]))
    analysis = replace(goal, body="", normal_post=_rel_between(poly, reduced, *approx, constant_rhs=True),
                       return_post=r"\true")
    if ideal_red_expr is None:
        return budget, rounding, analysis
    reduction = replace(analysis, normal_post=_rel_between(reduced, ideal, *red, constant_rhs=True))
    return budget, rounding, analysis, reduction


def tactic_error_decomp(goal, *, exact_poly_expr=None, ideal_red_expr=None, eps_rnd, eps_approx,
                        eps_red="0", bisect_vars=()):
    """Generate independent budget, rounding, approximation and reduction goals."""
    from veriplanner.kernel.goals import DualExitGoal, _conjunction
    if bisect_vars:
        raise Unsupported("case splitting is handled by the domain policy")
    poly = extract_real_expression(goal)
    if exact_poly_expr is not None and poly!=parse(exact_poly_expr).text:
        raise ValueError("supplied exact expression does not match the C source")
    ideal,total,other = _error_target(goal.return_post)
    _check_stable_terms(goal, poly, ideal)
    rnd,approx,red = (_number(parse(s)) for s in (eps_rnd,eps_approx,eps_red))
    if total<0 or min(rnd,approx,red)<0 or rnd+approx+red>total:
        raise ValueError("error budgets must be nonnegative and within the target")
    if ideal_red_expr is None and red:
        raise ValueError("reduction budget needs an ideal reduced expression")
    reduced = parse(ideal_red_expr).text if ideal_red_expr is not None else ideal
    denominator = lcm(*(v.denominator for v in (total,rnd,approx,red)))
    r,p,d,t = (int(v*denominator) for v in (rnd,approx,red,total))
    budget = DualExitGoal("",r"\true",f"0 <= {r} && 0 <= {p} && 0 <= {d} && {r}+{p}+{d} <= {t}",
                          r"\true",return_type="void")
    rounding = replace(goal,return_post=_conjunction([*other,_between(r"\result",poly,rnd)]))
    analysis = replace(goal,body="",return_post=r"\true",normal_post=_between(poly,reduced,approx))
    children = [budget,rounding,analysis]
    if reduced!=ideal:
        children.append(replace(analysis,normal_post=_between(reduced,ideal,red)))
    return tuple(children)


def _composition_task(goal, args):
    """Kernel-check the exact scalar error budget used by this proof rule."""
    from .coq_interval import CoqTask
    _,total,_ = _error_target(goal.return_post)
    rnd = _number(parse(args["eps_rnd"]))
    approx = _number(parse(args["eps_approx"]))
    red = _number(parse(args.get("eps_red", "0")))
    r,p,d,t = map(rational_coq,(rnd,approx,red,total))
    return CoqTask("\n".join((
        "Require Import Reals Psatz.",
        "Open Scope R_scope.",
        "Theorem compose : forall observed exact reduced ideal : R,",
        f"  Rabs (observed-exact) <= {r} -> Rabs (exact-reduced) <= {p} ->",
        f"  Rabs (reduced-ideal) <= {d} -> Rabs (observed-ideal) <= {t}.",
        "Proof.",
        "  intros observed exact reduced ideal Hr Ha Hd.",
        "  replace (observed-ideal) with ((observed-exact)+(exact-reduced)+(reduced-ideal)) by ring.",
        "  pose proof (Rabs_triang ((observed-exact)+(exact-reduced)) (reduced-ideal)).",
        "  pose proof (Rabs_triang (observed-exact) (exact-reduced)).",
        "  lra.",
        "Qed.","",
    )))


def _rel_composition_task(goal, args):
    """Instantiate the triangle inequalities with the exact rational allowances."""
    from .coq_interval import CoqTask

    _, total_abs, total_rel, _ = _rel_error_target(goal.return_post)
    ra, rr, pa, pr, da, dr = (
        rational_coq(_number(parse(args.get(f"eps_{stage}_{kind}", "0"))))
        for stage in ("rnd", "approx", "red") for kind in ("abs", "rel"))
    absolute = f"({ra} + (1+{rr}) * ({pa} + (1+{pr}) * {da}))"
    relative = f"((1+{rr}) * (1+{pr}) * (1+{dr}) - 1)"
    conclusion = f"Rabs (observed-ideal) <= {rational_coq(total_abs)} + {rational_coq(total_rel)} * Rabs ideal"
    source = f"""Require Import Reals Psatz.
Open Scope R_scope.
Lemma via_point : forall x y z : R, Rabs (x-z) <= Rabs (x-y) + Rabs (y-z).
Proof.
  intros. replace (x-z) with ((x-y)+(y-z)) by ring. apply Rabs_triang.
Qed.
Lemma magnitude_from : forall x y : R, Rabs x <= Rabs (x-y) + Rabs y.
Proof.
  intros. replace x with ((x-y)+y) at 1 by ring. apply Rabs_triang.
Qed.
Theorem rel_compose : forall observed exact reduced ideal : R,
  Rabs (observed-exact) <= {ra} + {rr} * Rabs exact ->
  Rabs (exact-reduced) <= {pa} + {pr} * Rabs reduced ->
  Rabs (reduced-ideal) <= {da} + {dr} * Rabs ideal ->
  {conclusion}.
Proof.
  intros observed exact reduced ideal Hr Hp Hd.
  eapply Rle_trans with (r2 := {absolute} + {relative} * Rabs ideal).
  - pose proof (via_point observed exact ideal).
    pose proof (via_point exact reduced ideal).
    pose proof (magnitude_from exact reduced).
    pose proof (magnitude_from reduced ideal).
    lra.
  - apply Rplus_le_compat.
    + lra.
    + apply Rmult_le_compat_r; [apply Rabs_pos | lra].
Qed.
"""
    if args.get("ideal_red_expr") is None:
        source += f"""Corollary rel_compose_unreduced : forall observed exact ideal : R,
  Rabs (observed-exact) <= {ra} + {rr} * Rabs exact ->
  Rabs (exact-ideal) <= {pa} + {pr} * Rabs ideal ->
  {conclusion}.
Proof.
  intros. apply (rel_compose observed exact ideal ideal); try assumption.
  replace (ideal-ideal) with 0 by ring. rewrite Rabs_R0.
  pose proof (Rabs_pos ideal). lra.
Qed.
"""
    return CoqTask(source)


def _audit_composition(goal, arguments, make_task):
    from .coq_interval import audit_coq_task
    args = dict(arguments)
    receipt = args.pop("composition",None)
    if receipt is None:
        raise ValueError("missing error-composition kernel evidence")
    folder = receipt_path(receipt["directory"])
    current = {p.name:sha256_file(p) for p in folder.iterdir() if p.is_file()}
    if current != receipt["files"]:
        raise ValueError("error-composition evidence SHA256 mismatch")
    audit_coq_task(make_task(goal,args),folder,json.loads((folder/"execution.json").read_bytes()))
    return args


def audit_composition(goal, arguments):
    return _audit_composition(goal, arguments, _composition_task)


def audit_rel_composition(goal, arguments):
    return _audit_composition(goal, arguments, _rel_composition_task)


def _query_rounding(goal, *, runner, folder, timeout):
    from copy import copy

    from veriplanner.backends.dispatch import lower_goal_to_task
    from veriplanner.runtime.docker_runner import MountSpec
    from veriplanner.translators.gappa import gappa_error_query
    try:
        script = gappa_error_query(lower_goal_to_task(goal,"gappa"))
    except Unsupported:
        return None
    active = copy(runner)
    if hasattr(active,"tools"):
        active.tools = {**active.tools,"gappa":{**active.tools["gappa"],"default_args":[]}}
    folder.mkdir(parents=True)
    (folder/"goal.g").write_text(script,encoding="ascii")
    run = active.run("gappa",["-Bnull","/work/goal.g"],mounts=[MountSpec(folder,"/work",False)],
                     timeout_s=timeout)
    output = run.stdout + "\n" + run.stderr
    (folder/"output.txt").write_bytes(output.encode())
    if run.returncode or run.timed_out or run.cancelled or not run.termination_confirmed:
        return None
    upper = re.findall(r"(?m)^[^\r\n]*\s+in\s+\[[^\],]+,\s*(\d+(?:b[+-]?\d+)?)(?:\s+\{[^}]+\})?\]",output)
    if len(upper)!=1:
        return None
    n,s,e = upper[0].partition("b")
    return Fraction(n)*(Fraction(2)**int(e)) if s else Fraction(n)


def _verify_return_before_loops(goal, runner, log_dir, deadline):
    """Try a checked early-return interface before the first loop-bearing statement."""
    from veriplanner.backends.dispatch import verify_goal
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.goals import _conjunction
    from veriplanner.kernel.proof import ProofNode, ProofTree
    from veriplanner.kernel.rules import tactic_consequence, tactic_infeasible, tactic_seq

    from .floating_cases import _early_values, _entry_bounds

    unit = goal._unit
    positions = {offset: i for i, offset in enumerate(dict.fromkeys(offset for offset, _ in unit.statements))}
    split = next((positions[offset] for offset, stmt in unit.statements
                  if any(isinstance(n, (C.For, C.While, C.DoWhile)) for n in walk_references(stmt, unit))), None)
    if not split:
        return None
    seq = {"split_index": split, "R": r"\false"}
    try:
        prefix, suffix = tactic_seq(goal, **seq)
    except Unsupported:
        return None
    candidates = _early_values(prefix)
    if not candidates:
        return None

    folder = Path(log_dir) / ("early-prefix-" + uuid4().hex)
    nodes = []

    def check(task, tool, limit):
        remaining = min(limit, deadline - monotonic())
        if remaining <= 0:
            return None
        node = verify_goal(task, tool, runner=runner, log_dir=folder, timeout_s=remaining)
        nodes.append(node)
        return node if node.verdict == "PROVED" else None

    for value in candidates:
        target = _conjunction([_entry_bounds(prefix), r"\is_finite(\result)", rf"\result == {value}"])
        args = {"return_post": target}
        sides, code = tactic_consequence(prefix, **args)
        if (analytic := check(sides[-1], "coq-interval", 7)) is None:
            continue
        logic = tuple(check(side, "z3", 3) for side in sides[:-1])
        if not all(logic):
            continue
        native = check(code, "esbmc-bitwuzla", 7)
        if native is None:
            continue
        dead, = tactic_infeasible(suffix)
        unreachable = check(dead, "z3", 3)
        if unreachable is None:
            continue
        left = ProofNode(prefix, "consequence", (*logic, analytic, native), args)
        right = ProofNode(suffix, "infeasible", (unreachable,))
        tree = ProofTree(ProofNode(goal, "seq", (left, right), seq))
        if not audit_proof_tree(tree, expected_root=goal):
            raise ValueError("early-return prefix audit failed")
        path = folder / "proof-tree.json"
        path.write_bytes(tree.to_json().encode())
        return dict(verdict="PROVED", nodes=nodes, proof_tree=tree, proof_tree_path=str(path),
                    proof_tree_sha256=sha256_file(path), rounding_bound_hint=None)
    return dict(verdict="UNCLOSED", nodes=nodes, proof_tree=None)


def _parallel_results(pool, solve, jobs):
    """Copy tactic selection into each worker, with a private replay cache."""
    from veriplanner.kernel.audit import internal_replay_scope

    def isolated(job):
        with internal_replay_scope():
            return solve(job)

    futures = [pool.submit(copy_context().run, isolated, job) for job in jobs]
    return (future.result() for future in futures)


def _prove_premises(tasks, active, log_dir, deadline):
    """Check budget first, then certify independent leaves in deterministic order."""
    from veriplanner.backends.dispatch import verify_goal

    def solve(job):
        task, tool = job
        remaining = deadline - monotonic()
        if remaining <= 0:
            raise TimeoutError("error decomposition timed out")
        return verify_goal(task, tool, log_dir=log_dir, runner=active, timeout_s=remaining)

    nodes = []
    try:
        nodes.append(solve((tasks[0], "z3")))
        if nodes[0].verdict != "PROVED":
            return nodes, nodes[0].verdict
        jobs = list(zip(tasks[1:], ("gappa", "coq-interval", "coq-interval")))
        budget = getattr(active, "budget", None)
        if budget and budget.parallel_proofs and len(jobs) > 1:
            with ThreadPoolExecutor(max_workers=min(len(jobs), budget.max_slots)) as pool:
                nodes.extend(_parallel_results(pool, solve, jobs))
        else:
            for job in jobs:
                nodes.append(solve(job))
                if nodes[-1].verdict != "PROVED":
                    break
    except TimeoutError:
        return nodes, "TIMEOUT"
    return nodes, next((n.verdict for n in nodes if n.verdict != "PROVED"), "PROVED")


def _composition_evidence(task, folder, active, seconds):
    """Share an exact scalar theorem within a request, never the parent C claim."""
    from .coq_interval import audit_coq_task, execute_coq_interval

    def build(limit):
        outcome, diagnostic = execute_coq_interval(task, folder, active, limit)
        if outcome != "PROVED":
            return outcome, diagnostic, None
        audit_coq_task(task, folder, json.loads((folder / "execution.json").read_bytes()))
        files = {p.name: sha256_file(p) for p in folder.iterdir() if p.is_file()}
        return outcome, diagnostic, json.dumps(dict(directory=str(folder.resolve()), files=files))

    budget = getattr(active, "budget", None)
    try:
        result = (budget.shared("composition", task.source, seconds, build, lambda r: r[0] == "PROVED")
                  if budget else build(seconds))
    except TimeoutError as error:
        return "TIMEOUT", str(error), None
    # Deserialize a fresh receipt. The caller's normal audit rechecks hashes,
    # source and kernel commands, including on every cache hit.
    return result[0], result[1], json.loads(result[2]) if result[2] else None


_ABSOLUTE_BUDGETS = ("eps_rnd", "eps_approx", "eps_red")
_RELATIVE_BUDGETS = tuple(
    f"eps_{stage}_{kind}" for stage in ("rnd", "approx", "red") for kind in ("abs", "rel")
)
_EXPRESSIONS = ("exact_poly_expr", "ideal_red_expr")


def _error_arguments(action, arguments):
    """Use only data that can be frozen in a plan, never a supplied certificate."""
    if type(action) is not str or action not in ("error_decomp", "rel_error_decomp"):
        raise ValueError("unknown error composition rule")
    budgets = _ABSOLUTE_BUDGETS if action == "error_decomp" else _RELATIVE_BUDGETS
    if type(arguments) is not dict or any(
        type(k) is not str or k not in (*_EXPRESSIONS, *budgets) for k in arguments
    ):
        raise ValueError("unexpected error rule arguments")
    if action == "error_decomp" and not {"eps_rnd", "eps_approx"} <= arguments.keys():
        raise ValueError("absolute error requires static eps_rnd and eps_approx")
    args = {k: arguments.get(k) for k in _EXPRESSIONS}
    args.update({k: arguments.get(k, "0") for k in budgets})
    for key, value in args.items():
        if key in _EXPRESSIONS and value is None:
            continue
        if type(value) is not str or not value.strip():
            raise ValueError(f"expected a nonempty ACSL expression for {key}")
    return args


def error_premises(goal: DualExitGoal, action: str, arguments: dict) -> tuple[DualExitGoal, ...]:
    """Reconstruct budget, rounding, approximation and optional reduction in order."""
    from veriplanner.kernel.goals import DualExitGoal

    if type(goal) is not DualExitGoal or type(goal.at_entry) is not bool:
        raise ValueError("invalid error composition goal")
    args = _error_arguments(action, arguments)
    tactic = tactic_error_decomp if action == "error_decomp" else tactic_rel_error_decomp
    return tactic(goal, **args)


def _check_error_children(goal, action, arguments, children):
    """Check links to already accepted proofs. The proof checker audits their contents."""
    _check_premise_links(error_premises(goal, action, arguments), children)


def _check_premise_links(expected, children):
    """Match accepted children to ordered numerical subgoals before kernel composition."""
    from veriplanner.kernel.proof import ProofNode, Receipt, _goal_digest

    if type(children) is not tuple or len(children) != len(expected):
        raise ValueError("wrong number or type of error premises")
    for child, premise in zip(children, expected, strict=True):
        if (type(child) is not ProofNode or type(child.goal) is not type(premise)
                or child.goal != premise or child.goal.at_entry is not premise.at_entry
                or type(child.tactic) is not str or not child.tactic
                or type(child.children) is not tuple or type(child.arguments) is not dict):
            raise ValueError("error premises differ from the ordered subgoals")
        if child.tactic == "verify":
            receipt = child.receipt
            if (type(receipt) is not Receipt or receipt.verdict != "PROVED"
                    or receipt.goal_sha256 != _goal_digest(premise) or child.children
                    or child.arguments != {"tool": receipt.tool}):
                raise ValueError("unproved or mismatched error premise")
        elif (child.receipt is not None or not child.children
              or any(type(c) is not ProofNode for c in child.children)):
            raise ValueError("expected a composite subproof for the error premise")


def _check_error_receipt(goal, action, args, receipt):
    if (type(receipt) is not dict or set(receipt) != {"directory", "files"}
            or type(receipt["directory"]) is not str or not receipt_path(receipt["directory"]).is_absolute()
            or type(receipt["files"]) is not dict
            or not {"execution.json", "IntervalGoal.v", "IntervalGoal.vo"} <= receipt["files"].keys()):
        raise ValueError("malformed error composition receipt")
    make_task = _composition_task if action == "error_decomp" else _rel_composition_task
    try:
        _audit_composition(goal, args | {"composition": receipt}, make_task)
    except (OSError, TypeError, KeyError, IndexError, AttributeError, StopIteration) as exc:
        raise ValueError("invalid error composition evidence") from exc


def compose_error(
    goal: DualExitGoal, action: str, arguments: dict, children: tuple[ProofNode, ...],
    *, runner, log_dir, timeout_s: float,
) -> tuple[str, ProofNode | None, str]:
    """Run only the Coq composition certificate for these previously checked children."""
    from veriplanner.kernel.proof import ProofNode
    from veriplanner.support._c_source import output_path

    if type(timeout_s) not in (int, float) or not isfinite(timeout_s) or timeout_s < 0:
        raise ValueError("expected a finite nonnegative composition timeout")
    start = monotonic()
    _check_error_children(goal, action, arguments, children)
    args = _error_arguments(action, arguments)
    make_task = _composition_task if action == "error_decomp" else _rel_composition_task
    task = make_task(goal, args)
    folder = output_path(log_dir)
    remaining = timeout_s - (monotonic() - start)
    if remaining <= 0:
        return "TIMEOUT", None, "error composition timed out"
    folder.mkdir(parents=True, exist_ok=True)
    evidence = folder / ("compose-" + uuid4().hex)
    verdict, diagnostic, receipt = _composition_evidence(task, evidence, runner, remaining)
    if verdict != "PROVED":
        return verdict, None, diagnostic
    # The receipt can be a cache hit from a sibling action in this request.
    _check_error_receipt(goal, action, args, receipt)
    node = ProofNode(goal, action, children, args | {"composition": receipt})
    return verdict, node, diagnostic


def bind_error(
    goal: DualExitGoal, action: str, arguments: dict, children: tuple[ProofNode, ...], node: ProofNode,
) -> None:
    """Bind the rule instance and its scalar certificate offline, without solving leaves."""
    from veriplanner.kernel.proof import ProofNode

    _check_error_children(goal, action, arguments, children)
    if (type(node) is not ProofNode or type(node.goal) is not type(goal)
            or node.goal != goal or node.goal.at_entry is not goal.at_entry
            or node.tactic != action or node.receipt is not None or node.children != children
            or type(node.arguments) is not dict):
        raise ValueError("composition does not bind the selected goal, rule and subproofs")
    actual = node.arguments.copy()
    receipt = actual.pop("composition", None)
    args = _error_arguments(action, arguments)
    if _error_arguments(action, actual) != args:
        raise ValueError("error parameters differ from the selected route")
    _check_error_receipt(goal, action, args, receipt)


def verify_error_decomp(goal, *, exact_poly_expr=None, ideal_red_expr=None, eps_rnd=None,
                         eps_approx=None, eps_red="0", runner=None, log_dir=None, timeout_s=90):
    """Verify an absolute error decomposition and audit the recomposed tree."""
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.proof import ProofNode, ProofTree
    from veriplanner.runtime.docker_runner import NativeDockerRunner
    start = monotonic()
    active = runner if runner is not None else NativeDockerRunner()
    measured = None
    if eps_rnd is None:
        _,total,_ = _error_target(goal.return_post)
        reduction = _number(parse(eps_red))
        available = total-reduction
        if log_dir is not None and available>=0:
            try:
                trial = tactic_error_decomp(goal,exact_poly_expr=exact_poly_expr,ideal_red_expr=ideal_red_expr,
                                            eps_rnd=_literal(available),eps_approx="0",eps_red=eps_red)
            except Unsupported:
                if exact_poly_expr is None and ideal_red_expr is None and eps_approx is None and not reduction:
                    result = _verify_return_before_loops(goal, active, log_dir, start + timeout_s)
                    if result is not None:
                        result["total_s"] = monotonic() - start
                        return result
                raise
            measured = _query_rounding(trial[1],runner=active,folder=Path(log_dir)/("rounding-query-"+uuid4().hex),
                                       timeout=min(5,timeout_s/4))
        eps_rnd = _literal(measured if measured is not None and measured<=available else available*Fraction(7,8))
    if eps_approx is None:
        _,total,_ = _error_target(goal.return_post)
        eps_approx = _literal(total-_number(parse(eps_rnd))-_number(parse(eps_red)))
    args = dict(exact_poly_expr=exact_poly_expr,ideal_red_expr=ideal_red_expr,
                eps_rnd=eps_rnd,eps_approx=eps_approx,eps_red=eps_red)
    tasks = tactic_error_decomp(goal,**args)
    nodes, verdict = _prove_premises(tasks, active, log_dir, start + timeout_s)
    if verdict != "PROVED":
        return dict(verdict=verdict, nodes=nodes, proof_tree=None)
    folder = Path(log_dir) if log_dir is not None else Path(nodes[-1].receipt.directory).parent
    evidence = folder/("compose-"+uuid4().hex)
    seconds = timeout_s-(monotonic()-start)
    if seconds <= 0:
        return dict(verdict="TIMEOUT",nodes=nodes,proof_tree=None)
    outcome, diagnostic, receipt = _composition_evidence(_composition_task(goal,args),evidence,active,seconds)
    if outcome != "PROVED":
        return dict(verdict=outcome,nodes=nodes,proof_tree=None,diagnostic=diagnostic)
    tree=ProofTree(ProofNode(goal,"error_decomp",tuple(nodes),args | {"composition":receipt}))
    if not audit_proof_tree(tree,expected_root=goal):
        raise ValueError("error-decomposition audit failed")
    out=None
    if log_dir is not None:
        out=Path(log_dir)/("error-decomp-"+uuid4().hex+".json")
        out.write_bytes(tree.to_json().encode())
    return dict(verdict="PROVED",nodes=nodes,proof_tree=tree,proof_tree_path=str(out) if out else None,
                proof_tree_sha256=sha256_file(out) if out else None,total_s=monotonic()-start,
                rounding_bound_hint=str(measured) if measured is not None else None)


def verify_rel_error_decomp(goal, *, runner=None, log_dir, timeout_s=90, exact_poly_expr=None,
                            ideal_red_expr=None, eps_rnd_abs="0", eps_rnd_rel="0", eps_approx_abs="0",
                            eps_approx_rel="0", eps_red_abs="0", eps_red_rel="0"):
    """Return the checked ProofTree, or None if a proof fails or runs out of time."""
    from veriplanner.kernel.audit import audit_proof_tree
    from veriplanner.kernel.proof import ProofNode, ProofTree
    from veriplanner.runtime.docker_runner import NativeDockerRunner

    deadline = monotonic() + timeout_s
    args = dict(exact_poly_expr=exact_poly_expr, ideal_red_expr=ideal_red_expr,
                eps_rnd_abs=eps_rnd_abs, eps_rnd_rel=eps_rnd_rel, eps_approx_abs=eps_approx_abs,
                eps_approx_rel=eps_approx_rel, eps_red_abs=eps_red_abs, eps_red_rel=eps_red_rel)
    tasks = tactic_rel_error_decomp(goal, **args)
    active = runner if runner is not None else NativeDockerRunner()
    nodes, outcome = _prove_premises(tasks, active, log_dir, deadline)
    if outcome != "PROVED":
        return None
    for task, node in zip(tasks, nodes, strict=True):
        audit_proof_tree(ProofTree(node), expected_root=task)

    evidence = Path(log_dir).resolve() / ("rel-compose-" + uuid4().hex)
    remaining = deadline - monotonic()
    if remaining <= 0:
        return None
    verdict, _, receipt = _composition_evidence(_rel_composition_task(goal, args), evidence, active, remaining)
    if verdict != "PROVED":
        return None
    arguments = args | {"composition": receipt}
    audit_rel_composition(goal, arguments)
    return ProofTree(ProofNode(goal, "rel_error_decomp", tuple(nodes), arguments))
