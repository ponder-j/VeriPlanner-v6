"""Built-in CoqInterval strategies for frozen scalar statements."""
import re
from itertools import combinations
from types import MappingProxyType

from veriplanner.kernel.docker import asset
from veriplanner.support._c_source import Unsupported
from veriplanner.support._predicate import rename_free
from veriplanner.translators.coq import _atoms, _idents, _real_source, rational_coq
from veriplanner.translators.literals import _number


def _literal_rows(expr, names):
    if expr.op == "||":
        return all(_literal_rows(child, names) for child in expr.args)
    for atom in _atoms(expr):
        if atom.op != "==":
            return False
        a, b = atom.args
        literal = b if a.op in names and not a.args else a if b.op in names and not b.args else None
        if literal is None:
            return False
        try:
            _number(literal)
        except Unsupported:
            return False
    return True


_LOG_NONEXPANSIVE = r"""Lemma log_nonexpansive : forall a b : R,
  1 <= a -> 1 <= b -> Rabs (ln a - ln b) <= Rabs (a - b).
Proof.
  intros a b Ha Hb.
  assert (HD : forall c, Rmin b a <= c <= Rmax b a -> derivable_pt_lim ln c (/c)).
  { intros c Hc. apply derivable_pt_lim_ln.
    unfold Rmin in Hc. destruct (Rle_dec b a); lra. }
  destruct (MVT_abs ln Rinv b a HD) as [c [He Hc]].
  assert (Hc1 : 1 <= c).
  { unfold Rmin in Hc. destruct (Rle_dec b a); lra. }
  assert (Hi : 0 < /c) by (apply Rinv_0_lt_compat; lra).
  assert (Hi1 : /c <= 1).
  { apply (Rmult_le_reg_r c); [lra | rewrite Rinv_l by lra; lra]. }
  rewrite He, (Rabs_right (/c)) by lra.
  pose proof (Rabs_pos (a-b)).
  nra.
Qed."""


_ATAN_REDUCTION = r"""Lemma atan_reduction : forall x a : R,
  0 < 1 + a*x -> -PI/2 < atan x - atan a < PI/2 ->
  atan x = atan a + atan ((x-a)/(1+a*x)).
Proof.
  intros x a Hden Hangle.
  assert (Hx := atan_bound x). assert (Ha := atan_bound a).
  assert (Htan : tan (atan x - atan a) = (x-a)/(1+a*x)).
  { rewrite tan_minus.
    - rewrite !atan_right_inv. replace (x*a) with (a*x) by ring. reflexivity.
    - apply Rgt_not_eq, cos_gt_0; lra.
    - apply Rgt_not_eq, cos_gt_0; lra.
    - apply Rgt_not_eq, cos_gt_0; lra.
    - rewrite !atan_right_inv. intro He. nra. }
  rewrite <- Htan. rewrite atan_tan by (split; lra). ring.
Qed.

Lemma atan_nonnegative : forall x : R, 0 <= x -> 0 <= atan x.
Proof.
  intros x Hx. destruct (Req_dec x 0) as [-> | Hne].
  - rewrite atan_0. lra.
  - pose proof (atan_increasing 0 x). rewrite atan_0 in *. lra.
Qed.

Lemma atan_nonexpansive : forall a b : R, Rabs (atan a - atan b) <= Rabs (a-b).
Proof.
  intros a b.
  assert (HD : forall c, Rmin b a <= c <= Rmax b a ->
                 derivable_pt_lim atan c (/(1+c^2))).
  { intros. apply derivable_pt_lim_atan. }
  destruct (MVT_abs atan (fun c => /(1+c^2)) b a HD) as [c [He Hc]].
  assert (Hpos : 0 < 1+c^2) by nra.
  assert (Hi : 0 < /(1+c^2)) by (apply Rinv_0_lt_compat; exact Hpos).
  assert (Hi1 : /(1+c^2) <= 1).
  { apply (Rmult_le_reg_r (1+c^2)); [exact Hpos | rewrite Rinv_l by lra; nra]. }
  rewrite He, (Rabs_right (/(1+c^2))) by lra.
  pose proof (Rabs_pos (a-b)). nra.
Qed."""


def _atan_bridge(post, absolute_premises, names):
    if post.op != "<=" or post.args[0].op != r"\abs":
        return None
    delta = post.args[0].args[0]
    if delta.op != "-":
        return None
    lhs, rhs = delta.args
    if lhs.op != "+" or rhs.op != r"\atan" or any(a.op != r"\atan" for a in lhs.args):
        return None
    center, reduced = (a.args[0] for a in lhs.args)
    for p in absolute_premises:
        error = p.args[0].args[0]
        if error.op != "-" or error.args[0] != reduced or error.args[1].op != "/":
            continue
        a, r, x, q = (_real_source(e, names) for e in (center, reduced, rhs.args[0], error.args[1]))
        ratio = f"(({x}-{a})/(1+{a}*{x}))"
        return (
            f"solve [ replace (atan {x}) with (atan {a} + atan {ratio}) "
            f"by (symmetry; apply atan_reduction; [nra | pose proof (atan_bound {x}); "
            f"pose proof (atan_bound {a}); "
            f"first [ assert (0 <= atan {x}) by (apply atan_nonnegative; lra) | idtac ]; "
            f"first [ assert (0 <= atan {a}) by (apply atan_nonnegative; lra) | idtac ]; lra ]); "
            f"replace {ratio} with {q} by (field; first [nra | split; nra]); "
            f"replace (atan {a} + atan {r} - (atan {a} + atan {q})) with (atan {r} - atan {q}) by ring; "
            "eapply Rle_trans; [apply atan_nonexpansive | lra] ]"
        )
    return None


def _rounded_tail_triangle(post, absolute_premises, names, bounded_vars):
    if post.op != "<=" or post.args[0].op != r"\abs" or "vp_value" not in names:
        return None
    d = post.args[0].args[0]
    if d.op != "-":
        return None
    result, target = (_real_source(t, names) for t in d.args)
    if result != names["vp_value"]:
        return None
    errors = []
    for p in absolute_premises:
        delta = p.args[0].args[0]
        if delta.op != "-":
            continue
        a, b = (_real_source(t, names) for t in delta.args)
        try:
            errors.append((a, b, _number(p.args[1])))
        except Unsupported:
            continue
    for a, polynomial, rounding in errors:
        if a != result:
            continue
        try:
            remainder = _number(post.args[1]) - rounding
        except Unsupported:
            return None
        reduced, reduction = next(((a, e) for a, b, e in errors if b == target), (target, 0))
        if remainder < reduction:
            continue
        analysis = f"Rabs ({polynomial} - {reduced}) <= {rational_coq(remainder - reduction)}"
        variables = sorted(set(bounded_vars),
                           key=lambda v: (-len(re.findall(rf"\b{v}\b", analysis)), v))
        trial = ["lra", "interval with (i_prec 130)"]
        for v in variables:
            settings = f"i_taylor {v}, i_degree 28, i_prec 180"
            trial.extend((f"interval with ({settings})",
                          f"interval with (i_bisect {v}, i_depth 8, {settings})"))
        attempts = " | ".join(f"solve [ try subst; {t} ]" for t in trial)
        if reduced == target:
            return (f"solve [ assert ({analysis}) by (first [ {attempts} ]); "
                    f"replace ({result} - {target}) with (({result} - {polynomial}) + "
                    f"({polynomial} - {target})) by ring; "
                    f"eapply Rle_trans; [apply Rabs_triang | lra] ]")
        return (f"solve [ assert ({analysis}) by (first [ {attempts} ]); "
                f"assert (Hnear : Rabs ({polynomial} - {target}) <= {rational_coq(remainder)}) "
                f"by (replace ({polynomial} - {target}) with (({polynomial} - {reduced}) + "
                f"({reduced} - {target})) by ring; eapply Rle_trans; [apply Rabs_triang | lra]); "
                f"replace ({result} - {target}) with (({result} - {polynomial}) + "
                f"({polynomial} - {target})) by ring; "
                f"eapply Rle_trans; [apply Rabs_triang | lra] ]")
    return None


def _is_log_error(post):
    if post.op != "<=" or post.args[0].op != r"\abs":
        return False
    error = post.args[0].args[0]
    return error.op == "-" and all(a.op in (r"\log", r"\log1p") for a in error.args)


def _additive_names(expr):
    if expr.op == "+" and len(expr.args) == 2:
        return set().union(*(_additive_names(a) for a in expr.args))
    return set() if expr.args else {expr.op}


def _midpoints(pre, terms):
    lower, upper = {}, {}
    for atom in _atoms(pre):
        if atom.op not in ("<", "<=", ">", ">="):
            continue
        a, b = atom.args
        ordered = ((a, b, atom.op in ("<", "<=")), (b, a, atom.op in (">", ">=")))
        for symbol, literal, is_upper in ordered:
            if symbol.args or symbol.op not in terms:
                continue
            try:
                value = _number(literal)
            except Unsupported:
                continue
            target = terms[symbol.op]
            bounds, choose = (upper,min) if is_upper else (lower,max)
            bounds[target] = choose(bounds.get(target,value),value)
    return {v: (lower[v]+upper[v])/2 for v in lower.keys() & upper.keys() if lower[v] < upper[v]}


_ARCHIVED_EXP_ASSEMBLE = (
    "solve [ match goal with "
    "| Hred : Rabs (?r + ?p - ?x) <= _, "
    "Hpoly : Rabs (?tmp - (?t + (exp ?r - 1))) <= _, "
    "Htable : Rabs (?scale * (1 + ?t) - exp ?p) <= _, "
    "Hout : Rabs (?v - (?scale + ?scale * ?tmp)) <= _ "
    "|- Rabs (?v - exp ?x) <= _ => "
    "apply (exp_assembly x p r t scale tmp v); "
    "first [ assumption | apply Rabs_le; lra | split; lra | lra | interval ] end ]"
)

_EXP_ASSEMBLY_LEMMA = r"""Lemma assembly_exp_difference : forall x y L : R,
  exp x <= L -> exp y <= L ->
  Rabs (exp x - exp y) <= L * Rabs (x-y).
Proof.
  intros x y L Hx Hy.
  assert (Hd : forall z, Rmin y x <= z <= Rmax y x ->
      derivable_pt_lim exp z (exp z)).
  { intros. apply derivable_pt_lim_exp. }
  destruct (MVT_abs exp exp y x Hd) as [z [He Hz]].
  assert (Hbound : exp z <= L).
  { assert (Hmax : forall u, z <= u -> exp z <= exp u).
    { intros u Hu. destruct (Rlt_dec z u) as [H|H].
      - left. now apply exp_increasing.
      - assert (z = u) by lra. subst. lra. }
    unfold Rmax in Hz. destruct (Rle_dec y x).
    - apply Rle_trans with (r2 := exp x); [apply Hmax; lra | exact Hx].
    - apply Rle_trans with (r2 := exp y); [apply Hmax; lra | exact Hy]. }
  rewrite He, (Rabs_right (exp z)) by (pose proof (exp_pos z); lra).
  apply Rmult_le_compat_r; [apply Rabs_pos | exact Hbound].
Qed.

Lemma assembly_exp_bound : forall x p r t s tmp actual er ep et eo S T E M L total : R,
  Rabs (r+p-x) <= er ->
  Rabs (tmp-(t+(exp r-1))) <= ep ->
  Rabs (s*(1+t)-exp p) <= et ->
  Rabs (actual-(s+s*tmp)) <= eo ->
  0 <= s <= S -> Rabs t <= T ->
  exp r <= E -> Rabs (exp r-1) <= M ->
  exp (x+er) <= L ->
  eo + S*(ep+T*M) + E*et + L*er <= total ->
  Rabs (actual-exp x) <= total.
Proof.
  intros x p r t s tmp actual er ep et eo S T E M L total
    Hred Hpoly Htable Hout Hs Ht HE HM HL Htotal.
  set (a := s+s*tmp).
  set (b := s*(1+t)*exp r).
  set (d := exp p*exp r).
  assert (Hab : Rabs (a-b) <= S*(ep+T*M)).
  { replace (a-b) with (s*((tmp-(t+(exp r-1))) + -(t*(exp r-1))))
      by (unfold a,b; ring).
    rewrite Rabs_mult, (Rabs_right s) by lra.
    apply Rmult_le_compat; try (apply Rabs_pos || lra).
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp, Rabs_mult.
    apply Rplus_le_compat; [exact Hpoly |].
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Hbd : Rabs (b-d) <= E*et).
  { replace (b-d) with (exp r*(s*(1+t)-exp p)) by (unfold b,d; ring).
    rewrite Rabs_mult, (Rabs_right (exp r)) by (pose proof (exp_pos r); lra).
    apply Rmult_le_compat; try apply Rabs_pos; try (left; apply exp_pos); assumption. }
  assert (Hdx : Rabs (d-exp x) <= L*er).
  { assert (Hmax : forall u, u <= x+er -> exp u <= L).
    { intros u Hu. apply Rle_lt_or_eq_dec in Hu. destruct Hu as [Hu| ->].
      - apply Rle_trans with (r2 := exp (x+er)).
        + left. now apply exp_increasing.
        + exact HL.
      - exact HL. }
    unfold d. rewrite <- exp_plus.
    pose proof (Rabs_pos (r+p-x)) as Hnonnegative.
    assert (Harg : r+p-x <= er).
    { unfold Rabs in Hred. destruct (Rcase_abs (r+p-x)); lra. }
    pose proof (exp_pos (x+er)) as Hpositive.
    apply Rle_trans with (r2 := L * Rabs (p+r-x)).
    - apply assembly_exp_difference; apply Hmax; lra.
    - apply Rmult_le_compat_l; [lra |].
      replace (p+r-x) with (r+p-x) by ring. exact Hred. }
  change (Rabs (actual-a) <= eo) in Hout.
  replace (actual-exp x) with ((actual-a)+((a-b)+((b-d)+(d-exp x)))) by ring.
  pose proof (Rabs_triang (actual-a) ((a-b)+((b-d)+(d-exp x)))).
  pose proof (Rabs_triang (a-b) ((b-d)+(d-exp x))).
  pose proof (Rabs_triang (b-d) (d-exp x)).
  lra.
Qed."""

_EXP_ASSEMBLE = r"""solve [
  match goal with
  | Hred : Rabs (?r + ?p - ?x) <= ?er,
    Hpoly : Rabs (?tmp - (?t + (exp ?r - 1))) <= ?ep,
    Htable : Rabs (?s * (1 + ?t) - exp ?p) <= ?et,
    Hout : Rabs (?v - (?s + ?s * ?tmp)) <= ?eo,
    Hs : ?s <= ?S, Ht : Rabs ?t <= ?T
    |- Rabs (?v - exp ?x) <= ?total =>
    interval_intro (exp r) as EB;
    interval_intro (Rabs (exp r - 1)) as MB;
    interval_intro (exp (x+er)) as LB;
    lazymatch type of EB with _ <= _ <= ?E =>
    lazymatch type of MB with _ <= _ <= ?M =>
    lazymatch type of LB with _ <= _ <= ?L =>
      apply (assembly_exp_bound x p r t s tmp v er ep et eo S T E M L total);
      first [assumption | split; lra | lra | interval with (i_prec 130)]
    end end end
  end ]"""


def _additive_assembly(post, premises, names):
    """Compose an explicit chain of bounded differences."""
    if post.op != "<=" or post.args[0].op != r"\abs":
        return None
    delta = post.args[0].args[0]
    if delta.op != "-":
        return None
    source, target = (_real_source(e, names) for e in delta.args)
    edges = {}
    for premise in premises:
        error = premise.args[0].args[0]
        if error.op == "-":
            left, right = (_real_source(e, names) for e in error.args)
            edges.setdefault(left, []).append(right)
    queue = [(source,)]
    seen = {source}
    for path in queue:
        if path[-1] == target:
            break
        for term in edges.get(path[-1], ()):
            if term not in seen:
                seen.add(term)
                queue.append((*path, term))
    if path[-1] == target and len(path) >= 3:
        steps = [f"({a} - {b})" for a, b in zip(path, path[1:])]
    else:
        # Additive table assembly can have independent output, local
        # polynomial, table and reduction errors rather than a chain.
        def summands(expr, weights, sign=1):
            if expr.op in ("+", "-") and len(expr.args) == 2:
                summands(expr.args[0], weights, sign)
                summands(expr.args[1], weights, sign if expr.op == "+" else -sign)
            else:
                term = _real_source(expr, names)
                if term != "0":
                    weights[term] = weights.get(term, 0) + sign

        def signature(expressions):
            weights = {}
            for expr in expressions:
                summands(expr, weights)
            return {term: weight for term, weight in weights.items() if weight}

        errors = [p.args[0].args[0] for p in premises[:8]]
        intended = signature([delta])
        matched = next((group for size in range(2, min(5, len(errors)+1))
                        for group in combinations(errors, size) if signature(group) == intended), ())
        if not matched:
            return None
        steps = [_real_source(e, names) for e in matched]
    suffix = steps[-1]
    triangles = []
    for step in reversed(steps[:-1]):
        triangles.append(f"pose proof (Rabs_triang {step} {suffix})")
        suffix = f"({step} + {suffix})"
    return (f"solve [ replace ({source} - {target}) with {suffix} by ring; "
            + "; ".join(triangles) + "; lra ]")


def _scaled_absolute(post, premises, names):
    """Transfer an error bound through a constant change of coordinates."""
    if post.op != "<=" or post.args[0].op != r"\abs":
        return ()
    delta = post.args[0].args[0]
    if delta.op != "-":
        return ()
    reduced = delta.args[0]
    if reduced.op != "+" or reduced.args[0].op != "*":
        return ()
    factor = reduced.args[0].args[1]
    if _idents(factor) & names.keys():
        return ()
    target = _real_source(delta, names)
    constant = _real_source(factor, names)
    try:
        total = _number(post.args[1])
    except Unsupported:
        return ()
    tactics = []
    for premise in premises:
        try:
            error = _number(premise.args[1])
        except Unsupported:
            continue
        original = _real_source(premise.args[0].args[0], names)
        if error == 0 and total >= 0:
            finish = (f"assert (Hzero : Rabs {original} = 0) by (pose proof (Rabs_pos {original}); lra); "
                      "rewrite Hzero; ring_simplify; lra")
        elif error > 0 and total >= 0:
            cap, bound = map(rational_coq, (total / error, error))
            finish = (f"apply Rle_trans with (r2 := {bound} * {cap}); "
                      f"[ apply Rmult_le_compat; try apply Rabs_pos; "
                      f"first [ assumption | interval with (i_prec 130) ] | lra ]")
        else:
            continue
        tactics.append(f"solve [ replace {target} with ({original} * {constant}) by ring; "
                       f"rewrite Rabs_mult; {finish} ]")
    return tactics

_ADAPTIVE_PROFILES = MappingProxyType({
    "light": (8, 12, 96),
    "fast": None,
    "taylor": (24, 0, 180),
    "bisect": (32, 9, 192),
    "deep": (40, 13, 256),
})


def _default_plan(statement, *, legacy_tactics=False, bisect_reduced=False, split_midpoint=True,
                  profile=None, analytic_extensions=True, archived_exp=False):
    pre, post = statement.pre, statement.post
    bounded_vars, terms, used = statement.bounded_vars, statement.terms, statement.used
    rounded, conclusion = statement.rounded, statement.conclusion
    tactics = ["lra", "nra", "interval", "interval with (i_prec 130)"]
    lemmas = []
    absolute_premises = [a for a in _atoms(pre) if a.op == "<=" and a.args[0].op == r"\abs"]
    if not legacy_tactics and not archived_exp:
        tactics[:0] = _scaled_absolute(post, absolute_premises, terms)
    absolute_premise = bool(absolute_premises)
    if rounded or absolute_premise and not legacy_tactics:
        tactics.insert(0, "solve [ repeat match goal with H : Rabs ?v <= _ |- _ => "
                          "unfold Rabs in H; destruct (Rcase_abs v) in H end; "
                          "repeat split; try apply Rabs_le; repeat split; lra ]")
    if not legacy_tactics and len(absolute_premises) >= 3:
        tactics.insert(1, "solve [ repeat match goal with H : Rabs ?v <= _ |- _ => "
                          "unfold Rabs in H; destruct (Rcase_abs v) in H end; "
                          "repeat split; try apply Rabs_le; repeat split; first [ lra | nra ] ]")
    if (not legacy_tactics and len(absolute_premises) >= 4 and post.op == "<="
            and post.args[0].op == r"\abs" and post.args[0].args[0].op == "-"
            and post.args[0].args[0].args[1].op in (r"\exp", r"\exp2")):
        if archived_exp:
            if post.args[0].args[0].args[1].op == r"\exp":
                lemmas.append(asset("proofs/FloatExpAssembly.v").read_text(encoding="utf-8"))
                tactics.insert(0, _ARCHIVED_EXP_ASSEMBLE)
        else:
            lemmas.append(_EXP_ASSEMBLY_LEMMA)
            tactics.insert(0, _EXP_ASSEMBLE)
    if not archived_exp and not legacy_tactics and len(absolute_premises) >= 2:
        if additive := _additive_assembly(post, absolute_premises, terms):
            tactics.insert(0, additive)
    if not legacy_tactics and post.op in ("<=",">=","&&"):
        for a in absolute_premises:
            delta = a.args[0].args[0]
            if delta.op!="-":
                continue
            subject = delta.args[0]
            if subject.op=="(real)":
                subject=subject.args[0]
            if not subject.args and subject.op in used:
                model = _real_source(delta.args[1],terms)
                tactics.append(f"solve [ interval_intro {model} as bound; "
                               "repeat match goal with H : Rabs ?v <= _ |- _ => "
                               "unfold Rabs in H; destruct (Rcase_abs v) in H end; "
                               "repeat split; lra ]")
    table_only = not legacy_tactics and not archived_exp and pre.op == "||" and _literal_rows(pre, terms)
    if not legacy_tactics and any(a.op=="||" for a in _atoms(pre)):
        split_cases = (r"solve [ repeat match goal with H : _ \/ _ |- _ => destruct H end; "
                       r"repeat match goal with H : _ /\ _ |- _ => destruct H end; subst; ")
        if not archived_exp and post.op == "&&":
            tactics.insert(0, split_cases + r"repeat match goal with |- _ /\ _ => split end; "
                             r"first [ lra | interval with (i_prec 130) ] ]")
        else:
            tactics.insert(0, split_cases + r"interval with (i_prec 130) ]")
    if table_only:
        table_tactic = tactics[0]
    if not legacy_tactics and _is_log_error(post):
        lemmas.append(_LOG_NONEXPANSIVE)
        tactics.insert(0, "solve [ eapply Rle_trans; [apply log_nonexpansive; lra | lra] ]")
    if analytic_extensions and not legacy_tactics and (atan := _atan_bridge(post, absolute_premises, terms)):
        lemmas.append(_ATAN_REDUCTION)
        tactics.insert(0, atan)
    if analytic_extensions and not legacy_tactics and (
            triangle := _rounded_tail_triangle(post, absolute_premises, terms, bounded_vars)):
        tactics.insert(0, triangle)
    if (not legacy_tactics and len(absolute_premises)>=2 and post.op=="<=" and post.args[0].op==r"\abs"
            and any(a.args[0]!=post.args[0] and a.args[1]==post.args[1] for a in absolute_premises)):
        tactics.insert(0,"solve [ match goal with H : Rabs ?previous <= ?bound "
                         "|- Rabs ?current <= ?bound => replace current with previous by ring; exact H end ]")
    if not legacy_tactics and post.op == "<=" and post.args[0].op == r"\abs":
        error = post.args[0].args[0]
        if error.op == "-" and len(error.args) == 2:
            left,right = map(_additive_names,error.args)
            shared = sorted((left & right) & used)
            if shared:
                reduced = rename_free(error,{n:"0" for n in shared})
                target = _real_source(reduced,terms)
                variables = dict.fromkeys(terms[n] for n in sorted(_idents(reduced) & used)
                                          if terms[n] in bounded_vars)
                integrations = [f"interval with (i_taylor {v}, i_degree 20, i_prec 180)" for v in variables]
                attempts = " | ".join(["interval with (i_prec 130)",*integrations])
                tactics.insert(0,f"solve [ replace {_real_source(error,terms)} with {target} by ring; "
                                 f"first [ {attempts} ] ]")
    bindings = [a for a in _atoms(pre) if a.op == "==" and any(t.op in terms for t in a.args)
                and a.args[0] != a.args[1]]
    if not legacy_tactics and bindings:
        tactics.append("solve [ subst; first [ lra | nra | interval with (i_prec 130) ] ]")
        if len(bindings) >= 2:
            for v in dict.fromkeys(bounded_vars):
                tactics.append(f"solve [ subst; interval with (i_taylor {v}, i_degree 24, i_prec 180, i_depth 8) ]")
        if bisect_reduced:
            focus = sorted(set(bounded_vars),
                           key=lambda v: (-len(re.findall(rf"\b{v}\b", conclusion)), v))
            midpoint = _midpoints(pre,terms)
            centers = [v for v in focus if v in midpoint and re.search(rf"\b{v}\b",conclusion)]
            if split_midpoint and centers:
                target = centers[0]
                point = rational_coq(midpoint[target])
                attempts = " | ".join(f"interval with (i_taylor {v}, i_degree 24, i_prec 180)"
                                     for v in focus if v in midpoint)
                tactics.insert(0, f"solve [ destruct (Rle_dec {target} {point}) as [left_half|right_half]; "
                               f"[ | assert ({point} <= {target}) by lra ]; "
                               f"subst; first [ {attempts} ] ]")
            for v in focus:
                if re.search(rf"\b{v}\b", conclusion):
                    tactics.append(f"solve [ subst; interval with (i_bisect {v}, i_taylor {v}, "
                                   "i_degree 20, i_depth 8, i_prec 160) ]")
        if absolute_premise and not rounded:
            focus = sorted(set(bounded_vars), key=lambda v:(-len(re.findall(rf"\b{v}\b", conclusion)),v))
            for v in focus:
                if re.search(rf"\b{v}\b", conclusion):
                    tactics.append(f"solve [ subst; interval with (i_bisect {v}, i_taylor {v}, "
                                   "i_degree 14, i_depth 10, i_prec 130) ]")
    if profile is None:
        for v in dict.fromkeys(bounded_vars):
            if not legacy_tactics:
                tactics.append(f"interval with (i_taylor {v}, i_degree 20, i_prec 180, i_depth 5)")
            tactics.append(f"interval with (i_bisect_taylor {v} 8, i_prec 100, i_depth 14)")
            tactics.append(f"interval with (i_bisect {v}, i_prec 128, i_depth 18)")
    else:
        settings = _ADAPTIVE_PROFILES[profile]
        if legacy_tactics or bisect_reduced or not split_midpoint:
            raise ValueError("adaptive profiles have a single canonical lowering")
        # Substitution can eliminate either side of an equality. Try every
        # bounded representative referenced by the conclusion.
        focus = sorted(set(bounded_vars),
                       key=lambda v: (-len(re.findall(rf"\b{v}\b", conclusion)), v))
        tactics = [t for t in tactics if not t.startswith("solve [ subst; interval")]
        if settings is not None:
            degree, depth, precision = settings
            specialized, attempts = [], []
            for v in focus:
                opts = f"i_taylor {v}, i_degree {degree}, i_prec {precision}"
                bisect = f"i_bisect {v}, i_depth {depth}, " if profile != "taylor" else ""
                attempt = f"interval with ({bisect}{opts})"
                if bindings:
                    specialized.append(f"solve [ subst; {attempt} ]")
                if re.search(rf"\b{v}\b", conclusion):
                    attempts.append(f"solve [ {attempt} ]")
            tactics = [*specialized, *attempts, *tactics]
    if table_only:
        tactics = [table_tactic]
    profiles = []
    if profile is None and bisect_reduced and split_midpoint and not legacy_tactics and not table_only:
        profiles = list(_ADAPTIVE_PROFILES)
        # Numerical cores have a single bounded axis and an absolute error
        # target. Keep the inexpensive algebraic route first on other goals.
        if len(set(bounded_vars)) != 1 or not any(f in post.text for f in (r"\tanh(", r"\atan(", r"\exp(")):
            profiles.remove("light")
            profiles.insert(1, "light")
    return lemmas, tactics, profiles


def prefer_bisection(goal, statement):
    """Try bounded subdivision on single-variable analytic targets."""
    functions = (r"\atan(", r"\tanh(")
    return (len(set(statement.terms.values())) == 1 and "v0" in statement.terms.values()
            and any(f in goal.normal_post for f in functions)
            and not any(f in goal.pre for f in functions))


def render_coq(statement, recipe=None, *, bisect_first=False, **options):
    """Render only approved proof bodies. Every profile proves the same declaration."""
    profile = getattr(recipe, "profile", None)
    if recipe is None or profile is not None:
        if profile is not None:
            recipe.validate("coq-interval")
            if (options.get("profile") not in (None, profile)
                    or options.get("legacy_tactics") or options.get("archived_exp")
                    or not options.get("split_midpoint", True)
                    or not options.get("analytic_extensions", True)):
                raise ValueError("explicit CoqInterval profiles have fixed settings")
            # verify_goal requests adaptive attempts by default. A selected
            # profile gets exactly the corresponding script and no retry list.
            options = {"profile": profile}
        lemmas, tactics, profiles = _default_plan(statement, **options)
        if bisect_first:
            tactics.insert(0, "solve [ interval with (i_bisect v0, i_depth 8) ]")
        stamp = "" if recipe is None else f"(* {recipe.stamp} *) "
    else:
        lemmas, profiles = [], []
        tactics = [f"solve [ {step} ]" for step in recipe.steps]
        stamp = f"(* {recipe.stamp} *) "
    proof = "Proof. intros. " + stamp
    # Split a known number of explicit domain conditions without unfolding
    # user conjunctions. A failed side goal must leave this branch unclosed.
    proof += ("split. { intros. first [ solve [lra] | solve [nra] | "
              "solve [interval with (i_prec 130)] | solve [apply Rgt_not_eq; interval] ]. } "
              * len(statement.domains))
    if statement.guarded_premises:
        proof += "intros. "
    proof += "first [ " + " | ".join(tactics) + " ]. Qed."
    return "\n".join((
        "Require Import Reals Psatz Interval.Tactic.",
        "Open Scope R_scope.",
        *lemmas,
        statement.declaration,
        proof,
        "",
    )), profiles
