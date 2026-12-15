"""Checked binary64 binade premises, table and composition certificates."""

from __future__ import annotations

import json
import math
import struct
from dataclasses import asdict, replace
from decimal import Decimal, localcontext
from fractions import Fraction
from time import perf_counter
from uuid import uuid4

from pycparser import c_ast as C

from veriplanner.ir import sha256_file
from veriplanner.kernel.goals import _conjunction, _names, _top_decls
from veriplanner.kernel.proof import ProofNode
from veriplanner.kernel.rules import (
    _logic,
    tactic_frame_normal,
    tactic_frame_return,
    tactic_observe_normal,
    tactic_seq,
)
from veriplanner.runtime.evidence import receipt_path
from veriplanner.support._c_source import (
    _TYPES,
    Unsupported,
    output_path,
)
from veriplanner.support._predicate import Expr, parse, rename_free
from veriplanner.translators.coq import rational_coq
from veriplanner.translators.literals import _number

from .binade_layout import static_binade_plan
from .coq_error_compose import (
    _between,
    _literal,
    _rel_error_target,
)
from .coq_interval import CoqTask, audit_coq_task, execute_coq_interval
from .floating_cases import _disjunction, _literal_intervals
from .musl_prep import walk
from .table_spec import (
    TableCertificate,
    _table_object,
    audit_table_spec,
    packed_table_entry,
    packed_table_word,
    scalar_table_entry,
    verify_table_spec,
)


def _bounds(name, lo, hi):
    return f"{_literal(lo)} <= {name} <= {_literal(hi)}"


def _finite(name):
    return rf"\is_finite({name})"


def _interval(expression, values):
    return _bounds(expression, min(values), max(values))


def _binary64_upper(value):
    rounded = float(value)
    return Fraction(math.nextafter(rounded, math.inf) if rounded < value else rounded)


def _layout_read(prefix, layout):
    """Select the table identified by the layout, independent of array order."""
    for read in walk(prefix._unit.function.ast.body):
        if isinstance(read, C.ArrayRef):
            try:
                name, fields = _table_object(prefix._unit, read)
            except Unsupported:
                continue
            if ".".join((name, *fields)) == layout.table:
                return read
    raise Unsupported("no source table read at the binade cut")


def _word_observation(prefix, layout, scale, machine):
    """Observe the actual binary64 representation at the C cut on normal exit."""
    read = _layout_read(prefix, layout)
    word = "binade_vp_bits"
    if word in _names(prefix.body + prefix.context) or word in dict(prefix.parameters):
        raise Unsupported("binade observation would shadow a C binding")
    body = prefix.body + f"\nunion {{ double d; unsigned long u; }} {word}_view = {{ .d = {scale} }};"
    if word + "_view" in _names(prefix.body + prefix.context) | dict(prefix.parameters).keys():
        raise Unsupported("binade observation would shadow a union")
    body += f"\nunsigned long {word} = {word}_view.u;"
    for name, expression in layout.observations:
        body += f"\nlong {name} = {expression};"
    # Addition is mathematical here. In particular, wrapping across zero
    # or the sign bit cannot be certified as a normal exponent shift.
    rows = []
    for i in range(layout.size):
        if layout.packed:
            bits = (packed_table_word(prefix._unit, read, i) + layout.bias * i) % (1 << 64)
        else:
            value, _ = scalar_table_entry(prefix._unit, read, i)
            (bits,) = struct.unpack(">Q", struct.pack(">d", float(value)))
        e = bits >> 52
        if not 1 <= e <= 2046:
            raise Unsupported("symbolic scaling needs positive normal table seeds")
        shift = f"({layout.exponent} + {layout.downshift})" if layout.downshift else layout.exponent
        rows.append(
            _conjunction(
                [
                    f"{layout.index} == {i}",
                    f"{word} == {bits} + {1 << 52} * {shift}",
                    _bounds(shift, 1 - e, 2046 - e),
                ]
            )
        )
    return replace(
        prefix, body=body, normal_post=_conjunction([machine, _disjunction(rows)]), return_post=r"\false"
    )


def _split_reduction(plan):
    """Recognize a two-part dyadic reduction and telescope the four RN errors.

    The *only* accepted shape is RN(RN(x - RN(q*hi)) - RN(q*lo)).
    The exact constants must sum to the grid in the assembled theorem.
    """

    def operands(term, op):
        if (
            term.op != r"\round_double"
            or len(term.args) != 2
            or term.args[0] != Expr(r"\NearestEven")
            or term.args[1].op != op
            or len(term.args[1].args) != 2
        ):
            raise Unsupported("expected a rounded binary operation")
        return term.args[1].args

    def error(term):
        return f"({term.text} - {term.args[1].text})"

    model = plan["model"]
    try:
        first, low = operands(model, "-")
        x, high = operands(first, "-")
        q, hi = operands(high, "*")
        q2, lo = operands(low, "*")
        if (
            x != parse(plan["coordinate"])
            or q != Expr(plan["quotient"])
            or q2 != q
            or _number(hi) + _number(lo) != plan["step"]
        ):
            return None
    except Unsupported:
        return None
    return (
        f"(({plan['reduced']} - {model.text}) + {error(model)} + {error(first)}"
        f" - {error(high)} - {error(low)})"
    )


def _reduction_lemmas(n, step):
    """The index equation proves the lattice. The residual identity is exact."""
    return rf"""Lemma quotient_lattice : forall (q : R) (k i : Z),
 q = {n} * IZR k + IZR i -> exists m : Z, q = IZR m.
Proof. intros q k i Q. exists ({n}*k+i)%Z. rewrite plus_IZR, mult_IZR. exact Q. Qed.
Lemma split_grid_error : forall x q hi lo r y s a b : R,
 hi + lo = {step} ->
 (r-y) + (y-(s-b)) + (s-(x-a)) - (a-q*hi) - (b-q*lo)
 = r - (x-q*{step}).
Proof. intros x q hi lo r y s a b Gd. rewrite <- Gd. ring. Qed.
"""


def _reduced_range(xmax, qmax, multiplier, high, low, step, radius):
    """Bridge the machine truncation interval and the reduced argument."""
    xlim, qlim, c, hi, lo, grid, rad = map(
        rational_coq, (xmax, qmax, multiplier, high, low, step, radius)
    )
    return rf"""Lemma reduced_range : forall x q r : R,
 -{xlim} <= x <= {xlim} -> -{qlim} <= q <= {qlim} ->
 q-1 <= rn (x*{c}) <= q+1 ->
 r = rn (rn (x-rn (q*{hi})) - rn (q*{lo})) ->
 -{rad} <= r <= {rad}.
Proof.
 intros x q r X Q K R.
 destruct (rounding (x*{c})) as [dc [tc [Dc [Tc Cc]]]].
 destruct (rounding (q*{hi})) as [da [ta [Da [Ta A]]]].
 destruct (rounding (q*{lo})) as [db [tb [Db [Tb B]]]].
 destruct (rounding (x-rn (q*{hi}))) as [ds [ts [Ds [Ts S]]]].
 destruct (rounding (rn (x-rn (q*{hi}))-rn (q*{lo}))) as [dr [tr [Dr [Tr T]]]].
 set (w := rn (x*{c}) - q).
 assert (W : -1 <= w <= 1) by (unfold w; lra).
 assert (Eq : r = (x*(1-{c}*{grid}) + (w-x*{c}*dc-tc)*{grid}
   - q*{hi}*da - ta + (x-q*{hi}*(1+da)-ta)*ds + ts - q*{lo}*db - tb)*(1+dr)+tr).
 {{ unfold w. rewrite R,T,S,A,B,Cc. field. }}
 rewrite Eq. clearbody w. destruct W,X,Q,Dc,Tc,Da,Ta,Db,Tb,Ds,Ts,Dr,Tr.
 split; interval with (i_prec 160).
Qed.
"""


def _correction_guard(xmax, step, radius, eps, last, cap):
    tail = rational_coq(xmax - last * step + eps)
    xlim, grid, rad, tol, limit = map(rational_coq, (xmax, step, radius, eps, cap))
    return rf"""Lemma correction_guard : forall x q r y : R,
 x <= {xlim} -> -{rad} <= r <= {rad} ->
 Rabs (r-(x-q*{grid})) <= {tol} ->
 Rabs (y-(exp r-1)) <= {tol} ->
 -(1/32) <= y <= 1/32 /\ (q = {last} -> y <= {limit}).
Proof.
 intros x q r y X [L H] D Y. apply Rabs_le_inv in D,Y.
 split.
 - assert (97/100 <= exp r <= 103/100) by (split; interval with (i_prec 160)). lra.
 - intro K. assert (U : r <= {tail}) by lra.
   assert (E : exp r <= {limit}+1-{tol}) by (clear H; interval with (i_prec 160)). lra.
Qed.
"""


def _downshift_guard(shift, upper, absolute, relative):
    """Check the exact scale identity and the half-minsub final rounding."""
    top, absolute, relative = map(rational_coq, (upper, absolute, relative))
    return rf"""Lemma exponent_offset : forall k : Z,
 bpow radix2 (k+{shift}) = bpow radix2 k * {2**shift}.
Proof. intro k. rewrite bpow_plus. reflexivity. Qed.
Lemma gradual_rounding : forall a x:R,
 x <= {top} -> Rabs(a - exp(1*x)) <= 0 + {relative} * Rabs(exp(1*x)) ->
 Rabs(rn a - exp(1*x)) <= {absolute} + {relative} * Rabs(exp(1*x)).
Proof.
 intros a x X E.
 assert (Small : Rabs a < bpow radix2 ((-1074)+53)).
 {{ pose proof (exp_le (1*x) {top} ltac:(lra)) as M.
    assert (Positive : 0 < exp(1*x)) by apply exp_pos.
    rewrite (Rabs_right (exp _)) in E by lra.
    assert (ExpBound : exp({top}) < 3/{2**1023}) by interval with (i_prec 160).
    change (Rabs a < /{2**1021}). apply Rabs_lt. apply Rabs_le_inv in E. split; lra. }}
 pose proof (@error_le_half_ulp radix2 (FLT_exp (-1074) 53)
             (@FLT_exp_valid (-1074) 53 ltac:(unfold Prec_gt_0; lia)) (fun z => negb (Z.even z)) a) as H.
 rewrite (@ulp_FLT_small radix2 (-1074) 53 ltac:(unfold Prec_gt_0; lia) a Small) in H.
 change (Rabs (rn a - a) <= /2 * /{2**1074}) in H.
 replace (rn a - exp(1*x)) with ((rn a-a)+(a-exp(1*x))) by ring.
 eapply Rle_trans; [apply Rabs_triang|]. lra.
Qed.
"""


def _edge_guard(goal, plan, types, radius, eps, absolute, relative):
    """Build machine observations and Coq implications at either exponent edge."""
    layout = plan["binade"]
    if (
        (layout.k_max != 1023 and not layout.downshift)
        or not layout.packed
        or plan["mode"] != "add"
        or plan["logarithm"]
        or radius > Fraction(1, 40)
    ):
        return None
    x, q, s, y = (plan[k] for k in ("coordinate", "quotient", "scale", "tmp"))
    param = next((name for name, snap in goal.entry_snapshots.items() if x == snap), None)
    lower, upper = _literal_intervals(goal.pre)
    if param not in lower or param not in upper:
        return None
    xmax = _binary64_upper(max(abs(lower[param][0]), abs(upper[param][0])))
    qmax = max(map(abs, plan["q_values"]))
    cell = next(
        (
            d.init.expr.name
            for _, d in goal._unit.statements
            if isinstance(d, C.Decl)
            and d.name == q
            and isinstance(d.init, C.Cast)
            and isinstance(d.init.expr, C.ID)
        ),
        None,
    )
    if types.get(cell) not in ("int", "int32_t"):
        return None
    coefficient = Fraction(float(1 / plan["step"]))
    mult = rf"\round_double(\NearestEven, {x} * {_literal(coefficient)})"
    relations = [
        _bounds(x, -xmax, xmax),
        f"{q} == {cell}",
        f"({cell}-1) <= {mult}",
        f"{mult} <= ({cell}+1)",
    ]
    first, low = plan["model"].args[1].args
    high = first.args[1].args[1]
    lemmas = _reduced_range(
        xmax,
        qmax,
        coefficient,
        _number(high.args[1].args[1]),
        _number(low.args[1].args[1]),
        plan["step"],
        radius,
    )
    if layout.downshift:
        top = _binary64_upper(upper[param][0])
        relations.append(f"{x} <= {_literal(top)}")
        return (
            _conjunction(relations),
            None,
            lemmas + _downshift_guard(layout.downshift, top, absolute, relative),
        )
    last = layout.size * (layout.k_max + 1) - 1
    if qmax < last:
        return None
    # These constants are proposals. ESBMC checks the actual C prefix against
    # them, and Coq checks the final correction bound, including its rounding.
    read = _layout_read(goal, layout)
    peak = (
        packed_table_entry(goal._unit, read, layout.size - 1, bias=layout.bias * (layout.size - 1))
        * 2**layout.k_max
    )
    if not 0 < peak < Fraction(2) ** 1024:
        return None
    peak = float(peak).hex()
    tail = xmax - last * plan["step"] + eps
    if abs(tail) > 1:
        return None
    with localcontext() as ctx:
        ctx.prec = 80
        limit = (Decimal(tail.numerator) / Decimal(tail.denominator)).exp() - 1
        cap = _binary64_upper(Fraction(limit) + eps)
    small = "0x1.fp+1023"
    relations.append(f"({s} <= {small} || ({s} == {peak} && {q} == {last}))")
    suffix = _disjunction(
        [
            _conjunction([f"0 <= {s} <= {small}", _bounds(y, -Fraction(1, 32), Fraction(1, 32))]),
            _conjunction([f"{s} == {peak}", _bounds(y, -Fraction(1, 32), cap)]),
        ]
    )
    lemmas += _correction_guard(xmax, plan["step"], radius, eps, last, cap)
    return _conjunction(relations), suffix, lemmas


def _binade_composition(
    layout,
    step,
    radius,
    qmax,
    budget,
    absolute,
    relative,
    base2,
    mode,
    *,
    version=5,
    split_grid=False,
    edge_lemmas="",
):
    """Kernel theorem for normal binary64 decoding and the original two roundings."""
    n = layout.size
    f = "(ln 2)" if base2 else "1"
    lo, hi = (rational_coq(Fraction(2) ** k) for k in (layout.k_min, layout.k_max))
    eps = rational_coq(budget / 16)
    # At the minimum normal binade, a half-minsub error divided by z can
    # reach 2^-53. Certify stronger analytic ranges for small reductions.
    normalized = budget / 256
    u_range, t_upper, y_range = ("3/4", "5/4"), "3", ("-2", "2")
    if version == 5:
        normalized = max(normalized, Fraction(2) ** (-1075 - min(layout.k_min + layout.downshift, 0)))
        if radius <= Fraction(1, 40) and budget / 16 <= Fraction(1, 100):
            u_range, t_upper = ("97/100", "103/100"), "21/10"
            y_range = ("0", "26/25") if mode == "product" else ("-1/25", "1/25")
    normalized = rational_coq(normalized)
    radius, qmax, step, absolute, relative = map(rational_coq, (radius, qmax, step, absolute, relative))
    poly = f"exp({f}*r)" if mode == "product" else f"(exp({f}*r)-1)"
    center = "u" if mode == "product" else "(u-1)"
    y_bounds = "0 <= y <= 2" if mode == "product" else "-1 <= y <= 1"
    if mode == "add":
        product, assembly = "z*t*y", "z*t+rn(z*t*y)"
        drift, scaled, eta = "t*y*e+hn", "t+t*y*(1+e)+hn", "h/z"
    elif mode == "one-plus":
        product, assembly = "1+y", "z*t*rn(1+y)"
        drift, scaled, eta = "t*(1+y)*e+t*hn", "t*(1+y)*(1+e)+t*hn", "h"
    else:
        product, assembly = None, "z*t*y"
        drift, scaled, eta = "0", "t*y", "0"
    jn = "j/z"
    observation = f"rn({assembly})"
    if layout.downshift:
        scale = f"(z*{2**layout.downshift})"
        product, assembly = f"{scale}*t*y", f"{scale}*t+rn({scale}*t*y)"
        eta, jn = f"h/{scale}", f"j/{scale}"
        observation = f"(rn({assembly})/{2**layout.downshift})"
    # Preserve the exact historical statement for archived certificates.
    target = observation if layout.downshift else f"rn ({assembly})"
    positive_z = "lra" if layout.downshift else "(eapply Rlt_le_trans; [|exact (proj1 Z)]; interval)"
    inner_round = f"destruct (rounding ({product})) as [e [h [E [H P]]]]." if product else ""
    round_bounds = "E," if product else ""
    rewrite_inner = ",P" if product else ""
    # Independent error variables keep the interval problem small even when
    # the absolute scale spans hundreds of decimal orders of magnitude.
    return CoqTask(rf"""Require Import Reals Psatz Lia Interval.Tactic.
From Flocq Require Import Core.Core IEEE754.Bits IEEE754.Binary Relative.
Open Scope R_scope.
Lemma normal_word : forall w m e,
 split_bits 52 11 w = (false,m,e) -> (0<=m<2^52)%Z -> (1<=e<=2046)%Z ->
 B2R 53 1024 (b64_of_bits w) = IZR (m+2^52) * bpow radix2 (e-1075).
Proof.
 intros w m e H Hm He. unfold b64_of_bits, binary_float_of_bits. rewrite B2R_FF2B.
 unfold binary_float_of_bits_aux. rewrite H. unfold Zeq_bool.
 assert (F : (e ?= 0)%Z = Gt) by (apply Z.compare_gt_iff; lia).
 assert (G : (e ?= 2^11-1)%Z = Lt) by (apply Z.compare_lt_iff; lia).
 rewrite F,G. destruct (m+2^52)%Z eqn:M; try lia.
 unfold FF2R,F2R; simpl. f_equal. f_equal. change (e + -1074 - 1 = e-1075)%Z. lia.
Qed.
Lemma shifted_word : forall w m e k,
 (w = (e*2^52+m) + 2^52*k)%Z -> (0<=m<2^52)%Z -> (1<=e+k<=2046)%Z ->
 B2R 53 1024 (b64_of_bits w) = bpow radix2 k * (IZR (m+2^52)*bpow radix2 (e-1075)).
Proof.
 intros w m e k W M E.
 assert (F : split_bits 52 11 w = (false,m,(e+k)%Z)).
 {{ replace w with (join_bits 52 11 false m (e+k)).
    - apply split_join_bits; lia.
    - unfold join_bits. rewrite Z.shiftl_mul_pow2 by lia. simpl Z.add. lia. }}
 rewrite (normal_word _ _ _ F M E).
 replace (e+k-1075)%Z with (k+(e-1075))%Z by lia. rewrite bpow_plus. ring.
Qed.
Definition rn := round radix2 (FLT_exp (-1074) 53) ZnearestE.
Lemma rounding : forall a, exists d t,
 - (1/2^53) <= d <= 1/2^53 /\ -(1/2^1075) <= t <= 1/2^1075 /\
 rn a = a*(1+d)+t.
Proof.
 intro a. destruct (error_N_FLT radix2 (-1074) 53 ltac:(lia) (fun v => negb (Z.even v)) a)
 as [d [t [D [T [_ R]]]]]. exists d,t.
 change (Rabs d <= /2 * /{2**52}) in D.
 replace (/2 * /{2**52}) with (1/2^53) in D by field.
 replace (/2 * bpow radix2 (-1074)) with (1/2^1075) in T
   by (change (1/2^1075 = /2 * /{2**1074}); field).
 apply Rabs_le_inv in D. apply Rabs_le_inv in T. repeat split; tauto.
Qed.
{_reduction_lemmas(n, step) if split_grid else ""}{edge_lemmas}Lemma polynomial_range : forall r y,
 -{radius} <= r <= {radius} -> Rabs (y-{poly}) <= {eps} -> {y_bounds}.
Proof.
 intros r y [L H] Y. apply Rabs_le_inv in Y.
 assert (3/4 <= exp({f}*r) <= 5/4) by (split; interval). lra.
Qed.
Theorem assembly : forall x q k i r t z y: R,
 {lo} <= z <= {hi} -> -{qmax} <= q <= {qmax} -> 0 <= i <= {n - 1} ->
 q = {n}*k+i -> -{radius} <= r <= {radius} ->
 Rabs (r-(x-q*{step})) <= {eps} ->
 Rabs (t-exp(i*ln 2/{n})) <= {eps} ->
 Rabs (y-{poly}) <= {eps} ->
 exp(k*ln 2+i*ln 2/{n}+{f}*r) = z*exp(i*ln 2/{n})*exp({f}*r) ->
 Rabs ({target} - exp({f}*x)) <= {absolute} + {relative}*Rabs (exp({f}*x)).
Proof.
 intros x q k i r t z y Z Q I K Rr D T Y S.
 assert (Zp : 0 < z) by {positive_z}.
 set (v := exp(i*ln 2/{n})) in *. set (u := exp({f}*r)) in *.
 set (d := {f}*(x-q*{step}-r) + q*({f}*{step}-ln 2/{n})).
 assert (X : exp({f}*x) = z*(v*u*exp d)).
 {{ rewrite <- Rmult_assoc, <- Rmult_assoc, <- S, <- exp_plus.
    f_equal. unfold d. rewrite K. field. }}
 set (a := t-v). set (b := y-{center}).
 apply Rabs_le_inv in D,T,Y.
 assert (D0 : -{eps} <= x-q*{step}-r <= {eps}) by lra.
 assert (Dr : -{rational_coq(budget / 8)} <= d <= {rational_coq(budget / 8)}).
 {{ unfold d. remember (x-q*{step}-r) as delta in *. destruct D0,Q. split; interval with (i_prec 160). }}
 assert (V : 99/100 <= v <= 201/100) by (unfold v; destruct I; split; interval).
 assert (U : {u_range[0]} <= u <= {u_range[1]})
   by (unfold u; destruct Rr; split; interval).
 {inner_round}
 destruct (rounding ({assembly})) as [g [j [G [J W]]]].
 set (hn := ({eta}:R)). set (jn := {jn}).
 assert (Hn : -{normalized} <= hn <= {normalized}).
 {{ unfold hn; try destruct H; destruct Z; split; interval with (i_prec 160). }}
 assert (Jn : -{normalized} <= jn <= {normalized}).
 {{ unfold jn; destruct J,Z; split; interval with (i_prec 160). }}
 set (diff := v*u*(1-exp d) + a*u + t*b + ({drift}) + ({scaled})*g + jn).
 assert (Diff : {observation}-exp({f}*x) = z*diff).
 {{ rewrite W{rewrite_inner},X. unfold diff,a,b,hn,jn. field. lra. }}
 assert (A : -{eps} <= a <= {eps}) by exact T.
 assert (B : -{eps} <= b <= {eps}) by exact Y.
 assert (Tb : 0 <= t <= {t_upper}) by lra. assert (Yb : {y_range[0]} <= y <= {y_range[1]}) by lra.
 assert (Bound : Rabs diff <= {absolute}/{hi} + {relative}*(v*u*exp d)).
 {{ unfold diff. clearbody a b v u d hn jn. destruct A,B,V,U,Tb,Yb,{round_bounds}G,Dr,Hn,Jn.
    apply Rminus_le. interval with (i_prec 160). }}
 rewrite Diff,Rabs_mult, (Rabs_right z) by lra.
 rewrite (Rabs_right (exp _)) by (pose proof (exp_pos ({f}*x)); lra).
 rewrite X. eapply Rle_trans; [apply Rmult_le_compat_l; [lra|exact Bound]|].
 assert (Babs : z*({absolute}/{hi}) <= {absolute}).
 {{ destruct Z; eapply Rle_trans; [apply Rmult_le_compat_r; [|eassumption]; interval|]; lra. }}
 try unfold hn. lra.
Qed.
""")


def _binade_obligations(goal, plan, absolute, relative, *, version=5):
    """Rebuild every interface from the C fragment and its original postcondition."""
    if type(version) is not int or version not in (4, 5):
        raise ValueError("unknown symbolic binade proof version")
    layout = plan["binade"]
    n, i, k = layout.size, layout.index, layout.exponent
    q, r, s, y = (plan[name] for name in ("quotient", "reduced", "scale", "tmp"))
    types = dict(goal.parameters) | _top_decls(goal._unit)
    witnesses = dict.fromkeys((name for name, _ in layout.observations), "long")
    if witnesses.keys() & (_names(goal.body + goal.context) | types.keys()):
        raise Unsupported("binade observations would shadow an existing C binding")
    types.update(witnesses)
    if (
        goal.return_type != "double"
        or goal.fp_contract
        or not goal.at_entry
        or goal.label_posts
        or plan["phase_offset"]
        or plan["ratio"] != 1
        or plan["tail"] != "0.0"
        or plan["poly_end"] != plan["end"]
        or any(types[v] != "double" for v in (r, s, y))
        or types[k] not in _TYPES
        or types[i] not in _TYPES
        or len({k, i, q, r, s, y}) != 6
    ):
        raise Unsupported(
            "symbolic assembly needs a normal binary64 scalar scale and reduced polynomial"
        )
    log2 = r"\log(2.0)"
    base2 = plan["logarithm"] is not None
    if base2 and _number(plan["logarithm"].args[0]) != 2:
        raise Unsupported("binade scaling requires a binary exponent")
    effective_r = f"({r} * {log2})" if base2 else r
    grid = plan["step"]
    shift = layout.downshift
    if shift and (version < 5 or absolute < Fraction(2) ** -1075 or relative <= 0):
        raise Unsupported("gradual underflow requires a mixed error budget covering half a minsub")
    if (
        grid <= 0
        or not -1022 <= layout.k_min + shift <= layout.k_max + shift <= 1023
        or min(absolute, relative) < 0
        or not (absolute or relative)
    ):
        raise Unsupported("symbolic scaling requires normal binades and a positive error allowance")
    internal_abs = Fraction(0) if shift else absolute
    budget = min(Fraction(1, 4), relative + internal_abs / Fraction(2) ** (layout.k_max + 2))
    eps = budget / 16
    table_args = dict(
        table_name=layout.table, reference=rf"\exp((i * {log2}) / {n}.0)", epsilon=_literal(eps)
    )
    if layout.packed:
        table_args.update(bit_biases=(layout.bias,), combine="t0")

    radius = _binary64_upper(grid * Fraction(17, 16))
    r_box = _bounds(r, -radius, radius)
    q_box = _interval(q, plan["q_values"])
    x_box = rename_free(parse(goal.pre), goal.entry_snapshots).text
    s_max = min(
        Fraction.from_float(float.fromhex("0x1.fffffffffffffp1023")),
        Fraction(2) ** (layout.k_max + shift + 2),
    )
    s_box = f"0 <= {s} <= {float(s_max).hex()}"
    model = f"{r} == {plan['model'].text}"
    arithmetic = _conjunction([x_box, q_box, r_box, model])
    carried = _conjunction([arithmetic, s_box])
    residual = _split_reduction(plan) if version == 5 and types[q] == "double" else None
    edge = _edge_guard(goal, plan, types, radius, eps, absolute, relative) if residual else None
    if shift and not edge:
        raise Unsupported("gradual underflow needs a bounded split-grid reduction")
    # For a tight upper edge, prove the truncation relation with the native
    # machine. reduced_range supplies r_box before the Gappa proof consumes it.
    observed = _conjunction([x_box, q_box, model, s_box, edge[0]]) if edge else carried
    machine = _conjunction(
        [
            observed,
            _bounds(k, layout.k_min, layout.k_max),
            _bounds(i, 0, n - 1),
            f"{q} == {n} * {k} + {i}",
        ]
    )
    prefix, rest = tactic_seq(goal, plan["poly_start"], carried)
    native = _word_observation(prefix, layout, s, machine)

    # Preserve the reduction and scale across the core. The two integer
    # witnesses describe the lookup completed before this cut.
    mode = plan["mode"]
    whole = mode == "product"
    reference = rf"\exp({effective_r})" if whole else rf"\expm1({effective_r})"
    poly_post = _conjunction([_finite(y), _between(y, reference, eps)])
    poly_box = _bounds(y, 0, 2) if whole else _bounds(y, -1, 1)
    core, final = tactic_seq(
        rest, plan["poly_end"] - plan["poly_start"], _conjunction([poly_post, carried])
    )
    _, framed = tactic_frame_normal(core, pre=r_box)
    (polynomial,) = tactic_observe_normal(framed, y)

    # Both roundings and their finiteness are verified on the original C
    # suffix. No claim about exact scaling follows from a sampled equality.
    expression = {
        "add": rf"{s} + \round_double(\NearestEven, {s} * {y})",
        "one-plus": rf"{s} * \round_double(\NearestEven, 1.0 + {y})",
        "product": f"{s} * {y}",
    }[mode]
    rounded = rf"\round_double(\NearestEven, {expression})"
    if shift:
        rounded = rf"\round_double(\NearestEven, {rounded} * 0x1p-{shift})"
    output = _conjunction([_finite(r"\result"), rf"\result == {rounded}"])
    _, _, suffix = tactic_frame_return(
        final,
        pre=edge[1] if edge and edge[1] else _conjunction([s_box, poly_box]),
        facts=final.pre,
        return_post=output,
    )
    # The actual prefix carries the rounded argument model. This separate
    # continuous bound also checks the affine proposal against the specified x.
    exact_r = f"({plan['coordinate']} - {q} * {_literal(grid)})"
    if residual:
        # machine above includes q = n*k + i with integer witnesses k, i.
        # Only project that fact onto q for this independent Gappa task.
        arithmetic = _conjunction([arithmetic, rf"{q} == \floor({q})"])
        conclusion = rf"\abs({residual}) <= {_literal(eps)}"
    else:
        conclusion = _between(r, exact_r, eps)
    reduction = _logic(prefix, arithmetic, conclusion, declarations=_top_decls(prefix._unit))
    p = rf"(({i} * {log2}) / {n}.0)"
    phase = f"(({k} * {log2} + {p}) + {effective_r})"
    identity = rf"\exp({phase}) == \pow(2.0, {k}) * \exp({p}) * \exp({effective_r})"
    scaling = _logic(final, _finite(r), identity, declarations={i: types[i], k: types[k]})
    composition = _binade_composition(
        layout,
        grid,
        radius,
        max(map(abs, plan["q_values"])),
        budget,
        internal_abs,
        relative,
        base2,
        mode,
        version=version,
        split_grid=residual is not None,
        edge_lemmas=edge[2] if edge else "",
    )
    return table_args, composition, budget, (native, reduction, polynomial, suffix, scaling)


def tactic_symbolic_binade(goal, *, table, composition, version=4):
    """Replay the word, table and analytic bridge and return its exact C/logic premises."""
    ideal, absolute, relative, _ = _rel_error_target(goal.return_post)
    plan = static_binade_plan(goal, ideal)
    params, expected, _, premises = _binade_obligations(goal, plan, absolute, relative, version=version)
    certificate = TableCertificate(**table)
    if certificate.table_name != params.pop("table_name"):
        raise ValueError("symbolic certificate refers to a different C table")
    audit_table_spec(goal, certificate, **params)
    folder = receipt_path(composition["directory"])
    if composition["files"] != {p.name: sha256_file(p) for p in folder.iterdir() if p.is_file()}:
        raise ValueError("binade composition evidence SHA256 mismatch")
    audit_coq_task(expected, folder, json.loads((folder / "execution.json").read_bytes()))
    return premises


def _binade_rule(goal, arguments):
    if (
        type(arguments) is not dict
        or arguments != {"version": 5}
        or type(arguments.get("version")) is not int
    ):
        raise ValueError("unknown symbolic binade parameters")
    ideal, absolute, relative, _ = _rel_error_target(goal.return_post)
    plan = static_binade_plan(goal, ideal)
    return _binade_obligations(goal, plan, absolute, relative)


def binade_premises(goal, arguments):
    """Derive all five proof obligations from the source and layout version."""
    return _binade_rule(goal, arguments)[3]


def _check_children(premises, children):
    from .coq_error_compose import _check_premise_links

    _check_premise_links(premises, children)


def _compose_binade(goal, children, params, task, *, runner, folder, deadline):
    """Check the table and scaling theorem. Never solve any child goals here."""
    remaining = deadline - perf_counter()
    if remaining <= 0:
        return "TIMEOUT", None, "table verification exhausted the deadline"
    table = verify_table_spec(
        goal, runner=runner, log_dir=folder / "table", timeout_s=remaining, **params
    )
    if table.verdict != "PROVED":
        return table.verdict, None, table.diagnostic
    remaining = deadline - perf_counter()
    if remaining <= 0:
        return "TIMEOUT", None, "binade composition exhausted the deadline"
    directory = folder / ("binade-compose-" + uuid4().hex)
    verdict, diagnostic = execute_coq_interval(task, directory, runner, remaining)
    if verdict != "PROVED":
        return verdict, None, diagnostic
    receipt = dict(
        directory=str(directory),
        files={p.name: sha256_file(p) for p in directory.iterdir() if p.is_file()},
    )
    args = dict(table=asdict(table), composition=receipt, version=5)
    node = ProofNode(goal, "symbolic_binade", children, args)
    return verdict, node, diagnostic


def compose_binade(goal, arguments, children, *, runner, log_dir, timeout_s):
    if not math.isfinite(timeout_s) or timeout_s < 0:
        raise ValueError("invalid binade composition timeout")
    deadline = perf_counter() + timeout_s
    params, task, _, premises = _binade_rule(goal, arguments)
    _check_children(premises, children)
    folder = output_path(log_dir)
    return _compose_binade(goal, children, params, task, runner=runner, folder=folder, deadline=deadline)


def bind_binade(goal, arguments, children, node):
    if (
        node.goal != goal
        or node.tactic != "symbolic_binade"
        or node.receipt is not None
        or node.children != children
        or set(node.arguments) != {"table", "composition", "version"}
        or arguments != {"version": node.arguments["version"]}
    ):
        raise ValueError("binade proof does not bind the selected rule")
    _check_children(binade_premises(goal, arguments), children)
    tactic_symbolic_binade(goal, **node.arguments)
