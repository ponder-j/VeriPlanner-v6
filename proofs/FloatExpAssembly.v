Require Import Reals Psatz Interval.Tactic.
Open Scope R_scope.

Lemma exp_difference_at_most_twice :
  forall x y, x <= 1/2 -> y <= 1/2 ->
    Rabs (exp x - exp y) <= 2 * Rabs (x-y).
Proof.
  intros x y Hx Hy.
  assert (Hd : forall t, Rmin y x <= t <= Rmax y x ->
          derivable_pt_lim exp t (exp t)).
  { intros. apply derivable_pt_lim_exp. }
  destruct (MVT_abs exp exp y x Hd) as [t [He Ht]].
  assert (Hhigh : t <= 1/2).
  { unfold Rmax in Ht. destruct (Rle_dec y x); lra. }
  pose proof (exp_pos t) as Hpositive.
  assert (Htwo : exp t <= 2).
  { eapply Rle_trans.
    - destruct (Rlt_dec t (1/2)) as [Hlt|Hlt].
      + left. apply exp_increasing. exact Hlt.
      + assert (t = 1/2) by lra. subst. lra.
    - interval. }
  rewrite He, (Rabs_right (exp t)) by lra.
  apply Rmult_le_compat_r; [apply Rabs_pos | exact Htwo].
Qed.

Theorem exp_assembly :
  forall x phase r tail scale tmp actual : R,
  0 <= x <= 7/20 ->
  phase + r <= 1/2 ->
  -(3/1024) <= r <= 3/1024 ->
  Rabs tail <= 1/4503599627370496 ->
  1 <= scale <= 3/2 ->
  Rabs (tmp - (tail + (exp r - 1))) <= 1/144115188075855872 ->
  Rabs (scale * (1+tail) - exp phase) <=
    1/1267650600228229401496703205376 ->
  Rabs (r + phase - x) <= 65537/590295810358705651712 ->
  Rabs (actual - (scale + scale*tmp)) <= 129/1152921504606846976 ->
  Rabs (actual - exp x) <= 1/2251799813685248.
Proof.
  intros x phase r tail scale tmp actual Hx Hphase Hr Htail Hscale Hp Htable Hred Hactual.
  set (a := scale + scale*tmp).
  fold a in Hactual.
  set (b := scale*(1+tail)*exp r).
  set (d := exp phase*exp r).
  assert (Hexpm1 : Rabs (exp r-1) <= 1/256) by
    (interval with (i_prec 90)).
  assert (Hexpr : 0 < exp r <= 2).
  { split; [apply exp_pos | interval]. }
  assert (Hab : Rabs (a-b) <= 1/72057594037927936).
  {
    replace (a-b) with
      (scale*((tmp-(tail+(exp r-1))) - tail*(exp r-1))) by
      (unfold a,b; ring).
    rewrite Rabs_mult, (Rabs_right scale) by lra.
    pose proof (Rabs_triang (tmp-(tail+(exp r-1))) (- (tail*(exp r-1)))) as Htriangle.
    rewrite Rabs_Ropp, Rabs_mult in Htriangle.
    change (Rabs (tmp-(tail+(exp r-1)) - tail*(exp r-1)) <=
            Rabs (tmp-(tail+(exp r-1))) + Rabs tail * Rabs (exp r-1)) in Htriangle.
    assert (Hsmall : Rabs tail * Rabs (exp r-1) <=
                      (1/4503599627370496)*(1/256)).
    { apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    assert (Herr : Rabs (tmp-(tail+(exp r-1)) - tail*(exp r-1)) <=
                   1/144115188075855872 + (1/4503599627370496)*(1/256)) by nra.
    pose proof (Rabs_pos (tmp-(tail+(exp r-1)) - tail*(exp r-1))) as Hnonneg.
    nra.
  }
  assert (Hbd : Rabs (b-d) <= 1/633825300114114700748351602688).
  {
    replace (b-d) with ((scale*(1+tail)-exp phase)*exp r) by
      (unfold b,d; ring).
    rewrite Rabs_mult, (Rabs_right (exp r)) by lra.
    pose proof (Rabs_pos (scale*(1+tail)-exp phase)) as Hnonneg.
    nra.
  }
  assert (Hdx : Rabs (d-exp x) <= 65537/295147905179352825856).
  {
    unfold d. rewrite <- exp_plus.
    assert (He : Rabs (exp (phase+r) - exp x) <=
                 2*Rabs (phase+r-x)).
    { apply exp_difference_at_most_twice; lra. }
    replace (phase+r-x) with (r+phase-x) in He by ring.
    lra.
  }
  replace (actual-exp x) with ((actual-a)+((a-b)+((b-d)+(d-exp x)))) by ring.
  pose proof (Rabs_triang (actual-a) ((a-b)+((b-d)+(d-exp x)))).
  pose proof (Rabs_triang (a-b) ((b-d)+(d-exp x))).
  pose proof (Rabs_triang (b-d) (d-exp x)).
  lra.
Qed.
