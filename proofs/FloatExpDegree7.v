Require Import Reals Psatz Interval.Tactic.
Open Scope R_scope.

Definition grid (k : R) := (7*k) * (/80).

Definition weighted (f : R -> R) :=
  f (grid (-4)) - 8*f (grid (-3)) + 28*f (grid (-2)) - 56*f (grid (-1))
  + 70*f (grid 0) - 56*f (grid 1) + 28*f (grid 2) - 8*f (grid 3) + f (grid 4).

Definition poly7 a0 a1 a2 a3 a4 a5 a6 a7 (x : R) :=
  a0+x*(a1+x*(a2+x*(a3+x*(a4+x*(a5+x*(a6+x*a7)))))).

Lemma weighted_poly7 a0 a1 a2 a3 a4 a5 a6 a7 :
  weighted (poly7 a0 a1 a2 a3 a4 a5 a6 a7) = 0.
Proof. unfold weighted, grid, poly7. ring. Qed.

Lemma weighted_exp_positive : 1/1000000000 <= weighted exp.
Proof. unfold weighted, grid. interval with (i_prec 130). Qed.

Lemma abs_bound z e : Rabs z <= e -> -e <= z <= e.
Proof. unfold Rabs. destruct (Rcase_abs z); lra. Qed.

Theorem degree7_cannot_meet_three_quarter_binary64_ulp a0 a1 a2 a3 a4 a5 a6 a7 :
  ~ (forall x, -7/20 <= x <= 7/20 ->
       Rabs (poly7 a0 a1 a2 a3 a4 a5 a6 a7 x - exp x) <= 3/18014398509481984).
Proof.
  intro H.
  assert (dom : forall k, -4 <= k <= 4 -> -7/20 <= grid k <= 7/20).
  { unfold grid. intros. lra. }
  pose proof (H (grid (-4)) (dom (-4) ltac:(lra))) as E0.
  pose proof (H (grid (-3)) (dom (-3) ltac:(lra))) as E1.
  pose proof (H (grid (-2)) (dom (-2) ltac:(lra))) as E2.
  pose proof (H (grid (-1)) (dom (-1) ltac:(lra))) as E3.
  pose proof (H (grid 0) (dom 0 ltac:(lra))) as E4.
  pose proof (H (grid 1) (dom 1 ltac:(lra))) as E5.
  pose proof (H (grid 2) (dom 2 ltac:(lra))) as E6.
  pose proof (H (grid 3) (dom 3 ltac:(lra))) as E7.
  pose proof (H (grid 4) (dom 4 ltac:(lra))) as E8.
  apply abs_bound in E0; apply abs_bound in E1; apply abs_bound in E2.
  apply abs_bound in E3; apply abs_bound in E4; apply abs_bound in E5.
  apply abs_bound in E6; apply abs_bound in E7; apply abs_bound in E8.
  pose proof (weighted_poly7 a0 a1 a2 a3 a4 a5 a6 a7) as P.
  pose proof weighted_exp_positive as X.
  unfold weighted in P,X.
  lra.
Qed.
