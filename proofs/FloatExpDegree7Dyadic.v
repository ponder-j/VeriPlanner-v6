Require Import Reals Psatz Lia Interval.Tactic.
Open Scope R_scope.

(* Each of these nine grid inputs is represented exactly by binary64. *)
Definition grid (n:nat) := (INR n - 4) * (/16).

Definition weighted (f:R -> R) :=
  f (grid 0) - 8*f (grid 1) + 28*f (grid 2) - 56*f (grid 3)
  + 70*f (grid 4) - 56*f (grid 5) + 28*f (grid 6) - 8*f (grid 7) + f (grid 8).

Definition poly7 a0 a1 a2 a3 a4 a5 a6 a7 (x:R) :=
  a0+x*(a1+x*(a2+x*(a3+x*(a4+x*(a5+x*(a6+x*a7)))))).

Lemma weighted_poly7 a0 a1 a2 a3 a4 a5 a6 a7 :
  weighted (poly7 a0 a1 a2 a3 a4 a5 a6 a7) = 0.
Proof. unfold weighted, grid, poly7. simpl INR. ring. Qed.

Lemma weighted_exp_positive : 1/10000000000 <= weighted exp.
Proof. unfold weighted, grid. simpl INR. interval with (i_prec 130). Qed.

Lemma abs_bound z e : Rabs z<=e -> -e<=z<=e.
Proof. unfold Rabs. destruct (Rcase_abs z); lra. Qed.

Theorem degree7_fails_at_a_binary64_grid_input a0 a1 a2 a3 a4 a5 a6 a7 :
  ~ (forall n:nat, (n < 9)%nat ->
       Rabs (poly7 a0 a1 a2 a3 a4 a5 a6 a7 (grid n) - exp (grid n))
         <= 3/18014398509481984).
Proof.
  intro H.
  pose proof (H 0%nat ltac:(lia)) as E0.
  pose proof (H 1%nat ltac:(lia)) as E1.
  pose proof (H 2%nat ltac:(lia)) as E2.
  pose proof (H 3%nat ltac:(lia)) as E3.
  pose proof (H 4%nat ltac:(lia)) as E4.
  pose proof (H 5%nat ltac:(lia)) as E5.
  pose proof (H 6%nat ltac:(lia)) as E6.
  pose proof (H 7%nat ltac:(lia)) as E7.
  pose proof (H 8%nat ltac:(lia)) as E8.
  apply abs_bound in E0; apply abs_bound in E1; apply abs_bound in E2.
  apply abs_bound in E3; apply abs_bound in E4; apply abs_bound in E5.
  apply abs_bound in E6; apply abs_bound in E7; apply abs_bound in E8.
  pose proof (weighted_poly7 a0 a1 a2 a3 a4 a5 a6 a7) as P.
  pose proof weighted_exp_positive as X.
  unfold weighted in P,X.
  lra.
Qed.
