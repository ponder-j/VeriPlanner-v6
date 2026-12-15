(* The live AND/OR frontier of a fixed plan at a scheduler commit boundary.
   Feasible means that a finite completion is still structurally possible.
   It does not say that a solver will actually discharge a leaf. *)
From Coq Require Import List.
Import ListNotations.

Section LiveFrontier.

Context {Goal Route : Type}.
Variable target : Route -> Goal.
Variable premises : Route -> list Goal.
Variable dependencies : Goal -> list Goal.
Variable root : Goal -> Prop.

Definition required (r : Route) := dependencies (target r) ++ premises r.

Record State := {
  proved : Goal -> Prop;
  refuted : Goal -> Prop;
  (* Unattempted or currently running. *)
  available : Route -> Prop
}.

Definition open_route (s : State) (r : Route) :=
  available s r /\ ~ proved s (target r) /\ ~ refuted s (target r).

(* The existential choice of a supplier is OR. Both the dependencies and
   the ordered logical premises of that supplier are required (AND). *)
Inductive feasible (s : State) : Goal -> Prop :=
| solved (g : Goal) : proved s g -> feasible s g
| via (r : Route) :
    open_route s r ->
    (forall g, In g (required r) -> feasible s g) ->
    feasible s (target r).

Definition viable (s : State) (r : Route) :=
  open_route s r /\ forall g, In g (required r) -> feasible s g.

(* Follow every viable supplier of each unfinished reachable goal. *)
Inductive needed (s : State) : Goal -> Prop :=
| initial (g : Goal) : root g -> feasible s g -> needed s g
| descend (r : Route) (g : Goal) :
    needed s (target r) -> viable s r -> In g (required r) -> needed s g.

Definition demanded (s : State) (r : Route) :=
  needed s (target r) /\ viable s r.

(* A local execution failure removes one route only. A validated local
   counterexample additionally rules out every supplier of that goal. *)
Definition fail_route (s : State) (failed : Route) : State :=
  {| proved := proved s; refuted := refuted s;
     available := fun r => available s r /\ r <> failed |}.

Definition refute_goal (s : State) (bad : Goal) : State :=
  {| proved := proved s; refuted := fun g => refuted s g \/ g = bad;
     available := available s |}.

Lemma failure_is_not_refutation s failed g :
    refuted (fail_route s failed) g <-> refuted s g.
Proof. reflexivity. Qed.

Lemma refutation_is_local s bad g :
    g <> bad -> (refuted (refute_goal s bad) g <-> refuted s g).
Proof. simpl. intuition. Qed.

Lemma refuted_obligation_unusable s bad :
    ~ proved s bad -> ~ feasible (refute_goal s bad) bad.
Proof.
  intros Hnot Hf. inversion Hf as [g Hg | r Hr _]; subst.
  - exact (Hnot Hg).
  - destruct Hr as [_ [_ H]]. apply H. now right.
Qed.

Theorem blocked_route s bad r :
    ~ proved s bad -> In bad (required r) -> ~ viable (refute_goal s bad) r.
Proof.
  intros Hnot Hin [_ Hall].
  exact (refuted_obligation_unusable s bad Hnot (Hall bad Hin)).
Qed.

Theorem alternative_survives s bad r :
    target r <> bad -> open_route s r ->
    (forall g, In g (required r) -> feasible (refute_goal s bad) g) ->
    feasible (refute_goal s bad) (target r).
Proof.
  intros Hneq Ho Hchildren. apply (via _ r); [|exact Hchildren].
  unfold open_route in *. simpl. intuition.
Qed.

(* Readiness is stronger than reachability. A running route remains in
   available but cannot be dispatched again by the scheduler. *)
Definition ready (s : State) (r : Route) :=
  open_route s r /\ forall g, In g (required r) -> proved s g.

Lemma ready_viable s r : ready s r -> viable s r.
Proof.
  intros [Ho Hall]. split; [assumption|].
  intros g Hin. apply solved. now apply Hall.
Qed.

Theorem barrier_before_dispatch s r g :
    ready s r -> In g (dependencies (target r)) -> proved s g.
Proof.
  intros [_ Hall] Hin. apply Hall. apply in_or_app. now left.
Qed.

Theorem all_premises_before_join s r g :
    ready s r -> In g (premises r) -> proved s g.
Proof.
  intros [_ Hall] Hin. apply Hall. apply in_or_app. now right.
Qed.

Theorem shared_producer_demanded s consumer producer :
    demanded s consumer ->
    In (target producer) (required consumer) ->
    viable s producer -> demanded s producer.
Proof.
  intros [Hroot Hsupplier] Hin Hviable. split; [|assumption].
  exact (descend s consumer _ Hroot Hsupplier Hin).
Qed.

Section Cancellation.
Variable before : State.
Variable drop : Route -> Prop.
Hypothesis no_live_loss : forall r, demanded before r -> ~ drop r.

Definition after : State :=
  {| proved := proved before; refuted := refuted before;
     available := fun r => available before r /\ ~ drop r |}.

Lemma feasible_kept g :
    feasible before g -> needed before g -> feasible after g.
Proof.
  intros H. induction H as [g Hp | r Ho Hall IH].
  - intros _. now apply solved.
  - intro Hn. assert (Hv : viable before r) by (split; assumption).
    apply (via _ r).
    + specialize (no_live_loss r (conj Hn Hv)).
      unfold open_route in *. simpl. intuition.
    + intros child Hin. apply IH; [exact Hin|].
      exact (descend before r child Hn Hv Hin).
Qed.

Lemma no_new_completion g : feasible after g -> feasible before g.
Proof.
  intros H. induction H as [g Hp | r Ho Hall IH].
  - now apply solved.
  - apply (via _ r); [|exact IH]. unfold open_route in *. simpl in *. intuition.
Qed.

(* A whole set of running jobs may be dropped together, even in a graph
   with shared subgoals. Neither cost estimates nor solver predictions
   occur in the preservation criterion. *)
Theorem cancellation_preserves_roots g :
    root g -> (feasible before g <-> feasible after g).
Proof.
  intro Hr. split.
  - intro Hf. apply feasible_kept; [assumption|]. now apply initial.
  - apply no_new_completion.
Qed.

End Cancellation.

Corollary discard_unreachable s g :
    root g ->
    (feasible s g <-> feasible (after s (fun r => ~ demanded s r)) g).
Proof.
  intro Hr. apply cancellation_preserves_roots.
  - intros r Hd Hnot. exact (Hnot Hd).
  - exact Hr.
Qed.

End LiveFrontier.

Print Assumptions blocked_route.
Print Assumptions alternative_survives.
Print Assumptions barrier_before_dispatch.
Print Assumptions shared_producer_demanded.
Print Assumptions cancellation_preserves_roots.
Print Assumptions discard_unreachable.
