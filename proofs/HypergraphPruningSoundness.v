From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition ObId := nat.
Definition ArtId := nat.

Record HyperEdge := {
  he_id : nat;
  he_target : ObId;
  he_req_ob : list ObId;
  he_req_art : list ArtId;
  he_out_art : list ArtId;
  he_cost : nat;
  he_mem : nat;
  he_trust : nat;  (* Smaller values denote more trusted routes. *)
  he_native : bool
}.

Definition edge_eq_dec (x y : HyperEdge) : {x = y} + {x <> y}.
Proof.
  decide equality; auto using Nat.eq_dec, bool_dec, list_eq_dec.
Defined.

(* Lists represent finite sets by membership. Removing an edge removes every
   occurrence of that record, without assuming that edge IDs are unique. *)
Definition remove_edge := List.remove edge_eq_dec.
Definition subset {A : Type} (xs ys : list A) :=
  forall x, In x xs -> In x ys.
Definition in_dec := List.in_dec Nat.eq_dec.
Definition inter (xs ys : list nat) :=
  filter (fun x => if in_dec x ys then true else false) xs.
Definition without (xs ys : list nat) :=
  filter (fun x => if in_dec x ys then false else true) xs.

Lemma in_inter x xs ys : In x (inter xs ys) <-> In x xs /\ In x ys.
Proof.
  unfold inter. rewrite filter_In. destruct (in_dec x ys); intuition discriminate.
Qed.

Lemma in_without x xs ys : In x (without xs ys) <-> In x xs /\ ~ In x ys.
Proof.
  unfold without. rewrite filter_In. destruct (in_dec x ys); intuition discriminate.
Qed.

(* H is the active graph at the pruning state. *)
Definition NeededArtifacts (H : list HyperEdge) (init_art : list ArtId) :=
  without (flat_map he_req_art H) init_art.

Fixpoint total_cost (sched : list HyperEdge) : nat :=
  match sched with
  | [] => 0
  | e :: tail => he_cost e + total_cost tail
  end.

Fixpoint peak (measure : HyperEdge -> nat) (sched : list HyperEdge) : nat :=
  match sched with
  | [] => 0
  | e :: tail => Nat.max (measure e) (peak measure tail)
  end.
Definition peak_mem := peak he_mem.
Definition max_trust := peak he_trust.

Inductive Executes (H : list HyperEdge) (roots : list ObId)
    : list ObId -> list ArtId -> list HyperEdge -> Prop :=
| exec_done closed ready :
    subset roots closed -> Executes H roots closed ready []
| exec_step closed ready e tail :
    In e H -> subset (he_req_ob e) closed -> subset (he_req_art e) ready ->
    Executes H roots (he_target e :: closed) (he_out_art e ++ ready) tail ->
    Executes H roots closed ready (e :: tail).

Definition ValidSchedule H init_ob init_art B M roots sched :=
  Executes H roots init_ob init_art sched /\
  total_cost sched <= B /\ peak_mem sched <= M.

(* Both a dominating edge and an unchanged edge satisfy these conditions.
   The native guard applies only when actually deleting an edge. *)
Record Replacement (H : list HyperEdge) (init_art : list ArtId)
    (r1 r2 : HyperEdge) : Prop := {
  target_eq : he_target r1 = he_target r2;
  trust_le : he_trust r1 <= he_trust r2;
  req_ob_le : subset (he_req_ob r1) (he_req_ob r2);
  req_art_le : subset (without (he_req_art r1) init_art)
                      (without (he_req_art r2) init_art);
  outputs_cover : subset (inter (he_out_art r2) (NeededArtifacts H init_art))
                         (inter (he_out_art r1) (NeededArtifacts H init_art));
  cost_le : he_cost r1 <= he_cost r2;
  mem_le : he_mem r1 <= he_mem r2
}.

Definition ArtifactDominates H init_art r1 r2 :=
  he_native r2 = false /\ Replacement H init_art r1 r2.

Lemma replacement_refl H init_art e : Replacement H init_art e e.
Proof. constructor; unfold subset; auto. Qed.

Lemma surviving_replacement H init_art r1 r2 e :
  In r1 H -> r1 <> r2 -> ArtifactDominates H init_art r1 r2 -> In e H ->
  exists f, In f (remove_edge r2 H) /\ Replacement H init_art f e.
Proof.
  intros Hr1 Hdistinct [_ Hreplace] He. destruct (edge_eq_dec e r2) as [->|Hne].
  - exists r1. split; [now apply in_in_remove | exact Hreplace].
  - exists e. split; [apply in_in_remove; assumption | apply replacement_refl].
Qed.

Section Replay.
  Context (H : list HyperEdge) (init_art : list ArtId).
  Local Notation needed := (NeededArtifacts H init_art).

  (* Keep the initial cache and every still-relevant artifact made available
     by the old prefix. Unused outputs of the old prefix may be missing. *)
  Definition covers_ready (old new : list ArtId) :=
    forall a, In a init_art \/ (In a needed /\ In a old) -> In a new.

  Lemma replay_inputs e f old new :
    In e H -> subset (he_req_art e) old -> covers_ready old new ->
    subset (without (he_req_art f) init_art) (without (he_req_art e) init_art) ->
    subset (he_req_art f) new.
  Proof.
    intros He Hready Hcover Hreq a Ha. apply Hcover.
    destruct (in_dec a init_art) as [Hinit|Hfresh]; [now left | right].
    assert (Hrequested : In a (without (he_req_art f) init_art)).
    { apply in_without. now split. }
    apply Hreq in Hrequested. apply in_without in Hrequested as [Hrequested _].
    split; [| now apply Hready].
    apply in_without. split; [apply in_flat_map; now exists e | exact Hfresh].
  Qed.

  Lemma replay_outputs e f old new :
    covers_ready old new ->
    subset (inter (he_out_art e) needed) (inter (he_out_art f) needed) ->
    covers_ready (he_out_art e ++ old) (he_out_art f ++ new).
  Proof.
    intros Hcover Hout a [Hinit | [Hneeded Havail]]; apply in_app_iff.
    - right. apply Hcover. now left.
    - apply in_app_iff in Havail as [Hproduced | Hold].
      + left. assert (Ha : In a (inter (he_out_art e) needed)).
        { apply in_inter. now split. }
        apply Hout in Ha. now apply in_inter in Ha as [Ha _].
      + right. apply Hcover. now right.
  Qed.

  Lemma replay_schedule r1 r2 roots closed ready sched :
    In r1 H -> r1 <> r2 -> ArtifactDominates H init_art r1 r2 ->
    Executes H roots closed ready sched ->
    forall ready', covers_ready ready ready' ->
    exists sched',
      Executes (remove_edge r2 H) roots closed ready' sched' /\
      total_cost sched' <= total_cost sched /\
      max_trust sched' <= max_trust sched /\ peak_mem sched' <= peak_mem sched.
  Proof.
    intros Hr1 Hdistinct Hdom Hrun.
    induction Hrun as [closed ready Hroots | closed ready e tail He Hob Hart Htail IH];
      intros ready' Hcover.
    - exists []. split; [now constructor | repeat split; reflexivity].
    - destruct (surviving_replacement H init_art r1 r2 e Hr1 Hdistinct Hdom He)
        as [f [Hf [Htarget Htrust Hreq_ob Hreq_art Hout Hcost Hmem]]].
      destruct (IH (he_out_art f ++ ready') (replay_outputs e f _ _ Hcover Hout))
        as [tail' [Hrun' [Htime [Htrust' Hmem']]]].
      exists (f :: tail'). split.
      + apply exec_step.
        * exact Hf.
        * intros o Ho. apply Hob, Hreq_ob, Ho.
        * exact (replay_inputs e f _ _ He Hart Hcover Hreq_art).
        * now rewrite Htarget.
      + split; [now apply Nat.add_le_mono |].
        split; apply Nat.max_le_compat; assumption.
  Qed.
End Replay.

Theorem pruning_preserves_feasibility_and_cost H init_ob init_art r1 r2 B M roots sched :
  In r1 H -> In r2 H -> r1 <> r2 -> ArtifactDominates H init_art r1 r2 ->
  ValidSchedule H init_ob init_art B M roots sched ->
  exists sched',
    ValidSchedule (remove_edge r2 H) init_ob init_art B M roots sched' /\
    total_cost sched' <= total_cost sched /\
    max_trust sched' <= max_trust sched /\ peak_mem sched' <= peak_mem sched.
Proof.
  intros Hr1 _ Hdistinct Hdom [Hrun [HB HM]].
  assert (Hinitial : covers_ready H init_art init_art init_art).
  { intros a [Ha | [_ Ha]]; exact Ha. }
  destruct (replay_schedule H init_art r1 r2 roots init_ob init_art sched
              Hr1 Hdistinct Hdom Hrun init_art Hinitial)
    as [sched' [Hrun' [Hcost [Htrust Hmem]]]].
  exists sched'. unfold ValidSchedule. repeat split; auto; lia.
Qed.

(* Each (keeper, removed) pair is certified against the graph remaining
   after its predecessors. The suffix starts from the same execution state. *)
Inductive PruningChain (init_art : list ArtId)
    : list HyperEdge -> list (HyperEdge * HyperEdge) -> list HyperEdge -> Prop :=
| chain_done H : PruningChain init_art H [] H
| chain_step H r1 r2 rest final :
    In r1 H -> In r2 H -> r1 <> r2 -> ArtifactDominates H init_art r1 r2 ->
    PruningChain init_art (remove_edge r2 H) rest final ->
    PruningChain init_art H ((r1, r2) :: rest) final.

Corollary iterative_pruning_preserves_feasibility_and_cost
    H init_ob init_art B M roots cert final sched :
  PruningChain init_art H cert final ->
  ValidSchedule H init_ob init_art B M roots sched ->
  exists sched',
    ValidSchedule final init_ob init_art B M roots sched' /\
    total_cost sched' <= total_cost sched /\
    max_trust sched' <= max_trust sched /\ peak_mem sched' <= peak_mem sched.
Proof.
  intros Hchain. revert sched.
  induction Hchain as [H | H r1 r2 rest final Hr1 Hr2 Hdistinct Hdom Hrest IH];
    intros sched Hvalid.
  - exists sched. split; [exact Hvalid | repeat split; reflexivity].
  - destruct (pruning_preserves_feasibility_and_cost H init_ob init_art r1 r2
                B M roots sched Hr1 Hr2 Hdistinct Hdom Hvalid)
      as [mid [Hmid [Hcost [Htrust Hmem]]]].
    destruct (IH mid Hmid) as [last [Hlast [Hcost' [Htrust' Hmem']]]].
    exists last. split; [exact Hlast | repeat split; lia].
Qed.

Print Assumptions pruning_preserves_feasibility_and_cost.
Print Assumptions iterative_pruning_preserves_feasibility_and_cost.
