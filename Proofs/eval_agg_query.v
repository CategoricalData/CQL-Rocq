(* Proofs for piece eval-agg-query. Statements: Spec/eval_agg_query.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.rel_query Spec.eval_agg_query.

(* ------------------------------------------------------------------ *)
(* Helpers for sch_remove_atts.                                         *)
(* ------------------------------------------------------------------ *)

Lemma att_in_iff_aux : forall (Att : Type)
    (dec : forall x y : Att, {x = y} + {x <> y}) (drop : list Att) (a : Att),
  att_in dec drop a = true <-> In a drop.
Proof.
  intros Att dec drop a. unfold att_in.
  induction drop as [|x l IH]; simpl.
  - split; [discriminate | intros [] ].
  - destruct (dec a x) as [e|n]; simpl.
    + split; [intros _; left; symmetry; exact e | intros _; reflexivity].
    + rewrite <- IH. split; [intros H; right; exact H | intros [H|H]; [exfalso; apply n; symmetry; exact H | exact H]].
Qed.

Lemma negb_att_iff_aux : forall (Att : Type)
    (dec : forall x y : Att, {x = y} + {x <> y}) (drop : list Att) (a : Att),
  negb (att_in dec drop a) = true <-> ~ In a drop.
Proof.
  intros Att dec drop a.
  rewrite Bool.negb_true_iff.
  split.
  - intros H Hb. pose proof (proj2 (att_in_iff_aux Att dec drop a) Hb) as K. congruence.
  - intros H. destruct (att_in dec drop a) eqn:Hb.
    + exfalso. apply H. exact (proj1 (att_in_iff_aux Att dec drop a) Hb).
    + reflexivity.
Qed.

Theorem sch_remove_atts_atts_proof : sch_remove_atts_atts.
Proof.
  intros V Ty En Sym Fk Att Obj Att_eq_dec.
  unfold sch_remove_atts_atts_prop.
  intros drop S a p.
  unfold sch_remove_atts.
  simpl.
  rewrite filter_In.
  simpl.
  rewrite negb_att_iff_aux.
  tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* agg_query_of gives the intended shape.                               *)
(* ------------------------------------------------------------------ *)

Theorem agg_query_of_split_proof : agg_query_of_split.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec.
  unfold agg_query_of_split_prop, aq_split, agg_query_of, aq_agg_atts.
  intros Q aggs.
  simpl.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* hasAgg.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma exists_inl_aux : forall (K X Y : Type) (l : list (K * X)),
  existsb (fun p : K * (X + Y) =>
             match snd p with inl _ => false | inr _ => true end)
          (map (fun p => (fst p, inl (snd p))) l) = false.
Proof.
  intros K X Y l. induction l as [|x l IH]; simpl.
  - reflexivity.
  - exact IH.
Qed.

Lemma exists_inr_aux : forall (K X Y : Type) (l : list (K * Y)),
  existsb (fun p : K * (X + Y) =>
             match snd p with inl _ => false | inr _ => true end)
          (map (fun p => (fst p, inr (snd p))) l) = true <-> l <> [].
Proof.
  intros K X Y l. induction l as [|x l IH]; simpl.
  - split; [discriminate | intros H; exfalso; apply H; reflexivity].
  - split; [intros _ H; discriminate | intros _; reflexivity].
Qed.

Theorem aq_has_agg_iff_proof : aq_has_agg_iff.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  unfold aq_has_agg_iff_prop.
  intros A.
  unfold aq_has_agg, aq_ret_clauses.
  rewrite existsb_app.
  rewrite exists_inl_aux.
  rewrite Bool.orb_false_l.
  apply exists_inr_aux.
Qed.

(* ------------------------------------------------------------------ *)
(* The frozen instance of the extended block.                           *)
(* ------------------------------------------------------------------ *)

Lemma qb_gens_of_app_aux : forall (V Ty En : Type)
    (l1 l2 : list (V * (En + Ty))),
  qb_gens_of (l1 ++ l2) = qb_gens_of l1 ++ qb_gens_of l2.
Proof.
  intros V Ty En l1 l2. induction l1 as [|[x [e|t]] l1 IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
  - exact IH.
Qed.

Lemma qb_sks_of_app_aux : forall (V Ty En : Type)
    (l1 l2 : list (V * (En + Ty))),
  qb_sks_of (l1 ++ l2) = qb_sks_of l1 ++ qb_sks_of l2.
Proof.
  intros V Ty En l1 l2. induction l1 as [|[x [e|t]] l1 IH]; simpl.
  - reflexivity.
  - exact IH.
  - rewrite IH. reflexivity.
Qed.

Lemma qb_gens_inl_aux : forall (V Ty En : Type) (new : list (V * En)),
  qb_gens_of (map (fun p => (fst p, (inl (snd p) : En + Ty))) new) = new.
Proof.
  intros V Ty En new. induction new as [|[a b] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma qb_sks_inl_aux : forall (V Ty En : Type) (new : list (V * En)),
  qb_sks_of (map (fun p => (fst p, (inl (snd p) : En + Ty))) new) = [].
Proof.
  intros V Ty En new. induction new as [|[a b] l IH]; simpl.
  - reflexivity.
  - exact IH.
Qed.

Theorem qa_ext_block_frozen_proof : qa_ext_block_frozen.
Proof.
  intros V Ty En1 Sym Fk1 Att1 Obj V_eq_dec En1_eq_dec.
  unfold qa_ext_block_frozen_prop.
  intros S0 S b g.
  unfold qa_to_frozen, qa_ext_block, qb_frozen.
  simpl.
  destruct (qa_new_gens V_eq_dec En1_eq_dec (qb_gens_of (qb_from b)) (qa_lgens g)) as [new|c] eqn:Hn.
  - simpl.
    rewrite qb_gens_of_app_aux, qb_gens_inl_aux.
    rewrite qb_sks_of_app_aux, qb_sks_inl_aux, app_nil_r.
    reflexivity.
  - reflexivity.
Qed.
