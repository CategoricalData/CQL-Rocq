(* Proofs for piece eval-agg-inst. Statements: Spec/eval_agg_inst.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>. *)

From Stdlib Require Import List PeanoNat Bool Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_agg_query.
From CqlCoq Require Import Spec.eval_agg_inst.

(* Implicit section arguments for the constants used below, local to this
   file (the spec file itself does the same for its term constructors). *)
#[local] Arguments ag_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y} _ _.
#[local] Arguments ag_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X} _.
#[local] Arguments ag_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X} _.
#[local] Arguments ag_of_ev {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X} _.
#[local] Arguments ag_of_option {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X} _ _.
#[local] Arguments ag_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y} _ _.
#[local] Arguments ag_sort {V Ty Sym Att1 Sk Obj} _.
#[local] Arguments ag_is_obj {V Ty Sym Att1 Sk Obj} _.
#[local] Arguments ag_fold {V Ty Sym Att1 Sk Obj} _ _ _ _.

(* ------------------------------------------------------------------ *)
(* Generic facts about filter, used for the sort.                       *)
(* ------------------------------------------------------------------ *)

Lemma ea_filter_perm : forall (X : Type) (p : X -> bool) (l : list X),
  Permutation (filter p l ++ filter (fun x => negb (p x)) l) l.
Proof.
  intros X p l. induction l as [|x l IH]; simpl.
  - reflexivity.
  - destruct (p x) eqn:Hp; simpl.
    + apply perm_skip. exact IH.
    + apply Permutation_trans with (x :: (filter p l ++ filter (fun y => negb (p y)) l)).
      * apply Permutation_sym. apply Permutation_middle.
      * apply perm_skip. exact IH.
Qed.

Lemma ea_filter_all_true : forall (X : Type) (p : X -> bool) (l : list X),
  (forall t, In t l -> p t = true) -> filter p l = l.
Proof.
  intros X p. induction l as [|x l IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)). f_equal. apply IH.
    intros t Ht. apply H. right. exact Ht.
Qed.

Lemma ea_filter_all_false : forall (X : Type) (p : X -> bool) (l : list X),
  (forall t, In t l -> p t = false) -> filter p l = [].
Proof.
  intros X p. induction l as [|x l IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)). apply IH.
    intros t Ht. apply H. right. exact Ht.
Qed.

Lemma ea_sort_one : forall (X : Type) (p : X -> bool) (t : X),
  filter p [t] ++ filter (fun x => negb (p x)) [t] = [t].
Proof.
  intros X p t. simpl. destruct (p t) eqn:H; simpl; reflexivity.
Qed.

Lemma ea_sort_two : forall (X : Type) (p : X -> bool) (z v : X),
  filter p [z; v] ++ filter (fun x => negb (p x)) [z; v]
  = if p v && negb (p z) then [v; z] else [z; v].
Proof.
  intros X p z v. simpl.
  destruct (p z) eqn:Hz; destruct (p v) eqn:Hv; simpl; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The six propositions.                                                *)
(* ------------------------------------------------------------------ *)

Theorem ag_sort_perm_proof : ag_sort_perm.
Proof.
  unfold ag_sort_perm, ag_sort_perm_prop.
  intros V Ty Sym Att1 Sk Obj l.
  unfold ag_sort.
  apply Permutation_sym.
  apply ea_filter_perm.
Qed.

Theorem ag_sort_no_obj_proof : ag_sort_no_obj.
Proof.
  unfold ag_sort_no_obj, ag_sort_no_obj_prop.
  intros V Ty Sym Att1 Sk Obj l H.
  unfold ag_sort.
  rewrite (ea_filter_all_false _ _ l H).
  rewrite (ea_filter_all_true _ (fun t => negb (ag_is_obj t)) l).
  - reflexivity.
  - intros t Ht. rewrite (H t Ht). reflexivity.
Qed.

Theorem ag_default_orders_ok_proof : ag_default_orders_ok.
Proof.
  unfold ag_default_orders_ok, ag_default_orders_ok_prop.
  intros V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj.
  unfold ag_plan_order_ok, ag_row_order_ok, ag_plan_as_written, ag_rows_as_found.
  split; intros; apply Permutation_refl.
Qed.

Theorem ag_value_empty_group_proof : ag_value_empty_group.
Proof.
  unfold ag_value_empty_group, ag_value_empty_group_prop.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec.
  intros po ro Hro T Ta q a e b b' g r Hext Hloc.
  unfold ag_row_order_ok in Hro.
  unfold ag_value_ord.
  rewrite Hext.
  cbn [ag_bind].
  rewrite Hloc.
  cbn [ag_bind ag_of_ev].
  assert (Hn : ro r [] = []) by exact (Permutation_nil (Hro r [])).
  rewrite Hn.
  cbn [ag_map ag_bind].
  match goal with
  | |- ag_bind ?r ?f = ag_bind ?r ?g => destruct r as [z|w]
  end.
  - cbn [ag_bind].
    match goal with
    | |- ag_bind ?r ?f = ag_bind ?r ?g => destruct r as [op|w']
    end.
    + cbn [ag_bind ag_of_option ag_fold].
      unfold ag_sort. rewrite ea_sort_one. cbn [ag_fold fold_left ag_of_option].
      reflexivity.
    + cbn [ag_bind]. reflexivity.
  - cbn [ag_bind]. reflexivity.
Qed.

Theorem ag_value_no_local_from_proof : ag_value_no_local_from.
Proof.
  unfold ag_value_no_local_from, ag_value_no_local_from_prop.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec.
  intros po ro Hpo Hro T Ta q a e b b' g r z v op Hlg Hext Hz Hv Hop.
  unfold ag_plan_order_ok in Hpo.
  unfold ag_row_order_ok in Hro.
  assert (Hpo0 : po [] = []) by exact (Permutation_nil (Hpo [])).
  assert (Hr : ro r [r] = [r]) by exact (Permutation_length_1_inv (Hro r [r])).
  unfold ag_value_ord, ag_local_rows_ord, ag_plan.
  rewrite Hext.
  cbn [ag_bind].
  rewrite Hlg.
  cbn [ag_first_entries ag_local_loop ag_bind ag_of_ev].
  rewrite Hpo0.
  cbn [ag_local_loop ag_bind ag_of_ev].
  rewrite Hz.
  rewrite Hr.
  cbn [ag_map ag_bind ag_of_ev].
  rewrite Hv.
  cbn [ag_bind ag_of_ev].
  rewrite Hop.
  cbn [ag_bind ag_of_ev].
  unfold ag_sort.
  rewrite ea_sort_two.
  match goal with
  | |- context [if ?c then _ else _] => destruct c eqn:Hc
  end.
  - cbn [ag_of_option ag_fold fold_left]. reflexivity.
  - cbn [ag_of_option ag_fold fold_left]. reflexivity.
Qed.

Theorem agg_eval_base_proof : agg_eval_base.
Proof.
  unfold agg_eval_base, agg_eval_base_prop.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.
  intros po ro A T Ta q o H.
  unfold agg_eval_ord in H.
  destruct (eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec (aq_base A) T Ta q) as [base|w] eqn:Hev.
  - cbn [ag_of_ev ag_bind] in H.
    match goal with H : ag_bind ?r _ = _ |- _ => destruct r as [tbl|w'] end.
    + cbn [ag_bind] in H.
      match goal with H : ag_bind ?r _ = _ |- _ => destruct r as [atts|w''] end.
      * cbn [ag_bind] in H. inversion H. reflexivity.
      * cbn [ag_bind] in H. discriminate H.
    + cbn [ag_bind] in H. discriminate H.
  - cbn [ag_of_ev ag_bind] in H. discriminate H.
Qed.
