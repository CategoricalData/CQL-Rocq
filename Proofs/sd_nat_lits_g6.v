(* sd-natural, G6L.
   RESULT: sdnl_gap_trans_sort is FALSE as stated.  See
   sdnl_gap_trans_sort_false below: a concrete counterexample.
   The plain collage (inst_collage) declares an external value (t_obj o ty)
   only when an equation mentions it (kb_obj_entries), but the lits-validity
   of a transform only asks pu_sort_with for the image of a null, which
   declares accepted literals itself.  So a null s: ty sent to a literal
   that no equation of the target mentions has image sort None in the plain
   collage of the target, while the gap's conclusion asks for Some (inl ty). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_transform
  Spec.base_instance Spec.base_collage Spec.base_typeside Spec.base_schema
  Spec.base_sig Spec.sd_natural_lits.
From CqlCoq Require Import Proofs.sd_nat_lits_gaps Proofs.sd_nat_lits_g268.

Set Warnings "-register-all".

Definition cx_dec (x y : unit) : {x = y} + {x <> y}.
Proof. left. destruct x, y. reflexivity. Defined.
Definition cx_edec (x y : Empty_set) : {x = y} + {x <> y}.
Proof. destruct x. Defined.

Definition cx_ts : typeside unit unit Empty_set unit :=
  Build_typeside (Build_base_sig [tt] []) [].
Definition cx_sch : schema unit unit Empty_set Empty_set Empty_set Empty_set unit :=
  Build_schema cx_ts [] [] [] [].
Definition cx_src : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit unit :=
  Build_inst_pres cx_sch [] [(tt, tt)] [].
Definition cx_dst : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit unit :=
  Build_inst_pres cx_sch [] [] [].

Definition cx_t : transform unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit Empty_set unit unit :=
  Build_transform cx_src cx_dst [] [(tt, t_obj tt tt)].

Definition cx_tys : list (unit * unit) := [(tt, tt)].
Definition cx_test : unit -> unit -> obj_verdict := fun _ _ => obj_ok.

Lemma cx_valid : sdn_tf_valid_lits cx_tys cx_test cx_dec cx_dec cx_edec
  cx_edec cx_edec cx_edec cx_dec cx_edec cx_dec cx_dec cx_edec cx_t.
Proof.
  unfold sdn_tf_valid_lits.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - unfold Spec.base_transform_id_comp.tf_total. split.
    + intros g Hg. destruct Hg as [x Hx]. destruct x.
    + intros s Hs. exists (t_obj tt tt). reflexivity.
  - unfold Spec.base_transform_id_comp.tf_names_in_dst. split.
    + intros g v Hg. destruct Hg as [x Hx]. destruct x.
    + intros s v Hs Hv. cbn in Hv. injection Hv as <-. cbn. exact I.
  - intros g en v Hm. destruct Hm as [l1 [l2 [Hm _]]]. destruct g.
  - intros s ty v Hm Hv. destruct ty. cbn in Hv. injection Hv as <-.
    vm_compute. reflexivity.
  - intros e He. destruct He.
Qed.

Lemma sdnl_gap_trans_sort_false : ~ sdnl_gap_trans_sort.
Proof.
  intro H.
  pose proof (H unit unit Empty_set Empty_set Empty_set Empty_set Empty_set
    unit Empty_set unit unit unit cx_dec cx_dec cx_edec cx_edec cx_edec
    cx_edec cx_dec cx_edec cx_dec cx_dec cx_tys cx_test cx_edec cx_t
    (t_sk tt) (t_obj tt tt) (inl tt) eq_refl cx_valid) as H1.
  assert (Hs : sort_of cx_dec cx_dec cx_edec cx_edec cx_edec cx_edec cx_dec
    cx_dec cx_edec (col_theory (inst_collage (tf_src cx_t))) [] (t_sk tt)
    = Some (inl tt)) by (vm_compute; reflexivity).
  specialize (H1 Hs eq_refl).
  vm_compute in H1. discriminate H1.
Qed.

Print Assumptions sdnl_gap_trans_sort_false.
