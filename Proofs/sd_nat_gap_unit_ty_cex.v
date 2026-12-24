From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_sound Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.base_saturate_correct
  Spec.base_translate Spec.base_instance_check Spec.base_sig Spec.base_typeside
  Spec.delta_inst Spec.delta_trans Spec.sigma_tables Spec.sd_unit Spec.sd_natural
  Proofs.sd_gaps Proofs.base_decide_sound.

Definition sdng5_U : forall x y : unit, {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition sdng5_E : forall x y : Empty_set, {x = y} + {x <> y}.
Proof. intros x. destruct x. Defined.

Definition sdng5_ts : typeside unit unit Empty_set unit :=
  Build_typeside (Build_base_sig [tt] []) [].
Definition sdng5_S : schema unit unit Empty_set Empty_set Empty_set Empty_set unit :=
  Build_schema sdng5_ts [] [] [] [].
Definition sdng5_M : mapping unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set Empty_set Empty_set unit :=
  Build_mapping sdng5_S sdng5_S [] [] [].
Definition sdng5_o : term unit unit Empty_set Empty_set Empty_set Empty_set Empty_set unit :=
  t_obj _ _ _ _ _ _ _ _ tt tt.
Definition sdng5_I : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set Empty_set unit :=
  Build_inst_pres sdng5_S [] [] [Build_inst_eq sdng5_o sdng5_o].
Definition sdng5_d : decider unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set Empty_set unit
    (collage unit unit Empty_set Empty_set Empty_set Empty_set Empty_set Empty_set unit) :=
  fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "no")).

Definition sdng5_run :=
  sd_unit sdng5_U sdng5_U sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E
    sdng5_E sdng5_E sdng5_U (mk_diverge_opts true 32%Z) sdng5_d 10 sdng5_M sdng5_I.


Lemma sdng5_map_ok : sdn_mapping_ok [(tt, tt)] (fun _ _ => obj_ok) tt sdng5_M.
Proof.
  unfold sdn_mapping_ok. simpl.
  repeat split; simpl; try (intros; contradiction);
      try (intros ? ? ? Ha; destruct Ha);
      try (intros ? Ha; destruct Ha); try (intros ? [? Ha]; destruct Ha).
Qed.

Lemma sdng5_inst_on : sdn_inst_on [(tt, tt)] (fun _ _ => obj_ok) (map_src sdng5_M) sdng5_I.
Proof.
  split; [reflexivity|].
  repeat split; simpl; try (intros ? ? ? Ha; destruct Ha);
    try (intros ? ? Ha; destruct Ha).
  intros e [He|[]]. subst e. exists (s_ty tt). simpl.
  split; apply hs_obj with (c := tt); try reflexivity;
    try (exists [], []; split; [reflexivity| simpl; auto]); simpl; auto.
  all: first [intros ? [] | unfold sig_has_sort; simpl; auto].
Qed.

Lemma sdng5_counterexample : ~ sdg_unit_ty.
Proof.
  unfold sdg_unit_ty. intro H.
  assert (Hrun : exists u, sdng5_run = sdu_ok u) by (eexists; vm_compute; reflexivity).
  destruct Hrun as [u Hrun].
  assert (Hresp : sdn_mapping_respects sdng5_U sdng5_U sdng5_E sdng5_E sdng5_E
    sdng5_E sdng5_E sdng5_E sdng5_E sdng5_U sdng5_M).
  { intros e He. destruct He. }
  assert (Hd : sdn_decider_right sdng5_U sdng5_U sdng5_E sdng5_E sdng5_E
    sdng5_E sdng5_E sdng5_U sdng5_E sdng5_d).
  { intros fuel Z q Hq. unfold sdng5_d in Hq. injection Hq as <-.
    intros c l r _. split; discriminate. }
  assert (Hsort : sort_of sdng5_U sdng5_U sdng5_E sdng5_E sdng5_E sdng5_E
    sdng5_E sdng5_U sdng5_E (col_theory (inst_collage sdng5_I)) [] sdng5_o
    = Some (inl tt)) by (vm_compute; reflexivity).
  destruct (H unit unit Empty_set Empty_set Empty_set Empty_set Empty_set
    Empty_set Empty_set Empty_set Empty_set unit unit
    sdng5_U sdng5_U sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E sdng5_E
    sdng5_E sdng5_E sdng5_U [(tt, tt)] (fun _ _ => obj_ok) tt
    (mk_diverge_opts true 32%Z) sdng5_d 10 sdng5_M sdng5_I u tt sdng5_o
    sdng5_map_ok Hresp sdng5_inst_on Hd Hrun Hsort)
    as [w [t' [v [Hw [Ht [Hv Hp]]]]]].
  vm_compute in Hrun. injection Hrun as <-.
  vm_compute in Hw. injection Hw as <-.
  vm_compute in Ht. injection Ht as <-.
  vm_compute in Hv. injection Hv as <-.
  apply provable_well_sorted_proof in Hp.
  destruct Hp as [_ [s [Hs _]]]. vm_compute in Hs. discriminate.
Qed.
Print Assumptions sdng5_counterexample.
