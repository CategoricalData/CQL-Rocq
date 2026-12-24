(* Sub-step sbc2_stage_in (piece sigma-by-chase): input
   satisfied gives a stage with no triggers.
   Route: the run gives C, eds0, I0 with sbc_input = inl I0 and
   ch_chase = cho_input_satisfied J t; sbcn_chase_in gives J = I0 and
   t = tf_id; the stage comes from sbc2_input_stage; the border lemma
   ch_chase_input_satisfied_iff gives no triggers (after the
   type-variable refusal is ruled out by the same chase equation). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.base_transform_id_comp Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_by_chase
  Proofs.rel_chase Proofs.base_transform_id_comp Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_step_in_nulls.
Set Warnings "-register-all".

Theorem sbc2_stage_in_proof :
  Proofs.sigma_by_chase_iface2.sbc2_input_stage ->
  Proofs.sigma_by_chase_iface2.sbc2_stage_in.
Proof.
  intros Hstage.
  unfold sbc2_stage_in.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co
    d_po d_s fuel rfuel n fuel_s M I out Hh J t Hrun.
  unfold sbc_in_run in Hrun. cbv zeta in Hrun.
  destruct Hrun as [C [eds0 [I0 [HC [Heds [Hin Hch]]]]]].
  pose proof Hch as Hch0.
  apply sbcn_chase_in in Hch as [-> ->].
  destruct (Hstage V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s
    d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 I0 Hh HC Heds Hin)
    as [igb [isb Hpre]].
  exists C, eds0, igb, isb. split; [exact Hpre|].
  set (En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  set (Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  set (Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  assert (Hf : ch_first_type_var
    (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) = None).
  { destruct (ch_first_type_var
      (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)))
      as [[i v]|] eqn:Ef; [|reflexivity].
    exfalso. unfold ch_chase in Hch0. rewrite Ef in Hch0. discriminate Hch0. }
  exact (proj1 (ch_chase_input_satisfied_iff_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec None rfuel o d_co d_po fuel _ n I0 Hf) Hch0).
Qed.

Print Assumptions sbc2_stage_in_proof.
