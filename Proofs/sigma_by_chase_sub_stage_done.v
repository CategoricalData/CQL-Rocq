(* Proof of the sub-step sbc2_stage_done (piece sigma-by-chase),
   from sbc2_input_stage, sbc2_round_stage and sbc2_loop_stage. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.

Lemma sbc2_chg_in_inj : forall (Gen V : Type) (a b : Gen),
  @chg_in Gen V a = @chg_in Gen V b -> a = b.
Proof. intros Gen V a b H. injection H as H. exact H. Qed.

Lemma sbc2_chk_in_inj : forall (Sk V : Type) (a b : Sk),
  @chk_in Sk V a = @chk_in Sk V b -> a = b.
Proof. intros Sk V a b H. injection H as H. exact H. Qed.

Theorem sbc2_stage_done_proof :
  Proofs.sigma_by_chase_iface2.sbc2_input_stage ->
  Proofs.sigma_by_chase_iface2.sbc2_round_stage ->
  Proofs.sigma_by_chase_iface2.sbc2_loop_stage ->
  Proofs.sigma_by_chase_iface2.sbc2_stage_done.
Proof.
  intros Hin Hrd Hlp.
  unfold sbc2_stage_done.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros Hh r J t Hrun.
  unfold sbc_done_run in Hrun. cbv zeta in Hrun.
  destruct Hrun as (C & eds0 & I0 & HC & Heds & Hinp & Hch).
  unfold ch_chase in Hch.
  destruct (ch_first_type_var _) as [[i v]|] eqn:Hftv; [discriminate|].
  destruct (ch_triggers _ _ _ _ _ _ _ _ _ None rfuel _ I0) as [ts|w] eqn:Htr0;
    [|discriminate].
  destruct ts as [|tr ts']; [discriminate|].
  destruct n as [|n']; [discriminate|].
  destruct (ch_round _ _ _ _ _ _ _ _ _ _ _ _ _ o d_co d_po fuel _ I0 (tr :: ts'))
    as [[J1 u]|w] eqn:Hrnd; [|discriminate].
  destruct (ch_compose _ _ _ _ _ _) as [t1|e] eqn:Hcmp; [|discriminate].
  destruct (Hin V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel (S n') fuel_s M I out C eds0 I0 Hh HC Heds Hinp)
    as (igb & isb & Hpre).
  destruct (Hrd V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel (S n') fuel_s M I out C eds0 igb isb I0 _
    (@chg_in Gen V) (@chk_in Sk V) _ J1 u t1
    (sbc2_chg_in_inj Gen V) (sbc2_chk_in_inj Sk V) Hpre Htr0 Hrnd Hcmp)
    as (igb' & isb' & Hpre1).
  destruct (Hlp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n' fuel_s M I out C eds0 igb' isb' 1 r J1 t1 J t Hpre1 Hch)
    as (igb2 & isb2 & Hpre2 & Htr2).
  exists C, eds0, igb2, isb2.
  split; assumption.
Qed.

Print Assumptions sbc2_stage_done_proof.
