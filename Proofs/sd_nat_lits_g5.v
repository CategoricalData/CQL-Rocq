(* sd-natural: gap G5L' (sdnl_gap_unit_ty_w).
   Statement: Proofs/sd_nat_lits_gaps.v sdnl_gap_unit_ty (G5L) with ONE change:
   the sort hypothesis on t is read with literals declared,
   Spec.pi_universal.pu_sort_with... I [] t = Some (inl ty),
   in place of the plain sort_of over I's collage. Reason: in the lits unit
   square the gap is applied to hv = tf_sk_img h s0, whose only sort fact
   (Spec.sd_natural_lits.sdn_tf_valid_lits) is a pu_sort_with sort; the
   plain hypothesis would not apply (cf. G6L -> G6L').
   Proof: below. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Proofs.sd_gaps Proofs.sigma_sat_presents Proofs.sd_unit
  Proofs.delta_inst_valid Proofs.sd_base.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

From CqlCoq Require Spec.pi_universal Spec.map_respects_lits Spec.sd_natural_lits Spec.delta_trans.

Definition sdnl_gap_unit_ty_w : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (u : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (ty : Ty) (t : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec I [] t = Some (inl ty) ->
    exists w t' v,
      Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
        (Spec.sd_unit.sdu_out_trans u) t = inl w /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t
        = Spec.base_translate.tr_ok t' /\
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma u))
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma u)) t'
        = Spec.delta_inst.dl_ok v /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
        En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u)) [] w (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v).

(* ------------------------------------------------------------------ *)
(* The proof (helpers: Proofs/sd_nat_lits_g5_aux.v).                    *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Proofs.sd_nat_lits_g5_aux.

Lemma sdnl_gap_unit_ty_w_proof : sdnl_gap_unit_ty_w.
Proof.
  unfold sdnl_gap_unit_ty_w.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I u ty t Hmok _ Hinst Hdec Hsdu Hsort.
  eapply Proofs.sd_nat_lits_g5_aux.g5B_final; eassumption.
Qed.

Print Assumptions sdnl_gap_unit_ty_w_proof.
