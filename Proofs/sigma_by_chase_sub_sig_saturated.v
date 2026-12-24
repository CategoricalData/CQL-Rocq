(* Proof of the sub-step sbc2_sig_saturated
   (Proofs/sigma_by_chase_iface2.v, piece sigma-by-chase).
   Sigma's output is saturated for its presentation over sigma_collage.
   From the unfolded answer of sigma_tables (sgt_ok_parts): the schema of
   the presentation is map_dst M (sbc_step_sig_pres), its check comes from
   the hypotheses, inst_check from sbc2_sig_inst_check, sat_presents from
   sigma_sat_presents_proof (with d_s right), typed rows from
   sbc2_sat_typed, and talg_of straight from the answer. The leaf
   sbc2_guarded_presents is taken as hypothesis but not needed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.sigma_sat_presents
  Proofs.sigma_tables Proofs.sigma_sat_presents
  Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_step_sig_pres.

Theorem sbc2_sig_saturated_proof :
  Proofs.sigma_by_chase_iface2.sbc2_sat_typed ->
  Proofs.sigma_by_chase_iface2.sbc2_guarded_presents ->
  Proofs.sigma_by_chase_iface2.sbc2_sig_inst_check ->
  Proofs.sigma_by_chase_iface2.sbc2_sig_saturated.
Proof.
  intros Hty _ Hic.
  unfold Proofs.sigma_by_chase_iface2.sbc2_sig_saturated.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po
    d_s fuel_s M I out Hh.
  pose proof (Hic V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s
    d_in d_co d_po d_s fuel_s M I out Hh) as Hic'.
  destruct Hh as (_ & _ & _ & Hdr & _ & _ & _ & _ & Hsd & _ & _ & Hst).
  destruct (sgt_ok_parts V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o_s d_s fuel_s M I out Hst) as (HP & Hc & Hsg & Ht).
  pose proof (proj2 (sbc_step_sig_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o_s d_s
    fuel_s M I out Hst)) as Hsch.
  rewrite Hc in Hsg, Ht.
  unfold Proofs.sigma_by_chase_iface2.sbc2_saturated.
  refine (conj _ (conj Hic' (conj _ (conj _ (conj Ht (or_intror eq_refl)))))).
  - rewrite Hsch. exact Hsd.
  - exact (sigma_sat_presents_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o_s
      d_s fuel_s M I out Hdr Hst).
  - exact (Hty V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec o_s d_s fuel_s (sgt_out_pres out)
      (sgt_out_tables out) (sigma_collage (sgt_out_pres out))
      (eq_trans (f_equal _ Hsch) Hsd) Hic' (or_intror eq_refl) Hsg).
Qed.

Print Assumptions sbc2_sig_saturated_proof.
