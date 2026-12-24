(* Proof of the step sbc_step_sig_pres (Proofs/sigma_by_chase_iface.v),
   which is part of the interface for Spec.sigma_by_chase.sigma_by_chase_iso
   (piece sigma-by-chase).
   The step: an ok answer of sigma_tables gives sigma_pres = sp_ok (its
   presentation), and that presentation's schema is map_dst M.
   Proof: the answer is ok only if sigma_pres was ok (the presentation is the
   one sigma_pres gave), and sigma_pres_ok_iff (Proofs.sigma_pres) gives the
   schema. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.sigma_pres Spec.sigma_tables
  Proofs.sigma_pres Proofs.sigma_by_chase_iface.

Theorem sbc_step_sig_pres_proof : Proofs.sigma_by_chase_iface.sbc_step_sig_pres.
Proof.
  unfold Proofs.sigma_by_chase_iface.sbc_step_sig_pres.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    o_s d_s fuel_s M I out.
  unfold sigma_tables.
  revert out.
  destruct (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I)
    as [e | J] eqn:Hp;
  repeat match goal with
  | |- context [match ?x with _ => _ end] => destruct x
  end.
  all: intros out H; try discriminate H.
  all: injection H as <-.
  all: cbn.
  all: split.
  - reflexivity.
  - exact (proj1 (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                    M I _ ) Hp)).
Qed.

Print Assumptions sbc_step_sig_pres_proof.
