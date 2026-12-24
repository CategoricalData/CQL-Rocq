(* Piece sd-valid: the final assembly.
   sdvc_delta_eqs_sorted_proof closes the open Prop sdvc_delta_eqs_sorted
   (Proofs/sd_valid_counit_sorts.v) from the pieces:
   - sdes_unpack (Proofs/sd_valid_deqs_asm.v): the counit's hypotheses give
     the saturation, the type algebra, delta's output, W2, F, keys_agree.
   - sdes_cls (Proofs/sd_valid_delta_eqs_sorted.v): every equation of delta's
     output is a foreign-key, attribute or type-algebra equation.
   - sdes_fk_case, sdes_att_case, sdes_talg_case: one per kind.
   sdv_gap_counit_sorts_proof then assembles the gap Prop
   Proofs.sd_valid_gaps.sdv_gap_counit_sorts through sdvc_gap_of_core and
   sdvc_core_of_delta. No axioms; no unproved steps. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_saturate_correct Spec.base_saturate Spec.base_talg Spec.base_mapping
  Spec.base_schema Spec.base_schema_check Spec.base_mapping_check Spec.delta_inst
  Spec.sd_valid Spec.base_instance_check Spec.sd_counit Spec.base_diverge_guard.
From CqlCoq Require Proofs.sd_valid_gaps Proofs.sd_valid_counit_sorts Proofs.sd_valid_deqs_asm
  Proofs.sd_valid_delta_eqs_sorted Proofs.sd_valid_deqs_att Proofs.sd_valid_deqs_talg.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma sdvc_delta_eqs_sorted_proof : Proofs.sd_valid_counit_sorts.sdvc_delta_eqs_sorted.
Proof.
  unfold Proofs.sd_valid_counit_sorts.sdvc_delta_eqs_sorted.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7 e He.
  destruct (Proofs.sd_valid_deqs_asm.sdes_unpack V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7)
    as (JT & JA & C & dd & fuel' & HC & HS & HA & HD & W2 & F & HKF & HKA).
  subst C.
  pose proof H1 as Hm.
  destruct Hm as (_ & Hwfd & Hts & _).
  destruct (@Proofs.sd_valid_delta_eqs_sorted.sdes_cls V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    M JT JA (Spec.sd_counit.sdo_delta o) e HD He)
    as [(r & en & k & e2 & r' & Hr & Hk & Hdfk & ->)
       | [(r & en & att & ty & v & em & Hr & Hatt & Hv & Hem & ->)
         | (a & b & ea & eb & Hab & Ea & Eb & ->)]].
  - exact (@Proofs.sd_valid_delta_eqs_sorted.sdes_fk_case V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      Cls java_tys obj_test dd fuel' (Spec.base_collage.inst_collage JP) M JT JA
      (Spec.sd_counit.sdo_delta o) r en k e2 r' HS HA HD W2 F HKF Hr Hk Hdfk).
  - exact (@Proofs.sd_valid_deqs_att.sdes_att_case V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      Cls java_tys obj_test fk_var dd fuel' (Spec.base_collage.inst_collage JP) M JT JA
      (Spec.sd_counit.sdo_delta o) r en att ty v em HS HA HD H1 HKA Hr Hatt Hv Hem).
  - exact (@Proofs.sd_valid_deqs_talg.sdes_talg_case V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj Cls Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test dd fuel' M JP JT JA (Spec.sd_counit.sdo_delta o)
      HS HA HD H3 H4 Hwfd Hts a b ea eb Hab Ea Eb).
Qed.

Lemma sdv_gap_counit_sorts_proof : Proofs.sd_valid_gaps.sdv_gap_counit_sorts.
Proof.
  exact (Proofs.sd_valid_counit_sorts.sdvc_gap_of_core
           (Proofs.sd_valid_counit_sorts.sdvc_core_of_delta sdvc_delta_eqs_sorted_proof)).
Qed.

Print Assumptions sdvc_delta_eqs_sorted_proof.
Print Assumptions sdv_gap_counit_sorts_proof.
