(* Proofs for piece sd-valid: the two statements of Spec/sd_valid.v.  assembly.

   Each statement follows from three gap Props (Proofs/sd_valid_gaps.v,
   sd_unit_valid_from_gaps / sd_counit_valid_from_gaps):
     unit   resp   Proofs/sd_valid_uresp_all.v
     unit   shape  Proofs/sd_valid_unit.v
     unit   sorts  Proofs/sd_valid_unit.v
     counit resp   Proofs/sd_valid_cresp_all.v
     counit shape  Proofs/sd_valid_counit_shape.v
     counit sorts  Proofs/sd_valid_deqs_final.v *)

From CqlCoq Require Spec.sd_valid Proofs.sd_valid_gaps
  Proofs.sd_valid_unit Proofs.sd_valid_counit_shape Proofs.sd_valid_deqs_final
  Proofs.sd_valid_uresp_all Proofs.sd_valid_cresp_all.

Definition sd_unit_valid_proof : Spec.sd_valid.sd_unit_valid :=
  Proofs.sd_valid_gaps.sd_unit_valid_from_gaps
    Proofs.sd_valid_uresp_all.sdv_gap_unit_resp_proof
    Proofs.sd_valid_unit.sdvu_gap_unit_shape_proof
    Proofs.sd_valid_unit.sdvu_gap_unit_sorts_proof.

Definition sd_counit_valid_proof : Spec.sd_valid.sd_counit_valid :=
  Proofs.sd_valid_gaps.sd_counit_valid_from_gaps
    Proofs.sd_valid_cresp_all.sdv_gap_counit_resp_proof
    Proofs.sd_valid_counit_shape.sdvc_gap_counit_shape_proof
    Proofs.sd_valid_deqs_final.sdv_gap_counit_sorts_proof.

Print Assumptions sd_unit_valid_proof.
Print Assumptions sd_counit_valid_proof.
