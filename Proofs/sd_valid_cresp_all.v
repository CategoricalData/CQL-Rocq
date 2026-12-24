(* Piece sd-valid: the counit's pu_eq_with gap
   sdv_gap_counit_resp, assembled from its proved steps.
   Split: Proofs.sd_valid_cresp_iface (sdvcr_assembly_fine). *)

From CqlCoq Require Proofs.sd_valid_cresp_iface
  Proofs.sd_valid_cresp_fk Proofs.sd_valid_cresp_atty
  Proofs.sd_valid_cresp_attc Proofs.sd_valid_cresp_talg.

Lemma sdv_gap_counit_resp_proof : Proofs.sd_valid_gaps.sdv_gap_counit_resp.
Proof.
  exact (Proofs.sd_valid_cresp_iface.sdvcr_assembly_fine
    Proofs.sd_valid_cresp_fk.sdvcr_step_fk_proof
    Proofs.sd_valid_cresp_atty.sdvcr_step_att_y_proof
    Proofs.sd_valid_cresp_attc.sdvcr_step_att_c_proof
    Proofs.sd_valid_cresp_talg.sdvcr_step_talg_proof).
Qed.

Print Assumptions sdv_gap_counit_resp_proof.
