(* Piece sd-valid: the unit's pu_eq_with gap
   sdv_gap_unit_resp, assembled from its proved steps.
   Split: Proofs.sd_valid_uresp_iface (sdvur_assembly) and
   Proofs.sd_valid_uresp_tymid_iface (sdvur_ty_mid_of_steps). *)

From CqlCoq Require Proofs.sd_valid_uresp_iface Proofs.sd_valid_uresp_tymid_iface
  Proofs.sd_valid_uresp_sorts Proofs.sd_valid_uresp_drop
  Proofs.sd_valid_uresp_ennf Proofs.sd_valid_uresp_cover
  Proofs.sd_valid_uresp_tmtalg Proofs.sd_valid_uresp_tmembed
  Proofs.sd_valid_uresp_tmsort.

Lemma sdv_gap_unit_resp_proof : Proofs.sd_valid_gaps.sdv_gap_unit_resp.
Proof.
  exact (Proofs.sd_valid_uresp_iface.sdvur_assembly
    Proofs.sd_valid_uresp_sorts.sdvur_step_en_sort_proof
    Proofs.sd_valid_uresp_sorts.sdvur_step_ty_sort_proof
    Proofs.sd_valid_uresp_drop.sdvur_step_drop_proof
    Proofs.sd_valid_uresp_ennf.sdvur_step_en_nf_proof
    (Proofs.sd_valid_uresp_tymid_iface.sdvur_ty_mid_of_steps
       Proofs.sd_valid_uresp_tmtalg.sdvur_tm_step_talg_proof
       Proofs.sd_valid_uresp_tmembed.sdvur_tm_step_embed_proof
       Proofs.sd_valid_uresp_tmsort.sdvur_tm_step_sort_proof)
    Proofs.sd_valid_uresp_cover.sdvur_step_ty_cover_proof).
Qed.

Print Assumptions sdv_gap_unit_resp_proof.
