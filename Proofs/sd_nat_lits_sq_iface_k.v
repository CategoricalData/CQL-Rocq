(* sd-natural, repair r1: the unit interface with the
   K forms of G1L, G2L, G3L (Proofs/sd_nat_lits_wk.v).

     sdnl_unit_from_K      G1L' -> G2L' -> G3L' -> G4' -> G5L'
                           -> sd_unit_natural_lits
                           (proved in Proofs/sd_nat_lits_sq_unit_k.v)
     sdnl_unit_assembly_K  sdnl_unit_from_K -> G2L' -> G3L'
                           -> sd_unit_natural_lits  (proved here: G1L', G4',
                           G5L' are applied as proved gaps)
   G4' is Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en (proved there), G5L' is
   Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w (proved there).  The refuted
   G3L is NOT used. *)

From CqlCoq Require Spec.sd_natural_lits Proofs.sd_nat_lits_gaps
  Proofs.sd_nat_lits_g5 Proofs.sd_nat_lits_wk.

Definition sdnl_unit_from_K : Prop :=
  Proofs.sd_nat_lits_wk.sdnl_gap_dt_finishes_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_trans_nf_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en ->
  Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w ->
  Spec.sd_natural_lits.sd_unit_natural_lits.

Lemma sdnl_unit_assembly_K :
  sdnl_unit_from_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_trans_nf_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K ->
  Spec.sd_natural_lits.sd_unit_natural_lits.
Proof.
  intros F G2 G3.
  exact (F Proofs.sd_nat_lits_wk.sdnl_gap_dt_finishes_K_proof
           G2 G3
           Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof
           Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w_proof).
Qed.

Print Assumptions sdnl_unit_assembly_K.

(* G2L' is proved too (Proofs.sd_nat_lits_wk.sdnl_gap_trans_nf_K_proof), so
   only G3L' remains. *)
Lemma sdnl_unit_assembly_K3 :
  sdnl_unit_from_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K ->
  Spec.sd_natural_lits.sd_unit_natural_lits.
Proof.
  intros F G3.
  exact (sdnl_unit_assembly_K F Proofs.sd_nat_lits_wk.sdnl_gap_trans_nf_K_proof G3).
Qed.

Print Assumptions sdnl_unit_assembly_K3.
