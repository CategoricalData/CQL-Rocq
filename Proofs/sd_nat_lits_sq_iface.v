(* sd-natural: interface for the with-literals squares.

   Two step Props, each the lits form of a reduction lemma of
   Proofs/sd_natural.v:
     sdnl_unit_from    lits form of sd_unit_natural_from
                       (G1L, G2L, G3L, G4', G5L' -> sd_unit_natural_lits)
     sdnl_counit_from  lits form of sd_counit_natural_from
                       (G1L, G6L', G7, G8L -> sd_counit_natural_lits)
   G5L' and G6L' are the restated gaps (Proofs/sd_nat_lits_g5.v,
   Proofs/sd_nat_lits_g6p.v); the refuted G5L / G6L of
   Proofs/sd_nat_lits_gaps.v are NOT used.  G7 is the plain
   Proofs.sd_gaps.sdg_reprT_sort.

   Assembly (proved below): from the two step Props and the proved gaps to
   the two theorems.  G3L is still a hypothesis of the unit
   assembly until it is proved. *)

From CqlCoq Require Spec.sd_natural_lits Proofs.sd_gaps
  Proofs.sd_nat_lits_gaps Proofs.sd_nat_lits_g1 Proofs.sd_nat_lits_g268
  Proofs.sd_nat_lits_g5 Proofs.sd_nat_lits_g6p Proofs.sd_nat_gap_reprT_sort.

Definition sdnl_unit_from : Prop :=
  Proofs.sd_nat_lits_gaps.sdnl_gap_dt_finishes ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_trans_nf ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en ->
  Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w ->
  Spec.sd_natural_lits.sd_unit_natural_lits.

Definition sdnl_counit_from : Prop :=
  Proofs.sd_nat_lits_gaps.sdnl_gap_dt_finishes ->
  Proofs.sd_nat_lits_g6p.sdnl_gap_trans_sort_w ->
  Proofs.sd_gaps.sdg_reprT_sort ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_counit_ty ->
  Spec.sd_natural_lits.sd_counit_natural_lits.

Lemma sdnl_unit_assembly :
  sdnl_unit_from ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid ->
  Spec.sd_natural_lits.sd_unit_natural_lits.
Proof.
  intros F G3.
  exact (F Proofs.sd_nat_lits_g1.sdnl_gap_dt_finishes_proof
           Proofs.sd_nat_lits_g268.sdnl_gap_trans_nf_proof
           G3
           Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof
           Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w_proof).
Qed.

Lemma sdnl_counit_assembly :
  sdnl_counit_from -> Spec.sd_natural_lits.sd_counit_natural_lits.
Proof.
  intros F.
  exact (F Proofs.sd_nat_lits_g1.sdnl_gap_dt_finishes_proof
           Proofs.sd_nat_lits_g6p.sdnl_gap_trans_sort_w_proof
           Proofs.sd_nat_gap_reprT_sort.sdg_reprT_sort_proof
           Proofs.sd_nat_lits_g268.sdnl_gap_counit_ty_proof).
Qed.

Print Assumptions sdnl_unit_assembly.
Print Assumptions sdnl_counit_assembly.
