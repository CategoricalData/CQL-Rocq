(* sd-natural, lits gaps: G1L.
   Proves Proofs.sd_nat_lits_gaps.sdnl_gap_dt_finishes.

   The statement is, hypothesis for hypothesis, the one of
   Proofs.sd_univ_lits_reduce.sdul_dt_finishes (sd-universal-lits), whose
   proof (Proofs.sd_univ_lits_dt_finishes) already does the lits version
   of the sdng1_intoY step: generator images are moved from the lits
   theory to the plain theory by Proofs.sd_univ_lits_entity, and null
   images are read in the collage with their literals declared
   (sdng1_intoY at that collage).  So no new shape lemmas are needed here.
   The two statements are unfolded to the same text; the proof is by
   conversion. *)

From CqlCoq Require Proofs.sd_nat_lits_gaps Proofs.sd_univ_lits_reduce
  Proofs.sd_univ_lits_dt_finishes.

Lemma sdnl_gap_dt_finishes_proof :
  Proofs.sd_nat_lits_gaps.sdnl_gap_dt_finishes.
Proof.
  exact Proofs.sd_univ_lits_dt_finishes.sdul_dt_finishes_proof.
Qed.

Print Assumptions sdnl_gap_dt_finishes_proof.
