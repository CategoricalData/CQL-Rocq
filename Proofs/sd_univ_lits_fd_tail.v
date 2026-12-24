(* sd-universal-lits: the gap
   Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail, assembled from the steps of
   Proofs/sd_univ_lits_fd_iface.v and Proofs/sd_univ_lits_fd_gr_iface.v.
   Nothing admitted, no axioms. *)

From CqlCoq Require Proofs.sd_univ_lits_reduce Proofs.sd_univ_lits_fd_iface
  Proofs.sd_univ_lits_fd_gr_iface Proofs.sd_univ_lits_fd_sf
  Proofs.sd_univ_lits_fd_gfp Proofs.sd_univ_lits_fd_dg
  Proofs.sd_univ_lits_fd_gr_gens Proofs.sd_univ_lits_fd_gr_eqs
  Proofs.sd_univ_lits_fd_geneval Proofs.sd_univ_lits_fd_att
  Proofs.sd_univ_lits_fd_sk.

Lemma sdul_gap_fd_tail_proof : Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail.
Proof.
  exact (Proofs.sd_univ_lits_fd_iface.sdul_gap_fd_tail_of_steps
    Proofs.sd_univ_lits_fd_sf.sdul_fd_sf_proof
    Proofs.sd_univ_lits_fd_gfp.sdul_fd_g_proof
    Proofs.sd_univ_lits_fd_dg.sdul_fd_dg_proof
    Proofs.sd_univ_lits_fd_gfp.sdul_fd_fp_proof
    (Proofs.sd_univ_lits_fd_gr_iface.sdul_fds_gen_row_from
       Proofs.sd_univ_lits_fd_gr_gens.sdul_gr_gens_proof
       Proofs.sd_univ_lits_fd_gr_eqs.sdul_gr_eqs_proof)
    Proofs.sd_univ_lits_fd_geneval.sdul_fds_gen_eval_proof
    (Proofs.sd_univ_lits_fd_sk.sdul_fds_sk_from
       Proofs.sd_univ_lits_fd_att.sdul_sdus_att_proof)).
Qed.

Print Assumptions sdul_gap_fd_tail_proof.
