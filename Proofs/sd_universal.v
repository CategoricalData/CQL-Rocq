(* Proofs of sd-universal.

   The reduction lives in Proofs/sd_univ_reduce.v: the three statements
   follow (Qed) from the gaps sdu_gap_fs_tail and sdu_gap_fd_tail.
   sdu_gap_fs_tail is proved in Proofs/sd_univ_gap_fs.v.  sdu_gap_fd_tail
   is assembled below from its sub-gaps:
     Proofs/sd_univ_gap_fd.v         sf, g, fp (and the reduction)
     Proofs/sd_univ_gap_fd_dg.v      dg
     Proofs/sd_univ_gap_fd_same.v    same <- fds_gen, fds_sk
     Proofs/sd_univ_gap_fds_gen_row.v fds_gen_row <- gr_gens, gr_eqs
     Proofs/sd_univ_gap_gr_gens.v, sd_univ_gap_gr_eqs.v
     Proofs/sd_univ_gap_fds_eval_sk.v fds_gen_eval
     Proofs/sd_univ_gap_fds_sk.v     fds_sk <- sdus_att
     Proofs/sd_univ_gap_sdus_att.v   sdus_att
   Nothing is admitted. *)

From CqlCoq Require Import Proofs.sd_univ_reduce.
From CqlCoq Require Import Proofs.sd_univ_gap_fs.
From CqlCoq Require Import Proofs.sd_univ_gap_fd Proofs.sd_univ_gap_fd_dg
  Proofs.sd_univ_gap_fd_same Proofs.sd_univ_gap_fds_gen_row
  Proofs.sd_univ_gap_gr_gens Proofs.sd_univ_gap_gr_eqs
  Proofs.sd_univ_gap_fds_eval_sk Proofs.sd_univ_gap_fds_sk
  Proofs.sd_univ_gap_sdus_att.

Definition sd_universal_from_sigma_proof : Spec.sd_universal.sd_universal_from_sigma :=
  Proofs.sd_univ_reduce.sd_universal_from_sigma_from
    Proofs.sd_univ_gap_fs.sdu_gap_fs_tail_proof.

Definition sdu_fd_same_proof : Proofs.sd_univ_gap_fd.sdu_fd_same :=
  Proofs.sd_univ_gap_fd_same.sdu_fd_same_from
    (Proofs.sd_univ_gap_fd_same.sdu_fds_gen_from
       (Proofs.sd_univ_gap_fds_gen_row.sdu_fds_gen_row_from
          Proofs.sd_univ_gap_gr_gens.sdu_gr_gens_proof
          Proofs.sd_univ_gap_gr_eqs.sdu_gr_eqs_proof)
       Proofs.sd_univ_gap_fds_eval_sk.sdu_fds_gen_eval_proof)
    (Proofs.sd_univ_gap_fds_sk.sdu_fds_sk_from
       Proofs.sd_univ_gap_sdus_att.sdus_att_proof).

Definition sdu_gap_fd_tail_proof : Proofs.sd_univ_reduce.sdu_gap_fd_tail :=
  Proofs.sd_univ_gap_fd.sdu_gap_fd_tail_from
    Proofs.sd_univ_gap_fd.sdu_fd_sf_proof
    Proofs.sd_univ_gap_fd.sdu_fd_g_proof
    Proofs.sd_univ_gap_fd_dg.sdu_fd_dg_proof
    Proofs.sd_univ_gap_fd.sdu_fd_fp_proof
    sdu_fd_same_proof.

Definition sd_universal_from_delta_proof : Spec.sd_universal.sd_universal_from_delta :=
  Proofs.sd_univ_reduce.sd_universal_from_delta_from sdu_gap_fd_tail_proof.

Definition sd_universal_proof : Spec.sd_universal.sd_universal :=
  Proofs.sd_univ_reduce.sd_universal_from
    Proofs.sd_univ_gap_fs.sdu_gap_fs_tail_proof sdu_gap_fd_tail_proof.

Print Assumptions sd_universal_proof.
