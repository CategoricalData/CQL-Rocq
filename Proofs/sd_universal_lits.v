(* Proofs of sd-universal-lits.

   The three statements of Spec.sd_universal_lits are proved from the
   reduction Proofs/sd_univ_lits_reduce.v and its three gaps:
     sdul_dt_finishes  Proofs/sd_univ_lits_dt_finishes.v,
     sdul_gap_fs_tail  Proofs/sd_univ_lits_fs_tail.v,
     sdul_gap_fd_tail  Proofs/sd_univ_lits_fd_tail.v (; steps in
                       Proofs/sd_univ_lits_fd_*.v).
   Nothing admitted, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.sd_universal_lits.
From CqlCoq Require Proofs.map_respects_lits Proofs.sd_univ_lits_reduce
  Proofs.sd_univ_lits_dt_finishes Proofs.sd_univ_lits_fs_tail
  Proofs.sd_univ_lits_fd_tail.

Lemma sd_universal_lits_from_sigma_proof :
  Spec.sd_universal_lits.sd_universal_lits_from_sigma.
Proof.
  exact (Proofs.sd_univ_lits_reduce.sd_universal_lits_from_sigma_from
    Proofs.sd_univ_lits_dt_finishes.sdul_dt_finishes_proof
    Proofs.sd_univ_lits_fs_tail.sdul_gap_fs_tail_proof).
Qed.

Lemma sd_universal_lits_from_delta_proof :
  Spec.sd_universal_lits.sd_universal_lits_from_delta.
Proof.
  exact (Proofs.sd_univ_lits_reduce.sd_universal_lits_from_delta_from
    Proofs.sd_univ_lits_fd_tail.sdul_gap_fd_tail_proof).
Qed.

Lemma sd_universal_lits_proof : Spec.sd_universal_lits.sd_universal_lits.
Proof.
  exact (Proofs.sd_univ_lits_reduce.sd_universal_lits_from
    Proofs.sd_univ_lits_dt_finishes.sdul_dt_finishes_proof
    Proofs.sd_univ_lits_fs_tail.sdul_gap_fs_tail_proof
    Proofs.sd_univ_lits_fd_tail.sdul_gap_fd_tail_proof).
Qed.

Print Assumptions sd_universal_lits_from_sigma_proof.
Print Assumptions sd_universal_lits_from_delta_proof.
Print Assumptions sd_universal_lits_proof.
