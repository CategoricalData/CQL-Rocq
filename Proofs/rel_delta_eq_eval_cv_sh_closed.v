(* Wiring: close the shared pieces that were proved on condition of rdec_sh_lits. *)
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_lits_fin.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_n_ind.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_n_att_of_done.

Definition rdec_sh_n_ind_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_ind :=
  rdec_sh_n_ind_of_lits rdec_sh_lits_proof.
Definition rdec_sh_n_att_of_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_att_of :=
  rdec_sh_n_att_of_of_lits rdec_sh_lits_proof.

Print Assumptions rdec_sh_n_ind_proof.
Print Assumptions rdec_sh_n_att_of_proof.
