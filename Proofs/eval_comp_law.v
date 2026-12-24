(* Proofs for piece eval-comp-law.

   eval_comp_iso: proved in Proofs/eval_comp_law_eval_half.v
   (eval_comp_iso_half), assembled from the eval-half step proofs.

   coeval_comp_iso: proved by ecl_cv_assemble
   (Proofs/eval_comp_law_coeval_iface.v) from the 24 co-eval step
   proofs in Proofs/eval_comp_law_coeval_s_*.v.

   Nothing is admitted or assumed. *)

From CqlCoq Require Import Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_eval_half.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require
  Proofs.eval_comp_law_coeval_s_map_valid
  Proofs.eval_comp_law_coeval_s_tf_sort
  Proofs.eval_comp_law_coeval_s_tf_round
  Proofs.eval_comp_law_coeval_s_tables_iso
  Proofs.eval_comp_law_coeval_s_frozen_interp
  Proofs.eval_comp_law_coeval_s_sch
  Proofs.eval_comp_law_coeval_s_ja
  Proofs.eval_comp_law_coeval_s_sks2
  Proofs.eval_comp_law_coeval_s_sks
  Proofs.eval_comp_law_coeval_s_F_sort
  Proofs.eval_comp_law_coeval_s_tr_sort
  Proofs.eval_comp_law_coeval_s_B_sort
  Proofs.eval_comp_law_coeval_s_tr_where
  Proofs.eval_comp_law_coeval_s_tr_prov
  Proofs.eval_comp_law_coeval_s_FB_gen
  Proofs.eval_comp_law_coeval_s_F_eqs_w1
  Proofs.eval_comp_law_coeval_s_F_eqs_w2
  Proofs.eval_comp_law_coeval_s_F_eqs_fk
  Proofs.eval_comp_law_coeval_s_F_eqs
  Proofs.eval_comp_law_coeval_s_B_eqs_where
  Proofs.eval_comp_law_coeval_s_B_eqs_fk
  Proofs.eval_comp_law_coeval_s_B_eqs
  Proofs.eval_comp_law_coeval_s_round_c
  Proofs.eval_comp_law_coeval_s_round_1.

Theorem eval_comp_iso_proof : Spec.eval_comp_law.eval_comp_iso.
Proof. exact Proofs.eval_comp_law_eval_half.eval_comp_iso_half. Qed.

Theorem coeval_comp_iso_proof : Spec.eval_comp_law.coeval_comp_iso.
Proof.
  exact (Proofs.eval_comp_law_coeval_iface.ecl_cv_assemble
    Proofs.eval_comp_law_coeval_s_map_valid.ecl_cv_map_valid_proof
    Proofs.eval_comp_law_coeval_s_tf_sort.ecl_cv_tf_sort_proof
    Proofs.eval_comp_law_coeval_s_tf_round.ecl_cv_tf_round_proof
    Proofs.eval_comp_law_coeval_s_tables_iso.ecl_cv_tables_iso_proof
    Proofs.eval_comp_law_coeval_s_frozen_interp.ecl_cv_frozen_interp_proof
    Proofs.eval_comp_law_coeval_s_sch.ecl_cv_sch_proof
    Proofs.eval_comp_law_coeval_s_ja.ecl_cv_ja_proof
    Proofs.eval_comp_law_coeval_s_sks2.ecl_cv_sks2_proof
    Proofs.eval_comp_law_coeval_s_sks.ecl_cv_sks_proof
    Proofs.eval_comp_law_coeval_s_F_sort.ecl_cv_F_sort_proof
    Proofs.eval_comp_law_coeval_s_tr_sort.ecl_cv_tr_sort_proof
    Proofs.eval_comp_law_coeval_s_B_sort.ecl_cv_B_sort_proof
    Proofs.eval_comp_law_coeval_s_tr_where.ecl_cv_tr_where_proof
    Proofs.eval_comp_law_coeval_s_tr_prov.ecl_cv_tr_prov_proof
    Proofs.eval_comp_law_coeval_s_FB_gen.ecl_cv_FB_gen_proof
    Proofs.eval_comp_law_coeval_s_F_eqs_w1.ecl_cv_F_eqs_w1_proof
    Proofs.eval_comp_law_coeval_s_F_eqs_w2.ecl_cv_F_eqs_w2_proof
    Proofs.eval_comp_law_coeval_s_F_eqs_fk.ecl_cv_F_eqs_fk_proof
    Proofs.eval_comp_law_coeval_s_F_eqs.ecl_cv_F_eqs_proof
    Proofs.eval_comp_law_coeval_s_B_eqs_where.ecl_cv_B_eqs_where_proof
    Proofs.eval_comp_law_coeval_s_B_eqs_fk.ecl_cv_B_eqs_fk_proof
    Proofs.eval_comp_law_coeval_s_B_eqs.ecl_cv_B_eqs_proof
    Proofs.eval_comp_law_coeval_s_round_c.ecl_cv_round_c_proof
    Proofs.eval_comp_law_coeval_s_round_1.ecl_cv_round_1_proof).
Qed.

Print Assumptions eval_comp_iso_proof.
Print Assumptions coeval_comp_iso_proof.
