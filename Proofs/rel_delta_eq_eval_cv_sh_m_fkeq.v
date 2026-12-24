(* sh m_fkeq (piece rel-delta-eq-eval).
   Not fully proved: rdec_sh_m_fkeq_proof does not exist.
   What is proved here, with no axioms: rdec_sh_m_fkeq follows from
   rdec_sh_m_part1 (open while rdec_m1_att is).
   mfk_yon is proved (rel_delta_eq_eval_cv_sh_m_fkeq_yon.v). When
   rdec_sh_m_part1_proof exists,
     rdec_sh_m_fkeq_proof:= rdec_sh_m_fkeq_of_part1 rdec_sh_m_part1_proof. *)
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_asm
  Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_gen
  Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_sk
  Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_yon.

(* The gap still open, stated as a Prop (not admitted). *)
Definition mfk_open : Prop := Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_fkeq.

Theorem rdec_sh_m_fkeq_of_yon :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_part1 -> mfk_yon ->
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_fkeq.
Proof.
  intros P Y.
  apply Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_asm.rdec_sh_m_fkeq_of_cores.
  - exact P.
  - exact (Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_gen.mfk_gen_core_of_yon Y).
  - exact (Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_sk.mfk_sk_core_of_yon Y).
Qed.

Print Assumptions rdec_sh_m_fkeq_of_yon.

Theorem rdec_sh_m_fkeq_of_part1 :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_part1 ->
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_fkeq.
Proof.
  intro P.
  exact (rdec_sh_m_fkeq_of_yon P Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_yon.mfk_yon_proof).
Qed.

Print Assumptions rdec_sh_m_fkeq_of_part1.
