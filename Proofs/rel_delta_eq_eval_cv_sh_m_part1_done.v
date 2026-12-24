(* rdec_sh_m_part1 from the one remaining gap, rdec_m1_att
   (Proofs/rel_delta_eq_eval_cv_sh_m_part1_gaps.v). gen, sk and fk are
   proved (_m_part1_gen.v, _m_part1_sk.v, _m_part1_fk.v). When
   rdec_m1_att_proof exists, rdec_sh_m_part1_proof is
     rdec_sh_m_part1_of_att rdec_m1_att_proof. *)

From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gaps
  Proofs.rel_delta_eq_eval_cv_sh_m_part1
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gen
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_sk.

Theorem rdec_sh_m_part1_of_att :
  rdec_m1_att -> Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_part1.
Proof.
  intro Ga.
  exact (rdec_sh_m_part1_of_three_gaps rdec_m1_gen_proof rdec_m1_sk_proof Ga).
Qed.

Print Assumptions rdec_sh_m_part1_of_att.
