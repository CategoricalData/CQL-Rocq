(* Proof of the law coeval_chain_wf_equiv (piece eval-coeval-chain-wf): the interface's assembly cwf_assemble applied to the 22 step
   proofs. *)
From CqlCoq Require Spec.eval_coeval_chain_wf.
From CqlCoq Require Import Proofs.eval_coeval_chain_wf_iface.
From CqlCoq Require
  Proofs.eval_coeval_chain_wf_s_dedup_in
  Proofs.eval_coeval_chain_wf_s_dedup_nodup
  Proofs.eval_coeval_chain_wf_s_q1_vars_perm
  Proofs.eval_coeval_chain_wf_s_struct
  Proofs.eval_coeval_chain_wf_s_gen_uniq
  Proofs.eval_coeval_chain_wf_s_ja
  Proofs.eval_coeval_chain_wf_s_sks2
  Proofs.eval_coeval_chain_wf_s_F_sort
  Proofs.eval_coeval_chain_wf_s_tr_sort
  Proofs.eval_coeval_chain_wf_s_B_sort
  Proofs.eval_coeval_chain_wf_s_tr_where
  Proofs.eval_coeval_chain_wf_s_tr_prov
  Proofs.eval_coeval_chain_wf_s_FB_gen
  Proofs.eval_coeval_chain_wf_s_F_eqs_w1
  Proofs.eval_coeval_chain_wf_s_F_eqs_w2
  Proofs.eval_coeval_chain_wf_s_F_eqs_fk
  Proofs.eval_coeval_chain_wf_s_F_eqs
  Proofs.eval_coeval_chain_wf_s_B_eqs_where
  Proofs.eval_coeval_chain_wf_s_B_eqs_fk
  Proofs.eval_coeval_chain_wf_s_B_eqs
  Proofs.eval_coeval_chain_wf_s_round_c
  Proofs.eval_coeval_chain_wf_s_round_1.

Theorem coeval_chain_wf_equiv_proof :
  Spec.eval_coeval_chain_wf.coeval_chain_wf_equiv.
Proof.
  exact (cwf_assemble
    Proofs.eval_coeval_chain_wf_s_dedup_in.cwf_dedup_in_proof
    Proofs.eval_coeval_chain_wf_s_dedup_nodup.cwf_dedup_nodup_proof
    Proofs.eval_coeval_chain_wf_s_q1_vars_perm.cwf_q1_vars_perm_proof
    Proofs.eval_coeval_chain_wf_s_struct.cwf_struct_proof
    Proofs.eval_coeval_chain_wf_s_gen_uniq.cwf_gen_uniq_proof
    Proofs.eval_coeval_chain_wf_s_ja.cwf_ja_proof
    Proofs.eval_coeval_chain_wf_s_sks2.cwf_sks2_proof
    Proofs.eval_coeval_chain_wf_s_F_sort.cwf_F_sort_proof
    Proofs.eval_coeval_chain_wf_s_tr_sort.cwf_tr_sort_proof
    Proofs.eval_coeval_chain_wf_s_B_sort.cwf_B_sort_proof
    Proofs.eval_coeval_chain_wf_s_tr_where.cwf_tr_where_proof
    Proofs.eval_coeval_chain_wf_s_tr_prov.cwf_tr_prov_proof
    Proofs.eval_coeval_chain_wf_s_FB_gen.cwf_FB_gen_proof
    Proofs.eval_coeval_chain_wf_s_F_eqs_w1.cwf_F_eqs_w1_proof
    Proofs.eval_coeval_chain_wf_s_F_eqs_w2.cwf_F_eqs_w2_proof
    Proofs.eval_coeval_chain_wf_s_F_eqs_fk.cwf_F_eqs_fk_proof
    Proofs.eval_coeval_chain_wf_s_F_eqs.cwf_F_eqs_proof
    Proofs.eval_coeval_chain_wf_s_B_eqs_where.cwf_B_eqs_where_proof
    Proofs.eval_coeval_chain_wf_s_B_eqs_fk.cwf_B_eqs_fk_proof
    Proofs.eval_coeval_chain_wf_s_B_eqs.cwf_B_eqs_proof
    Proofs.eval_coeval_chain_wf_s_round_c.cwf_round_c_proof
    Proofs.eval_coeval_chain_wf_s_round_1.cwf_round_1_proof).
Qed.

Print Assumptions coeval_chain_wf_equiv_proof.
