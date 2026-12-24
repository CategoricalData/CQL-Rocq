(* Piece eval-coeval-chain-wf: the step cwf_tr_prov
, adapted from
   eval_comp_law_coeval_s_tr_prov.v.  TR carries a provable equation
   r = r' of P2 at sort e2 to a provable equation of Pc at every FROM
   variable u of Q1's block of e2.  The induction on the proof of
   r = r' is cwf_tr_prov_sec_main (eval_coeval_chain_wf_s_tr_prov_sec.v);
   its axiom case splits into schema equations of q_dst Q1 (family A,
   eval_coeval_chain_wf_s_tr_prov_famA.v) and instance equations of P2
   (family B, eval_coeval_chain_wf_s_tr_prov_famB.v). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface
  Proofs.eval_coeval_chain_wf_iface.
From CqlCoq Require Proofs.eval_coeval_chain_wf_s_tr_prov_sec
  Proofs.eval_coeval_chain_wf_s_tr_prov_famA
  Proofs.eval_coeval_chain_wf_s_tr_prov_famB.
Set Warnings "-register-all".

Theorem cwf_tr_prov_proof : cwf_tr_prov.
Proof.
  unfold cwf_tr_prov.
  intros HTS HTW HFI HDI HDN HGU HQP HST TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta. intros e2 r r' b1 u en H1 H2 H3 H4.
  eapply Proofs.eval_coeval_chain_wf_s_tr_prov_sec.cwf_tr_prov_sec_main;
    [..|exact H1|exact H2|exact H3|exact H4].
  all: try eassumption.
  eapply Proofs.eval_coeval_chain_wf_s_tr_prov_sec.cwf_tr_prov_HAX_split.
  all: try eassumption.
  - eapply Proofs.eval_coeval_chain_wf_s_tr_prov_famA.cwf_tr_prov_famA; eassumption.
  - eapply Proofs.eval_coeval_chain_wf_s_tr_prov_famB.cwf_tr_prov_famB; eassumption.
Qed.

Print Assumptions cwf_tr_prov_proof.
