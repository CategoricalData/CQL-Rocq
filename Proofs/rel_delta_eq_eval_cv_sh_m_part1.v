(* Piece rdec_sh_m_part1 (piece rel-delta-eq-eval).
   Status: rdec_sh_m_part1 is reduced to four model facts, stated as
   closed Props in Proofs/rel_delta_eq_eval_cv_sh_m_part1_gaps.v
   (rdec_m1_gen, rdec_m1_sk, rdec_m1_fk, rdec_m1_att), by the generic
   term induction p1_core (Proofs/rel_delta_eq_eval_cv_sh_m_part1_core.v).
   rdec_m1_fk is proved (Proofs/rel_delta_eq_eval_cv_sh_m_part1_fk.v);
   gen, sk and att remain open.
   The signature fact (P's typeside is T's) and the declared values
   (P's literals are in ms) are proved here. rdec_sh_m_part1_proof itself
   is NOT yet stated: it needs the four gaps proved. *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_schema_check
  Spec.pi_coquery Spec.eval_coeval Spec.rel_query Spec.base_typeside.
From CqlCoq Require Proofs.eval_coeval Proofs.pi_coquery.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_core
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gaps
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_fk.

Set Warnings "-register-all".

Lemma rdec_sh_m_part1_of_gaps :
  rdec_m1_gen -> rdec_m1_sk -> rdec_m1_fk -> rdec_m1_att -> rdec_sh_m_part1.
Proof.
  intros Gg Gk Gf Ga.
  unfold rdec_m1_gen, rdec_m1_sk, rdec_m1_fk, rdec_m1_att in *.
  unfold rdec_sh_m_part1. cbv zeta in *.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl c t s rho rho' HCD HSO HVS.
  specialize (Gg TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  specialize (Gk TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  specialize (Gf TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  specialize (Ga TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  (* P's schema is S (to_coquery's source, co-eval's schema) *)
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hsc.
  cbv zeta in Hsc. specialize (Hsc Hcoe). rewrite Hqs in Hsc.
  eapply p1_core.
  - rewrite Hsc, HTS. reflexivity.
  - exact Hincl.
  - exact Gg.
  - exact Gk.
  - exact Gf.
  - exact Ga.
  - exact HSO.
  - exact HVS.
Qed.

Print Assumptions rdec_sh_m_part1_of_gaps.

Lemma rdec_sh_m_part1_of_three_gaps :
  rdec_m1_gen -> rdec_m1_sk -> rdec_m1_att -> rdec_sh_m_part1.
Proof.
  intros Gg Gk Ga. exact (rdec_sh_m_part1_of_gaps Gg Gk rdec_m1_fk_proof Ga).
Qed.

Print Assumptions rdec_sh_m_part1_of_three_gaps.
