(* Step rdec_step_presents of Proofs/rel_delta_eq_eval_cv_iface.v (row
   rel-delta-eq-eval, co-eval half). Co-eval's tables present P (sat_presents),
   inst_sch P = S, and the ends of S's foreign keys and attributes are
   entities of S. Sources: Proofs.eval_id_law_c3.eil_sat_presents (sat_presents),
   Proofs.pi_coquery.to_coquery_schemas_proof (q_src Q = map_src F),
   Proofs.eval_coeval.coeval_tables_schema_proof (inst_sch P = q_src Q),
   and sch_wf S (the ends of fks and attributes). *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_schema_check
  Spec.pi_coquery Spec.eval_coeval Spec.rel_query.
From CqlCoq Require Proofs.eval_id_law_c3 Proofs.eval_coeval Proofs.pi_coquery.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.

Lemma rdec_step_presents_proof : rdec_step_presents.
Proof.
  unfold rdec_step_presents. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd.
  (* q_src Q = S and q_dst Q = T, from to_coquery *)
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  (* inst_sch (cv_out_pres out) = q_src Q *)
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hsc.
  cbv zeta in Hsc.
  specialize (Hsc Hcoe).
  (* sat_presents from eil_sat_presents, the decider hypothesis at q_src Q *)
  rewrite <- Hqs in Hd.
  pose proof (Proofs.eval_id_law_c3.eil_sat_presents TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out Hd Hcoe) as HC.
  cbv zeta in HC.
  split; [exact HC |].
  split.
  - rewrite Hqs in Hsc. exact Hsc.
  - destruct HwfS as [_ [_ [_ [Hat [Hfk _]]]]].
    split.
    + intros k e e' H. destruct (Hfk k e e' H) as [A B]. split; assumption.
    + intros a e ty H. exact (proj2 (Hat a e ty H)).
Qed.

Print Assumptions rdec_step_presents_proof.
