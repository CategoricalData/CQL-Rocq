(* Piece eval-comp-law: the step ecl_cv_sch (Proofs/eval_comp_law_coeval_iface.v).
   The three schemas of Pc, P1 and P2 come from the proved schema clause of
   coeval_tables (Proofs/eval_coeval.v, coeval_tables_schema_proof), applied
   once to each of the three runs oc, o2, o1, and from the proved source /
   destination clause of query_comp (Proofs/eval_query_comp_core.v,
   query_comp_src_dst_proof). Premises used: clause 5 of ecl_cv_ctx (query_comp),
   clause 10 (inst_sch IJ = q_dst Q2), and the three coeval_tables runs
   (clauses 15, 16, 17). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.eval_coeval Proofs.eval_query_comp_core.

Set Warnings "-register-all".

Lemma ecl_cv_sch_proof : ecl_cv_sch.
Proof.
  unfold ecl_cv_sch.
  intros until o1.
  intro HC.
  unfold ecl_cv_ctx in HC.
  cbv zeta.
  destruct HC as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                  & H12 & H13 & H14 & H15 & H16 & H17).
  (* query_comp: source of the composite is the source of Q1, destination
     of the composite is the destination of Q2. *)
  destruct (Proofs.eval_query_comp_core.query_comp_src_dst_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H5) as [Hqs_src _].
  (* Pc: the composite run oc. *)
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Sk_eq_dec Obj_eq_dec o dc fuel orderc reduction require fast XJc XQc
    (inst_sch IJ) JT JA Q oc H15) as HscC.
  (* P2: the run o2 of Q2. *)
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Sk_eq_dec Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2 H16) as HscM.
  (* P1: the run o1 of Q1 on the presentation P2 (its JS is inst_sch P2). *)
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
    Obj_eq_dec o d1 fuel order1 reduction require fast XJ1 XQ1
    (inst_sch (Spec.eval_coeval.cv_out_pres o2))
    (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1 o1 H17) as HscO.
  split; [|split].
  - rewrite HscC. exact Hqs_src.
  - exact HscO.
  - rewrite HscM. exact H1.
Qed.

Print Assumptions ecl_cv_sch_proof.
