(* Step ecl_cv_F_eqs_w2 of eval-comp-law (co-eval half).
   A translated Q2 WHERE equation (trans(u, l) = trans(u, r)) copied at
   row j3 of e3: by cv_qct_main each side is TR (copy of the Q2 side) u;
   by FB_GEN each goes under F to the generator at the row of its Q2
   side in T2; the two rows agree because the copied Q2 equation is an
   equation of P2 (sat_presents of P2, clauses 3 and 4). *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type Spec.base_transform Spec.eval_coeval_chain
  Spec.eval_query_check Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_core Proofs.eval_coeval_sat_presents
  Proofs.eval_comp_law_s_where_q_terms Proofs.eval_comp_law_s_where_q_w2
  Proofs.eval_comp_law_coeval_s_F_eqs_w1 Proofs.eval_comp_law_coeval_kit_qct.
Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_kit.

Set Warnings "-register-all".

Theorem ecl_cv_F_eqs_w2_proof : ecl_cv_F_eqs_w2.
Proof.
  unfold ecl_cv_F_eqs_w2.
  intros HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as FB.
  clear HFB.
  cbv zeta in FB. cbv zeta.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hn1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
  pose proof (cv_kit_ok_pres o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    Hd2 Hco2) as SP2.
  cbv zeta in SP2.
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2
    En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
    fk_dv2 false Q2 (or_introl Hchk2)) as (Htot2 & _ & _).
  intros e3 b2 ps w2 eq j3 Hb2 Hbp Hq2e Hin Hj3.
  (* The Q2 WHERE equation q0 that eq comes from. *)
  unfold Spec.eval_query_comp.qc_q2_eqs in Hq2e.
  match type of Hq2e with
  | match ?m with _ => _ end = _ => destruct m as [ls|er] eqn:Els; [|discriminate Hq2e]
  end.
  injection Hq2e as <-.
  apply in_concat in Hin as (L & HL & Hin).
  destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Els _ HL) as (q0 & Hq0 & E0).
  unfold Spec.eval_query_comp.qc_q2_eq in E0. cbv zeta in E0.
  (* Both sides of q0 are K1-shaped at one entity en of b2's block. *)
  assert (Hts2' : sch_ts (q_src Q2) = ts_empty) by (rewrite Hsrc; exact (proj1 Hts2)).
  destruct (cv_kit_where_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
    fk_dv2 Q2 Hchk2 e3 b2 q0 Hts2' Hb2 Hq0) as (en & Hfl & Hfr).
  pose proof (Proofs.eval_comp_law_s_where_q_w2.ecl_s_where_q_dedup_id V_eq_dec
    (qb_from b2) [] (Hn2 _ _ Hb2) (fun _ _ H => H)) as Hdd2.
  match type of E0 with
  | match ?m with _ => _ end = _ => destruct m as [s|w why] eqn:Ety; [|discriminate E0]
  end.
  unfold Spec.eval_query_comp.qc_q2_type in Ety. cbv zeta in Ety.
  rewrite Hdd2 in Ety.
  destruct s as [ty|enn].
  { exfalso.
    pose proof (fun H => cv_kit_term_type_en _ _ _ _ _ _ _ _ _ _ _ _ H Ety) as Hte.
    destruct (Hte ltac:(cbn [Spec.base_term_type.td_sig]; rewrite Hts2'; reflexivity))
      as [e' He'].
    discriminate He'. }
  pose proof (cv_kit_term_type_fsort _ _ _ _ _ _ _ _ _ _ _ _ Ety) as Hfl2.
  cbn [Spec.base_term_type.td_fks Spec.base_term_type.td_gens] in Hfl2.
  rewrite Hfl in Hfl2. injection Hfl2 as <-.
  (* The Q1 block b1 of en and the FROM variable u. *)
  cbv beta iota in E0.
  unfold Spec.eval_query_comp.qc_q1_block in E0.
  destruct (q_block_of En2_eq_dec Q1 en) as [b1|] eqn:Hb1; [|discriminate E0].
  destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ E0 _ Hin) as (u & Hu & Eu).
  cbv beta in Eu.
  match type of Eu with
  | match ?m with _ => _ end = _ => destruct m as [xl|er] eqn:Exl; [|discriminate Eu]
  end.
  match type of Eu with
  | match ?m with _ => _ end = _ => destruct m as [xr|er] eqn:Exr; [|discriminate Eu]
  end.
  injection Eu as <-. cbn [ieq_lhs ieq_rhs].
  rewrite (Proofs.eval_comp_law_s_where_q_w2.ecl_s_where_q_dedup_id V_eq_dec
    (qb_from b1) [] (Hn1 _ _ Hb1) (fun _ _ H => H)) in Hu.
  assert (Hinu : exists en_u, In (u, inl en_u) (qb_from b1)).
  { apply in_app_or in Hu as [Hu|Hu].
    - apply in_map_iff in Hu as ([u' en_u] & Eu' & Hp). cbn in Eu'. subst u'.
      exists en_u. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in Hp.
      exact Hp.
    - exfalso. rewrite (Hs1 _ _ Hb1) in Hu. exact Hu. }
  destruct Hinu as (en_u & Hinu).
  (* The two sides as TR of the copied Q2 sides. *)
  assert (Hfl1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                   (qb_gens_of (qb_from b2)) (ieq_lhs q0) = Some en)
    by (rewrite <- Hsrc; exact Hfl).
  assert (Hfr1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                   (qb_gens_of (qb_from b2)) (ieq_rhs q0) = Some en)
    by (rewrite <- Hsrc; exact Hfr).
  assert (Ecl : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 e3 xl
    = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
        nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
        (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3
           (ieq_lhs q0)) u).
  { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
      [exact Hchk1 | exact Hs1 | exact Hbp | exact Hfl1 | exact Exl]. }
  assert (Ecr : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 e3 xr
    = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
        nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
        (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3
           (ieq_rhs q0)) u).
  { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
      [exact Hchk1 | exact Hs1 | exact Hbp | exact Hfr1 | exact Exr]. }
  rewrite Ecl, Ecr.
  (* e3 is an entity of J. *)
  assert (He3d : In e3 (sch_ens (q_dst Q2))).
  { unfold Spec.eval_query_check.q_total in Htot2. cbv zeta in Htot2.
    destruct Htot2 as (_ & Htk & _). apply Htk.
    unfold Spec.base_term_type.has_key. exists b2.
    exact (cv_kit_assoc_in _ _ _ _ Hb2). }
  assert (He3 : In e3 (sch_ens (inst_sch IJ))) by (rewrite Hsch; exact He3d).
  (* The copied sides are terms of en in P2. *)
  assert (HPET : forall t0,
    cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_src Q2))
      (qb_gens_of (qb_from b2)) t0 = Some en ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) en
      (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 t0)).
  { intros t0 Ht0.
    rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_copy_subst _ j3 e3 _
      (cv_kit_fsort_shape _ _ _ _ _ _ _ Ht0)).
    apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b2)) _ en).
    - rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
      exact Ht0.
    - intros x e' Hx.
      exact (cv_kit_cv_gen_of_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 Hn2 x j3 e3 b2 e'
        He3 Hj3 Hb2 (cv_kit_assoc_in _ _ _ _ Hx)). }
  pose proof (HPET _ Hfl) as Hel. pose proof (HPET _ Hfr) as Her.
  (* Their rows in T2. *)
  destruct (cv_kit_sat_nf _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ Hel)
    as (jl & rl & Hnl & Hrl & _ & _ & _ & Pl & _).
  destruct (cv_kit_sat_nf _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ Her)
    as (jr & rr & Hnr & Hrr & _ & _ & _ & Pr & _).
  (* The copied equation is an equation of P2. *)
  assert (Peq : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2)
      (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 (ieq_lhs q0))
      (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 (ieq_rhs q0))).
  { destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 e3 j3 He3 Hj3)
      as (es & Hres & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hres.
    rewrite Hb2 in Hres.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hres] end.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hres] end.
    injection Hres as <-.
    apply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_prov with (en := en).
    - intros x Hx. apply Hes. apply in_or_app. left.
      unfold Spec.eval_coeval_pres.ce_where_eqs. apply in_flat_map.
      exists q0. split; [exact Hq0 | exact Hx].
    - exact Hel.
    - exact Her. }
  (* One row. *)
  assert (Plr : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) rl rr).
  { unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact Pl|].
    eapply Spec.base_decide_sound.pv_trans; [exact Peq | exact Pr]. }
  destruct (cv_kit_sat_same _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ _ _ _ _ Hrl Hrr Plr)
    as (<- & _ & _).
  (* FB_GEN on both sides. *)
  destruct (FB en _ jl b1 u en_u Hel Hnl Hb1 Hinu) as (tl & Htl & Ptl).
  destruct (FB en _ jl b1 u en_u Her Hnr Hb1 Hinu) as (tr & Htr & Ptr).
  exists tl, tr. split; [exact Htl|]. split; [exact Htr|].
  unfold Spec.base_saturate_correct.pres_provable in *.
  eapply Spec.base_decide_sound.pv_trans; [exact Ptl|].
  apply Spec.base_decide_sound.pv_symm. exact Ptr.
Qed.

Print Assumptions ecl_cv_F_eqs_w2_proof.
