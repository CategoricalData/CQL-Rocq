(* Step ecl_cv_F_eqs_fk of eval-comp-law (co-eval half).
   A foreign key equation of Pc for k: e3 -> e3' at row j3 of J:
   (v0, fk(j3), e3') = copy at j3 of Q's image x of v0. By the
   composite clause of k (qc_fk), x is trans(v1, l) with (v2, v1) the
   pair of v0 and l Q2's image of v2, so the copy of x is TR (copy of l)
   v1 (cv_qct_main), which F sends to the generator of v1 at the row of
   the copy of l (FB_GEN). F sends the left side to the generator of v1
   at the row of (v2, fk(j3), e3'); P2's foreign key equation for k at
   j3 makes the two rows one (sat_presents of P2). *)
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
  Proofs.eval_comp_law_coeval_s_F_eqs_w1 Proofs.eval_comp_law_coeval_kit_qct
  Proofs.eval_comp_law_coeval_s_B_eqs_fk Proofs.eval_comp_law_coeval_s_F_sort
  Proofs.eval_comp_law_coeval_s_sks Proofs.eval_comp_law_o1eqs_s_carry_typed
  Proofs.eval_query_comp Proofs.eval_query_comp_decl Proofs.eval_comp_law_s_split
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.pi_universal_nodup_s08
  Proofs.base_inst_model_sound_part1 Proofs.eval_comp_law_path_s_fkc_o_fk
  Proofs.eval_query_check.
Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_kit.

Set Warnings "-register-all".

(* ---- images of Q's foreign key terms are copies ---- *)

Lemma cv_F_eqs_fk_img_copy {V Ty Sym Fk Att En Att' Sk Obj : Type} j (t : En)
    (u : term V Ty Sym Fk Att V V Obj) r :
  Spec.eval_coeval_pres.ce_ent_image
    (Sk' := Spec.eval_coeval_pres.ce_sk V En Sk Att')
    (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En) u = Some r ->
  r = Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t u.
Proof.
  revert r.
  induction u as [x|f0 args|a0 u IH|k u IH|g|s0|o ty]; intros r H; cbn in H;
    try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (Spec.eval_coeval_pres.ce_ent_image _ u) as [a|] eqn:Ea;
      [|discriminate H].
    injection H as <-. rewrite (IH a eq_refl). reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma cv_F_eqs_fk_img_shape {V Ty Sym Fk Att En Att' Sk Obj : Type} (Pv : V -> Prop)
    j (t : En) (u : term V Ty Sym Fk Att V V Obj) :
  cv_kit_shape Pv u ->
  Spec.eval_coeval_pres.ce_ent_image
    (Sk' := Spec.eval_coeval_pres.ce_sk V En Sk Att')
    (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En) u
  = Some (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t u).
Proof.
  induction u as [x|f0 args|a0 u IH|k u IH|g|s0|o ty]; intro Hs;
    cbn [cv_kit_shape] in Hs; try contradiction.
  - cbn [Spec.eval_coeval_pres.ce_ent_image]. rewrite (IH Hs). reflexivity.
  - reflexivity.
Qed.

(* ---- an equation of ce_fk_eqs, forwards ---- *)

Section FkFwd.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_F_eqs_fk_fwd
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) (fk : Fk2) (tt : En2) es T v e l rhs j' :
    Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt = inl es ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q fk = inl T ->
    In (v, e) (inst_gens (Spec.base_transform.tf_src T)) ->
    Spec.base_transform.tf_gen_img V_eq_dec T v = Some l ->
    Spec.eval_coeval_pres.ce_ent_image
      (Sk' := Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
      (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En2) l = Some rhs ->
    sat_fk Fk2_eq_dec JT fk j = Some j' ->
    forall x, In x (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
                     V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                     Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     (t_gen ((v, j', tt) : Spec.eval_coeval_pres.ce_gen V En2)) rhs) ->
      In x es.
  Proof.
    unfold Spec.eval_coeval_pres.ce_fk_eqs.
    intros H HT Hv Hl Hr Hj x Hx. rewrite HT in H. cbv zeta in H.
    match type of H with match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [gs|er] eqn:Eg; [|discriminate H] end.
    match type of H with match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [ss|er] eqn:Es; [|discriminate H] end.
    injection H as <-. apply in_or_app. left.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Eg (v, e) Hv)
      as (bs & Hbs & Hsub).
    apply Hsub. cbn [fst] in Hbs. rewrite Hl, Hr, Hj in Hbs.
    injection Hbs as <-. exact Hx.
  Qed.
End FkFwd.
Arguments cv_F_eqs_fk_fwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt es T v e l rhs j' _ _ _ _ _ _ x _.

(* ---- the composite block of an entity ---- *)

Lemma cv_F_eqs_fk_block
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (Ty_eq_dec : forall x z : Ty, {x = z} + {x <> z})
    (En2_eq_dec : forall x z : En2, {x = z} + {x <> z})
    (Sym_eq_dec : forall x z : Sym, {x = z} + {x <> z})
    (Fk2_eq_dec : forall x z : Fk2, {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec : forall x z : En3, {x = z} + {x <> z})
    (Fk3_eq_dec : forall x z : Fk3, {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
    (HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    (t : En3) (b : q_block V Ty En1 Sym Fk1 Att1 Obj) :
  q_block_of En3_eq_dec Q t = Some b ->
  exists ps b2,
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t = inl ps /\
    q_block_of En3_eq_dec Q2 t = Some b2 /\
    qb_from b = Spec.eval_query_comp.qc_from_of V Ty En1 nm ps.
Proof.
  intros Hb.
  pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q t b HQC Hb) as Hd.
  unfold Spec.eval_query_comp.qc_block_decl in Hd.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [b2|er2] eqn:G2; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [ps|er3] eqn:G3; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w1|er4] eqn:G4; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w2|er5] eqn:G5; [|discriminate]
  end.
  injection Hd as <-.
  unfold Spec.eval_query_comp.qc_q2_block in G2.
  match type of G2 with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [c|] eqn:Gq2; [|discriminate]
  end.
  injection G2 as ->.
  exists ps, b2. repeat split; first [reflexivity | assumption].
Qed.

Theorem ecl_cv_F_eqs_fk_proof : ecl_cv_F_eqs_fk.
Proof.
  unfold ecl_cv_F_eqs_fk.
  intros HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as FB.
  clear HFB.
  cbv zeta in FB. cbv zeta.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hn1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
  pose proof (cv_kit_ok_pres o dc fuel orderc reduction require fast XJc XQc
    (inst_sch IJ) JT JA Q oc Hcoc) as HPc.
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
    fk_dv2 false Q2 (or_introl Hchk2)) as (Htot2 & Hsorted & _).
  intros e3 e3' k j3 es eq Hk Hj3 Hfk Hin.
  pose proof (Proofs.eval_comp_law_coeval_s_sks.cv_sks_comp_blocks
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Q1 Q2 Q Hs1 Hs2 Hqc) as Hsksc.
  destruct (Proofs.eval_comp_law_coeval_s_B_eqs_fk.cv_B_eqs_fk_inv V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
    Obj_eq_dec JT Q e3 j3 k e3' es eq Hfk Hin)
    as (TT & HT & [(v0 & en & u & rhs & j' & Hsrc0 & Hgimg & Hrhs & Hsfk & Heq)
                  | (v0 & ty & Hsk)]).
  2:{ destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
        En3_eq_dec Fk3_eq_dec Q k TT HT)
        as (e1_ & e2_ & b & b' & c & Hlk' & Hb' & Hb & Hc & ETs).
      rewrite ETs in Hsk. cbn in Hsk. rewrite (Hsksc _ _ Hb') in Hsk.
      destruct Hsk. }
  destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
    En3_eq_dec Fk3_eq_dec Q k TT HT)
    as (e1_ & e2_ & b & b' & c & Hlk' & Hb' & Hb & Hc & ETs).
  assert (Hsd : q_src Q = q_src Q1 /\ q_dst Q = q_dst Q2).
  { pose proof Proofs.eval_query_comp_core.query_comp_src_dst_proof as Hsdp.
    unfold Spec.eval_query_comp.query_comp_src_dst in Hsdp.
    eapply Hsdp; exact Hqc. }
  assert (Hk2a : Spec.base_term_type.assoc_lookup Fk3_eq_dec k (sch_fks (q_dst Q2))
                 = Some (e3, e3')).
  { rewrite Proofs.base_inst_model_sound_part1.assoc_key. exact Hk. }
  rewrite (proj2 Hsd), Hk2a in Hlk'. injection Hlk' as E1 E2. subst e1_ e2_.
  assert (Hsrc' : In (v0, en) (qb_gens_of (qb_from b'))).
  { rewrite ETs in Hsrc0. exact Hsrc0. }
  assert (Hgu : Spec.base_term_type.assoc_lookup V_eq_dec v0 (qk_gens c) = Some u).
  { unfold Spec.base_transform.tf_gen_img in Hgimg. rewrite ETs in Hgimg. exact Hgimg. }
  (* The pair (v2, v1) of v0 and the blocks around it. *)
  destruct (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_struct java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hnm Hqc
    Hs1 Hn1 Hs2 Hn2 e3' b' v0 en Hb' Hsrc')
    as (ps' & b2' & v2 & v1 & e2 & b1 & Hbp' & Hbw & Hb2' & Hg2 & Hb1 & Hg1).
  destruct (cv_F_eqs_fk_block java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc e3' b' Hb')
    as (ps'' & b2'' & Hbp'' & Hb2'' & Hfrom').
  rewrite Hbp' in Hbp''. injection Hbp'' as <-. clear Hb2'' b2''.
  destruct (cv_F_eqs_fk_block java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc e3 b Hb)
    as (ps & b2 & Hbp & Hb2 & Hfrom).
  (* The clause of k in the composite: Q's image of v0 is trans(v1, l). *)
  destruct (Proofs.eval_query_comp.query_comp_fks_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q k e3 e3' Hqc Hk2a)
    as (c' & Hdecl & Hqfk).
  unfold q_fk_of in Hqfk. rewrite Hc in Hqfk. injection Hqfk as Ec. subst c'.
  unfold Spec.eval_query_comp.qc_fk_decl in Hdecl.
  rewrite Hbp, Hbp' in Hdecl.
  assert (Hpp : e3 = e3' -> ps = ps').
  { intro E. subst e3'. rewrite Hbp in Hbp'. injection Hbp' as ->. reflexivity. }
  assert (Htabs : Spec.base_term_type.assoc_lookup En3_eq_dec e3'
      [(e3, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
       (e3', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
      = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')
    /\ Spec.base_term_type.assoc_lookup En3_eq_dec e3
      [(e3, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
       (e3', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
      = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps)).
  { split; simpl.
    - destruct (En3_eq_dec e3' e3) as [E|E].
      + rewrite (Hpp (eq_sym E)). reflexivity.
      + destruct (En3_eq_dec e3' e3') as [_|n]; [reflexivity | congruence].
    - destruct (En3_eq_dec e3 e3) as [_|n]; [reflexivity | congruence]. }
  unfold Spec.eval_query_comp.qc_fk in Hdecl.
  destruct (q_fk_of Fk3_eq_dec Q2 k) as [h|] eqn:Hh; [|discriminate Hdecl].
  rewrite (proj1 Htabs) in Hdecl.
  rewrite (proj2 Htabs) in Hdecl.
  unfold Spec.eval_query_comp.qc_q2_block in Hdecl. rewrite Hb2' in Hdecl.
  cbv beta iota zeta in Hdecl.
  apply Proofs.eval_query_comp_core.qc_bind_inv in Hdecl as [[gs ss] [Hfold Hcq]].
  injection Hcq as Hcq.
  destruct (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_fold3 Hfold
    ltac:(intros s0 [w0 srt] s1 H; revert H; cbv beta; cbn [fst snd];
          destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
          [|intro H; discriminate H];
          intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
          destruct srt as [a|a]; injection H as <-; cbn [fst snd];
          [exists ([(w0, x)], []) | exists ([], [(w0, x)])];
          (split; [rewrite Hx; reflexivity | split; cbn [fst snd]; rewrite ?app_nil_r; reflexivity])))
    as [bs [HF Hgs]].
  lazymatch type of HF with Forall2 ?R _ _ => set (RR := R) in HF end.
  assert (HR1 : forall ws b, RR ws b -> fst b = [] \/ exists xv, fst b = [(fst ws, xv)]).
  { intros [w0 srt] bq H; unfold RR in H; revert H; cbv beta; cbn [fst snd];
    destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
    [|intro H; discriminate H];
    intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
    destruct srt as [a|a]; injection H as <-; cbn [fst snd];
    [right; eexists; reflexivity | left; reflexivity]. }
  assert (HR2 : forall ws b en, RR ws b -> snd ws = inl en -> exists xv, fst b = [(fst ws, xv)]).
  { intros [w0 srt] bq en0 H Hs; unfold RR in H; revert H; cbv beta; cbn [fst snd] in *;
    destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
    [|intro H; discriminate H];
    intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
    destruct srt as [a|a]; [injection H as <-; cbn [fst snd]; eexists; reflexivity | discriminate Hs]. }
  assert (Hw : In (v0, inl en) (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps')).
  { rewrite <- Hfrom'.
    exact (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in _ _ _ Hsrc'). }
  destruct (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_assoc_h V_eq_dec RR HR1 HR2 _ bs HF
    (Proofs.eval_comp_law_s_split.ecs_names_nodup V Ty En1 nm ps' Hnm) v0 en Hw)
    as [bw [x [HRb [Hfb Hasg]]]].
  assert (Hgx : Spec.base_term_type.assoc_lookup V_eq_dec v0 (qk_gens c) = Some x).
  { rewrite <- Hcq. cbn [qk_gens]. cbn [fst] in Hgs. rewrite Hgs. exact Hasg. }
  rewrite Hgu in Hgx. injection Hgx as Exu. subst x.
  assert (Ha2 : Spec.base_term_type.assoc_lookup V_eq_dec v2 (qb_from b2') = Some (inl e2)).
  { exact (Proofs.eval_comp_law_s_split.ecs_lookup_in V_eq_dec v2 (inl e2) (qb_from b2')
      (Hn2 _ _ Hb2')
      (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in _ _ _ Hg2)). }
  unfold RR in HRb. cbv beta in HRb. cbn [fst snd] in HRb.
  change (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) with (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') in HRb.
  rewrite Hbw in HRb. cbv beta iota in HRb. rewrite Ha2 in HRb. cbv beta iota in HRb.
  destruct (Spec.base_term_type.assoc_lookup V_eq_dec v2 (qk_gens h)) as [l|] eqn:Hgi;
    [|discriminate HRb].
  lazymatch type of HRb with (match ?M with inl _ => _ | inr _ => _ end) = _ =>
    destruct M as [x1|er] eqn:Hqt end; [|discriminate HRb].
  cbv beta iota in HRb.
  injection HRb as <-. cbn [fst] in Hfb. inversion Hfb; subst x1. clear Hfb.
  change (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps)) with (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) in Hqt.
  (* l is K1-shaped at e2 over b2 (the block of e3), and Q's image is its translation. *)
  destruct (cv_kit_fk_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
    fk_dv2 Q2 Hchk2 k e3 e3' b2 b2' Hk2a Hb2 Hb2') as (h' & Hh' & Hfs).
  rewrite Hh in Hh'. injection Hh' as <-.
  destruct (Hfs v2 e2 Hg2) as (s & Hs & Hfl).
  rewrite Hgi in Hs. injection Hs as <-.
  assert (Hfl1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                   (qb_gens_of (qb_from b2)) l = Some e2)
    by (rewrite <- Hsrc; exact Hfl).
  assert (Ecl : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 e3 u
    = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
        nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
        (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 l) v1).
  { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
      [exact Hchk1 | exact Hs1 | exact Hbp | exact Hfl1 | exact Hqt]. }
  (* e3 and e3' are entities of J. *)
  assert (He3d : In e3 (sch_ens (q_dst Q2))).
  { unfold Spec.eval_query_check.q_total in Htot2. cbv zeta in Htot2.
    destruct Htot2 as (_ & Htk & _). apply Htk.
    unfold Spec.base_term_type.has_key. exists b2.
    exact (cv_kit_assoc_in _ _ _ _ Hb2). }
  assert (He3 : In e3 (sch_ens (inst_sch IJ))) by (rewrite Hsch; exact He3d).
  assert (He3d' : In e3' (sch_ens (q_dst Q2))).
  { unfold Spec.eval_query_check.q_total in Htot2. cbv zeta in Htot2.
    destruct Htot2 as (_ & Htk & _). apply Htk.
    unfold Spec.base_term_type.has_key. exists b2'.
    exact (cv_kit_assoc_in _ _ _ _ Hb2'). }
  assert (He3' : In e3' (sch_ens (inst_sch IJ))) by (rewrite Hsch; exact He3d').
  (* The copied l is a term of e2 in P2. *)
  assert (Hel : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) e2
      (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 l)).
  { rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_copy_subst _ j3 e3 _
      (cv_kit_fsort_shape _ _ _ _ _ _ _ Hfl)).
    apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b2)) _ e2).
    - rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
      exact Hfl.
    - intros x e' Hx.
      exact (cv_kit_cv_gen_of_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 Hn2 x j3 e3 b2 e'
        He3 Hj3 Hb2 (cv_kit_assoc_in _ _ _ _ Hx)). }
  destruct (cv_kit_sat_nf _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ Hel)
    as (jl & rl & Hnl & Hrl & _ & _ & _ & Pl & _).
  (* FB_GEN on the copy. *)
  destruct (FB e2 _ jl b1 v1 en Hel Hnl Hb1
    (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in _ _ _ Hg1))
    as (tl & Htl & Ptl).
  (* The row j' = k(j3) of e3'. *)
  destruct Hinst as (_ & _ & Hsat & _).
  unfold saturate_inst in Hsat.
  destruct (proj1 (Proofs.eval_comp_law_coeval_s_B_eqs_fk.cv_B_eqs_fk_en_in En3_eq_dec JT j3 e3) Hj3) as (r3 & Hr3).
  assert (HkI : key_lookup Fk3_eq_dec k (sch_fks (inst_sch IJ)) = Some (e3, e3'))
    by (rewrite Hsch; exact Hk).
  destruct (Proofs.base_saturate.saturate_fk_total_proof _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ j3 e3 e3' r3 k Hsat Hr3
    (Proofs.base_saturate_correct.key_first _ _ Fk3_eq_dec _ k _ HkI))
    as (yy & ty' & Hyy & Hrowy).
  rewrite Hsfk in Hyy. injection Hyy as <-.
  pose proof (cv_kit_sat_en_in En3_eq_dec JT j' e3' ty' Hrowy) as Hj'.
  (* The P2 generator (v2, j', e3') and its row j2. *)
  assert (Hg2in : In ((v2, j', e3'), e2) (inst_gens (Spec.eval_coeval.cv_out_pres o2))).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 v2 j' e3' b2' e2 He3' Hj' Hb2' Hg2). }
  assert (Hen2g : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec
                   (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
                   (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
                   Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) e2
                   (t_gen (v2, j', e3'))).
  { exact (cv_kit_cv_gen_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 Hn2 _ _ Hg2in). }
  destruct (cv_kit_sat_gen _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ Hen2g)
    as (j2 & r2 & Hsg & Hrow2 & Hkl & _ & _ & Pg & _).
  (* The Q2 fk equation (v2, j', e3') = copy l is an equation of P2. *)
  assert (HT2 : q_fk_transform En3_eq_dec Fk3_eq_dec Q2 k
      = inl (Spec.base_transform.Build_transform (qb_frozen (q_src Q2) b2')
               (qb_frozen (q_src Q2) b2) (qk_gens h) (qk_sks h))).
  { unfold q_fk_transform. rewrite Hk2a, Hb2', Hb2, Hh. reflexivity. }
  assert (Peq : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2)
      (t_gen (v2, j', e3'))
      (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3 l)).
  { destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 e3 j3 He3 Hj3)
      as (es2 & Hres & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hres.
    rewrite Hb2 in Hres.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hres] end.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hres] end.
    injection Hres as <-.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Ef (k, e3')
      (Proofs.pi_universal_nodup_s08.s08_fks_from_of_lookup En3_eq_dec Fk3_eq_dec
         (inst_sch IJ) k e3 e3' HkI)) as (bs2 & Hbs2 & Hsub2).
    cbn [fst snd] in Hbs2.
    apply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_prov with (en := e2).
    - intros z Hz. apply Hes. apply in_or_app. right. apply in_or_app. left.
      apply Hsub2.
      exact (cv_F_eqs_fk_fwd V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec JT Q2 e3 j3 k e3' bs2 _
        v2 e2 l _ j' Hbs2 HT2 Hg2 Hgi
        (cv_F_eqs_fk_img_shape _ j3 e3 l (cv_kit_fsort_shape _ _ _ _ _ _ _ Hfl))
        Hsfk z Hz).
    - exact Hen2g.
    - exact Hel. }
  assert (Plr : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
      Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) r2 rl).
  { unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact Pg|].
    eapply Spec.base_decide_sound.pv_trans; [exact Peq | exact Pl]. }
  destruct (cv_kit_sat_same _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ _ _ _ _ Hrow2 Hrl Plr)
    as (<- & _ & _).
  (* Assemble. *)
  subst eq. cbn [ieq_lhs ieq_rhs].
  rewrite (cv_F_eqs_fk_img_copy _ _ _ _ Hrhs), Ecl.
  exists (t_gen (v1, j2, e2)), tl.
  split; [|split; [exact Htl|]].
  - pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc v0 j' e3' b' en He3' Hj' Hb' Hsrc') as Hwg.
    apply cv_kit_tf_gen.
    unfold Spec.eval_coeval_chain.ccc_transform. cbn [Spec.base_transform.tf_gens].
    rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_assoc_map _ _ _ _ _ Hwg).
    f_equal.
    unfold ecl_cv_F. rewrite Hbp'. cbv iota.
    rewrite Hbw. cbv iota.
    rewrite Hsg. cbv iota. rewrite Hkl. cbv iota. reflexivity.
  - unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Ptl.
Qed.

Print Assumptions ecl_cv_F_eqs_fk_proof.
