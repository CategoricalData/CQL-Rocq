(* Step cwf_F_sort of eval-coeval-chain-wf; adapted from eval_comp_law_coeval_s_F_sort.v. *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct Proofs.sigma_pw_trans_sort Proofs.eval_query_check.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.base_saturate Proofs.eval_comp_law_s_split
  Proofs.eval_comp_law_coeval_s_F_sort Proofs.eval_coeval_chain_wf_iface.
Import Proofs.eval_comp_law_coeval_iface.
Import Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".

Lemma cwf_F_sort_mem_dec_spec {V : Type} (dec : forall x y : V, {x = y} + {x <> y}) x (l : list V) :
  Spec.base_term_type.mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|a l IH]; simpl; [split; [discriminate|tauto]|].
  destruct (dec x a) as [E|E]; split; intro H; try (left; congruence); try reflexivity.
  - right. apply IH. exact H.
  - destruct H as [H|H]; [congruence|]. apply IH. exact H.
Qed.

Lemma cwf_F_sort_dn : cwf_dedup_nodup.
Proof.
  intros V X dec l. induction l as [|[x s] l IH]; intro seen; simpl.
  - split; [constructor|intros ? []].
  - destruct (Spec.base_term_type.mem_dec dec x seen) eqn:Hm.
    + apply IH.
    + destruct (IH (x :: seen)) as [Hn Hs]. split.
      * constructor; [|exact Hn]. intro Hi. apply (Hs x Hi). left. reflexivity.
      * intros z [<-|Hz].
        -- intro Hz. simpl in Hz. apply (proj2 (cwf_F_sort_mem_dec_spec dec x seen)) in Hz. rewrite Hm in Hz. discriminate.
        -- intro Hz'. apply (Hs z Hz). right. exact Hz'.
Qed.

Lemma cwf_F_sort_struct
    (DI : cwf_dedup_in) (DN : cwf_dedup_nodup) (VP : cwf_q1_vars_perm) (ST : cwf_struct)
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
    (Hinj : forall i j, nm i = nm j -> i = j)
    (HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    (Hs1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hf1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
        forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
    (Hs2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hf2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b ->
        forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
    (t : En3) (b : q_block V Ty En1 Sym Fk1 Att1 Obj) (w : V) (en : En1) :
  q_block_of En3_eq_dec Q t = Some b ->
  In (w, en) (qb_gens_of (qb_from b)) ->
  exists ps b2 v2 v1 e' b1,
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t = inl ps /\
    Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
      (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w = Some (v2, v1) /\
    q_block_of En3_eq_dec Q2 t = Some b2 /\
    In (v2, e') (qb_gens_of (qb_from b2)) /\
    q_block_of En2_eq_dec Q1 e' = Some b1 /\
    In (v1, en) (qb_gens_of (qb_from b1)).
Proof.
  intros Hb Hw.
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
  injection G2 as <-.
  cbn [qb_from] in Hw.
  apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hw.
  destruct (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_iso nm V_eq_dec Hinj ps w (inl en) Hw) as [[v2 v1] [Hps Hbw]].
  destruct (ST DI DN V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
    En3_eq_dec Q1 Q2 t c ps Gq2 G3 (Hf2 _ _ Gq2) (Hs2 _ _ Gq2))
    as (gbs & Hpsg & _ & Hgb & _).
  unfold Proofs.eval_query_comp_decl.qcd_psA in Hpsg.
  rewrite Hpsg in Hps.
  apply Proofs.eval_comp_law_s_split.ecs_psA_in in Hps.
  destruct Hps as [[[v2' e'] b1] [Hpb [Hv Hin]]].
  simpl in Hv, Hin. subst v2'.
  destruct (Hgb _ Hpb) as [Hq1 Hfr]. simpl in Hq1, Hfr.
  exists ps, c, v2, v1, e', b1.
  repeat split; try assumption.
  - apply Proofs.eval_comp_law_s_split.ecs_gens_in. exact Hfr.
  - apply Proofs.eval_comp_law_s_split.ecs_gens_in.
    apply (proj1 (DI V _ V_eq_dec (qb_from b1) [] v1 (inl en) (Hf1 _ _ Hq1))).
    eapply Permutation_in; [|exact Hin].
    apply VP. exact (Hs1 _ _ Hq1).
Qed.
Theorem cwf_F_sort_proof : cwf_F_sort.
Proof.
  unfold cwf_F_sort.
  intros DI VP ST GU TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3 & Hsch & Hinst & Hsks
    & Hdc & Hsat & Hta & Hd2 & Hco2 & HPc & HP1 & Hskc & Hsk1).
  destruct Hqok1 as (_ & _ & _ & _ & _ & Hs1 & Hf1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hf2).
  pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    Hd2 Hco2) as SP2.
  cbv zeta in SP2.
  destruct SP2 as (SP2a & _ & _ & _ & _ & SP2g).
  intros g en Hg.
  destruct g as [[w j3] t3].
  destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ HPc _ _ Hg) as (v & j & t & b & E & Ht & Hj & Hb & Hw).
  injection E as <- <- <-.
  destruct (cwf_F_sort_struct DI cwf_F_sort_dn VP ST java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hnm Hqc Hs1 Hf1 Hs2 Hf2 t3 b w en Hb Hw)
    as (ps & b2 & v2 & v1 & e' & b1 & Hbp & Hbw & Hb2 & Hg2 & Hb1 & Hg1).
  assert (Hg2in : In ((v2, j3, t3), e') (inst_gens (Spec.eval_coeval.cv_out_pres o2))).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 v2 j3 t3 b2 e' Ht Hj Hb2 Hg2). }
  assert (Hu2 : forall g0 e1 e2, In (g0, e1) (inst_gens (Spec.eval_coeval.cv_out_pres o2)) ->
                  In (g0, e2) (inst_gens (Spec.eval_coeval.cv_out_pres o2)) -> e1 = e2).
  { intros g0 e1 e2 H1 H2. exact (GU _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q2 _ HP2 Hf2 g0 e1 e2 H1 H2). }
  assert (Hen2 : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec
                   (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
                   (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
                   Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) e'
                   (t_gen (v2, j3, t3))).
  { apply Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_en_gen. apply Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_assoc; [exact Hg2in|].
    intros e2 H2. exact (Hu2 _ _ _ H2 Hg2in). }
  destruct (SP2g _ _ Hen2) as (x & r & Hsg & Hrow & _).
  pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_kl Nat.eq_dec _ x (e', r) SP2a Hrow) as Hkl.
  unfold ecl_cv_F. rewrite Hbp. cbv iota. rewrite Hbw. cbv iota.
  rewrite Hsg. cbv iota. rewrite Hkl. cbv iota.
  assert (He' : In e' (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2)))).
  { rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
    destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2
      En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 q2fuel
      fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
    exact (proj1 (Hsorted _ _ Hb2) v2 e' Hg2). }
  assert (Hg1in : In ((v1, x, e'), en) (inst_gens P1)).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 v1 x e' b1 en He'
      (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_sat_en En2_eq_dec _ x e' r Hrow) Hb1 Hg1). }
  assert (Hu1 : forall g0 e1 e2, In (g0, e1) (inst_gens P1) ->
                  In (g0, e2) (inst_gens P1) -> e1 = e2).
  { intros g0 e1 e2 H1 H2. exact (GU _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec) Obj_eq_dec (inst_sch (Spec.eval_coeval.cv_out_pres o2)) (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1 _ HP1 Hf1 g0 e1 e2 H1 H2). }
  apply Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_en_gen. apply Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_assoc; [exact Hg1in|].
  intros e2 H2. exact (Hu1 _ _ _ H2 Hg1in).
Qed.

Print Assumptions cwf_F_sort_proof.
