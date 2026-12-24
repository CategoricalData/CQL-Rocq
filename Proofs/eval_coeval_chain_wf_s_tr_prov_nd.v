(* Helpers for cwf_tr_prov.
   Sort-functional (NoDup-free) forms of facts the ecl_cv_tr_prov proof
   took from NoDup FROM lists:
   - cwf_trp_assoc_gens / cwf_trp_fsort_gens: lookups and cv_kit_fsort
     over a list with the same members (copied from the sibling
     eval_coeval_chain_wf_s_F_eqs_w2_h.v);
   - cwf_trp_lookup_in: assoc_lookup of a member of a sort-functional list;
   - cwf_trp_ps: the pair list of Q's block via cwf_struct;
   - cwf_trp_struct: copy of the sibling cv_tr_sort_struct (cwf version)
     with the dedup NoDup fact as an argument. *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Proofs.sigma_pw_trans_sort Proofs.eval_query_check.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.base_saturate Proofs.eval_comp_law_s_split
  Proofs.eval_comp_law_coeval_s_F_sort Proofs.eval_comp_law_coeval_kit
  Proofs.eval_query_comp_core Proofs.base_saturate_correct.
From CqlCoq Require Spec.base_decide_free Spec.eval_query_check
  Proofs.base_inst_model_sound_lookup.
Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.eval_coeval_chain_wf_iface.
Import Proofs.eval_coeval_chain_wf_iface.

From CqlCoq Require Proofs.eval_comp_law_s_where_q_terms.
Set Warnings "-register-all".

Lemma cwf_trp_assoc_gens {V Ty En : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (l l' : list (V * (En + Ty))) :
  (forall v s s', In (v, s) l -> In (v, s') l -> s = s') ->
  (forall v s, In (v, s) l' <-> In (v, s) l) ->
  forall k, Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l')
          = Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l).
Proof.
  intros Hf Hiff k.
  destruct (Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l)) as [e|] eqn:E.
  - apply Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in in E.
    apply Proofs.eval_comp_law_coeval_kit.cv_kit_assoc.
    + apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in.
      apply Hiff. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E. exact E.

    + intros e' He'. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in He'.
      apply Hiff in He'.
      apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E.
      pose proof (Hf _ _ _ He' E) as H. congruence.
  - destruct (Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l')) as [e|] eqn:E'; [|reflexivity].
    exfalso. apply Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in in E'.
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E'.
    apply Hiff in E'.
    assert (Hg : In (k, e) (qb_gens_of l))
      by (apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in; exact E').
    assert (Hu : forall e', In (k, e') (qb_gens_of l) -> e' = e).
    { intros e' He'. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in He'.
      pose proof (Hf _ _ _ He' E') as H. congruence. }
    rewrite (Proofs.eval_comp_law_coeval_kit.cv_kit_assoc Vd _ k e Hg Hu) in E. discriminate E.
Qed.

Lemma cwf_trp_fsort_gens {V Ty Sym Att G K Obj En Fk' : Type}
    (Fkd : forall x y : Fk', {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    fks (g1 g2 : list (G * En)) (t : term V Ty Sym Fk' Att G K Obj) :
  (forall k, Spec.base_term_type.assoc_lookup Gd k g1
           = Spec.base_term_type.assoc_lookup Gd k g2) ->
  Proofs.eval_comp_law_coeval_kit.cv_kit_fsort Fkd End Gd fks g1 t
  = Proofs.eval_comp_law_coeval_kit.cv_kit_fsort Fkd End Gd fks g2 t.
Proof.
  intro H. induction t; cbn [Proofs.eval_comp_law_coeval_kit.cv_kit_fsort]; try reflexivity;
    try (rewrite IHt; reflexivity); try apply H.
Qed.

Lemma cwf_trp_lookup_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (x : X) (l : list (K * X)) :
  (forall x1 x2, In (k, x1) l -> In (k, x2) l -> x1 = x2) ->
  In (k, x) l -> Spec.base_term_type.assoc_lookup Kd k l = Some x.
Proof.
  intros Hf Hin.
  apply Proofs.eval_comp_law_coeval_kit.cv_kit_assoc; [exact Hin|].
  intros x' Hx'. exact (Hf _ _ Hx' Hin).
Qed.

Section CwfTrpStruct.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}.
  Context {java_tys : list (Ty * Cls)}.
  Context {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}.
  Context {nm : nat -> V}.
  Context {y : V}.
  Context {ent1_cmp : V * En1 -> V * En1 -> comparison}.
  Context {ent2_cmp : V * En2 -> V * En2 -> comparison}.
  Context {entT_cmp : V * Ty -> V * Ty -> comparison}.
  Context {hs_order : list V -> list V}.
  Context {V_eq_dec : forall x z : V,    {x = z} + {x <> z}}.
  Context {Ty_eq_dec : forall x z : Ty,   {x = z} + {x <> z}}.
  Context {En2_eq_dec : forall x z : En2,  {x = z} + {x <> z}}.
  Context {Sym_eq_dec : forall x z : Sym,  {x = z} + {x <> z}}.
  Context {Fk2_eq_dec : forall x z : Fk2,  {x = z} + {x <> z}}.
  Context {Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}}.
  Context {En3_eq_dec : forall x z : En3,  {x = z} + {x <> z}}.
  Context {Fk3_eq_dec : forall x z : Fk3,  {x = z} + {x <> z}}.
  Context {Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}}.
  Context {Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj}.
  Context {Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj}.
  Hypothesis HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp
    ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q.

  Local Abbreviation BP := (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec
    Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2).

  (* The FROM of the block of Q at t is qc_from_of nm ps. *)
  Lemma cwf_trp_decl t b :
    q_block_of En3_eq_dec Q t = Some b ->
    exists b2 ps, q_block_of En3_eq_dec Q2 t = Some b2 /\ BP t = inl ps /\
      qb_from b = Spec.eval_query_comp.qc_from_of V Ty En1 nm ps.
  Proof.
    intro Hb.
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
    exists c, ps. split; [first [exact Gq2 | reflexivity]|].
    split; [first [exact G3 | reflexivity]|]. reflexivity.
  Qed.

  Lemma cwf_trp_ps
      (Hdi : cwf_dedup_in) (Hdn : cwf_dedup_nodup) (Hqv : cwf_q1_vars_perm) (Hst : cwf_struct)
      (Hs1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> qb_sks_of (qb_from b) = [])
      (Hf1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
         forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
      (Hs2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> qb_sks_of (qb_from b) = [])
      (Hf2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b ->
         forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
      t b2 ps :
    q_block_of En3_eq_dec Q2 t = Some b2 -> BP t = inl ps ->
    NoDup (map fst ps) /\
    (forall v e b1 u s, In (v, inl e) (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e = Some b1 -> In (u, s) (qb_from b1) ->
       In ((v, u), s) ps).
  Proof.
    intros Hb2 Hbp.
    destruct (Hst Hdi Hdn V Ty En1 Sym Fk1 Att1 En2 Fk2
      Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t b2 ps Hb2 Hbp (Hf2 _ _ Hb2) (Hs2 _ _ Hb2))
      as (gbs & Hpsg & Hgnd & Hgb & Hgc).
    assert (HQ1 : forall e' b0, q_block_of En2_eq_dec Q1 e' = Some b0 ->
              Permutation (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec b0)
                (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b0))).
    { intros e' b0 H0. apply Hqv. exact (Hs1 _ _ H0). }
    split.
    { rewrite Hpsg. unfold Proofs.eval_query_comp_decl.qcd_psA.
      apply Proofs.eval_comp_law_s_split.ecs_psA_nodup; [exact Hgnd|].
      intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
      apply (Permutation_NoDup (l := map fst (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from (snd pb))))).
      - apply Permutation_map. apply Permutation_sym. exact (HQ1 _ _ Hq).
      - exact (proj1 (Hdn V (sum En1 Ty) V_eq_dec (qb_from (snd pb)) [])). }
    intros v e b1 u s Hv Hb1 Hu.
    destruct (Hgc v e Hv) as [b1' Hpb].
    destruct (Hgb _ Hpb) as [Hq1 _]. simpl in Hq1.
    rewrite Hb1 in Hq1. injection Hq1 as <-.
    rewrite Hpsg. unfold Proofs.eval_query_comp_decl.qcd_psA.
    apply (proj2 (Proofs.eval_comp_law_s_split.ecs_psA_in _ _ _ _ _)).
    exists ((v, e), b1). split; [exact Hpb|]. split; [reflexivity|].
    simpl. apply (Permutation_in _ (Permutation_sym (HQ1 _ _ Hb1))).
    apply (proj2 (Hdi V (sum En1 Ty) V_eq_dec (qb_from b1) [] u s (Hf1 _ _ Hb1))).
    split; [exact Hu | intros []].
  Qed.

  Lemma cwf_trp_struct
      (Hdi : cwf_dedup_in) (Hdn : cwf_dedup_nodup) (Hqv : cwf_q1_vars_perm) (Hst : cwf_struct)
      (Hs1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> qb_sks_of (qb_from b) = [])
      (Hf1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
         forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
      (Hs2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> qb_sks_of (qb_from b) = [])
      (Hf2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b ->
         forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
      t b b2 v2 e2 b1 u en :
    q_block_of En3_eq_dec Q t = Some b ->
    q_block_of En3_eq_dec Q2 t = Some b2 ->
    In (v2, e2) (qb_gens_of (qb_from b2)) ->
    q_block_of En2_eq_dec Q1 e2 = Some b1 ->
    In (u, inl en) (qb_from b1) ->
    exists ps w, BP t = inl ps /\
      Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 u = Some w /\
      In (w, en) (qb_gens_of (qb_from b)).
  Proof.
    intros Hb Hb2 Hv2 Hb1 Hu.
    destruct (cwf_trp_decl t b Hb) as (b2' & ps & Hb2' & Hbp & Hfr).
    rewrite Hb2 in Hb2'. injection Hb2' as <-.
    destruct (Hst Hdi Hdn V Ty En1 Sym Fk1 Att1 En2 Fk2
      Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t b2 ps Hb2 Hbp (Hf2 _ _ Hb2) (Hs2 _ _ Hb2))
      as (gbs & Hpsg & Hgnd & Hgb & Hgc).
    apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hv2.
    destruct (Hgc v2 e2 Hv2) as [b1' Hpb].
    destruct (Hgb _ Hpb) as [Hq1 _]. simpl in Hq1.
    rewrite Hb1 in Hq1. injection Hq1 as <-.
    assert (HQ1 : forall e' b0, q_block_of En2_eq_dec Q1 e' = Some b0 ->
              Permutation (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec b0)
                (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b0))).
    { intros e' b0 H0. apply Hqv. exact (Hs1 _ _ H0). }
    assert (Hps : NoDup (map fst ps)).
    { rewrite Hpsg. unfold Proofs.eval_query_comp_decl.qcd_psA.
      apply Proofs.eval_comp_law_s_split.ecs_psA_nodup; [exact Hgnd|].
      intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
      apply (Permutation_NoDup (l := map fst (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from (snd pb))))).
      - apply Permutation_map. apply Permutation_sym. exact (HQ1 _ _ Hq).
      - exact (proj1 (Hdn V (sum En1 Ty) V_eq_dec (qb_from (snd pb)) [])). }
    assert (Hpin : In ((v2, u), inl en) ps).
    { rewrite Hpsg. unfold Proofs.eval_query_comp_decl.qcd_psA.
      apply (proj2 (Proofs.eval_comp_law_s_split.ecs_psA_in _ _ _ _ _)).
      exists ((v2, e2), b1). split; [exact Hpb|]. split; [reflexivity|].
      simpl. apply (Permutation_in _ (Permutation_sym (HQ1 _ _ Hb1))).
      apply (proj2 (Hdi V (sum En1 Ty) V_eq_dec (qb_from b1) [] u (inl en) (Hf1 _ _ Hb1))).
      split; [exact Hu | intros []]. }
    destruct (Proofs.eval_comp_law_s_split.ecs_pos_fwd V Ty En1 nm V_eq_dec ps Hps
      v2 u (inl en) Hpin) as [w [Hw Hfw]].
    exists ps, w. split; [exact Hbp|]. split; [exact Hfw|].
    apply Proofs.eval_comp_law_s_split.ecs_gens_in. rewrite Hfr. exact Hw.
  Qed.
End CwfTrpStruct.
