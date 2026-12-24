(* Step cwf_tr_sort of eval-coeval-chain-wf (adapted from eval_comp_law_coeval_s_tr_sort).
   Plan. Induction on the P2 term r. A term of an entity of P2 is a
   generator or a foreign key (cv_tr_sort_shape).
   - Generator (v2, j3, t3): it is a copy of a FROM variable v2: e2 of
     Q2's block of t3 at a row j3 (cv_kit_cv_gen_inv). Q has a block b
     at t3 (cv_tr_sort_blk_ex) whose FROM is qc_from_of nm ps for the
     pairs ps of t3 (cv_tr_sort_decl); (v2, u) is a pair of ps of sort
     inl en, so its fresh name w is found by qc_iso_fwd and w: en is in
     b (cv_tr_sort_struct). TR r u = t_gen (w, j3, t3), a term of en of
     Pc (cv_kit_cv_gen_of_sort).
   - Foreign key t_fk k a, k: e1 -> e2 (cv_tr_sort_fk_inv): Q1 has a
     block b1' of e1 (cv_tr_sort_blk1), the clause of k sends u to a
     term s of b1' of entity en (cv_kit_fk_fsort), TR r u = ecl_cv_subst
     (TR a) s, typed by cv_kit_subst_sort with the induction hypothesis
     at the variables of b1'. *)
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
From CqlCoq Require Proofs.eval_coeval_chain_wf_iface Proofs.base_instance_read.
Import Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Entity-sorted terms of a presentation.                              *)
(* ------------------------------------------------------------------ *)

Lemma cv_tr_sort_fk_inv {V Ty En Sym Fk Att G K Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att G K Obj) k u e :
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gd Kd Objd End P e
    (t_fk k u) ->
  exists e1,
    Spec.base_term_type.assoc_lookup Fkd k (sch_fks (inst_sch P)) = Some (e1, e) /\
    Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gd Kd Objd End P e1 u.
Proof.
  unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of.
  intro H.
  apply Proofs.base_inst_model_sound_lookup.ks_fk_inv in H.
  destruct H as (s0 & Hk & Hu).
  cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb] in Hk.
  rewrite Proofs.base_inst_model_sound_lookup.fk_lk in Hk.
  change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)) in Hk.
  rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_kl in Hk.
  destruct (Spec.base_term_type.assoc_lookup Fkd k (sch_fks (inst_sch P)))
    as [[a b]|]; cbn in Hk; [|discriminate Hk].
  inversion Hk; subst.
  exists a. split; [reflexivity | exact Hu].
Qed.

Lemma cv_tr_sort_shape {V Ty En Sym Fk Att G K Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att G K Obj) e t :
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gd Kd Objd End P e t ->
  (exists k u, t = t_fk k u) \/ (exists g, t = t_gen g).
Proof.
  unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of.
  intro H.
  cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb] in H.
  apply Proofs.base_saturate_correct.ks_inr_shape in H.
  destruct H as [(x & -> & Hx)|[(k & u & e1 & -> & _)|(g & -> & _)]].
  - cbn in Hx. discriminate Hx.
  - left. exists k, u. reflexivity.
  - right. exists g. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Blocks.                                                             *)
(* ------------------------------------------------------------------ *)

Lemma cv_tr_sort_map_fst_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map fst (combine l l') = l.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; simpl in *;
    try discriminate; [reflexivity|].
  rewrite IH; [reflexivity | injection H as H; exact H].
Qed.

(* A query with a total check has a block at the source of each target
   foreign key. *)
Lemma cv_tr_sort_blk1 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Hchk : Spec.eval_query_check.eval_query_check java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q
     = Spec.eval_query_check.eqc_ok)
    k e1 e2 :
  Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
  exists b1, q_block_of En2_eq_dec Q e1 = Some b1.
Proof.
  intro Hkl.
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel
    fk_dv false Q (or_introl Hchk)) as (Htot & _ & Hfk).
  assert (Hhk : Spec.base_term_type.has_key (q_fks Q) k).
  { apply (proj1 (proj2 (proj2 (proj2 (proj2 Htot))))).
    exists (e1, e2).
    exact (Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in _ _ _ _ Hkl). }
  destruct (Hfk k Hhk e1 e2 Hkl) as (T & Et & _).
  unfold q_fk_transform in Et. rewrite Hkl in Et.
  destruct (q_block_of En2_eq_dec Q e2) as [b2|]; [|discriminate Et].
  destruct (q_block_of En2_eq_dec Q e1) as [b1|]; [|discriminate Et].
  exists b1. reflexivity.
Qed.

Section CvTrSortComp.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable hs_order : list V -> list V.
  Variable V_eq_dec    : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj.
  Hypothesis HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp
    ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q.

  Local Abbreviation BP := (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec
    Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2).

  (* Q has a block at each target entity of Q2 (as in ecl_s_decl). *)
  Lemma cv_tr_sort_blk_ex e :
    In e (sch_ens (q_dst Q2)) -> exists b, q_block_of En3_eq_dec Q e = Some b.
  Proof.
    intro HIN. pose proof HQC as H.
    unfold Spec.eval_query_comp.query_comp in H.
    apply Proofs.eval_query_comp_core.qc_bind_inv in H as [tabs [E1 H]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in H as [ens [E2 H]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in H as [fks [E3 H]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in H as [atts [E4 H]].
    injection H as <-.
    assert (K1 : map fst tabs = map (fun x : En3 => x) (sch_ens (q_dst Q2))).
    { refine (Proofs.eval_query_comp_core.qc_map_keys _ fst (fun x => x) _ _ ?[HK1] E1).
      intros x0 y0 Hx. cbv beta in Hx.
      match type of Hx with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [st|er] eqn:Hm; [|discriminate]
      end.
      simpl in Hx. injection Hx as <-. reflexivity. }
    assert (K2 : map fst ens = map fst tabs).
    { refine (Proofs.eval_query_comp_core.qc_map_keys _ fst fst _ _ ?[HK2] E2).
      intros x0 y0 Hx. cbv beta in Hx.
      match type of Hx with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [es|er] eqn:Hm; [|discriminate]
      end.
      simpl in Hx. injection Hx as <-. reflexivity. }
    assert (Hin1 : In e (map fst tabs)).
    { rewrite K1. apply in_map_iff. exists e. split; [reflexivity | exact HIN]. }
    assert (Hin2 : In e (map fst ens)) by (rewrite K2; exact Hin1).
    destruct (Proofs.eval_query_comp_core.qc_assoc_lookup_some
                En3_eq_dec e ens Hin2) as [v Hv].
    exists v. unfold q_block_of. cbn [q_ens]. exact Hv.
  Qed.

  (* The FROM of the block of Q at t is qc_from_of nm ps. *)
  Lemma cv_tr_sort_decl t b :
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

  Lemma cv_tr_sort_nodup (Hinj : forall i j, nm i = nm j -> i = j) t b :
    q_block_of En3_eq_dec Q t = Some b -> NoDup (map fst (qb_from b)).
  Proof.
    intro Hb. destruct (cv_tr_sort_decl t b Hb) as (b2 & ps & _ & _ & ->).
    unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
    rewrite cv_tr_sort_map_fst_combine.
    - apply Proofs.eval_comp_law_s_split.ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup].
    - rewrite length_map, length_map, length_seq. reflexivity.
  Qed.

  Lemma cv_tr_sort_dedup_nodup : cwf_dedup_nodup.
  Proof.
    unfold cwf_dedup_nodup. intros V0 X Vd l.
    induction l as [|[x s] l IH]; intro seen; simpl.
    - split; [constructor | intros z []].
    - destruct (Spec.base_term_type.mem_dec Vd x seen) eqn:Hm; [apply IH|].
      assert (Hn : ~ In x seen).
      { intro Hi. pose proof (proj2 (Proofs.base_instance_read.mem_dec_in_iff Vd x seen) Hi) as E.
        rewrite Hm in E. discriminate E. }
      destruct (IH (x :: seen)) as [IH1 IH2].
      split.
      + simpl. constructor; [|exact IH1].
        intro Hx. apply (IH2 x Hx). left. reflexivity.
      + intros z [<-|Hz]; [exact Hn|].
        intro Hs. apply (IH2 z Hz). right. exact Hs.
  Qed.

  Lemma cv_tr_sort_struct
      (Hdi : cwf_dedup_in) (Hqv : cwf_q1_vars_perm) (Hst : cwf_struct)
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
    destruct (cv_tr_sort_decl t b Hb) as (b2' & ps & Hb2' & Hbp & Hfr).
    rewrite Hb2 in Hb2'. injection Hb2' as <-.
    destruct (Hst Hdi cv_tr_sort_dedup_nodup V Ty En1 Sym Fk1 Att1 En2 Fk2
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
      - exact (proj1 (cv_tr_sort_dedup_nodup V (sum En1 Ty) V_eq_dec (qb_from (snd pb)) [])). }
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
End CvTrSortComp.

Arguments cv_tr_sort_blk_ex {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec
  En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
  Q1 Q2 Q HQC e _.
Arguments cv_tr_sort_nodup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec
  En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
  Q1 Q2 Q HQC Hinj t b _.
Arguments cv_tr_sort_struct {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec
  En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
  Q1 Q2 Q HQC Hdi Hqv Hst Hs1 Hf1 Hs2 Hf2 t b b2 v2 e2 b1 u en _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Theorem cwf_tr_sort_proof : cwf_tr_sort.
Proof.
  unfold cwf_tr_sort.
  intros Hdi Hqv Hst Hgu.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3
    & Hsch & Hinst & Hsks & HdJ & Hsat & Hta & Hd2 & Hco2 & HcPc & HcP1 & Hskc & Hsk1).
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hf1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hf2).
  pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o d2 fuel
    order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
  assert (Hsd : q_src Q = q_src Q1 /\ q_dst Q = q_dst Q2).
  { pose proof Proofs.eval_query_comp_core.query_comp_src_dst_proof as Hsdp.
    unfold Spec.eval_query_comp.query_comp_src_dst in Hsdp.
    eapply Hsdp; exact Hqc. }
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ HP2) as Hsch2.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ HcPc) as Hschc.
  pose proof (cv_tr_sort_nodup java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc Hnm) as HndQ.
  assert (HfQ : forall t b, q_block_of En3_eq_dec Q t = Some b ->
    forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s').
  { intros t b Hb v s s' H1 H2.
    exact (Proofs.eval_comp_law_s_split.ecs_in_nodup_eq _ _ _ _ (HndQ t b Hb) H1 H2). }
  assert (HGU : forall g e1 e2, In (g, e1) (inst_gens Pc) -> In (g, e2) (inst_gens Pc) -> e1 = e2).
  { intros g e1 e2 H1 H2.
    exact (Hgu V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q Pc HcPc HfQ g e1 e2 H1 H2). }
  intros e2 r. revert e2.
  induction r as [x|f args|b0 a IH|k a IH|g|z|o0 ty];
    intros e2 b1 u en H Hb1 Hu;
    try (destruct (cv_tr_sort_shape _ _ _ _ _ _ _ _ _ _ _ _ H)
           as [(k' & u' & E)|(g' & E)]; discriminate E).
  - (* foreign key *)
    destruct (cv_tr_sort_fk_inv _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (e1 & Hkl & Ha).
    rewrite Hsch2, Hsrc in Hkl.
    destruct (cv_tr_sort_blk1 java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1
      q1fuel fk_dv1 Q1 Hchk1 k e1 e2 Hkl) as [b1' Hb1'].
    destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_fk_fsort java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of1 q1fuel fk_dv1 Q1 Hchk1 k e1 e2 b1' b1 Hkl Hb1' Hb1)
      as (c & Hc & Hcg).
    destruct (Hcg u en (proj2 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) Hu))
      as (s & Hs & Hfs).
    unfold ecl_cv_tr. cbn [Spec.base_term.term_fold]. rewrite Hc, Hs.
    apply (Proofs.eval_comp_law_coeval_kit.cv_kit_subst_sort _ _ _ _ _ _ _ _ _
      Pc _ (qb_gens_of (qb_from b1')) s en).
    + rewrite Hschc, (proj1 Hsd). exact Hfs.
    + intros x e' Hx. apply (IH e1 b1' x e' Ha Hb1').
      apply Proofs.eval_comp_law_s_split.ecs_gens_in.
      exact (Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in _ _ _ _ Hx).
  - (* generator *)
    destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_cv_gen_inv V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec En2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q2 _ HP2 g e2 H)
      as (v2 & j3 & t3 & b2 & -> & Ht & Hj & Hb2 & Hv2).
    assert (Ht' : In t3 (sch_ens (q_dst Q2))) by (rewrite <- Hsch; exact Ht).
    destruct (cv_tr_sort_blk_ex java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
      hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc t3 Ht') as [b Hb].
    destruct (cv_tr_sort_struct java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
      hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc Hdi Hqv Hst Hs1 Hf1 Hs2 Hf2
      t3 b b2 v2 e2 b1 u en Hb Hb2 Hv2 Hb1 Hu) as (ps & w & Hbp & Hfwd & Hw).
    unfold ecl_cv_tr. cbn [Spec.base_term.term_fold]. rewrite Hbp, Hfwd.
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ HcPc w j3 t3 b en Ht Hj Hb Hw) as Hgin.
    exact (Proofs.eval_comp_law_coeval_kit.cv_kit_gen_sort _ _ _ _ _ _ _ _ _ Pc
      _ en (fun e' H' => HGU _ _ _ H' Hgin) Hgin).
Qed.

Print Assumptions cwf_tr_sort_proof.
