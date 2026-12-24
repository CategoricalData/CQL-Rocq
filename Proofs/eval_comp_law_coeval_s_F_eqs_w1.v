(* Step ecl_cv_F_eqs_w1 of eval-comp-law (co-eval half). *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type Spec.base_transform Spec.eval_coeval_chain
  Spec.eval_query_check.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_decide_free
  Spec.base_saturate_correct Proofs.sigma_pw_trans_sort Proofs.eval_query_check.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.eval_query_comp Proofs.base_saturate
  Proofs.eval_comp_law_s_split Proofs.eval_comp_law_coeval_s_F_sort
  Proofs.eval_coeval_sat_presents Proofs.eval_comp_law_s_w1
  Proofs.eval_comp_law_s_where_q_terms Proofs.eval_comp_law_s_where_q_iso
  Proofs.base_term.
Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_kit.

Set Warnings "-register-all".

(* Helper: a row of a NoDup-keyed list is found by key_lookup. *)
Lemma cv_F_eqs_w1_key_lookup {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) (k : K) (v : X) :
  NoDup (map fst l) -> In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; intros Hnd Hin; simpl in *.
  - contradiction.
  - inversion Hnd as [|? ? Hn Hnd']; subst.
    destruct (dec k k0) as [E|N].
    + subst. destruct Hin as [H|H].
      * congruence.
      * exfalso. apply Hn. apply in_map_iff. exists (k0, v). split; [reflexivity | exact H].
    + destruct Hin as [H|H].
      * congruence.
      * apply IH; assumption.
Qed.

Lemma cv_F_eqs_w1_assoc_map {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (F : K -> Y) (l : list (K * X)) k v :
  In (k, v) l ->
  Spec.base_term_type.assoc_lookup dec k (map (fun p => (fst p, F (fst p))) l)
  = Some (F k).
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [destruct H|].
  destruct (dec k k') as [E|E].
  - subst. reflexivity.
  - destruct H as [H|H].
    + injection H as <- _. exfalso. apply E. reflexivity.
    + exact (IH H).
Qed.

Lemma cv_F_eqs_w1_assoc_ex {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k :
  In k (map fst l) -> exists v, Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [destruct H|].
  destruct (dec k k') as [E|E].
  - exists v'. reflexivity.
  - destruct H as [H|H]; [exfalso; apply E; symmetry; exact H | exact (IH H)].
Qed.

Lemma cv_F_eqs_w1_bwd {V Ty En1 : Type} (nm : nat -> V)
    (dec : forall x y : V, {x = y} + {x <> y})
    (Hinj : forall i j, nm i = nm j -> i = j)
    (ps : list ((V * V) * (En1 + Ty))) v u w :
  Spec.eval_query_comp.qc_iso_fwd V dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u
    = Some w ->
  Spec.eval_query_comp.qc_iso_bwd V dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w
    = Some (v, u).
Proof.
  intro H.
  apply Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_bwd_in.
  - assert (Hlen : length (map fst ps) = length (Spec.eval_query_comp.qc_names V nm (length ps))).
    { unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq. reflexivity. }
    unfold Spec.eval_query_comp.qc_iso_of. rewrite map_rev. apply NoDup_rev.
    rewrite Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_map_snd_combine; [|exact Hlen].
    unfold Spec.eval_query_comp.qc_names.
    apply Proofs.eval_comp_law_s_split.ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup].
  - exact (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_iso_fwd_in dec _ v u w H).
Qed.

Lemma cv_F_eqs_w1_copy_gen {V Ty Sym Fk Att En Att' Sk Obj : Type} j (t : En) (x : V) :
  Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t (t_gen x)
  = t_gen (x, j, t).
Proof. reflexivity. Qed.

Lemma cv_F_eqs_w1_copy_fk {V Ty Sym Fk Att En Att' Sk Obj : Type} j (t : En) k
    (u : term V Ty Sym Fk Att V V Obj) :
  Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t (t_fk k u)
  = t_fk k (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t u).
Proof. reflexivity. Qed.

Lemma cv_F_eqs_w1_copy_subst {V Ty Sym Fk Att En Att' Sk Obj : Type} (Pv : V -> Prop)
    j (t : En) (t0 : term V Ty Sym Fk Att V V Obj) :
  cv_kit_shape Pv t0 ->
  Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t t0
  = ecl_cv_subst (fun x => t_gen (x, j, t)) t0.
Proof.
  induction t0 as [x|f0 args|a0 u IH|k u IH|g|s0|o ty]; intro Hs;
    cbn [cv_kit_shape] in Hs; try contradiction.
  - rewrite cv_F_eqs_w1_copy_fk, cv_kit_subst_fk, (IH Hs). reflexivity.
  - rewrite cv_F_eqs_w1_copy_gen, cv_kit_subst_gen. reflexivity.
Qed.

(* A renamed, then copied, entity term goes under T to the copy of the
   original term, given that it does so on generators. *)
Lemma cv_F_eqs_w1_ren
    {V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls En EnA AttA SkA EnB AttB SkB : Type}
    (GD : forall x y : Spec.eval_coeval_pres.ce_gen V EnA, {x = y} + {x <> y})
    (KD : forall x y : Spec.eval_coeval_pres.ce_sk V EnA SkA AttA, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk1 Att1
           (Spec.eval_coeval_pres.ce_gen V EnA) (Spec.eval_coeval_pres.ce_sk V EnA SkA AttA)
           (Spec.eval_coeval_pres.ce_gen V EnB) (Spec.eval_coeval_pres.ce_sk V EnB SkB AttB) Obj)
    (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
    (Pv : V -> Prop) jA (tA : EnA) jB (tB : EnB) :
  forall (t0 : term V Ty Sym Fk1 Att1 V V Obj) t',
  cv_kit_shape Pv t0 ->
  Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    true f t0 = inl t' ->
  (forall u w, Pv u -> f u = inl w ->
     Spec.base_transform.tf_apply GD KD T (t_gen (w, jA, tA)) = inl (t_gen (u, jB, tB))) ->
  Spec.base_transform.tf_apply GD KD T
    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 EnA AttA SkA Obj jA tA t')
  = inl (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 EnB AttB SkB Obj jB tB t0).
Proof.
  intro t0.
  induction t0 as [x|f0 args|a0 u IH|k u IH|g|s0|o ty]; intros t' Hs Hr HG;
    cbn [cv_kit_shape] in Hs; try contradiction.
  - rewrite cv_kit_rename_fk in Hr.
    destruct (Spec.eval_query_comp.qc_rename _ _ _ _ _ _ _ _ _ _ _ _ _ true f u)
      as [u'|er] eqn:Hu; [|discriminate Hr].
    injection Hr as <-.
    rewrite !cv_F_eqs_w1_copy_fk, cv_kit_tf_fk, (IH u' Hs eq_refl HG). reflexivity.
  - cbn [Spec.eval_query_comp.qc_rename] in Hr.
    destruct (f g) as [w|er] eqn:Hf; [|discriminate Hr].
    injection Hr as <-.
    rewrite !cv_F_eqs_w1_copy_gen. exact (HG g w Hs Hf).
Qed.

(* An equation of a co-eval presentation (or a trivial one) is provable. *)
Lemma cv_F_eqs_w1_prov {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (I : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj) l r en :
  (forall x, In x (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
                     V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                     Att2_eq_dec Sk_eq_dec Obj_eq_dec l r) -> In x (inst_eqs I)) ->
  Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
    Obj_eq_dec En1_eq_dec I en l ->
  Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
    Obj_eq_dec En1_eq_dec I en r ->
  Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
    Obj_eq_dec En1_eq_dec I l r.
Proof.
  intros H Hl Hr. unfold Spec.eval_coeval_pres.ce_eq_if in H.
  destruct (Spec.eval_coeval_pres.ce_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r)
    eqn:E.
  - unfold Spec.eval_coeval_pres.ce_term_eqb in E.
    pose proof Proofs.base_term.term_eqb_correct_proof as TC.
    unfold term_eqb_correct in TC. apply TC in E. subst r.
    unfold Spec.base_saturate_correct.pres_provable.
    apply Spec.base_decide_sound.pv_refl with (s := inr en);
      [intros x s [] | exact Hl].
  - pose proof (H _ (or_introl eq_refl)) as Hi.
    unfold Spec.base_saturate_correct.pres_provable.
    apply Spec.base_decide_sound.pv_ax with (s := inr en).
    + unfold Spec.base_saturate_correct.col_theory, col_to_kb.
      cbn [Spec.base_decide_free.kb_eqs].
      apply in_map_iff. eexists. split.
      2: { cbn [inst_collage col_eqs]. apply in_or_app. right.
           apply in_map_iff. exists (Build_inst_eq l r). split; [reflexivity | exact Hi]. }
      reflexivity.
    + intros x s [].
    + exact Hl.
    + exact Hr.
Qed.

Theorem ecl_cv_F_eqs_w1_proof : ecl_cv_F_eqs_w1.
Proof.
  unfold ecl_cv_F_eqs_w1.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  cbv zeta.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hn1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
  pose proof (cv_kit_ok_pres o dc fuel orderc reduction require fast XJc XQc
    (inst_sch IJ) JT JA Q oc Hcoc) as HPc.
  pose proof (cv_kit_ok_pres o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
  pose proof (cv_kit_ok_pres o d1 fuel order1 reduction require fast XJ1 XQ1
    (inst_sch (Spec.eval_coeval.cv_out_pres o2))
    (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1 o1 Hco1) as HP1.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    Hd2 Hco2) as SP2.
  cbv zeta in SP2.
  destruct SP2 as (SP2a & _ & _ & _ & _ & SP2g).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2
    En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
    fk_dv2 false Q2 (or_introl Hchk2)) as (Htot2 & Hsorted & _).
  intros e3 b2 ps w1 eq j3 Hb2 Hbp Hq1e Hin Hj3.
  (* The Q1 WHERE equation eq0 that eq renames. *)
  destruct (Proofs.eval_comp_law_s_w1.w1_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Obj Cls V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec nm y ent1_cmp
    ent2_cmp entT_cmp Q1 Q2 e3 b2 Hb2 (Hn2 _ _ Hb2) (Hs2 _ _ Hb2) ps w1 Hbp Hq1e)
    as (_ & Hw1 & _).
  destruct (Hw1 eq Hin) as (v2 & e2p & b1 & eq0 & Hv2 & Hb1 & Heq0 & Hren).
  unfold Spec.eval_query_comp.qc_rename_eq in Hren.
  destruct (Spec.eval_query_comp.qc_rename _ _ _ _ _ _ _ _ _ _ _ _ _ true _ (ieq_lhs eq0))
    as [l0|er] eqn:Hl0; [|discriminate Hren].
  destruct (Spec.eval_query_comp.qc_rename _ _ _ _ _ _ _ _ _ _ _ _ _ true _ (ieq_rhs eq0))
    as [r0|er] eqn:Hr0; [|discriminate Hren].
  injection Hren as <-. cbn [ieq_lhs ieq_rhs].
  (* Both sides are entity terms of b1's frozen block. *)
  destruct (cv_kit_where_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 qfuel
    fk_dv1 Q1 Hchk1 e2p b1 eq0 (proj1 Hts1) Hb1 Heq0) as (en & Hfl & Hfr).
  pose proof (cv_kit_fsort_shape _ _ _ _ _ _ _ Hfl) as Shl.
  pose proof (cv_kit_fsort_shape _ _ _ _ _ _ _ Hfr) as Shr.
  (* e3 is an entity of J. *)
  assert (He3d : In e3 (sch_ens (q_dst Q2))).
  { unfold Spec.eval_query_check.q_total in Htot2. cbv zeta in Htot2.
    destruct Htot2 as (_ & Htk & _). apply Htk.
    unfold Spec.base_term_type.has_key. exists b2.
    exact (cv_kit_assoc_in _ _ _ _ Hb2). }
  assert (He3 : In e3 (sch_ens (inst_sch IJ))) by (rewrite Hsch; exact He3d).
  (* The P2 generator (v2, j3, e3) and its row j2 of T2. *)
  assert (Hg2 : In (v2, e2p) (qb_gens_of (qb_from b2))).
  { apply Proofs.eval_comp_law_s_split.ecs_gens_in. exact Hv2. }
  assert (Hg2in : In ((v2, j3, e3), e2p) (inst_gens (Spec.eval_coeval.cv_out_pres o2))).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 v2 j3 e3 b2 e2p He3 Hj3 Hb2 Hg2). }
  assert (Hen2 : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec
                   (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
                   (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
                   Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) e2p
                   (t_gen (v2, j3, e3))).
  { exact (cv_kit_cv_gen_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 Hn2 _ _ Hg2in). }
  destruct (SP2g _ _ Hen2) as (j2 & r & Hsg & Hrow & _).
  pose proof (cv_kit_kl Nat.eq_dec _ j2 (e2p, r) SP2a Hrow) as Hkl.
  assert (He' : In e2p (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2)))).
  { rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
    exact (proj1 (Hsorted _ _ Hb2) v2 e2p Hg2). }
  pose proof (cv_kit_sat_en_in En2_eq_dec _ j2 e2p r Hrow) as Hj2.
  (* The composite block b of e3. *)
  destruct (Proofs.eval_query_comp.query_comp_keys_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q Hqc) as [Hkeys _].
  assert (He3Q : In e3 (map fst (q_ens Q))) by (rewrite Hkeys; exact He3d).
  destruct (cv_F_eqs_w1_assoc_ex En3_eq_dec _ _ He3Q) as [b Hb].
  change (q_block_of En3_eq_dec Q e3 = Some b) in Hb.
  assert (Hfrom : qb_from b = Spec.eval_query_comp.qc_from_of V Ty En1 nm ps).
  { pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Q1 Q2 Q e3 b Hqc Hb) as Hd.
    unfold Spec.eval_query_comp.qc_block_decl in Hd.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [c2|er2] eqn:G2; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [ps'|er3] eqn:G3; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w1'|er4] eqn:G4; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w2'|er5] eqn:G5; [|discriminate]
    end.
    injection Hd as <-.
    cbn [qb_from]. congruence.
    }
  (* The transform on the generators that occur. *)
  match goal with
  | |- context [Spec.base_transform.tf_apply ?a ?b ?T] =>
      set (FHT := Spec.base_transform.tf_apply a b T)
  end.
  assert (HG : forall u w e_u,
     Spec.base_term_type.assoc_lookup V_eq_dec u (qb_gens_of (qb_from b1)) = Some e_u ->
     Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
       (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 u = Some w ->
     FHT (t_gen (w, j3, e3)) = inl (t_gen (u, j2, e2p))).
  { intros u w e_u Hlk Hfw.
    pose proof (cv_kit_assoc_in _ _ _ _ Hlk) as Hu.
    pose proof (Proofs.eval_comp_law_s_where_q_iso.ecl_s_where_q_iso_maps nm y
      ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 e3 b2 ps
      Hb2 Hbp (Hn2 _ _ Hb2) (Hs2 _ _ Hb2) Hnm v2 e2p b1 u e_u w Hg2 Hb1
      (Hn1 _ _ Hb1) (Hs1 _ _ Hb1) Hu Hfw) as Hm.
    destruct Hm as (l1 & l2 & Em & _).
    assert (Hw : In (w, e_u) (qb_gens_of (qb_from b))).
    { rewrite Hfrom, Em. apply in_or_app. right. left. reflexivity. }
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc w j3 e3 b e_u He3 Hj3 Hb Hw) as Hwg.
    unfold FHT. apply cv_kit_tf_gen.
    unfold Spec.eval_coeval_chain.ccc_transform. cbn [Spec.base_transform.tf_gens].
    rewrite (cv_F_eqs_w1_assoc_map _ _ _ _ _ Hwg). f_equal.
    unfold ecl_cv_F. rewrite Hbp. cbv iota.
    rewrite (cv_F_eqs_w1_bwd nm V_eq_dec Hnm ps v2 u w Hfw). cbv iota.
    rewrite Hsg. cbv iota. rewrite Hkl. cbv iota. reflexivity. }
  exists (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2p (ieq_lhs eq0)),
         (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2p (ieq_rhs eq0)).
  split; [|split].
  - eapply cv_F_eqs_w1_ren; [exact Shl | exact Hl0 |].
    intros u w [e_u Hlk] Hf.
    unfold Proofs.eval_comp_law_s_w1.w1_fv in Hf.
    destruct (Spec.eval_query_comp.qc_iso_fwd _ _ _ _ _) as [w'|] eqn:Hfw;
      [injection Hf as <- | discriminate Hf].
    exact (HG u w' e_u Hlk Hfw).
  - eapply cv_F_eqs_w1_ren; [exact Shr | exact Hr0 |].
    intros u w [e_u Hlk] Hf.
    unfold Proofs.eval_comp_law_s_w1.w1_fv in Hf.
    destruct (Spec.eval_query_comp.qc_iso_fwd _ _ _ _ _) as [w'|] eqn:Hfw;
      [injection Hf as <- | discriminate Hf].
    exact (HG u w' e_u Hlk Hfw).
  - (* The copy of eq0 at row j2 of e2p is an equation of P1. *)
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 e2p j2 He' Hj2)
      as (es & Hres & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hres.
    rewrite Hb1 in Hres.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hres] end.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hres] end.
    injection Hres as <-.
    apply cv_F_eqs_w1_prov with (en := en).
    + intros x Hx. apply Hes. apply in_or_app. left.
      unfold Spec.eval_coeval_pres.ce_where_eqs. apply in_flat_map.
      exists eq0. split; [exact Heq0 | exact Hx].
    + rewrite (cv_F_eqs_w1_copy_subst _ j2 e2p _ Shl).
      apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b1)) _ en).
      * rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1).
        exact Hfl.
      * intros x e' Hx.
        exact (cv_kit_cv_gen_of_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 Hn1 x j2 e2p b1 e'
          He' Hj2 Hb1 (cv_kit_assoc_in _ _ _ _ Hx)).
    + rewrite (cv_F_eqs_w1_copy_subst _ j2 e2p _ Shr).
      apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b1)) _ en).
      * rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1).
        exact Hfr.
      * intros x e' Hx.
        exact (cv_kit_cv_gen_of_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 Hn1 x j2 e2p b1 e'
          He' Hj2 Hb1 (cv_kit_assoc_in _ _ _ _ Hx)).
Qed.

Print Assumptions ecl_cv_F_eqs_w1_proof.
