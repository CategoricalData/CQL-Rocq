(* Step cwf_F_eqs_w1 of eval-coeval-chain-wf. *)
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
  Proofs.base_term Proofs.eval_comp_law_coeval_s_F_eqs_w1
  Proofs.eval_query_comp_core.
Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_coeval_chain_wf_iface.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_kit.

Set Warnings "-register-all".

Lemma cwf_w1_mem_true {V : Type} (dec : forall x y : V, {x = y} + {x <> y}) x (l : list V) :
  Spec.base_term_type.mem_dec dec x l = true -> In x l.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|].
  destruct (dec x a) as [E|E]; [intros _; left; symmetry; exact E|].
  intro H. right. exact (IH H).
Qed.

Lemma cwf_w1_mem_false {V : Type} (dec : forall x y : V, {x = y} + {x <> y}) x (l : list V) :
  Spec.base_term_type.mem_dec dec x l = false -> ~ In x l.
Proof.
  induction l as [|a l IH]; cbn; [intros _ []|].
  destruct (dec x a) as [E|E]; [discriminate|].
  intros H [H1|H1]; [apply E; symmetry; exact H1 | exact (IH H H1)].
Qed.

Lemma cwf_w1_dedup_nodup : cwf_dedup_nodup.
Proof.
  intros V X dec l. induction l as [|[x s] l IH]; intro seen; cbn.
  - split; [constructor | intros z []].
  - destruct (Spec.base_term_type.mem_dec dec x seen) eqn:E.
    + exact (IH seen).
    + pose proof (cwf_w1_mem_false dec x seen E) as Hn.
      destruct (IH (x :: seen)) as [I1 I2].
      split.
      * cbn. constructor; [|exact I1].
        intro H. exact (I2 x H (or_introl eq_refl)).
      * intros z [<-|H]; [exact Hn|].
        intro Hz. apply (I2 z H). right. exact Hz.
Qed.

(* The renamed WHERE equations of the composite block come from the
   WHERE of a Q1 block of a FROM variable of b2. *)
Section CwfW1Mem.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable e : En3.
  Variable b2 : q_block V Ty En2 Sym Fk2 Att2 Obj.

  Lemma cwf_w1_mem iso w1 :
    Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      ent2_cmp V_eq_dec En2_eq_dec Q1 e iso b2 = inl w1 ->
    forall eq', In eq' w1 -> exists v e' b1 q0,
      In (v, inl e') (qb_from b2) /\ q_block_of En2_eq_dec Q1 e' = Some b1 /\
      In q0 (qb_where b1) /\
      Spec.eval_query_comp.qc_rename_eq V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
        (fun u => match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u with
                  | Some w => inl w
                  | None => inr (Spec.eval_query_comp.qc_no_iso e v u)
                  end) q0 = inl eq'.
  Proof.
    intro Hq1. unfold Spec.eval_query_comp.qc_q1_eqs in Hq1.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [gbs [Hg Hq1]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [ls [Hls Hq1]].
    cbv beta in Hq1. injection Hq1 as Hq1.
    intros eq' Hin. rewrite <- Hq1 in Hin.
    apply in_concat in Hin as [l0 [Hl0 Hin]].
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hls _ Hl0) as [[[v0 e0] b0] [Hpb Hf]].
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hf _ Hin) as [eq0 [Heq0 Hr]].
    exists v0, e0, b0, eq0.
    unfold Spec.eval_query_comp.qc_gen_blocks in Hg.
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hg _ Hpb) as [[v1 e1] [Hp Hf1]].
    cbv beta in Hf1. unfold Spec.eval_query_comp.qc_q1_block in Hf1. cbn [snd] in Hf1.
    destruct (q_block_of En2_eq_dec Q1 e1) as [b'|] eqn:Hq; [|discriminate].
    injection Hf1 as H1 H2 H3. subst.
    apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm V ent2_cmp _)) in Hp.
    refine (conj _ (conj Hq (conj Heq0 Hr))).
    exact (Proofs.eval_comp_law_s_w1.w1_dedup_sub _ V_eq_dec _ _ _ (Proofs.eval_comp_law_s_w1.w1_gens_in _ _ _ Hp)).
  Qed.
End CwfW1Mem.

Lemma cwf_iso_maps
    {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (Ty_eq_dec : forall x z : Ty, {x = z} + {x <> z})
    (En2_eq_dec : forall x z : En2, {x = z} + {x <> z})
    (En3_eq_dec : forall x z : En3, {x = z} + {x <> z})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
    (ps : list ((V * V) * (En1 + Ty)))
    (Hdi : cwf_dedup_in) (Hdn : cwf_dedup_nodup) (Hvp : cwf_q1_vars_perm)
    (Hstr : cwf_struct)
    (Hinj : forall i j, nm i = nm j -> i = j) :
  q_block_of En3_eq_dec Q2 e = Some b2 ->
  Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
    En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
  (forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b2) ->
     In (v, s') (qb_from b2) -> s = s') ->
  qb_sks_of (qb_from b2) = [] ->
  forall v e' b1 u en w,
  In (v, e') (qb_gens_of (qb_from b2)) ->
  q_block_of En2_eq_dec Q1 e' = Some b1 ->
  (forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b1) ->
     In (v, s') (qb_from b1) -> s = s') ->
  qb_sks_of (qb_from b1) = [] ->
  In (u, en) (qb_gens_of (qb_from b1)) ->
  Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
    (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u = Some w ->
  Spec.base_term_type.maps_to (qb_gens_of (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)) w en.
Proof.
  intros Hb2 Hps Hs2 Hsk2 v e' b1 u en w Hv Hb1 Hs1 Hsk1 Hu Hw.
  apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_iso_fwd_in in Hw.
  unfold Spec.eval_query_comp.qc_iso_of in Hw. apply in_rev in Hw.
  destruct (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_combine_swap ps _ _ _ ltac:(
              unfold Spec.eval_query_comp.qc_names;
              rewrite length_map, length_seq; reflexivity) Hw) as (s & Hs & Hws).
  assert (Hse : s = inl en).
  { destruct (Hstr Hdi Hdn V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
      ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 e b2 ps
      Hb2 Hps Hs2 Hsk2) as (gbs & Eps & _ & Hgb & _).
    rewrite Eps in Hs. unfold Proofs.eval_query_comp_decl.qcd_psA in Hs.
    apply in_concat in Hs as (L & HL & Hin).
    apply in_map_iff in HL as (pb & <- & Hpb).
    apply in_map_iff in Hin as (q & Eq & Hq). cbn in Eq.
    injection Eq as E1 E2 E3. subst v u s.
    destruct (Hgb pb Hpb) as (Hqb & Hfr).
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in Hv.
    pose proof (Hs2 _ _ _ Hfr Hv) as Ee. injection Ee as Ee.
    rewrite Ee in Hqb. rewrite Hb1 in Hqb. injection Hqb as Eb. subst b1.
    destruct q as [u0 s0]. cbn in Hq |- *.
    pose proof (Hvp V Ty En1 Sym Fk1 Att1 Obj ent1_cmp entT_cmp V_eq_dec (snd pb) Hsk1) as Hp.
    pose proof (Permutation_in _ Hp Hq) as Hq2.
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in Hu.
    pose proof (proj1 (Hdi V _ V_eq_dec (qb_from (snd pb)) [] u0 s0 Hs1) Hq2) as [Hq3 _].
    exact (Hs1 _ _ _ Hq3 Hu). }
  rewrite Hse in Hws.
  apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_nodup_maps.
  - apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_nodup_gens.
    unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
    rewrite Proofs.eval_comp_law_s_where_q_iso.ecl_s_where_q_map_fst_combine.
    + apply Proofs.eval_comp_law_s_where_q_iso.ecl_s_where_q_names_nodup. exact Hinj.
    + rewrite length_map, length_seq, length_map. reflexivity.
  - apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in. exact Hws.
Qed.

Theorem cwf_F_eqs_w1_proof : cwf_F_eqs_w1.
Proof.
  unfold cwf_F_eqs_w1.
  intros Hgu Hdi Hvp Hstr.
  pose proof cwf_w1_dedup_nodup as Hdn.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3 & Hsch
    & Hinst & Hsks & HdJ & Hsat & Hta & Hd2 & Hco2 & HPc & HP1 & Hskc & Hsk1).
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
  destruct SP2 as (SP2a & _ & _ & _ & _ & SP2g).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2
    En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 q2fuel
    fk_dv2 false Q2 (or_introl Hchk2)) as (Htot2 & Hsorted & _).
  pose proof (Hgu V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
    Obj_eq_dec (inst_sch IJ) JT JA Q2 _ HP2 Hn2) as Gu2.
  pose proof (Hgu V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    (Spec.eval_coeval_pres.ce_gen V En3) (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
    Obj_eq_dec (inst_sch (Spec.eval_coeval.cv_out_pres o2)) (Spec.eval_coeval.cv_out_tables o2)
    (Spec.eval_coeval.cv_out_talg o2) Q1 _ HP1 Hn1) as Gu1.
  assert (GS1 : forall x j t b en,
     In t (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2))) ->
     In j (sat_en En2_eq_dec (Spec.eval_coeval.cv_out_tables o2) t) ->
     q_block_of En2_eq_dec Q1 t = Some b ->
     In (x, en) (qb_gens_of (qb_from b)) ->
     Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec
       (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
       (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
          (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
          Att2_eq_dec)
       Obj_eq_dec En1_eq_dec P1 en
       (t_gen ((x, j, t) : Spec.eval_coeval_pres.ce_gen V En2))).
  { intros x j t b en Ht Hj Hb Hx.
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 x j t b en Ht Hj Hb Hx) as Hg.
    apply cv_kit_gen_sort; [intros e' H'; exact (Gu1 _ _ _ H' Hg) | exact Hg]. }
  intros e3 b2 ps w1 eq j3 Hb2 Hbp Hq1e Hin Hj3.
  (* The Q1 WHERE equation eq0 that eq renames. *)
  pose proof (cwf_w1_mem V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    V_eq_dec En2_eq_dec ent2_cmp Q1 e3 b2 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w1
    Hq1e) as Hw1.
  destruct (Hw1 eq Hin) as (v2 & e2p & b1 & eq0 & Hv2 & Hb1 & Heq0 & Hren).
  unfold Spec.eval_query_comp.qc_rename_eq in Hren.
  destruct (Spec.eval_query_comp.qc_rename _ _ _ _ _ _ _ _ _ _ _ _ _ true _ (ieq_lhs eq0))
    as [l0|er] eqn:Hl0; [|discriminate Hren].
  destruct (Spec.eval_query_comp.qc_rename _ _ _ _ _ _ _ _ _ _ _ _ _ true _ (ieq_rhs eq0))
    as [r0|er] eqn:Hr0; [|discriminate Hren].
  injection Hren as <-. cbn [ieq_lhs ieq_rhs].
  (* Both sides are entity terms of b1's frozen block. *)
  destruct (cv_kit_where_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 q1fuel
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
  { apply cv_kit_gen_sort; [intros e' H'; exact (Gu2 _ _ _ H' Hg2in) | exact Hg2in]. }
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
  destruct (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_assoc_ex En3_eq_dec _ _ He3Q) as [b Hb].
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
    pose proof (cwf_iso_maps nm y
      ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 e3 b2 ps
      Hdi Hdn Hvp Hstr Hnm Hb2 Hbp (Hn2 _ _ Hb2) (Hs2 _ _ Hb2) v2 e2p b1 u e_u w Hg2 Hb1
      (Hn1 _ _ Hb1) (Hs1 _ _ Hb1) Hu Hfw) as Hm.
    destruct Hm as (l1 & l2 & Em & _).
    assert (Hw : In (w, e_u) (qb_gens_of (qb_from b))).
    { rewrite Hfrom, Em. apply in_or_app. right. left. reflexivity. }
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc w j3 e3 b e_u He3 Hj3 Hb Hw) as Hwg.
    unfold FHT. apply cv_kit_tf_gen.
    unfold Spec.eval_coeval_chain.ccc_transform. cbn [Spec.base_transform.tf_gens].
    rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_assoc_map _ _ _ _ _ Hwg). f_equal.
    unfold ecl_cv_F. rewrite Hbp. cbv iota.
    rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_bwd nm V_eq_dec Hnm ps v2 u w Hfw). cbv iota.
    rewrite Hsg. cbv iota. rewrite Hkl. cbv iota. reflexivity. }
  exists (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2p (ieq_lhs eq0)),
         (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2p (ieq_rhs eq0)).
  split; [|split].
  - eapply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_ren; [exact Shl | exact Hl0 |].
    intros u w [e_u Hlk] Hf.
    cbv beta in Hf.
    destruct (Spec.eval_query_comp.qc_iso_fwd _ _ _ _ _) as [w'|] eqn:Hfw;
      [injection Hf as <- | discriminate Hf].
    exact (HG u w' e_u Hlk Hfw).
  - eapply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_ren; [exact Shr | exact Hr0 |].
    intros u w [e_u Hlk] Hf.
    cbv beta in Hf.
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
    apply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_prov with (en := en).
    + intros x Hx. apply Hes. apply in_or_app. left.
      unfold Spec.eval_coeval_pres.ce_where_eqs. apply in_flat_map.
      exists eq0. split; [exact Heq0 | exact Hx].
    + rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_copy_subst _ j2 e2p _ Shl).
      apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b1)) _ en).
      * rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1).
        exact Hfl.
      * intros x e' Hx.
        exact (GS1 x j2 e2p b1 e' He' Hj2 Hb1 (cv_kit_assoc_in _ _ _ _ Hx)).
    + rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_copy_subst _ j2 e2p _ Shr).
      apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b1)) _ en).
      * rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1).
        exact Hfr.
      * intros x e' Hx.
        exact (GS1 x j2 e2p b1 e' He' Hj2 Hb1 (cv_kit_assoc_in _ _ _ _ Hx)).
Qed.

Print Assumptions cwf_F_eqs_w1_proof.
