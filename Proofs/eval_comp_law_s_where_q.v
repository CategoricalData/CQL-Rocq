(* Step ecl_s_where_q of eval_comp_law (see Proofs/eval_comp_law_iface.v).
   Plan. The composite block of e is qc_block_decl Q1 Q2 e
   (query_comp_blocks): FROM qc_from_of ps, WHERE w1 ++ w1 ++ w2. Over
   its frozen declarations Dc on q_src Q1 every WHERE equation is well
   sorted: w1 by renaming Q1's well-sorted WHERE equations with the
   fresh names (part w2, lemma ecl_s_where_q_w1), w2 by carrying Q2's
   well-sorted WHERE equations through Q1's foreign-key transforms
   (ecl_s_where_q_w2). The fresh names keep entities (part iso). A
   well-sorted equation of a block on a full tuple holds in I's theory
   in the sense of question_ok (part gen, ecl_s_where_q_gen_eqs), with
   sat_presents from eval_comp_law_s_where_q_sat. Nothing is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.rel_query Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.eval_query_comp Spec.base_transform
  Spec.base_transform_check Spec.base_transform_shape Spec.base_sig Spec.base_typeside.
From CqlCoq Require Proofs.base_term_type Proofs.eval_query_check
  Proofs.eval_query_comp_core Proofs.eval_query_comp_decl.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_s_where_q_sat Proofs.eval_comp_law_s_where_q_terms
  Proofs.eval_comp_law_s_where_q_iso Proofs.eval_comp_law_s_where_q_w2.
From CqlCoq Require Proofs.eval_comp_law_s_where_q_gen.
Set Warnings "-register-all".

Theorem ecl_s_where_q_proof : ecl_s_where_q.
Proof.
  unfold ecl_s_where_q.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12.
  intros e b Hb Hne r Hfit.
  unfold ecl_query_ok in Hqok1, Hqok2.
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hsks1 & Hnd1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  pose proof (ecl_where_q_sat_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                d fuel I T A Hinst) as Hsat.
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk1))
    as (Htot1 & Hsorted1 & Hfkv1).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2))
    as (_ & Hsorted2 & _).
  (* The composite block. *)
  pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q e b Hqc Hb) as Hd.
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
  (* Facts for the parts. *)
  assert (Hns1 : forall ty, ~ In ty (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (sch_ts (q_src Q1))))).
  { intros ty Hty. destruct Hts1 as [E _]. rewrite E in Hty. exact Hty. }
  assert (Hns2 : forall ty, ~ In ty (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (sch_ts (q_dst Q1))))).
  { intros ty Hty. destruct Hts2 as [E _]. rewrite E in Hty. exact Hty. }
  assert (Hgen1 : forall e' b0, q_block_of En2_eq_dec Q1 e' = Some b0 ->
    forall x en, In (x, en) (qb_gens_of (qb_from b0)) -> In en (sch_ens (q_src Q1))).
  { intros e' b0 Hb0 x en Hin. exact (proj1 (Hsorted1 e' b0 Hb0) x en Hin). }
  assert (Hsort1 : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
    forall w, In w (qb_where b1) -> exists s,
      has_sort obj_test (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                           java_tys (q_src Q1) b1) [] [] (ieq_lhs w) s
      /\ has_sort obj_test (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                              java_tys (q_src Q1) b1) [] [] (ieq_rhs w) s).
  { intros e' b1 Hb1 w Hw.
    destruct (proj2 (proj2 (Hsorted1 e' b1 Hb1)) w Hw) as (s & Hl & Hr).
    unfold Spec.eval_query_check.q_frozen_type in Hl, Hr.
    exists s. split.
    - exact (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                      obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec _ s) Hl).
    - exact (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                      obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec _ s) Hr). }
  pose proof (Hnd2 e c Gq2) as Hnd2c.
  pose proof (Hsks2 e c Gq2) as Hsk2c.
  assert (Hsort2 : forall w, In w (qb_where c) -> exists s,
    Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 c
      (ieq_lhs w) = type_ok s
    /\ Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 c
      (ieq_rhs w) = type_ok s).
  { intros w Hw.
    destruct (proj2 (proj2 (Hsorted2 e c Gq2)) w Hw) as (s & Hl & Hr).
    assert (Eq : forall t,
      Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
        obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 c t
      = Spec.eval_query_check.q_frozen_type V Ty En2 Sym Fk2 Att2 Obj Cls java_tys
          obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
          (q_src Q2) c t).
    { intro t. unfold Spec.eval_query_comp.qc_q2_type,
        Spec.eval_query_check.q_frozen_type, Spec.eval_query_check.q_frozen_decls.
      rewrite (ecl_s_where_q_dedup_id V_eq_dec (qb_from c) [] Hnd2c
                 (fun _ _ H => H)).
      reflexivity. }
    exists s. rewrite !Eq. split; assumption. }
  assert (HfkT : forall k e1 e2 Tk,
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl Tk ->
    exists b_e1 b_e2,
      q_block_of En2_eq_dec Q1 e1 = Some b_e1
      /\ q_block_of En2_eq_dec Q1 e2 = Some b_e2
      /\ (forall w s, has_sort obj_test
              (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                 java_tys (q_src Q1) b_e2) [] [] w s -> forall w',
            Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w = inl w' ->
            has_sort obj_test
              (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                 java_tys (q_src Q1) b_e1) [] [] w' s)).
  { intros k e1 e2 Tk Hlk HT.
    assert (Hhk : has_key (q_fks Q1) k).
    { apply (proj1 (proj2 (proj2 (proj2 (proj2 Htot1))))).
      exists (e1, e2). exact (Proofs.eval_query_comp_core.qc_assoc_lookup_in _ _ _ _ Hlk). }
    destruct (Hfkv1 k Hhk e1 e2 Hlk) as (T' & HT' & Hgens & _).
    rewrite HT in HT'. injection HT' as <-.
    pose proof HT as HT2. unfold q_fk_transform in HT2. rewrite Hlk in HT2.
    destruct (q_block_of En2_eq_dec Q1 e2) as [b_e2|] eqn:E2; [|discriminate HT2].
    destruct (q_block_of En2_eq_dec Q1 e1) as [b_e1|] eqn:E1; [|discriminate HT2].
    destruct (q_fk_of Fk2_eq_dec Q1 k) as [c'|] eqn:Ec; [|discriminate HT2].
    injection HT2 as HTk. subst Tk.
    exists b_e1, b_e2. split; [reflexivity|]. split; [reflexivity|].
    apply ecl_s_where_q_tfap.
    - exact Hns1.
    - reflexivity.
    - reflexivity.
    - intros g en u Hm Hu.
      destruct (Hgens g en (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as (u' & Hu' & Hty).
      rewrite Hu in Hu'. injection Hu' as <-.
      unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
        Spec.base_transform_shape.tsh_type in Hty.
      exact (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                      obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec u (s_en en)) Hty). }
  set (Dc := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls java_tys
               (q_src Q1) (Build_q_block (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)
                             (w1 ++ w1 ++ w2))).
  assert (HDg : forall w en,
    maps_to (qb_gens_of (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)) w en ->
    maps_to (td_gens Dc) w en) by (intros w en H; exact H).
  assert (HDf : td_fks Dc = sch_fks (q_src Q1)) by reflexivity.
  assert (HDe : td_ens Dc = sch_ens (q_src Q1)) by reflexivity.
  (* The equations. *)
  assert (W1 : forall q0, In q0 w1 -> exists s,
      has_sort obj_test Dc [] [] (ieq_lhs q0) s /\ has_sort obj_test Dc [] [] (ieq_rhs q0) s).
  { intros q0 Hq0. eapply ecl_s_where_q_w1; [eassumption ..|exact G4|exact Hq0]. }
  assert (W2 : forall q0, In q0 w2 -> exists s,
      has_sort obj_test Dc [] [] (ieq_lhs q0) s /\ has_sort obj_test Dc [] [] (ieq_rhs q0) s).
  { intros q0 Hq0. eapply ecl_s_where_q_w2; [eassumption ..|exact G5|exact Hq0]. }
  cbn [qb_from qb_where].
  apply Proofs.eval_comp_law_s_where_q_gen.ecl_s_where_q_gen_eqs with (D := Dc) (obj_test := obj_test) (e := e) (java_tys := java_tys).
  - exact Hsat.
  - eapply ecl_s_where_q_from_nodup. exact Hnm.
  - exact Hfit.
  - exact Hns1.
  - rewrite Hsch. reflexivity.
  - intros g en Hm. apply ecl_s_where_q_gens_in.
    exact (Proofs.base_term_type.maps_to_in _ _ _ Hm).
  - intros q0 Hq0. apply in_app_or in Hq0 as [Hq0|Hq0]; [exact (W1 q0 Hq0)|].
    apply in_app_or in Hq0 as [Hq0|Hq0]; [exact (W1 q0 Hq0)|exact (W2 q0 Hq0)].
Qed.

Print Assumptions ecl_s_where_q_proof.
