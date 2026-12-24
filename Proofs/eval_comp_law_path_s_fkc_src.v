(* Step ecl_fkc_src (see Proofs/eval_comp_law_path_iface.v).
   Plan. A row r of o at e sits on the composite block b of Q at e
   (ecl_l_rows_o gives it, ecl_s_decl gives the same block with b2, ps,
   w1, w2). ecl_s_split gives that each FROM variable v:e' of b2 has a
   Q1 block whose sub-row of r fits it. For that sub-row, ecl_l_rows_o1
   says it is a row of o1 once its FROM fits and its WHERE holds: the
   WHERE is the w1 part of b's WHERE, which ecl_s_w1 gives from r's
   WHERE when b has a FROM. When b has an empty FROM, ps = [] and every
   Q1 block of a Q2 FROM entity has an empty FROM (the argument of
   ecl_maps_gap in Proofs/eval_comp_law_s_maps.v), so no WHERE is needed.
   Helpers: ecl_maps_* (Proofs/eval_comp_law_s_maps.v), maps_gap_*
   (Proofs/eval_comp_law_s_maps_gap.v). Nothing is assumed. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_path_iface Proofs.eval_comp_law_iface
  Proofs.eval_query_check Proofs.base_term_type Proofs.eval_query_comp_core
  Proofs.eval_comp_law_s_maps_gap Proofs.eval_comp_law_s_maps.
Import CqlCoq.Proofs.eval_comp_law_path_iface.
Import CqlCoq.Proofs.eval_comp_law_iface.
Import CqlCoq.Proofs.eval_comp_law_s_maps_gap.
Import CqlCoq.Proofs.eval_comp_law_s_maps.
Set Warnings "-register-all".

Theorem ecl_fkc_src_proof : ecl_fkc_src.
Proof.
  unfold ecl_fkc_src.
  intros Lo Lo1 Sread Sdecl Ssplit Sw1.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HC e r He Hr.
  unfold ecl_pth_ctx in HC.
  destruct HC as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  pose proof (Lo V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho.
  pose proof (Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho1.
  destruct (Ho e He) as (b0 & Hb0 & Hiff).
  destruct (proj1 (Hiff r) Hr) as (Hfit & Hq).
  destruct (Sdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e He) as (b & b2 & ps & w1 & w2 & Hb & Hb2 & Hps & Hw1 & Hw2 & Hfrom & Hwhere).
  rewrite Hb in Hb0. injection Hb0 as <-.
  destruct (Ssplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps Hb Hb2 Hps Hfrom) as (Sp1 & _ & _).
  pose proof (Sw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps w1 w2 Hb Hb2 Hps Hw1 Hw2 Hfrom Hwhere r Hfit) as Hw1iff.
  (* the Q2 FROM entities are entities of Q1's target *)
  pose proof H4 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
  assert (Hens : forall v e', In (v, inl e') (qb_from b2) -> In e' (sch_ens (q_dst Q1))).
  { intros v e' Hin.
    destruct (Hsorted e b2 Hb2) as (Hg & _ & _).
    rewrite <- H1. exact (Hg v e' (ecl_maps_gens_in _ v e' Hin)). }
  destruct (ecl_maps_nil_dec (qb_from b)) as [Hfb|Hne].
  - (* empty FROM of b: ps = [], and every Q2 FROM entity has an empty Q1 block FROM *)
    assert (Hps0 : ps = []).
    { rewrite Hfrom in Hfb. exact (maps_gap_from_of_nil nm ps Hfb). }
    assert (HEgen : forall g en, In (g, en) (qb_gens_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2))) ->
        exists b1, q_block_of En2_eq_dec Q1 en = Some b1 /\ qb_from b1 = []).
    { intros g en Hin.
      unfold Spec.eval_query_comp.qc_block_pairs, Spec.eval_query_comp.qc_q2_block in Hps.
      rewrite Hb2 in Hps.
      destruct (Spec.eval_query_comp.qc_gen_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [gbs|] eqn:Hgb; [|discriminate Hps].
      destruct (Spec.eval_query_comp.qc_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [_|]; [|discriminate Hps].
      injection Hps as Hps. rewrite Hps0 in Hps.
      apply app_eq_nil in Hps. destruct Hps as [Hc _].
      unfold Spec.eval_query_comp.qc_gen_blocks in Hgb.
      apply Proofs.eval_query_comp_core.qc_map_forall2 in Hgb.
      destruct (maps_gap_f2_left _ _ _ (g, en) Hgb (maps_gap_sort_in _ _ _ Hin)) as (pb & Hpb & Hf).
      cbn beta in Hf. unfold Spec.eval_query_comp.qc_q1_block in Hf.
      destruct (q_block_of En2_eq_dec Q1 (snd (g, en))) as [b1|] eqn:Hb1; [|discriminate Hf].
      injection Hf as <-.
      exists b1. split; [exact Hb1|].
      pose proof (maps_gap_concat_nil _ Hc _ (in_map _ _ _ Hpb)) as Hn.
      apply map_eq_nil in Hn. cbn in Hn.
      exact (maps_gap_q1_vars_nil _ _ _ _ Hn). }
    assert (HEb2 : forall v e', In (v, inl e') (qb_from b2) ->
        exists b1, q_block_of En2_eq_dec Q1 e' = Some b1 /\ qb_from b1 = []).
    { intros v e' Hin. apply (HEgen v e').
      rewrite (maps_gap_dedup_id V_eq_dec _ [] (Hnd2 e b2 Hb2) (fun _ _ H => H)).
      exact (ecl_maps_gens_in _ v e' Hin). }
    assert (Hsub : forall v e', In (v, inl e') (qb_from b2) ->
      In (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r)
         (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')).
    { intros v e' Hin.
      destruct (Sp1 r Hfit v e' Hin) as (b1 & Hb1 & Hfit1).
      destruct (Ho1 e' (Hens v e' Hin)) as (b1' & Hb1' & Hiff1).
      rewrite Hb1 in Hb1'. injection Hb1' as <-.
      apply (proj2 (Hiff1 _)). split; [exact Hfit1|left].
      destruct (HEb2 v e' Hin) as (b1'' & Hb1'' & Hf1).
      rewrite Hb1 in Hb1''. injection Hb1'' as <-. exact Hf1. }
    exists b, b2, ps.
    unfold ecl_pth_blk.
    exact (conj Hb (conj Hb2 (conj Hps (conj Hfrom (conj Hfit Hsub))))).
  - (* non-empty FROM of b: the WHERE of r's composite gives the w1 part *)
    destruct Hq as [Hq|Hq]; [exfalso; exact (Hne Hq)|].
    rewrite Hwhere in Hq.
    pose proof (proj1 Hw1iff (fun eq Hin => Hq eq (ltac:(apply in_or_app; left; exact Hin)))) as Hw1r.
    assert (Hsub : forall v e', In (v, inl e') (qb_from b2) ->
      In (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r)
         (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')).
    { intros v e' Hin.
      destruct (Sp1 r Hfit v e' Hin) as (b1 & Hb1 & Hfit1).
      destruct (Ho1 e' (Hens v e' Hin)) as (b1' & Hb1' & Hiff1).
      rewrite Hb1 in Hb1'. injection Hb1' as <-.
      apply (proj2 (Hiff1 _)). split; [exact Hfit1|].
      destruct (ecl_maps_nil_dec (qb_from b1)) as [H|H]; [left; exact H|right].
      exact (Hw1r v e' b1 Hin Hb1). }
    exists b, b2, ps.
    unfold ecl_pth_blk.
    exact (conj Hb (conj Hb2 (conj Hps (conj Hfrom (conj Hfit Hsub))))).
Qed.

Print Assumptions ecl_fkc_src_proof.
