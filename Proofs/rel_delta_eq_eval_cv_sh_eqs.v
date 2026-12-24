(* rdec_sh_eqs (piece rel-delta-eq-eval): every axiom of the type
   algebra's theory lifts (rde_up) to a provable equation of P. Copy of
   Proofs/eval_id_law_c4_hyps_eqs.v, with S:= T over En2 and P over S
   (En1); the typeside equations agree because sch_ts S = sch_ts T. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.base_typeside Spec.base_diverge_guard Spec.eval_id_law.
From CqlCoq Require Spec.base_decide_free Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_coeval_pres Spec.eval_coeval
  Spec.eval_coeval_check Spec.pi_inst Spec.pi_universal Spec.eval_query_id
  Spec.base_mapping Spec.pi_coquery Spec.rel_delta_eq_eval.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.eval_id_law_c4 Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval_id_presents_two Proofs.eval_id_law_c4_hyps_eqs
  Proofs.eval_coeval Proofs.pi_coquery.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Import Proofs.eval_id_law_c4_hyps_eqs.
Import Spec.rel_delta_eq_eval.

Set Warnings "-register-all".


Lemma rdsq_up_ts_lift {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type}
    (l : Spec.base_typeside.ts_term V Ty Sym Obj) :
  @rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj
    (Spec.base_collage.col_ts_lift (Gen := Empty_set) (Sk := talg_gen Sk Att2)
       (Fk := Empty_set) (Att := Empty_set) l)
  = Spec.base_collage.col_ts_lift l.
Proof.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun l => @rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj
       (Spec.base_collage.col_ts_lift (Gen := Empty_set) (Sk := talg_gen Sk Att2)
          (Fk := Empty_set) (Att := Empty_set) l)
      = Spec.base_collage.col_ts_lift l) _ _ _ _ _ _ _ l).
  - intros x. reflexivity.
  - intros f args HF. cbn [Spec.base_collage.col_ts_lift]. unfold rde_up in *.
    cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
    induction HF as [|a l' Ha HF IH]; [reflexivity|].
    cbn [map]. f_equal; [exact Ha|exact IH].
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Lemma rdsq_generic {V Ty En1 Fk1 Att1 En2 Fk2 Att2 Sym Sk Obj : Type}
    (S : schema V Ty En2 Sym Fk2 Att2 Obj) (JA : talg V Ty Sym Sk Att2 Obj)
    (P : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    (HS : sch_ts (inst_sch P) = sch_ts S)
    (HE : forall u w, In (u, w) (talg_eqs JA) ->
       Spec.rel_delta_eq_eval.rde_up (Fk1:=Fk1) (Att1:=Att1) (En2:=En2) u = rde_up w \/
       In (Build_inst_eq (rde_up u) (rde_up w)) (inst_eqs P))
    (L1 L2 : list (Obj * Ty)) (c : dp_ctx V Ty Empty_set)
    (l r : talg_term V Ty Sym Sk Att2 Obj) :
  In (c, l, r) (Spec.base_decide_free.kb_eqs
    (Spec.base_saturate_correct.col_theory
       (Spec.pi_inst.pi_dec_collage (eil_talg_pres S JA) L1))) ->
  Spec.rel_delta_eq_eval.rde_up (Fk1:=Fk1) (Att1:=Att1) (En2:=En2) l = rde_up r \/
  In (Proofs.eval_id_law_c4.c4_ctx_up c, rde_up l, rde_up r)
    (Spec.base_decide_free.kb_eqs
       (Spec.base_saturate_correct.col_theory
          (Spec.pi_inst.pi_dec_collage P L2))).
Proof.
  intro H.
  cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
    col_to_kb] in H.
  apply in_map_iff in H as [ce [Hce Hin]].
  unfold col_eq_to_kb in Hce. injection Hce as Hc Hl Hr.
  apply c4he_dec_cases in Hin as [Hin|[q [Hq ->]]].
  - unfold inst_collage, sch_collage in Hin. cbn [col_eqs eil_talg_pres
      inst_sch sch_eqs sch_ts inst_eqs map app] in Hin.
    apply in_app_iff in Hin as [Hin|Hin].
    + (* typeside equation *)
      apply in_map_iff in Hin as [e [<- He]].
      cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Hc, Hl, Hr.
      subst c l r. right.
      cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb]. apply in_map_iff.
      exists (ts_eq_to_col e). split.
      * unfold col_eq_to_kb. cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs].
        rewrite c4he_ctx_ts, !rdsq_up_ts_lift. reflexivity.
      * apply c4he_dec_in. unfold inst_collage, sch_collage.
        cbn [col_eqs]. rewrite HS. apply in_or_app. left.
        apply in_or_app. right. apply in_map. exact He.
    + (* an equation of JA *)
      rewrite map_map in Hin. apply in_map_iff in Hin as [[u w] [<- Huw]].
      cbn [inst_eq_to_col ceq_ctx ceq_lhs ceq_rhs ieq_lhs ieq_rhs fst snd] in Hc, Hl, Hr.
      subst c l r.
      destruct (HE u w Huw) as [E|HI]; [left; exact E|right].
      cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb]. apply in_map_iff.
      exists (inst_eq_to_col (Build_inst_eq (rde_up u) (rde_up w))). split.
      * reflexivity.
      * apply c4he_dec_in. unfold inst_collage. cbn [col_eqs].
        apply in_or_app. right. apply in_map. exact HI.
  - (* declared value: o = o *)
    cbn [ceq_ctx ceq_lhs ceq_rhs] in Hc, Hl, Hr. subst l r. left. reflexivity.
Qed.


Theorem rdec_sh_eqs_proof : rdec_sh_eqs.
Proof.
  unfold rdec_sh_eqs. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    ts HSort Hty c l r s Hin Hdecl HAl HAr.
  pose proof (c4he_cv_ok_pres o d fuel order reduction require fast XJ XQ _ _ _
    _ out Hcoe) as HP.
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hsc.
  cbv zeta in Hsc. specialize (Hsc Hcoe).
  assert (HS : sch_ts (inst_sch (Spec.eval_coeval.cv_out_pres out))
               = sch_ts (Spec.base_mapping.map_dst F)).
  { rewrite Hsc, Hqs. exact HTS. }
  assert (HE : forall u w, In (u, w) (talg_eqs JA) ->
      Spec.rel_delta_eq_eval.rde_up (Fk1:=Fk1) (Att1:=Att1) (En2:=En2) u = rde_up w \/
      In (Build_inst_eq (rde_up u) (rde_up w))
        (inst_eqs (Spec.eval_coeval.cv_out_pres out))).
  { intros u w Huw.
    assert (Hq : forall e, In e (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1
        En2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1
        Att1 En2 Att2 Sk Obj u) (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2
        Sk Obj w)) -> In e (inst_eqs (Spec.eval_coeval.cv_out_pres out))).
    { intros e He.
      refine (Proofs.eval_coeval_chain_pres.cep_eqs_talg _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP e _).
      unfold Spec.eval_coeval_pres.ce_talg_eqs. apply in_flat_map.
      exists (u, w). split; [exact Huw|exact He]. }
    unfold Spec.eval_coeval_pres.ce_eq_if in Hq.
    match type of Hq with context [if ?b then _ else _] =>
      destruct b eqn:Eb end.
    - left. apply (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) in Eb.
      exact Eb.
    - right. apply Hq. left. reflexivity. }
  destruct (rdsq_generic (Spec.base_mapping.map_dst F) JA
    (Spec.eval_coeval.cv_out_pres out) HS HE _
    (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
       (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out)
     ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (col_sig (inst_collage
             (Spec.eval_coeval.cv_out_pres out))))
          (map (fun u => Spec.rel_delta_eq_eval.rde_up (Fk1:=Fk1) (Att1:=Att1) (En2:=En2) u) ts))
    c l r Hin) as [E|Hp].
  - rewrite <- E.
    eapply Spec.base_decide_sound.pv_refl.
    + intros x s' Hx. unfold Proofs.eval_id_law_c4.c4_ctx_up in Hx.
      apply in_map_iff in Hx as [[x' s''] [Hx1 Hx2]]. cbn in Hx1.
      injection Hx1 as <- <-. apply Hty. apply Hdecl with (x := x'). exact Hx2.
    + exact (HSort c l s HAl).
  - eapply Spec.base_decide_sound.pv_ax.
    + exact Hp.
    + intros x s' Hx. unfold Proofs.eval_id_law_c4.c4_ctx_up in Hx.
      apply in_map_iff in Hx as [[x' s''] [Hx1 Hx2]]. cbn in Hx1.
      injection Hx1 as <- <-. apply Hty. apply Hdecl with (x := x'). exact Hx2.
    + exact (HSort c l s HAl).
    + exact (HSort c r s HAr).
Qed.

Print Assumptions rdec_sh_eqs_proof.
