(* eval-id-law, step c4_hyps_eqs: every equation of the type algebra's
   theory (typeside equations, JA's equations, declared o = o) is
   provable in P's theory after eil_up. Either the two lifted sides are
   one term (pv_refl), or the lifted equation is an equation of P's
   collage (pv_ax). *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.base_typeside Spec.base_diverge_guard Spec.eval_id_law.
From CqlCoq Require Spec.base_decide_free Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_coeval_pres Spec.eval_coeval
  Spec.eval_coeval_check Spec.pi_inst Spec.pi_universal Spec.eval_query_id.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.eval_id_law_c4 Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval_id_presents_two.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* A finished co-eval run hands back the presentation coeval_pres made *)
(* (copy of cv_ok_pres of Proofs/eval_id_law.v, which cannot be        *)
(* imported).                                                          *)
(* ------------------------------------------------------------------ *)

Section CoevalPresCopy.

  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma c4he_cv_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.

End CoevalPresCopy.

Arguments c4he_cv_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

(* ------------------------------------------------------------------ *)
(* The generic part.                                                   *)
(* ------------------------------------------------------------------ *)

(* eil_up leaves a lifted typeside term alone. *)
Lemma c4he_up_ts_lift {V Ty Sym Fk Att En Sk Obj : Type}
    (l : Spec.base_typeside.ts_term V Ty Sym Obj) :
  @eil_up V Ty Sym Fk Att En Sk Obj
    (Spec.base_collage.col_ts_lift (Gen := Empty_set) (Sk := talg_gen Sk Att)
       (Fk := Empty_set) (Att := Empty_set) l)
  = Spec.base_collage.col_ts_lift l.
Proof.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun l => @eil_up V Ty Sym Fk Att En Sk Obj
       (Spec.base_collage.col_ts_lift (Gen := Empty_set) (Sk := talg_gen Sk Att)
          (Fk := Empty_set) (Att := Empty_set) l)
      = Spec.base_collage.col_ts_lift l) _ _ _ _ _ _ _ l).
  - intros x. reflexivity.
  - intros f args HF. cbn [Spec.base_collage.col_ts_lift]. unfold eil_up in *.
    cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
    induction HF as [|a l' Ha HF IH]; [reflexivity|].
    cbn [map]. f_equal; [exact Ha|exact IH].
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Lemma c4he_dec_cases {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (L : list (Obj * Ty))
    (ce : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
  In ce (col_eqs (Spec.pi_inst.pi_dec_collage X L)) ->
  In ce (col_eqs (inst_collage X)) \/
  exists q, In q L /\
    ce = Build_col_eq [] (t_obj (fst q) (snd q)) (t_obj (fst q) (snd q)).
Proof.
  intro H. destruct L as [|j L']; [left; exact H|].
  cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs] in H.
  apply in_app_iff in H as [H|H]; [left; exact H|right].
  apply in_map_iff in H as [q [<- Hq]]. exists q. split; [exact Hq|reflexivity].
Qed.

Lemma c4he_dec_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (L : list (Obj * Ty))
    (ce : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
  In ce (col_eqs (inst_collage X)) ->
  In ce (col_eqs (Spec.pi_inst.pi_dec_collage X L)).
Proof.
  intro H. destruct L; [exact H|].
  cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
  apply in_or_app. left. exact H.
Qed.

Lemma c4he_ctx_ts {V Ty En : Type} (c : ts_ctx V Ty) :
  Proofs.eval_id_law_c4.c4_ctx_up (En := En)
    (Spec.base_collage.ts_ctx_to_col (En := Empty_set) c)
  = Spec.base_collage.ts_ctx_to_col c.
Proof.
  unfold Proofs.eval_id_law_c4.c4_ctx_up, Spec.base_collage.ts_ctx_to_col.
  rewrite map_map. apply map_ext. intros [x ty]. reflexivity.
Qed.

Lemma c4he_generic {V Ty En Sym Fk Att Sk Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj) (JA : talg V Ty Sym Sk Att Obj)
    (P : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
           (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj)
    (HS : inst_sch P = S)
    (HE : forall u w, In (u, w) (talg_eqs JA) ->
       eil_up (Fk:=Fk) (En:=En) u = eil_up w \/
       In (Build_inst_eq (eil_up u) (eil_up w)) (inst_eqs P))
    (L1 L2 : list (Obj * Ty)) (c : dp_ctx V Ty Empty_set)
    (l r : talg_term V Ty Sym Sk Att Obj) :
  In (c, l, r) (Spec.base_decide_free.kb_eqs
    (Spec.base_saturate_correct.col_theory
       (Spec.pi_inst.pi_dec_collage (eil_talg_pres S JA) L1))) ->
  eil_up (Fk:=Fk) (En:=En) l = eil_up r \/
  In (Proofs.eval_id_law_c4.c4_ctx_up c, eil_up l, eil_up r)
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
        rewrite c4he_ctx_ts, !c4he_up_ts_lift. reflexivity.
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
      exists (inst_eq_to_col (Build_inst_eq (eil_up u) (eil_up w))). split.
      * reflexivity.
      * apply c4he_dec_in. unfold inst_collage. cbn [col_eqs].
        apply in_or_app. right. apply in_map. exact HI.
  - (* declared value: o = o *)
    cbn [ceq_ctx ceq_lhs ceq_rhs] in Hc, Hl, Hr. subst l r. left. reflexivity.
Qed.

Lemma c4_hyps_eqs_proof : Proofs.eval_id_law_c4.c4_hyps_eqs.
Proof.
  unfold Proofs.eval_id_law_c4.c4_hyps_eqs. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd ts HSort Hty c l r s Hin Hdecl HAl HAr.
  pose proof (c4he_cv_ok_pres o d fuel order reduction require fast XJ XQ _ _ _
    _ out Hcv) as HP.
  pose proof (Proofs.eval_coeval_id_presents_two.idp_sch _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ HP) as HS.
  assert (HE : forall u w, In (u, w) (talg_eqs JA) ->
      eil_up (Fk:=Fk) (En:=En) u = eil_up w \/
      In (Build_inst_eq (eil_up u) (eil_up w))
        (inst_eqs (Spec.eval_coeval.cv_out_pres out))).
  { intros u w Huw.
    assert (Hq : forall e, In e (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk Att
        En Att Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec
        Att_eq_dec Sk_eq_dec Obj_eq_dec (Spec.eval_coeval_pres.ce_up V Ty Sym Fk
        Att En Att Sk Obj u) (Spec.eval_coeval_pres.ce_up V Ty Sym Fk Att En Att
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
  destruct (c4he_generic (inst_sch IJ) JA (Spec.eval_coeval.cv_out_pres out) HS HE _
    (eil_shared_values java_tys obj_test Ty_eq_dec (inst_sch IJ) JA
       (Spec.eval_coeval.cv_out_pres out)
     ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (col_sig (inst_collage
             (Spec.eval_coeval.cv_out_pres out))))
          (map (fun u => eil_up (Fk:=Fk) (En:=En) u) ts))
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

Print Assumptions c4_hyps_eqs_proof.
