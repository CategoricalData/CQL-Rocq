(* dlt-h-ax-ent, proof file.

   dlt_h_AX_ent_all_proof is at the end of
   this file; helpers in dlt_h_ax_ent_core.v (symbol-table lookups) and
   dlt_h_ax_ent_walk.v (fk walk, eq_read). Method: sat_presents from
   repr_tables + dlt_dY_right at js=[]; walk the entity-sorted sides
   with sat_presents parts 2,4,5,6; pv_ax then pv_subst along the
   representative substitution.
   No unproved placeholder and no axiom is used. This file compiles
   against Spec.dlt_h_ax_ent. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free Spec.base_collage
  Spec.base_saturate Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_instance Spec.pi_inst Spec.pi_repr Spec.dlt_model
  Spec.dpf_l_transfer Spec.dlt_h_ax_ent.
From CqlCoq Require Import Proofs.dlt_h_ax_ent_core Proofs.dlt_h_ax_ent_walk
  Proofs.pi_repr Proofs.base_saturate_correct.
Set Warnings "-register-all".

Lemma pi_declare_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) : pi_declare Z [] = Z.
Proof. destruct Z as [a b c d e f eqs]; unfold pi_declare; cbn; rewrite app_nil_r; reflexivity. Qed.

Lemma repr_sat_presents {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  (forall Z q, d fuel Z = built_ok q ->
     answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory (pi_declare Z [])) q) ->
  repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec (repr_pres S g en) T.
Proof.
  intros Hd Hr.
  destruct (repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _ En_eq_dec Fk_eq_dec
    Gen_eq_dec d fuel S g en T Hr) as (_ & Hs).
  unfold saturate_inst, saturate in Hs.
  destruct (sat_en_collage (inst_sch (repr_pres S g en))
    (inst_collage (repr_pres S g en))) as [Z|w] eqn:HZ; [|discriminate Hs].
  destruct (d fuel Z) as [q|why] eqn:Hdq; [|discriminate Hs].
  pose proof (Hd Z q Hdq) as Hq. rewrite pi_declare_nil in Hq.
  eapply (saturate_correct_proof V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    d fuel (repr_pres S g en) Z q T HZ Hdq Hq).
  unfold saturate_inst, saturate. rewrite HZ, Hdq. exact Hs.
Qed.

Theorem dlt_h_AX_ent_all_proof : Spec.dlt_h_ax_ent.dlt_h_AX_ent_all.
Proof.
  unfold dlt_h_AX_ent_all, Spec.dlt_model.dlt_all, dlt_h_AX_ent.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s'
    Hrun e en Hin.
  destruct Hrun as (Hset & Hright & _).
  destruct Hset as (_ & _ & _ & _ & Hrt & _).
  unfold dlt_ax_ok. intros Hdecl Hl Hr E Hgood.
  set (I := @repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_mapping.map_dst M) tt t).
  assert (Hpres : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
    En2_eq_dec I YT).
  { eapply repr_sat_presents; [|exact Hrt].
    intros Z q Hq. exact (Hright fuel Z q [] Hq (fun p Hp => False_ind _ Hp)). }
  apply in_map_iff in Hin. destruct Hin as (se & Heq & Hse). subst e.
  assert (Hctx : @ceq_ctx V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (sch_eq_to_col se)
    = [(Spec.base_schema.sch_eq_var se, inr (Spec.base_schema.sch_eq_en se))])
    by reflexivity.
  rewrite Hctx in Hdecl, Hl, Hr, Hgood.
  set (v := Spec.base_schema.sch_eq_var se) in *.
  set (e0 := Spec.base_schema.sch_eq_en se) in *.
  assert (Hv : Spec.base_decide_cong.ctx_lookup V Ty En2 V_eq_dec v
                 [(v, inr e0)] = Some (inr e0)).
  { cbn. destruct (V_eq_dec v v); [reflexivity|contradiction]. }
  pose proof (Hgood v _ Hv) as Hval. cbn in Hval.
  destruct (E v) as [n|a] eqn:HEv; [|contradiction].
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in Hval.
  apply in_map_iff in Hval. destruct Hval as (row2 & Hn2 & Hrow2).
  apply in_map_iff in Hrow2. destruct Hrow2 as (row & Hrow1 & Hrow2).
  apply filter_In in Hrow2. destruct Hrow2 as (Hrow2 & Hrow3).
  destruct row as [n' [e' r0]]. cbn in Hrow1, Hrow3, Hn2.
  subst row2. cbn in Hn2. subst n'.
  destruct (En2_eq_dec e' e0) as [->|]; [|discriminate].
  assert (Hc : forall x s0, Spec.base_decide_cong.ctx_lookup V Ty En2 V_eq_dec x
      [(v, inr e0)] = Some s0 ->
      exists e1 n1, s0 = inr e1 /\ E x = inl n1 /\
        In (n1, (e1, (fun _ => r0) x)) (sat_rows YT)).
  { intros x s0 Hx. cbn in Hx. destruct (V_eq_dec x v) as [->|]; [|discriminate].
    injection Hx as <-. exists e0, n. split; [reflexivity|]. split; assumption. }
  assert (Hax : In (@ceq_ctx V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (sch_eq_to_col se), @ceq_lhs V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (sch_eq_to_col se),
                    @ceq_rhs V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (sch_eq_to_col se))
                  (kb_eqs (col_theory (inst_collage I)))).
  { unfold col_theory, col_to_kb. cbn.
    apply in_map_iff. exists (sch_eq_to_col se). split; [reflexivity|].
    cbn [inst_collage col_eqs]. apply in_or_app. left.
    cbn [sch_collage col_eqs inst_sch I repr_pres]. apply in_or_app. left.
    apply in_map. exact Hse. }
  rewrite Hctx in Hax.
  destruct (eq_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec I YT
    (dlt_js java_tys obj_test Ty_eq_dec M t g' s')
    (fun x : Empty_set => match x with end)
    (fun a x => t_sk (inr (x, a))) E [(v, inr e0)] (fun _ => r0) Hpres Hc
    _ _ en Hax Hdecl Hl Hr) as (y & H1 & H2).
  unfold dlt_relT, dm_relT. exists (inl y), (inl y).
  split; [exact H1|]. split; [exact H2|]. reflexivity.
Qed.

Print Assumptions dlt_h_AX_ent_all_proof.
