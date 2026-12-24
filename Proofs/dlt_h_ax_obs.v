(* dlt-h-ax-obs, proof file.

   Theorem dlt_h_AX_obs_all_proof proves Spec.dlt_h_ax_obs.dlt_h_AX_obs_all.
   Proof idea: at an equation e of T and a good environment E, E v = inl n for
   the equation's variable v and a row n of the entity. The representative r of
   row n (sat_repr, talg_nf r = n) is given to Spec.delta_pres_obs_eqs, which
   yields terms l, l' of the type algebra (trans_x of each side with v:= r)
   whose embeddings a, b are provably equal in D (pu_eq_with). The bridge
   (Proofs/dlt_h_ax_obs_bridge.v) shows that dm_interp reads each side, under
   E, as exactly the embedding a (resp. b). pu_eq_with lifts to dlt_eqD by
   declare-monotone: the objects of a, b are objects of the sides, which are
   among dpf_y_values (D and y(t) have one set of types).
   No axioms. *)

From Stdlib Require Import List Bool PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_decide
  Spec.base_decide_cong Spec.base_decide_free Spec.base_collage Spec.base_mapping Spec.base_instance Spec.base_typeside Spec.base_sig
  Spec.base_saturate Spec.base_talg Spec.delta_inst Spec.pi_inst Spec.pi_repr
  Spec.base_decide_sound Spec.dpf_l_transfer Spec.dlt_model Spec.dlt_h_ax_obs
  Spec.delta_pres_obs_eqs Spec.declare_monotone Spec.pi_universal.
From CqlCoq Require Import Proofs.dlt_h_ax_obs_bridge Proofs.delta_pres_obs_eqs
  Proofs.declare_monotone Proofs.pi_repr Proofs.base_saturate_roundtrip
  Proofs.dlt_h_ax_ent_core Proofs.map_trans_respects_tables.
Set Warnings "-register-all".

(* A variable context of one entry: lookup gives that entry. *)
Lemma dhx_lookup1 {V Ty En : Type} (Vd : forall x y : V, {x = y} + {x <> y})
    (x y : V) (s0 s : Ty + En) :
  ctx_lookup V Ty En Vd x [(y, s0)] = Some s ->
  x = y /\ s = s0.
Proof.
  cbn [ctx_lookup].
  destruct (Vd x y); [intro H; injection H as <-; auto | discriminate].
Qed.

(* A side of an equation whose sort is a type is not a variable or a foreign key. *)
Lemma dhx_not_entity {V Ty Sym Fk Att Obj En : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (syms : list (head Ty Sym Fk Att unit Empty_set Obj *
                  (list (Ty + En) * (Ty + En))))
    (v : V) (en : En) (ty : Ty)
    (Hfk : forall k s0 r, In (@h_fk Ty Sym Fk Att unit Empty_set Obj k, ([s0], r)) syms ->
       exists e1 e2, s0 = inr e1 /\ r = inr e2)
    (u : sch_term V Ty Sym Fk Att Obj) :
  kb_sort Vd Tyd Symd Fkd Attd pi_unit_eq_dec
    empty_set_eq_dec Objd End syms [(v, inr en)]
    (col_sch_lift u) = Some (inl ty) ->
  sch_side_is_entity u = false.
Proof.
  intro H. destruct u as [y|f args|a arg|k arg|g|s|o ty0]; try reflexivity.
  - cbn [col_sch_lift kb_sort] in H.
    apply dhx_lookup1 in H. destruct H as [_ H]. discriminate H.
  - cbn [col_sch_lift] in H.
    apply ksort_fk_inv in H.
    destruct H as [s0 [H1 _]].
    pose proof (look_in Tyd Symd Fkd Attd pi_unit_eq_dec
      empty_set_eq_dec Objd _ _ _ H1) as H1'. clear H1.
    destruct (Hfk _ _ _ H1') as (e1 & e2 & _ & H2). discriminate H2.
Qed.

Theorem dlt_h_AX_obs_all_proof : Spec.dlt_h_ax_obs.dlt_h_AX_obs_all.
Proof.
  unfold Spec.dlt_h_ax_obs.dlt_h_AX_obs_all, dlt_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  unfold Spec.dlt_h_ax_obs.dlt_h_AX_obs.
  intros g s g' s' Hrun e ty Hin.
  destruct Hrun as (Hset & Hright & Hqok & Htr1 & Htr2).
  destruct Hset as (Hsrc & Hdst & Hts & Hmw & Hrt & Hta & Hdelta).
  unfold dlt_ax_ok. intros Hdecl Hl Hr E Hgood.
  apply in_map_iff in Hin. destruct Hin as (se & Heq & Hse). subst e.
  assert (Hctx : @ceq_ctx V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                   (sch_eq_to_col se)
    = [(sch_eq_var se, inr (sch_eq_en se))])
    by reflexivity.
  rewrite Hctx in Hdecl, Hl, Hr, Hgood.
  set (v := sch_eq_var se) in *.
  set (en := sch_eq_en se) in *.
  (* The row of the variable. *)
  assert (Hv : ctx_lookup V Ty En2 V_eq_dec v
                 [(v, inr en)] = Some (inr en)).
  { cbn. destruct (V_eq_dec v v); [reflexivity|contradiction]. }
  pose proof (Hgood v _ Hv) as Hval. cbn in Hval.
  destruct (E v) as [n|a] eqn:HEv; [|contradiction].
  (* its representative *)
  destruct (repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
    En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel
    (map_dst M) tt t YT Hrt) as [_ HS].
  unfold saturate_inst in HS.
  destruct (@sat_en_repr _ _ _ _ _ _ _ _ _
    En2_eq_dec Fk2_eq_dec pi_unit_eq_dec _ _ _ _ _ HS n en Hval)
    as (r & _ & Hnf).
  (* the sort facts *)
  assert (Hent : sch_side_is_entity (sch_eq_lhs se) = false).
  { refine (dhx_not_entity V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec En2_eq_dec _ v en ty _ _ Hl).
    intros k s0 r0 Hk.
    exact (syms_fk _ _ _ _ Hk). }
  (* delta_pres_obs_eqs *)
  destruct (delta_pres_obs_eqs_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO
    Hdst Hts Hrt Hta Hdelta se r n Hse Hent Hnf Hval)
    as (l & rr & Htl & Htr' & a & b & Hal & Hbr & Hpu).
  assert (Hc : forall x s0, ctx_lookup V Ty En2 V_eq_dec x [(v, inr en)] = Some s0
                            -> x = v).
  { intros x s0 H. exact (proj1 (dhx_lookup1 V_eq_dec x v _ _ H)). }
  epose proof (bridge V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec En2_eq_dec YT v E n r HEv Hnf _ _ Hc) as HB.
  pose proof (proj2 (HB _ _ Hl) _ _ Htl Hal) as HIa.
  pose proof (proj2 (HB _ _ Hr) _ _ Htr' Hbr) as HIb.
  unfold dlt_relT, dm_relT.
  exists (inr a), (inr b). split; [exact HIa|]. split; [exact HIb|].
  (* objects of the two sides *)
  epose proof (objs_bridge V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec En2_eq_dec YT v E n HEv _ _ Hc) as HO.
  pose proof (HO _ _ Hl _ HIa) as HOa.
  pose proof (HO _ _ Hr _ HIb) as HOb.
  (* D has y(t)'s sorts *)
  assert (Hinst : inst_sch (dlo_pres DO) = map_src M).
  { pose proof Hdelta as H. unfold delta_inst, dl_bind in H.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection H as H. rewrite <- H. cbn [dlo_pres inst_sch]. reflexivity. }
  assert (Hsorts : sig_sorts (@col_sig V Ty En1 Sym Fk1 Att1 (delta_row En1)
                     (talg_gen Empty_set Att2) Obj (inst_collage (dlo_pres DO)))
                 = sig_sorts (@col_sig V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                     (inst_collage (repr_pres (map_dst M) tt t)))).
  { cbn [inst_collage sch_collage col_sig]. rewrite Hinst. cbn [repr_pres inst_sch].
    rewrite Hts. reflexivity. }
  assert (Hcol : In (@sch_eq_to_col V Ty En2 Sym Fk2 Att2 unit Empty_set Obj se)
      (col_eqs (inst_collage (repr_pres (map_dst M) tt t)))).
  { cbn [inst_collage col_eqs]. apply in_or_app. left.
    cbn [sch_collage col_eqs inst_sch repr_pres]. apply in_or_app. left.
    apply in_map. exact Hse. }
  cbn [dm_rel]. unfold dlt_eqD, dlt_DT, dlt_D.
  refine (declare_monotone_th_with_provable_proof _ _ _ _ _ _ _ _ _ _
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
    (dlo_pres DO) [] _ [a; b] [g; s] [] a b _ Hpu).
  intros p Hp. unfold dm_declared, pu_term_values in *.
  apply in_or_app. left. cbn [app] in Hp.
  apply filter_In in Hp. destruct Hp as [Hp Hacc].
  unfold Spec.delta_pres_decider_faithful.dpf_y_values, pu_term_values. apply filter_In. split.
  - rewrite in_flat_map in Hp |- *. destruct Hp as (x & Hx & Hpx).
    cbn [In] in Hx. 
    destruct Hx as [<-|[<-|[]]].
    + exists (ceq_lhs (sch_eq_to_col se)). split; [|exact (HOa _ Hpx)].
      apply in_flat_map. exists (sch_eq_to_col se). split; [exact Hcol|].
      cbn; auto.
    + exists (ceq_rhs (sch_eq_to_col se)). split; [|exact (HOb _ Hpx)].
      apply in_flat_map. exists (sch_eq_to_col se). split; [exact Hcol|].
      cbn; auto.
  - rewrite <- Hsorts. exact Hacc.
Qed.
Print Assumptions dlt_h_AX_obs_all_proof.
