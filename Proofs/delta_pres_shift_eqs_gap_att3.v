(* Gap steps dga_talg_col and dga_att_sorted of piece delta-pres-shift-eqs.
   Named Props from Proofs/delta_pres_shift_eqs_gap_att.v.

   This file proves dga_talg_col (dga_talg_col_proof, Qed, closed).
   dga_att_sorted is proved in Proofs/delta_pres_shift_eqs_gap_att4.v
   (dga_att_sorted_from_same, from dga_att_same). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_talg Proofs.delta_pres_shift_eqs_reduce
  Proofs.delta_pres_shift_eqs_gap_att Proofs.delta_pres_obs_eqs
  Proofs.declare_monotone Proofs.talg_nf_sorts Proofs.base_transform_id_comp
  Proofs.delta_inst_provable.
From CqlCoq Require Import Spec.base_term Spec.base_collage Spec.base_talg
  Spec.delta_inst Spec.base_transform.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Lifted typeside terms through trans_x, delta_embed and tf_apply.    *)
(* ------------------------------------------------------------------ *)

Lemma g3_lift_tx {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (u : Spec.base_typeside.ts_term V Ty Sym Obj) :
  trans_x Fk_eq_dec Gen_eq_dec T
    (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) u)
  = ta_ok (col_ts_lift u).
Proof.
  refine (Proofs.delta_inst_provable.term_induction_proof
    V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun u => trans_x Fk_eq_dec Gen_eq_dec T
       (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) u)
     = ta_ok (col_ts_lift u)) _ _ _ _ _ _ _ u).
  - intros x. reflexivity.
  - intros f args IH. cbn [col_ts_lift].
    rewrite Proofs.talg_nf_sorts.tgo_sym.
    assert (G : Proofs.talg_nf_sorts.tgo Fk_eq_dec Gen_eq_dec T
                  (map (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk)) args)
                = ta_ok (map col_ts_lift args)).
    { induction IH as [|u0 us Pu Pus IHus]; [reflexivity|].
      cbn [map Proofs.talg_nf_sorts.tgo]. rewrite Pu, IHus. reflexivity. }
    rewrite G. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Lemma g3_lift_demb {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (u : Spec.base_typeside.ts_term V Ty Sym Obj)
    (x : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj) :
  delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (col_ts_lift u)
  = dl_ok x -> x = col_ts_lift u.
Proof.
  revert x.
  refine (Proofs.delta_inst_provable.term_induction_proof
    V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun u => forall x : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj,
       delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (col_ts_lift u)
       = dl_ok x -> x = col_ts_lift u) _ _ _ _ _ _ _ u).
  - intros y x H. discriminate H.
  - intros f args IH.
    induction IH as [|u0 us Pu Pus IHus]; intros x H.
    + cbn in H. injection H as <-. reflexivity.
    + cbn [col_ts_lift map] in H |- *. cbn [delta_embed] in H.
      case_eq (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                 (col_ts_lift u0));
        [intros u0' E0
        |intros w E0; rewrite E0 in H; cbn [dl_bind] in H; discriminate H].
      rewrite E0 in H. cbn [dl_bind] in H.
      rewrite (Pu u0' E0) in H.
      match type of H with
      | dl_bind (dl_bind ?X _) _ = _ =>
          destruct X as [us'|w] eqn:E1; [|discriminate H]
      end.
      cbn [dl_bind] in H. injection H as <-.
      assert (Hus : delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                      (col_ts_lift (t_sym f us)) = dl_ok (t_sym f us')).
      { cbn [col_ts_lift delta_embed]. rewrite E1. reflexivity. }
      specialize (IHus _ Hus). cbn [col_ts_lift] in IHus.
      injection IHus as ->. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty x H. injection H as <-. reflexivity.
Qed.

Lemma g3_lift_tfa {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1d : forall x y : Gen1, {x = y} + {x <> y})
    (S1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_typeside.ts_term V Ty Sym Obj) :
  tf_apply G1d S1d T (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen1) (Sk := Sk1) u)
  = inl (col_ts_lift u).
Proof.
  refine (Proofs.delta_inst_provable.term_induction_proof
    V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun u => tf_apply G1d S1d T
       (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen1) (Sk := Sk1) u)
     = inl (col_ts_lift u)) _ _ _ _ _ _ _ u).
  - intros x. reflexivity.
  - intros f args IH. cbn [col_ts_lift].
    rewrite Proofs.base_transform_id_comp.tfa_eq_sym.
    assert (G : Proofs.base_transform_id_comp.tfa_list G1d S1d T
                  (map (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen1) (Sk := Sk1)) args)
                = inl (map col_ts_lift args)).
    { induction IH as [|u0 us Pu Pus IHus]; [reflexivity|].
      cbn [map]. rewrite Proofs.base_transform_id_comp.tfa_list_cons_eq.
      rewrite Pu, IHus. reflexivity. }
    rewrite G. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Print Assumptions g3_lift_tfa.

(* talg_col_eqs does not read the tables on lists whose ground
   equations are lifted typeside equations. *)
Lemma g3_tce {V Ty En Sym Fk Att Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec
    (T1 T2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)) :
  (forall ce, In ce es -> ceq_ctx ce = [] ->
     exists te, ce = ts_eq_to_col te) ->
  talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec T1 es
  = talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T2 es.
Proof.
  induction es as [|ce es IH]; intros H; [reflexivity|].
  cbn [talg_col_eqs].
  assert (IH' := IH (fun c Hc => H c (or_intror Hc))).
  destruct (ceq_ctx ce) as [|c0 cs] eqn:Ec; [|exact IH'].
  destruct (H ce (or_introl eq_refl) Ec) as [te ->].
  destruct (Spec.base_saturate.has_type_type _) as [[|]|]; [|exact IH'|reflexivity].
  unfold trans_eq. cbn [ts_eq_to_col ceq_lhs ceq_rhs].
  rewrite !g3_lift_tx. rewrite IH'. reflexivity.
Qed.

(* The ground equations of a representable's collage are lifted
   typeside equations. *)
Lemma g3_shape {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (g : Gen) (e : En)
    (ce : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
  In ce (col_eqs (inst_collage (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att Gen Sk Obj S g e))) ->
  ceq_ctx ce = [] ->
  exists te, In te (Spec.base_typeside.ts_eqs (Spec.base_schema.sch_ts S))
             /\ ce = ts_eq_to_col te.
Proof.
  intros Hce Hctx.
  simpl in Hce. rewrite app_nil_r in Hce.
  apply in_app_or in Hce. destruct Hce as [Hce|Hce].
  - apply in_map_iff in Hce. destruct Hce as (e0 & <- & _). discriminate Hctx.
  - apply in_map_iff in Hce. destruct Hce as (te & <- & He).
    exists te. split; [exact He|reflexivity].
Qed.

(* Delta's presentation is over M's source schema. *)
Lemma g3_sch {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) J A
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = dl_ok out ->
  Spec.base_instance.inst_sch (dlo_pres out) = Spec.base_mapping.map_src M.
Proof.
  intro H. unfold delta_inst, dl_bind in H.
  destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w]; [|discriminate].
  destruct (dl_map _ rows) as [data|w]; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H as <-. reflexivity.
Qed.

Print Assumptions g3_tce.
Print Assumptions g3_shape.
Print Assumptions g3_sch.

Section G3Setting.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables t tm : En2.
  Variable ks : list Fk2.
  Variables YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variables YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variables DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
  Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
  Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
  Local Abbreviation TS := (Spec.base_mapping.map_dst M).
  Local Abbreviation D := (Spec.delta_inst.dlo_pres DO).
  Local Abbreviation Dm := (Spec.delta_inst.dlo_pres DOm).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation tmD := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation reprP := (fun e : En2 =>
    @Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt e).
  Local Abbreviation dprow := (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks).
  Local Abbreviation dtf := (Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks Dm D).
  Local Abbreviation tfa := (Spec.base_transform.tf_apply rd yd).
  Local Abbreviation datt := (Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj Att1_eq_dec Fk2_eq_dec Att2_eq_dec ud ed M).
  Local Abbreviation demb := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj).
  Local Abbreviation HYPS := (@Proofs.delta_pres_shift_eqs_reduce.dpse_hyps
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm).
  Local Abbreviation EQD := (@Proofs.delta_pres_shift_eqs_reduce.dpse_eqD
    V Ty Sym En1 Fk1 Att1 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Obj_eq_dec DO DOm).
  Local Abbreviation SRT := (@Proofs.delta_pres_shift_eqs_reduce.dpse_src_sorted
    V Ty Sym En1 Fk1 Att1 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Obj_eq_dec DOm).
  Local Abbreviation DM := (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test
    Ty_eq_dec Dm).
  Local Abbreviation sortD := (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec rd yd Obj_eq_dec En1_eq_dec
    (Spec.prov_eq_cong_declared.pcd_th_dst D DM)).


  Local Abbreviation liftD := (col_ts_lift (V := V) (Ty := Ty) (Sym := Sym) (Obj := Obj)
                                 (Fk := Fk1) (Att := Att1) (Gen := row) (Sk := ygen)).

  Lemma g3_talg_col :
    @Proofs.delta_pres_shift_eqs_gap_att.dga_talg_col_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.
  Proof.
    intros Hh h Htf e1 a b ea eb ea' eb' E1 Hin Ha Hb _ Ha' Hb'.
    pose proof Hh as (Hwf & Hts & HR & HA & HD & HRm & HAm & HDm & _).
    destruct (Proofs.delta_pres_obs_eqs.dpo_col_eqs_in _ _ _ _ _ _ _ _ YTm _ _ _ E1 Hin)
      as (ce & k' & Hce & Hctx & Ek & Hp).
    destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
      as (l' & r' & El & Er & Epq).
    injection Epq as <- <-.
    destruct (g3_shape _ _ _ _ Hce Hctx) as (te & Hte & ->).
    cbn [ts_eq_to_col ceq_lhs ceq_rhs] in El, Er.
    rewrite g3_lift_tx in El, Er.
    injection El as El. injection Er as Er. subst a b.
    pose proof (g3_lift_demb _ _ Ha) as Ea. pose proof (g3_lift_demb _ _ Hb) as Eb.
    subst ea eb.
    rewrite g3_lift_tfa in Ha', Hb'.
    injection Ha' as <-. injection Hb' as <-.
    (* the equation is one of y(t)'s type-algebra equations *)
    assert (HinA : In (col_ts_lift (Spec.base_typeside.ts_eq_lhs te),
                       col_ts_lift (Spec.base_typeside.ts_eq_rhs te))
                      (talg_eqs YA)).
    { destruct (Proofs.delta_pres_shift_eqs_gap_att.dga_talg_of_eqs
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA)
        as (e1' & e2' & E1' & _ & Eq).
      rewrite Eq. apply in_or_app. left.
      assert (C : talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud ed
                    Obj_eq_dec YT (col_eqs (inst_collage (reprP t)))
                  = talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud ed
                      Obj_eq_dec YTm (col_eqs (inst_collage (reprP tm)))).
      { change (col_eqs (inst_collage (reprP t))) with (col_eqs (inst_collage (reprP tm))).
        apply g3_tce. intros c Hc Hx.
        destruct (g3_shape _ _ _ _ Hc Hx) as (te' & _ & ->). exists te'. reflexivity. }
      rewrite C, E1 in E1'. injection E1' as <-. exact Hin. }
    destruct (Proofs.delta_pres_obs_eqs.delta_pres_talg_eqs_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO _ _
                Hwf Hts HR HA HD HinA) as (a0 & b0 & Ea0 & Eb0 & Hpe).
    apply g3_lift_demb in Ea0. apply g3_lift_demb in Eb0. subst a0 b0.
    (* from the values of the two sides to Dm's values *)
    pose proof Proofs.declare_monotone.declare_monotone_dec_collage_proof as DC.
    unfold Spec.declare_monotone.declare_monotone_dec_collage in DC.
    pose proof Proofs.declare_monotone.declare_monotone_provable_proof as DP.
    unfold Spec.declare_monotone.declare_monotone_provable in DP.
    unfold Proofs.delta_pres_shift_eqs_reduce.dpse_eqD,
      Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst.
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hpe.
    rewrite DC in Hpe |- *.
    eapply DP; [|exact Hpe].
    assert (Esig : col_sig (inst_collage D) = col_sig (inst_collage Dm)).
    { cbn [inst_collage col_sig sch_collage].
      rewrite (g3_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD),
              (g3_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDm).
      reflexivity. }
    clear Hp. intros p Hp. cbn [app] in Hp.
    unfold Spec.pi_universal.pu_term_values in Hp.
    unfold Proofs.delta_pres_shift_eqs_reduce.dpse_dm,
      Spec.delta_pres_shift_eqs.dpse_dm_values, Spec.pi_universal.pu_term_values.
    apply filter_In in Hp. destruct Hp as [Hp1 Hp2].
    apply filter_In. split; [|rewrite <- Esig; exact Hp2].
    apply in_flat_map in Hp1. destruct Hp1 as (z & Hz & Hpz).
    apply in_flat_map. exists z. split; [|exact Hpz].
    apply in_flat_map. exists (ts_eq_to_col te). split; [|exact Hz].
    cbn [inst_collage col_eqs sch_collage].
    rewrite (g3_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDm), Hts.
    apply in_or_app. left. apply in_or_app. right. apply in_map. exact Hte.
  Qed.

End G3Setting.

Lemma dga_talg_col_proof : Proofs.delta_pres_shift_eqs_gap_att.dga_talg_col.
Proof.
  unfold Proofs.delta_pres_shift_eqs_gap_att.dga_talg_col. intros.
  apply g3_talg_col.
Qed.

Print Assumptions dga_talg_col_proof.
