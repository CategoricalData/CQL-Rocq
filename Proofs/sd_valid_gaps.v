(* Proofs for piece sd-valid.

   The six gap Props and the two _from_gaps lemmas. Proofs/sd_valid.v
   assembles the final proofs from these; the six gaps are proved in the
   files it names.
   Proved here (all Qed, Print Assumptions closed):
   - sdv_check_generic: tf_check answers tfk_eqs (if b then types_only else
     ok) when the shape check passes, tf_respects_eqs holds for a relation R,
     dp answers "equal" on R-pairs and images have one sort on both sides.
   - sd_unit_valid_from_gaps, sd_counit_valid_from_gaps: each statement follows from three named gap Props (with
     map_respects_lits and pi_universal.pu_eq_with):
       sdv_gap_unit_resp / sdv_gap_counit_resp   conjunct (1)
       sdv_gap_unit_shape / sdv_gap_counit_shape  tf_shape_check passes
       sdv_gap_unit_sorts / sdv_gap_counit_sorts  one sort on both sides of
                                                  each equation and image
   The gap Props are not proved in this file. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_talg Spec.delta_inst Spec.sd_unit
  Spec.sd_counit.
From CqlCoq Require Proofs.base_transform_check.
From CqlCoq Require Spec.sd_valid Spec.map_respects_lits Spec.pi_universal.
Import Spec.sd_valid.

Lemma sdv_check_generic
  (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
  (Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y})
  (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
  (Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (TE IM OK OV NM RT : Type)
  (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
  (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
  (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
  (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
  (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
  (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
  (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
  (b : bool)
  (dp : Spec.base_decide.built V Ty En Sym Fk Att Gen2 Sk2 Obj)
  (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (R : _ -> _ -> Prop)
  (HS : Spec.base_transform_shape.tf_shape_check java_tys obj_test V_eq_dec
          Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
          Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec
          OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec X X T
        = Spec.base_transform_shape.tf_shape_ok)
  (Hresp : Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec R T)
  (Hask : forall l r, R l r ->
            Spec.base_transform_check.tfc_ask dp l r = Spec.base_decide.d_equal)
  (Hsort : forall e, In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src T)) ->
     forall l r, Spec.base_transform_check.tfc_images Gen1_eq_dec Sk1_eq_dec T e l r ->
     exists s,
       Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
         Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
         Sk2_eq_dec T l = Spec.base_term_type.type_ok s /\
       Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
         Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
         Sk2_eq_dec T r = Spec.base_term_type.type_ok s /\
       Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
         Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec T (Spec.base_instance.ieq_lhs e) = Spec.base_term_type.type_ok s /\
       Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
         Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec T (Spec.base_instance.ieq_rhs e) = Spec.base_term_type.type_ok s) :
  Spec.base_transform_check.tf_check java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec X X b dp T
  = Spec.base_transform_check.tfk_eqs
      (if b then Spec.base_transform_check.tfc_types_only
       else Spec.base_transform_check.tfc_ok).
Proof.
  unfold Spec.base_transform_check.tf_check.
  rewrite HS. simpl.
  destruct b; simpl; f_equal.
  - pose proof Proofs.base_transform_check.tf_eqs_check_switch_on_proof as H.
    unfold Spec.base_transform_check.tf_eqs_check_switch_on in H.
    specialize (H V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T).
    destruct H as [_ H].
    apply H.
    intros e He.
    unfold Spec.base_transform_check.tf_respects_eqs in Hresp.
    destruct (Hresp e He) as (l & r & Himg & HR).
    destruct (Hsort e He l r Himg) as (s & Hl & Hr & Hls & Hrs).
    unfold Spec.base_transform_check.tfc_eq_types_agree.
    exists l, r, s. split; [exact Himg | split; assumption].
  - pose proof Proofs.base_transform_check.tf_eqs_check_ok_iff_proof as H.
    unfold Spec.base_transform_check.tf_eqs_check_ok_iff in H.
    specialize (H V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T).
    destruct H as [_ H].
    apply H.
    intros e He.
    unfold Spec.base_transform_check.tf_respects_eqs in Hresp.
    destruct (Hresp e He) as (l & r & Himg & HR).
    destruct (Hsort e He l r Himg) as (s & Hl & Hr & Hls & Hrs).
    unfold Spec.base_transform_check.tfc_eq_holds_cql.
    exists l, r, s.
    split; [exact Himg | split; [exact Hl | split; [exact Hr | split;
      [exact Hls | split; [exact Hrs | apply Hask; exact HR]]]]].
Qed.

(* ------------------------------------------------------------------ *)
(* Gap Props for sd_unit_valid (open; the facts about the computation). *)
(* ------------------------------------------------------------------ *)

Definition sdv_gap_unit_resp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    (* Sigma's decider answers rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    (* the unit finishes *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs Gen_eq_dec Sk_eq_dec
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Obj_eq_dec En1_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) [])
      (Spec.sd_unit.sdu_out_trans o).

Definition sdv_gap_unit_shape : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    (* Sigma's decider answers rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    (* the unit finishes *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT),
    Spec.base_transform_shape.tf_shape_check java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec X X
      (Spec.sd_unit.sdu_out_trans o)
    = Spec.base_transform_shape.tf_shape_ok.

Definition sdv_gap_unit_sorts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    (* Sigma's decider answers rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    (* the unit finishes *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    
  forall e, In e (Spec.base_instance.inst_eqs
                    (Spec.base_transform.tf_src (Spec.sd_unit.sdu_out_trans o))) ->
  forall l r, Spec.base_transform_check.tfc_images Gen_eq_dec Sk_eq_dec
                (Spec.sd_unit.sdu_out_trans o) e l r ->
  exists s,
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (Spec.sd_unit.sdu_out_trans o) l = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (Spec.sd_unit.sdu_out_trans o) r = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec (Spec.sd_unit.sdu_out_trans o) (Spec.base_instance.ieq_lhs e) = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec (Spec.sd_unit.sdu_out_trans o) (Spec.base_instance.ieq_rhs e) = Spec.base_term_type.type_ok s.

Lemma sd_unit_valid_from_gaps :
  sdv_gap_unit_resp -> sdv_gap_unit_shape -> sdv_gap_unit_sorts ->
  Spec.sd_valid.sd_unit_valid.
Proof.
  intros Hr Hs Hso.
  unfold Spec.sd_valid.sd_unit_valid.
  intros.
  split.
  - eapply Hr; eauto.
  - intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec X b dp Hask.
    eapply sdv_check_generic.
    + eapply Hs; eauto.
    + eapply Hr; eauto.
    + exact Hask.
    + eapply Hso; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Gap Props for sd_counit_valid (open).                                *)
(* ------------------------------------------------------------------ *)

Definition sdv_gap_counit_resp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En2_eq_dec JP [])
      (Spec.sd_counit.sdo_trans o).

Definition sdv_gap_counit_shape : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT),
    Spec.base_transform_shape.tf_shape_check java_tys obj_test V_eq_dec
      Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Gen_eq_dec
      Sk_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec X X (Spec.sd_counit.sdo_trans o)
    = Spec.base_transform_shape.tf_shape_ok.

Definition sdv_gap_counit_sorts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    
  forall e, In e (Spec.base_instance.inst_eqs
                    (Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans o))) ->
  forall l r, Spec.base_transform_check.tfc_images
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                (Spec.sd_counit.sdo_trans o) e l r ->
  exists s,
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec (Spec.sd_counit.sdo_trans o) l = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec (Spec.sd_counit.sdo_trans o) r = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
      Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) (Spec.base_instance.ieq_lhs e) = Spec.base_term_type.type_ok s /\
    Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
      Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) (Spec.base_instance.ieq_rhs e) = Spec.base_term_type.type_ok s.

Lemma sd_counit_valid_from_gaps :
  sdv_gap_counit_resp -> sdv_gap_counit_shape -> sdv_gap_counit_sorts ->
  Spec.sd_valid.sd_counit_valid.
Proof.
  intros Hr Hs Hso.
  unfold Spec.sd_valid.sd_counit_valid.
  intros.
  split.
  - eapply Hr; eauto.
  - intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec X b dp Hask.
    eapply sdv_check_generic.
    + eapply Hs; eauto.
    + eapply Hr; eauto.
    + exact Hask.
    + eapply Hso; eauto.
Qed.
