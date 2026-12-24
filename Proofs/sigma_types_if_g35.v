(* Proofs for piece sigma-types-iff, the "if" half: gaps G3, G5 of
   Proofs/sigma_types_if.v (faithfulness of the reading on I and on
   Sigma_M I).
   Status: REDUCED.  Both gaps are proved here from smaller named Props
   about one presentation P whose tables T present it and whose type
   algebra is A = talg_of S C T:
     faith_fwd_gen    provably equal closed type-sorted terms of P's
                      collage read to provably equal terms of A;
     faith_bwd_gen    the converse, given that P's equations and the
                      schema's equations are well sorted;
     eqs_sorted_I     I's equations are well sorted in I's collage;
     eqs_sorted_J     Sigma_M I's equations are well sorted in its
                      collage.
   Proved here (closed):
     gap_faith_I_of   faith_fwd_gen -> faith_bwd_gen -> eqs_sorted_I
                        -> gap_faith_I
     gap_faith_J_of   faith_fwd_gen -> faith_bwd_gen -> eqs_sorted_J
                        -> gap_faith_J
   I side: P = I, C = inst_collage I (presents_of_saturate).  J side:
   P = sgt_out_pres o, C = sgt_out_col o = sigma_collage P
   (presents_of_sigma, sigma_tables_ok_iff, sigma_pres_ok_iff); the
   ground equations of P's collage are those of C plus ground typeside
   equations.
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_tables
  Spec.sigma_types_iff Spec.base_schema_check Spec.base_instance_check.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_presents
  Proofs.sigma_tables Proofs.sigma_pres Proofs.sigma_types_if.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* The generic Props.                                                  *)
(* ------------------------------------------------------------------ *)

(* The ground equations of P's collage are C's or ground typeside
   equations. *)
Definition ground_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj)
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  forall ce, In ce (col_eqs (inst_collage P)) -> ceq_ctx ce = [] ->
    In ce (col_eqs C) \/
    exists u, In u (ts_eqs (sch_ts S)) /\ ce = ts_eq_to_col u.

(* The ground equations of C are equations of P's collage. *)
Definition ground_out {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  forall ce, In ce (col_eqs C) -> ceq_ctx ce = [] ->
    In ce (col_eqs (inst_collage P)).

(* Every equation of P has one sort on both sides, in the empty
   context of P's collage, the values of both sides declared. *)
Definition inst_eqs_sorted {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  forall e, In e (inst_eqs P) ->
    exists s,
      sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
        (col_to_kb (with_vals (inst_collage P)
           (term_objs (ieq_lhs e) ++ term_objs (ieq_rhs e)))) [] (ieq_lhs e)
        = Some s /\
      sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
        (col_to_kb (with_vals (inst_collage P)
           (term_objs (ieq_lhs e) ++ term_objs (ieq_rhs e)))) [] (ieq_rhs e)
        = Some s.

(* Forward faithfulness, for any presentation P presented by T. *)
Definition faith_fwd_gen : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj),
    inst_sch P = S ->
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A ->
    col_sks C = col_sks (inst_collage P) ->
    sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T ->
    (forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S)) ->
    ground_in S P C ->
    forall (t t' : term V Ty Sym Fk Att Gen Sk Obj) tau s s',
      vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t
        = Some (inl tau) ->
      vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t'
        = Some (inl tau) ->
      trans_x Fkd Gend T t = ta_ok s ->
      trans_x Fkd Gend T t' = ta_ok s' ->
      vals_eq Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t t' ->
      talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s'.

(* Backward faithfulness, for any presentation P presented by T whose
   own and schema equations are well sorted. *)
Definition faith_bwd_gen : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (S : schema V Ty En Sym Fk Att Obj)
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj),
    inst_sch P = S ->
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A ->
    col_sks C = col_sks (inst_collage P) ->
    sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T ->
    (forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S)) ->
    (forall e, In e (sch_eqs S) -> sch_eq_wf java_tys obj_test S e) ->
    ground_out P C ->
    inst_eqs_sorted Vd Tyd Symd Fkd Attd Gend Skd Objd End P ->
    forall (t t' : term V Ty Sym Fk Att Gen Sk Obj) tau s s',
      vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t
        = Some (inl tau) ->
      vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t'
        = Some (inl tau) ->
      trans_x Fkd Gend T t = ta_ok s ->
      trans_x Fkd Gend T t' = ta_ok s' ->
      talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
      vals_eq Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t t'.

(* I's equations are well sorted (from inst_wf). *)
Definition eqs_sorted_I : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    sch_wf java_tys obj_test (inst_sch I) ->
    inst_wf java_tys obj_test I ->
    inst_eqs_sorted V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I.

(* Sigma_M I's equations are well sorted (from inst_wf I and M's
   well-formedness). *)
Definition eqs_sorted_J : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
      = Spec.sigma_pres.sp_ok J ->
    inst_eqs_sorted V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J.

(* ------------------------------------------------------------------ *)
(* G3 and G5 from the generic Props.                                   *)
(* ------------------------------------------------------------------ *)

Lemma gap_faith_I_of :
  faith_fwd_gen -> faith_bwd_gen -> eqs_sorted_I ->
  Proofs.sigma_types_if.gap_faith_I.
Proof.
  intros FF FB ESI.
  unfold Proofs.sigma_types_if.gap_faith_I.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ
    TI AI o Hset Hiwf HIS Hrun.
  unfold Proofs.sigma_types_if.gap_faith_I_at. cbv zeta.
  destruct Hrun as (Hsat & HA & _).
  destruct Hset as (Hwf1 & _ & _ & _ & _ & HdI & _).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI HdI Hsat) as PT.
  rewrite <- HIS in Hwf1.
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (inst_sch I)) ->
                   In e (sch_ens (inst_sch I))).
  { intros a e ty H. destruct Hwf1 as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (HSW : forall e, In e (sch_eqs (inst_sch I)) ->
            sch_eq_wf java_tys obj_test (inst_sch I) e).
  { destruct Hwf1 as (_ & _ & _ & _ & _ & H6). exact H6. }
  assert (Hin : ground_in (inst_sch I) I (inst_collage I)).
  { intros ce Hce _. left. exact Hce. }
  assert (Hout : ground_out I (inst_collage I)).
  { intros ce Hce _. exact Hce. }
  pose proof (ESI V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd
                E1d F1d A1d Gd Skd Od java_tys obj_test I Hwf1 Hiwf) as HIW.
  intros t t' tau s s' H1 H2 H3 H4. split.
  - exact (FF V Ty En1 Sym Fk1 Att1 Gen Sk Obj Vd Tyd Symd F1d A1d Gd Skd Od E1d
             (inst_sch I) I (inst_collage I) TI AI eq_refl HA eq_refl PT Hens Hin
             t t' tau s s' H1 H2 H3 H4).
  - exact (FB V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls Vd Tyd Symd F1d A1d Gd Skd Od E1d
             java_tys obj_test (inst_sch I) I (inst_collage I) TI AI eq_refl HA
             eq_refl PT Hens HSW Hout HIW t t' tau s s' H1 H2 H3 H4).
Qed.

Lemma gap_faith_J_of :
  faith_fwd_gen -> faith_bwd_gen -> eqs_sorted_J ->
  Proofs.sigma_types_if.gap_faith_J.
Proof.
  intros FF FB ESJ.
  unfold Proofs.sigma_types_if.gap_faith_J.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ
    TI AI o Hset Hiwf HIS Hrun.
  unfold Proofs.sigma_types_if.gap_faith_J_at. cbv zeta.
  pose proof Hset as Hset0.
  destruct Hrun as (_ & _ & Hsgt).
  destruct Hset as (_ & Hwf2 & _ & _ & _ & _ & HdJ).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                HdJ Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & _).
  pose proof (ESJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd
                E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dI dJ
                M I _ Hset0 Hiwf HIS Hsp) as HIW.
  set (J := sgt_out_pres o) in *.
  assert (HCs : col_sks (sgt_out_col o) = col_sks (inst_collage J)).
  { rewrite Hcol. reflexivity. }
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (map_dst M)) ->
                   In e (sch_ens (map_dst M))).
  { intros a e ty H. destruct Hwf2 as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (HSW : forall e, In e (sch_eqs (map_dst M)) ->
            sch_eq_wf java_tys obj_test (map_dst M) e).
  { destruct Hwf2 as (_ & _ & _ & _ & _ & H6). exact H6. }
  assert (Hin : ground_in (map_dst M) J (sgt_out_col o)).
  { intros ce Hce Hctx. rewrite Hcol. unfold Spec.sigma_tables.sigma_collage.
    cbn [col_eqs]. unfold inst_collage in Hce. cbn zeta in Hce.
    cbn [col_eqs sch_collage] in Hce.
    apply in_app_or in Hce. destruct Hce as [Hce|Hce].
    - apply in_app_or in Hce. destruct Hce as [Hce|Hce].
      + apply in_map_iff in Hce. destruct Hce as [e [<- _]].
        cbn in Hctx. discriminate Hctx.
      + right. apply in_map_iff in Hce. destruct Hce as [u [<- Hu]].
        exists u. rewrite <- HJ. split; [exact Hu|reflexivity].
    - left. exact Hce. }
  assert (Hout : ground_out J (sgt_out_col o)).
  { intros ce Hce _. rewrite Hcol in Hce. unfold Spec.sigma_tables.sigma_collage in Hce.
    cbn [col_eqs] in Hce. unfold inst_collage. cbn zeta. cbn [col_eqs].
    apply in_or_app. right. exact Hce. }
  intros u u' tau w w' H1 H2 H3 H4. split.
  - exact (FF V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd F2d A2d Gd Skd Od E2d
             (map_dst M) J (sgt_out_col o) (sgt_out_tables o) (sgt_out_talg o)
             HJ HA HCs PT Hens Hin u u' tau w w' H1 H2 H3 H4).
  - exact (FB V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd F2d A2d Gd Skd Od E2d
             java_tys obj_test (map_dst M) J (sgt_out_col o) (sgt_out_tables o)
             (sgt_out_talg o) HJ HA HCs PT Hens HSW Hout HIW u u' tau w w'
             H1 H2 H3 H4).
Qed.

Print Assumptions gap_faith_I_of.
Print Assumptions gap_faith_J_of.
