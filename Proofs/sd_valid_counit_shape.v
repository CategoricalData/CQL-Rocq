(* Piece sd-valid, gap sdv_gap_counit_shape.
   sdvcc_core: what a finished counit gives (the counit analogue of
   sdvu_core); sdvc_gap_counit_shape_proof then follows the unit's
   reduction. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.sd_counit
  Proofs.sd_valid_unit.
From CqlCoq Require Proofs.sd_valid_gaps Proofs.sd_gaps Proofs.sort_with_check_agree
  Proofs.pi_values_complete_lemmas Proofs.sd_nat_gap_reprT_sort
  Proofs.sd_nat_gap_counit_ty Proofs.sigma_tables Proofs.sigma_pres
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.sigma_pointwise
  Proofs.sd_nat_gap_unit_en Proofs.base_transform_shape.
From CqlCoq Require Spec.base_transform_shape Spec.base_transform_check
  Spec.sd_valid Spec.pi_universal Spec.pi_inst Spec.sd_natural.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* A sort in the collage theory is a has_sort over the declarations.   *)
(* ------------------------------------------------------------------ *)

Lemma sdvcc_bridge {V Ty Sym Fk Att En Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) u s :
  sch_wf java_tys obj_test (inst_sch P) ->
  inst_wf java_tys obj_test P ->
  sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (col_theory (inst_collage P)) [] u = Some s ->
  has_sort obj_test (ic_decls java_tys P) [] [] u
    (Spec.sort_with_check_agree.sws_sort s).
Proof.
  intros HS HI H.
  apply (Proofs.sort_with_check_agree.swc_sort_with_has_sort java_tys obj_test
           Vd Tyd End Symd Fkd Attd Gend Skd Objd P [] u s HS HI).
  - intros p Hp. destruct Hp.
  - unfold Spec.pi_universal.pu_sort_with, Spec.pi_universal.pu_th_with.
    refine (Proofs.pi_values_complete_lemmas.pvc_so_mono _ _ _ _ _ _ _ _ _
              (col_theory (inst_collage P)) _
              (Proofs.pi_values_complete_lemmas.pvc_col_le_th _ _ _ _ _ _ _ _ _
                 (Proofs.pi_values_complete_lemmas.pvc_le_pdc P _)) [] u s H).
Qed.

Lemma sdvcc_guard_sat_run {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {En_eq_dec Fk_eq_dec Gen_eq_dec} {o} {d} {fuel}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) {T} :
  saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P = gr_run (run_ok T) ->
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel P = run_ok T.
Proof.
  intro H. unfold saturate_inst_guarded, saturate_guarded in H.
  unfold saturate_inst.
  destruct (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch P) (inst_collage P))
    as [[|fk] | w] eqn:Hg.
  - cbn in H. injection H as H'. exact H'.
  - cbn in H. discriminate H.
  - cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* What a finished counit gives.                                       *)
(* ------------------------------------------------------------------ *)

Lemma sdvcc_core
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (En1d : forall x y : En1, {x = y} + {x <> y})
  (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
  (Att1d : forall x y : Att1, {x = y} + {x <> y})
  (En2d : forall x y : En2, {x = y} + {x <> y})
  (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
  (Att2d : forall x y : Att2, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> obj_verdict)
  (fk_var : V)
  (dvJ : diverge_opts)
  (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
         (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuelJ : nat)
  (dv : diverge_opts)
  (d : decider V Ty En2 Sym Fk2 Att2 (delta_row En1) (talg_gen Sk Att2) Obj
         (collage V Ty En2 Sym Fk2 Att2 (delta_row En1) (talg_gen Sk Att2) Obj))
  (fuel : nat)
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (JP : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (o : sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
  inst_sch JP = map_dst M ->
  inst_wf java_tys obj_test JP ->
  Spec.sd_valid.sdv_decider_right Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ ->
  sd_counit_pres Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    dvJ dJ fuelJ dv d fuel M JP = sdr_ok o ->
  tf_dst (sdo_trans o) = JP
  /\ inst_sch (tf_src (sdo_trans o)) = map_dst M
  /\ keys_agree (tf_gens (sdo_trans o))
  /\ keys_agree (tf_sks (sdo_trans o))
  /\ (forall g u, In (g, u) (tf_gens (sdo_trans o)) ->
        has_key (inst_gens (tf_src (sdo_trans o))) g)
  /\ (forall g u en, In (g, u) (tf_gens (sdo_trans o)) ->
        maps_to (inst_gens (tf_src (sdo_trans o))) g en ->
        has_sort obj_test (ic_decls java_tys JP) [] [] u (s_en en))
  /\ (forall s u, In (s, u) (tf_sks (sdo_trans o)) ->
        has_key (inst_sks (tf_src (sdo_trans o))) s)
  /\ (forall s u ty, In (s, u) (tf_sks (sdo_trans o)) ->
        maps_to (inst_sks (tf_src (sdo_trans o))) s ty ->
        has_sort obj_test (ic_decls java_tys JP) [] [] u (s_ty ty))
  /\ (forall g en, In (g, en) (inst_gens (tf_src (sdo_trans o))) ->
        has_key (tf_gens (sdo_trans o)) g)
  /\ (forall s ty, In (s, ty) (inst_sks (tf_src (sdo_trans o))) ->
        has_key (tf_sks (sdo_trans o)) s).
Proof.
  intros Hmok HsJ Hiwf HdJ Hpres.
  destruct Hmok as (_ & HwfD & _).
  unfold sd_counit_pres in Hpres.
  destruct (saturate_inst_guarded En2d Fk2d Gend dvJ dJ fuelJ JP)
    as [fk|[JT|w]] eqn:Hgd; try discriminate Hpres.
  cbv beta iota zeta in Hpres.
  destruct (talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd (inst_sch JP)
              (inst_collage JP) JT) as [JA|w] eqn:HJA; [|discriminate Hpres].
  rename Hpres into Hk.
  pose proof (sdvcc_guard_sat_run JP Hgd) as HJT.
  pose proof (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ fuelJ JP JT HdJ HJT)
    as Hsat.
  destruct (Proofs.sd_counit.sd_counit_inv Hk)
    as (HD & Hs & HFg & HFk & Hsrc & Hdst).
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ Vd En1d Fk1d Att1d M
              (dlo_pres (sdo_delta o)) (sgt_out_pres (sdo_sigma o))) Hsp)
    as (Hsch & Hsks & HGen & _).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d
              Att2d Gend Skd Objd M _ _ (sdo_delta o) HD) as [HgP EDs].
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M JT JA (sdo_delta o)) as Hrows.
  pose proof Hsat as Hsat0.
  destruct Hsat as (Hnd & Hrr & _).
  assert (HwfJ : sch_wf java_tys obj_test (inst_sch JP))
    by (rewrite HsJ; exact HwfD).
  rewrite Hdst, Hsrc.
  split; [reflexivity|].
  split; [exact Hsch|].
  split.
  { (* keys_agree gens *)
    intros k v1 v2 H1 H2.
    destruct (F2_in_r _ _ _ _ _ HFg _ H1) as [p1 [_ [E1 R1]]].
    destruct (F2_in_r _ _ _ _ _ HFg _ H2) as [p2 [_ [E2 R2]]].
    cbn [fst snd] in E1, E2.
    rewrite <- E1 in R1. rewrite <- E2 in R2.
    cbn [fst] in R1, R2. rewrite R1 in R2. injection R2 as R2. exact R2. }
  split.
  { (* keys_agree sks *)
    intros k v1 v2 H1 H2.
    destruct (F2_in_r _ _ _ _ _ HFk _ H1) as [p1 [_ [E1 R1]]].
    destruct (F2_in_r _ _ _ _ _ HFk _ H2) as [p2 [_ [E2 R2]]].
    cbn [fst snd] in E1, E2.
    rewrite <- E1 in R1. rewrite <- E2 in R2.
    cbn [fst] in R1, R2. rewrite R1 in R2. injection R2 as R2. exact R2. }
  split.
  { intros g u H. destruct (F2_in_r _ _ _ _ _ HFg _ H) as [p [Hp [E _]]].
    cbn [fst] in E. subst g. exists (snd p). destruct p; exact Hp. }
  split.
  { (* generator images *)
    intros g u en H Hm.
    destruct (F2_in_r _ _ _ _ _ HFg _ H) as [p [Hp [E R]]].
    cbn [fst snd] in E, R. subst g.
    apply Proofs.base_term_type.maps_to_in in Hm.
    destruct (F2_in_r _ _ _ _ _ HGen _ Hm) as [p0 [Hp0 [E0 R0]]].
    cbn [fst snd] in E0, R0.
    rewrite HgP in Hp0.
    destruct p0 as [r0 e0]. cbn [fst snd] in E0, R0. subst r0.
    apply (proj1 (Hrows (fst p) e0 HD)) in Hp0.
    destruct Hp0 as [_ (en2 & x & Hen2 & Hx & Er)].
    rewrite R0 in Hen2. injection Hen2 as Hee. subst en2.
    destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx) as [r Hrow].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ Hnd Hrow) as Rep.
    assert (Esnd : snd (fst p) = x) by (rewrite Er; reflexivity).
    rewrite Esnd in R. rewrite Rep in R. injection R as <-.
    pose proof (Hrr x en r Hrow) as Hr.
    unfold pres_en_term in Hr.
    exact (sdvcc_bridge java_tys obj_test Vd Tyd Symd Fk2d Att2d En2d Gend Skd
             Objd JP _ (inr en) HwfJ Hiwf Hr). }
  split.
  { intros s u H. destruct (F2_in_r _ _ _ _ _ HFk _ H) as [p [Hp [E _]]].
    cbn [fst] in E. subst s. exists (snd p). destruct p; exact Hp. }
  split.
  { (* labelled null images *)
    intros s u ty H Hm.
    destruct (F2_in_r _ _ _ _ _ HFk _ H) as [p [Hp [E R]]].
    cbn [fst snd] in E, R. subst s.
    apply Proofs.base_term_type.maps_to_in in Hm.
    assert (Hin : In (fst p, ty) (talg_sks JA)).
    { rewrite <- EDs, <- Hsks. exact Hm. }
    pose proof (Proofs.sd_nat_gap_reprT_sort.sdg_reprT_sort_proof
                  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d java_tys obj_test
                  JP JT JA (fst p) ty u
                  (conj eq_refl Hiwf) Hsat0 HJA Hin R) as Hs0.
    exact (sdvcc_bridge java_tys obj_test Vd Tyd Symd Fk2d Att2d En2d Gend Skd
             Objd JP _ (inl ty) HwfJ Hiwf Hs0). }
  split.
  { intros g en H. destruct (F2_in_l _ _ _ _ _ HFg _ H) as [q [Hq [E _]]].
    exists (snd q). destruct q as [a b]. cbn [fst] in E. subst a. exact Hq. }
  { intros s ty H. destruct (F2_in_l _ _ _ _ _ HFk _ H) as [q [Hq [E _]]].
    exists (snd q). destruct q as [a b]. cbn [fst] in E. subst a. exact Hq. }
Qed.

Import Spec.base_transform_shape Spec.base_transform_check.

Definition sdvc_gap_counit_shape_proof : Proofs.sd_valid_gaps.sdv_gap_counit_shape.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    Hmok _ HsJ Hiwf HdJ _ Hk TE IM OK OV NM RT TEd IMd OKd OVd NMd RTd X.
  destruct (sdvcc_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
              Hmok HsJ Hiwf HdJ Hk)
    as (Hdst & Hsch & Hag & Hak & Hgk & Hgs & Hsk & Hss & Hgr & Hsr).
  apply Proofs.base_transform_shape.tf_shape_check_correct_proof.
  unfold tf_shape_wf, Spec.base_transform_shape.tsh_has_sort.
  split; [exact Hag|].
  split; [exact Hak|].
  split.
  { unfold sch_xp_same, same_elems, same_map.
    repeat split; intros; first [reflexivity | tauto]. }
  split.
  { rewrite Hdst, Hsch, <- HsJ.
    unfold sch_same, ts_same, ts_eqs_same, ts_eq_same, same_elems, same_map.
    repeat split; try (intros; tauto);
      intros e1 He1; exists e1; repeat split; try (intros; tauto); exact He1. }
  split; [exact Hgk|].
  split.
  { intros g u en Hin Hm. pose proof (Hgs g u en Hin Hm) as H.
    unfold Spec.base_transform_shape.tsh_decls. rewrite Hdst. exact H. }
  split; [exact Hsk|].
  split.
  { intros g u ty Hin Hm. pose proof (Hss g u ty Hin Hm) as H.
    unfold Spec.base_transform_shape.tsh_decls. rewrite Hdst. exact H. }
  split; [exact Hgr|exact Hsr].
Qed.

Print Assumptions sdvc_gap_counit_shape_proof.
