(* Proofs for piece sd-counit-check. Statements: Spec/sd_counit_check.v
  . For each proposition <thm>, a proof <thm>_proof.
   Helper lemmas (prefix sdcc_) come first. The schema-expression level
   comparison is taken from Proofs.base_transform_shape
   (sch_xp_sameb_correct_proof); the schema-level comparison from its
   bt_ lemmas (bt_same_elemsb_iff, bt_same_mapb_gen, bt_ts_sameb_iff,
   bt_list_eqb_iff, bt_sch_eq_eqb_iff). No axioms. *)

From Stdlib Require Import List Bool.
From Stdlib Require String.
Import ListNotations.
From CqlCoq Require Import Spec.sd_counit_check Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* The js part of TypeSide.equals.                                     *)
(* ------------------------------------------------------------------ *)

Lemma sdcc_js_sameb_iff {Ty Sym : Type}
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (J1 J2 : option (Spec.sd_counit_check.counit_js Ty Sym)) :
  Spec.sd_counit_check.counit_js_sameb Ty_eq_dec Sym_eq_dec J1 J2 = true
  <-> Spec.sd_counit_check.counit_js_same J1 J2.
Proof.
  destruct J1 as [a|]; destruct J2 as [b|];
    unfold Spec.sd_counit_check.counit_js_sameb,
           Spec.sd_counit_check.counit_js_same; cbn.
  - rewrite !andb_true_iff.
    rewrite (Proofs.base_transform_shape.bt_same_mapb_iff Sym_eq_dec String.string_dec).
    rewrite (Proofs.base_transform_shape.bt_same_mapb_iff Ty_eq_dec String.string_dec).
    rewrite (Proofs.base_transform_shape.bt_same_mapb_iff Ty_eq_dec String.string_dec).
    tauto.
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intros _; exact I | intros _; reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Test 2, computed comparison (statement below).               *)
(* ------------------------------------------------------------------ *)

Theorem counit_sch_eval_sameb_correct_proof :
  Spec.sd_counit_check.counit_sch_eval_sameb_correct.
Proof.
  unfold Spec.sd_counit_check.counit_sch_eval_sameb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2 E1 E2 J1 J2.
  unfold Spec.sd_counit_check.counit_sch_eval_sameb,
    Spec.sd_counit_check.counit_sch_eval_same.
  assert (H1 : forall a b : En * En,
    Spec.base_transform_shape.pair_eqb
      (Spec.base_transform_shape.dec_eqb En_eq_dec)
      (Spec.base_transform_shape.dec_eqb En_eq_dec) a b = true <-> a = b).
  { intros a b. apply Proofs.base_transform_shape.bt_pair_eqb_iff;
      intros x y; apply Proofs.base_transform_shape.bt_dec_eqb_iff. }
  assert (H2 : forall a b : En * Ty,
    Spec.base_transform_shape.pair_eqb
      (Spec.base_transform_shape.dec_eqb En_eq_dec)
      (Spec.base_transform_shape.dec_eqb Ty_eq_dec) a b = true <-> a = b).
  { intros a b. apply Proofs.base_transform_shape.bt_pair_eqb_iff;
      intros x y; apply Proofs.base_transform_shape.bt_dec_eqb_iff. }
  assert (H3 : forall a b : Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj,
    Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Obj_eq_dec a b = true <-> a = b).
  { intros a b. apply Proofs.base_transform_shape.bt_sch_eq_eqb_iff. }
  rewrite !andb_true_iff.
  rewrite (Proofs.base_transform_shape.bt_same_elemsb_iff En_eq_dec).
  rewrite (Proofs.base_transform_shape.bt_same_mapb_gen Fk_eq_dec _ H1).
  rewrite (Proofs.base_transform_shape.bt_same_mapb_gen Att_eq_dec _ H2).
  rewrite (Proofs.base_transform_shape.bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  rewrite (sdcc_js_sameb_iff Ty_eq_dec Sym_eq_dec).
  rewrite (Proofs.base_transform_shape.bt_list_eqb_iff _ H3).
  tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Test 1.                                                             *)
(* ------------------------------------------------------------------ *)

Theorem counit_check_correct_proof : Spec.sd_counit_check.counit_check_correct.
Proof.
  unfold Spec.sd_counit_check.counit_check_correct.
  intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec XT XI.
  cbn zeta.
  pose proof (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
                TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec XI XT) as H.
  unfold Spec.sd_counit_check.counit_check.
  destruct (Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec XI XT) eqn:E.
  - split.
    + split; [intros _; exact (proj1 H eq_refl) | intros _; reflexivity].
    + intros c h. split.
      * intro X. discriminate X.
      * intros [N _]. exfalso. apply N. exact (proj1 H eq_refl).
  - assert (Hn : ~ Spec.base_transform_shape.sch_xp_same XI XT).
    { intro S. pose proof (proj2 H S) as S'. discriminate S'. }
    split.
    + split; [intro X; discriminate X | intro S; exfalso; exact (Hn S)].
    + intros c h. split.
      * intro X. injection X as Ec Eh. subst c h.
        split; [exact Hn | split; reflexivity].
      * intros [_ [Ec Eh]]. subst c h. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The counit with both tests in front.                                *)
(* ------------------------------------------------------------------ *)

Theorem counit_checked_spec_proof : Spec.sd_counit_check.counit_checked_spec.
Proof.
  unfold Spec.sd_counit_check.counit_checked_spec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    dv d fuel XT XI M EM EJ JSM JSJ JP JT JA.
  cbn zeta.
  unfold Spec.sd_counit_check.counit_checked, Spec.sd_counit_check.counit_check.
  pose proof (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
                TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec XI XT) as Hsb.
  destruct (Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec XI XT) eqn:Esb.
  - assert (Hs : Spec.base_transform_shape.sch_xp_same XI XT)
      by exact (proj1 Hsb eq_refl).
    cbn.
    match goal with
    | |- context [ if ?b then _ else _ ] => destruct b eqn:Eb
    end.
    + pose proof (counit_sch_eval_sameb_correct_proof
                    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                    (Spec.base_mapping.map_dst M) (Spec.base_instance.inst_sch JP)
                    EM EJ JSM JSJ) as He.
      rewrite Eb in He.
      assert (Hev := proj1 He eq_refl).
      split.
      * intro r. split.
        -- intro X. injection X as Xr. subst r.
           split; [exact Hs | split; [exact Hev | reflexivity]].
        -- intros [_ [_ Er]]. subst r. reflexivity.
      * split.
        -- intros c h. split.
           ++ intro X. discriminate X.
           ++ intros [N _]. exfalso. exact (N Hs).
        -- intros s h. split.
           ++ intro X. discriminate X.
           ++ intros [_ [N _]]. exfalso. exact (N Hev).
    + pose proof (counit_sch_eval_sameb_correct_proof
                    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                    (Spec.base_mapping.map_dst M) (Spec.base_instance.inst_sch JP)
                    EM EJ JSM JSJ) as He.
      rewrite Eb in He.
      split.
      * intro r. split.
        -- intro X. discriminate X.
        -- intros [_ [Ee _]]. apply (proj2 He) in Ee. discriminate Ee.
      * split.
        -- intros c h. split.
           ++ intro X. discriminate X.
           ++ intros [N _]. exfalso. exact (N Hs).
        -- intros s h. split.
           ++ intro X. injection X as E1 E2. subst s h.
              split; [exact Hs | split; [intro Ee; apply (proj2 He) in Ee; discriminate Ee | split; reflexivity]].
           ++ intros [_ [Hne [Es Eh]]]. subst s h. reflexivity.
  - assert (Hn : ~ Spec.base_transform_shape.sch_xp_same XI XT).
    { intro S. pose proof (proj2 Hsb S) as S'. discriminate S'. }
    cbn.
    split.
    + intro r. split.
      * intro X. discriminate X.
      * intros [S _]. exfalso. exact (Hn S).
    + split.
      * intros c h. split.
        -- intro X. injection X as Ec Eh. subst c h.
           split; [exact Hn | split; reflexivity].
        -- intros [_ [Ec Eh]]. subst c h. reflexivity.
      * intros s h. split.
        -- intro X. discriminate X.
        -- intros [S _]. exfalso. exact (Hn S).
Qed.
