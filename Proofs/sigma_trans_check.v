(* Proofs for piece sigma-trans-check. Statements: Spec/sigma_trans_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix sct_) are above the proofs. Reuses the proved
   boolean-equality lemmas of Proofs.base_transform_shape (bt_ prefix).
   No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.base_transform_shape
  Spec.base_diverge_guard Spec.base_decide Spec.base_collage
  Spec.sigma_tables Spec.sigma_trans Spec.sigma_trans_check.
From CqlCoq Require Import Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* schema_equalsb computes schema_equals.                              *)
(* ------------------------------------------------------------------ *)

Lemma sct_schema_equalsb_correct : schema_equalsb_correct.
Proof.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S1 S2.
  unfold schema_equalsb, schema_equals.
  rewrite !andb_true_iff.
  rewrite (bt_same_elemsb_iff En_eq_dec).
  assert (H1 : forall a b : En * En,
            pair_eqb (dec_eqb En_eq_dec) (dec_eqb En_eq_dec) a b = true <-> a = b).
  { intros a b. apply bt_pair_eqb_iff; exact (bt_dec_eqb_iff En_eq_dec). }
  assert (H2 : forall a b : En * Ty,
            pair_eqb (dec_eqb En_eq_dec) (dec_eqb Ty_eq_dec) a b = true <-> a = b).
  { intros a b. apply bt_pair_eqb_iff; [exact (bt_dec_eqb_iff En_eq_dec) | exact (bt_dec_eqb_iff Ty_eq_dec)]. }
  rewrite (bt_same_mapb_gen Fk_eq_dec _ H1), (bt_same_mapb_gen Att_eq_dec _ H2),
    (bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  assert (H3 : list_eqb (sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec Obj_eq_dec) (sch_eqs S1) (sch_eqs S2) = true
               <-> sch_eqs S1 = sch_eqs S2).
  { apply bt_list_eqb_iff. intros a b.
    exact (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
             Att_eq_dec Obj_eq_dec a b). }
  rewrite H3.
  tauto.
Qed.

Definition schema_equalsb_correct_proof : schema_equalsb_correct :=
  sct_schema_equalsb_correct.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma sct_sigma_trans_check_correct : sigma_trans_check_correct.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XM XH M h.
  cbv zeta.
  unfold sigma_trans_check.
  destruct (Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec XM XH) eqn:E1.
  - pose proof (proj1 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec
                  OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XM XH) E1) as HP.
    destruct (schema_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec Obj_eq_dec (Spec.base_mapping.map_src M)
                (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))) eqn:E2.
    + pose proof (proj1 (sct_schema_equalsb_correct V Ty En1 Sym Fk1 Att1 Obj V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                  (Spec.base_mapping.map_src M)
                  (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))) E2) as HQ.
      simpl.
      split.
      * split.
        -- intros _. split; assumption.
        -- intros _. reflexivity.
      * split.
        -- intros d x. split.
           ++ discriminate.
           ++ intros [NP _]. exfalso. exact (NP HP).
        -- intros s x. split.
           ++ discriminate.
           ++ intros [_ [NQ _]]. exfalso. exact (NQ HQ).
    + assert (NQ : ~ schema_equals (Spec.base_mapping.map_src M)
                       (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))).
      { intro HQ.
        pose proof (proj2 (sct_schema_equalsb_correct V Ty En1 Sym Fk1 Att1 Obj V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                  (Spec.base_mapping.map_src M)
                  (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))) HQ) as H'.
        rewrite H' in E2. discriminate. }
      simpl.
      split.
      * split.
        -- discriminate.
        -- intros [_ HQ']. exfalso. exact (NQ HQ').
      * split.
        -- intros d x. split.
           ++ discriminate.
           ++ intros [NP _]. exfalso. exact (NP HP).
        -- intros s x. split.
           ++ intro H. inversion H; subst. split; [exact HP | split; [exact NQ | split; reflexivity]].
           ++ intros [_ [_ [Hs Hx']]]. subst. reflexivity.
  - assert (NP : ~ Spec.base_transform_shape.sch_xp_same XM XH).
    { intro HP.
      pose proof (proj2 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec
                  OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XM XH) HP) as H'.
      rewrite H' in E1. discriminate. }
    simpl.
    split.
    + split.
      * discriminate.
      * intros [HP' _]. exfalso. exact (NP HP').
    + split.
      * intros d x. split.
        -- intro H. inversion H; subst. split; [exact NP | split; reflexivity].
        -- intros [_ [Hd Hx']]. subst. reflexivity.
      * intros s x. split.
        -- discriminate.
        -- intros [HP' _]. exfalso. exact (NP HP').
Qed.

Definition sigma_trans_check_correct_proof : sigma_trans_check_correct :=
  sct_sigma_trans_check_correct.

(* ------------------------------------------------------------------ *)
(* The check looks only at the source instance of the transform.       *)
(* ------------------------------------------------------------------ *)

Lemma sct_sigma_trans_check_src_only : sigma_trans_check_src_only.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XM XH M h h' Hsrc.
  unfold sigma_trans_check.
  rewrite Hsrc.
  reflexivity.
Qed.

Definition sigma_trans_check_src_only_proof : sigma_trans_check_src_only :=
  sct_sigma_trans_check_src_only.

(* ------------------------------------------------------------------ *)
(* sigma_trans_checked: the check first, then sigma_trans.             *)
(* ------------------------------------------------------------------ *)

Lemma sct_sigma_trans_checked_spec : sigma_trans_checked_spec.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 XM XH M h.
  cbv zeta.
  unfold sigma_trans_checked.
  destruct (sigma_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Obj_eq_dec XM XH M h) as [|d x|s x] eqn:Ec.
  - destruct (Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h) as [o|w] eqn:Es.
    + (* accepted, sigma_trans finished *)
      simpl.
      split.
      * intros o'. split.
        -- intro H. inversion H; subst. split; reflexivity.
        -- intros [_ H]. inversion H; subst. reflexivity.
      * split.
        -- intros w. split; [intro H; inversion H | intros [_ H]; inversion H].
        -- split.
           ++ intros d' x'. split; (intro H; inversion H).
           ++ intros S' x'. split; (intro H; inversion H).
    + (* accepted, sigma_trans stopped *)
      simpl.
      split.
      * intros o'. split; [intro H; inversion H | intros [_ H]; inversion H].
      * split.
        -- intros w'. split.
           ++ intro H. inversion H; subst. split; reflexivity.
           ++ intros [_ H]. inversion H; subst. reflexivity.
        -- split.
           ++ intros d' x'. split; (intro H; inversion H).
           ++ intros S' x'. split; (intro H; inversion H).
  - (* refused at typing: sigma_trans is not consulted *)
    simpl.
    split.
    + intros o. split; [intro H; inversion H | intros [H _]; inversion H].
    + split.
      * intros w. split; [intro H; inversion H | intros [H _]; inversion H].
      * split.
        -- intros d' x'. split.
           ++ intro H. inversion H; subst. reflexivity.
           ++ intro H. inversion H; subst. reflexivity.
        -- intros S x'. split; (intro H; inversion H).
  - (* refused at evaluation: sigma_trans is not consulted *)
    simpl.
    split.
    + intros o. split; [intro H; inversion H | intros [H _]; inversion H].
    + split.
      * intros w. split; [intro H; inversion H | intros [H _]; inversion H].
      * split.
        -- intros d' x'. split; (intro H; inversion H).
        -- intros S' x'. split.
           ++ intro H. inversion H; subst. reflexivity.
           ++ intro H. inversion H; subst. reflexivity.
Qed.

Definition sigma_trans_checked_spec_proof : sigma_trans_checked_spec :=
  sct_sigma_trans_checked_spec.
