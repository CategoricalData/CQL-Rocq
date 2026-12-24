(* Proofs for piece pi-counit-check. Statements: Spec/pi_counit_check.v
  . For each proposition <thm>, a proof <thm>_proof.
   The schema-expression comparison (test 1, literal case) is taken from
   Proofs.base_transform_shape (sch_xp_sameb_correct_proof); the equality
   on names and other forms from its bt_dec_eqb_iff; the schema-level
   test 2 from Proofs.sd_counit_check (counit_sch_eval_sameb_correct_proof).
   No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.pi_counit_check Proofs.base_transform_shape
  Proofs.sd_counit_check.

(* ------------------------------------------------------------------ *)
(* Test 1, computed comparison.                                        *)
(* ------------------------------------------------------------------ *)

Theorem sch_ux_sameb_correct_proof : Spec.pi_counit_check.sch_ux_sameb_correct.
Proof.
  unfold Spec.pi_counit_check.sch_ux_sameb_correct.
  intros TE IM OK OV NM RT SN OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec a b.
  destruct a as [n1|x1|o1], b as [n2|x2|o2];
    unfold Spec.pi_counit_check.sch_ux_same,
           Spec.pi_counit_check.sch_ux_sameb; cbn.
  - exact (Proofs.base_transform_shape.bt_dec_eqb_iff SN_eq_dec n1 n2).
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intro H; discriminate H | intro H; contradiction].
  - exact (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
             TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
             NM_eq_dec RT_eq_dec x1 x2).
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intro H; discriminate H | intro H; contradiction].
  - split; [intro H; discriminate H | intro H; contradiction].
  - exact (Proofs.base_transform_shape.bt_dec_eqb_iff OX_eq_dec o1 o2).
Qed.

(* ------------------------------------------------------------------ *)
(* Test 1: acceptance and refusal.                                     *)
(* ------------------------------------------------------------------ *)

Theorem pi_counit_check_correct_proof :
  Spec.pi_counit_check.pi_counit_check_correct.
Proof.
  unfold Spec.pi_counit_check.pi_counit_check_correct.
  intros TE IM OK OV NM RT SN OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec XF XI.
  pose proof (sch_ux_sameb_correct_proof TE IM OK OV NM RT SN OX TE_eq_dec
    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec
    XF XI) as Hc.
  cbv zeta.
  unfold Spec.pi_counit_check.pi_counit_check.
  destruct (Spec.pi_counit_check.sch_ux_sameb TE IM OK OV NM RT SN OX TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec XF XI) eqn:Hb;
    cbn.
  - pose proof (proj1 Hc eq_refl) as Hs.
    split.
    + split; [intros _; exact Hs | intros _; reflexivity].
    + intros s h. split.
      * intro H; discriminate H.
      * intros [Hn _]. exfalso. apply Hn. exact Hs.
  - assert (Hn : ~ Spec.pi_counit_check.sch_ux_same TE IM OK OV NM RT SN OX XF XI).
    { intro H. pose proof (proj2 Hc H) as H'. congruence. }
    split.
    + split; [intro H; discriminate H | intro H; contradiction].
    + intros s h. split.
      * intro H. injection H as E1 E2.
        split; [exact Hn | split; [symmetry; exact E1 | symmetry; exact E2]].
      * intros [_ [E1 E2]]. subst. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The checked counit: both tests in front of the counit.              *)
(* ------------------------------------------------------------------ *)

Theorem pi_counit_checked_spec_proof :
  Spec.pi_counit_check.pi_counit_checked_spec.
Proof.
  unfold Spec.pi_counit_check.pi_counit_checked_spec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    TE IM OK OV NM RT SN OX java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec
    OX_eq_dec dI dY fuel size XF XI M EM EI JSM JSI IP
    Hwf1 Hwf2 Hwf3.
  cbv zeta.
  unfold Spec.pi_counit_check.pi_counit_checked.
  pose proof (sch_ux_sameb_correct_proof TE IM OK OV NM RT SN OX TE_eq_dec
    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec
    XF XI) as Hc.
  unfold Spec.pi_counit_check.pi_counit_check.
  destruct (Spec.pi_counit_check.sch_ux_sameb TE IM OK OV NM RT SN OX TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec XF XI) eqn:Hb;
    cbn.
  - (* test 1 passes *)
    pose proof (proj1 Hc eq_refl) as Hs.
    destruct (Spec.sd_counit_check.counit_sch_eval_sameb V_eq_dec Ty_eq_dec
                En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                (Spec.base_mapping.map_src M) EM JSM
                (Spec.base_instance.inst_sch IP) EI JSI) eqn:He; cbn.
    + (* test 2 passes: the counit runs *)
      pose proof (proj1 (counit_sch_eval_sameb_correct_proof V Ty En1 Sym Fk1
                    Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                    (Spec.base_mapping.map_src M) (Spec.base_instance.inst_sch IP)
                    EM EI JSM JSI) He) as Hev.
      split; [| split].
      * intro r. split.
        -- intro H. injection H as E.
           split; [exact Hs | split; [exact Hev | symmetry; exact E]].
        -- intros [_ [_ E]]. subst. reflexivity.
      * intros s h. split.
        -- intro H. discriminate H.
        -- intros [Hn _]. exfalso. apply Hn. exact Hs.
      * intros s h. split.
        -- intro H. discriminate H.
        -- intros [_ [Hn _]]. exfalso. apply Hn. exact Hev.
    + (* test 2 refuses *)
      assert (Hnev : ~ Spec.sd_counit_check.counit_sch_eval_same
                  (Spec.base_mapping.map_src M) EM JSM
                  (Spec.base_instance.inst_sch IP) EI JSI).
      { intro H.
        pose proof (proj2 (counit_sch_eval_sameb_correct_proof V Ty En1 Sym Fk1
                    Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                    (Spec.base_mapping.map_src M) (Spec.base_instance.inst_sch IP)
                    EM EI JSM JSI) H) as H'.
        congruence. }
      split; [| split].
      * intro r. split.
        -- intro H. discriminate H.
        -- intros [_ [Hev _]]. exfalso. apply Hnev. exact Hev.
      * intros s h. split.
        -- intro H. discriminate H.
        -- intros [Hn _]. exfalso. apply Hn. exact Hs.
      * intros s h. split.
        -- intro H. injection H as E1 E2.
           split; [exact Hs | split; [exact Hnev |
             split; [symmetry; exact E1 | symmetry; exact E2]]].
        -- intros [_ [_ [E1 E2]]]. subst. reflexivity.
  - (* test 1 refuses *)
    assert (Hn : ~ Spec.pi_counit_check.sch_ux_same TE IM OK OV NM RT SN OX XF XI).
    { intro H. pose proof (proj2 Hc H) as H'. congruence. }
    split; [| split].
    + intro r. split.
      * intro H. discriminate H.
      * intros [Hs _]. exfalso. apply Hn. exact Hs.
    + intros s h. split.
      * intro H. injection H as E1 E2.
        split; [exact Hn | split; [symmetry; exact E1 | symmetry; exact E2]].
      * intros [_ [E1 E2]]. subst. reflexivity.
    + intros s h. split.
      * intro H. discriminate H.
      * intros [Hs _]. exfalso. apply Hn. exact Hs.
Qed.
