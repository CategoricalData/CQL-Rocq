(* Proofs for piece sigma-check. Statements: Spec/sigma_check.v.
   For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix sck_) are above the proofs. Reuses the proved
   lemmas of Proofs.base_transform_shape (bt_ prefix: bt_sch_xp_sameb_correct,
   bt_dec_eqb_iff). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_transform_shape Spec.sigma_pres Spec.sigma_check.
From CqlCoq Require Import Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* sch_rx_sameb decides sch_rx_same.                                   *)
(* ------------------------------------------------------------------ *)

Lemma sck_sch_rx_sameb_correct : sch_rx_sameb_correct.
Proof.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec a b.
  destruct a as [x1|o1], b as [x2|o2].
  - cbn [sch_rx_sameb sch_rx_same].
    exact (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
             OV_eq_dec NM_eq_dec RT_eq_dec x1 x2).
  - cbn [sch_rx_sameb sch_rx_same].
    split; [intro H; discriminate H | intros []].
  - cbn [sch_rx_sameb sch_rx_same].
    split; [intro H; discriminate H | intros []].
  - cbn [sch_rx_sameb sch_rx_same].
    exact (bt_dec_eqb_iff OX_eq_dec o1 o2).
Qed.

Definition sch_rx_sameb_correct_proof : sch_rx_sameb_correct :=
  sck_sch_rx_sameb_correct.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma sck_sigma_check_correct : sigma_check_correct.
Proof.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XF XI.
  unfold sigma_check.
  destruct (sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XF XI) eqn:E.
  - pose proof (proj1 (sck_sch_rx_sameb_correct TE IM OK OV NM RT OX TE_eq_dec
                  IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) E)
      as HP.
    simpl.
    split.
    + split.
      * intros _. exact HP.
      * intros _. reflexivity.
    + intros d h. split.
      * intro H. discriminate H.
      * intros [NP _]. exfalso. exact (NP HP).
  - assert (NP : ~ sch_rx_same XF XI).
    { intro HP.
      pose proof (proj2 (sck_sch_rx_sameb_correct TE IM OK OV NM RT OX TE_eq_dec
                    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) HP)
        as H'.
      rewrite H' in E. discriminate E. }
    simpl.
    split.
    + split.
      * intro H. discriminate H.
      * intro HP. exfalso. exact (NP HP).
    + intros d h. split.
      * intro H. injection H as E1 E2.
        split; [exact NP | split; [exact (eq_sym E1) | exact (eq_sym E2)]].
      * intros [_ [Ed Eh]]. subst. reflexivity.
Qed.

Definition sigma_check_correct_proof : sigma_check_correct :=
  sck_sigma_check_correct.

(* ------------------------------------------------------------------ *)
(* sigma_checked: the check first, then sigma_pres.                    *)
(* ------------------------------------------------------------------ *)

Lemma sck_sigma_checked_spec : sigma_checked_spec.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I XF XI.
  unfold sigma_checked, sigma_check.
  destruct (sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XF XI) eqn:E.
  - pose proof (proj1 (sck_sch_rx_sameb_correct TE IM OK OV NM RT OX TE_eq_dec
                  IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) E)
      as HS.
    simpl.
    destruct (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I)
      as [J0|e0] eqn:EP.
    + (* sigma_pres accepted *)
      split.
      * intro J. split.
        -- intro H. injection H as H'.
           split; [exact HS | subst; reflexivity].
        -- intros [_ H]. injection H as H'. subst. reflexivity.
      * split.
        -- intro e. split.
           ++ intro H. discriminate H.
           ++ intros [_ H]. discriminate H.
        -- intros d h. split.
           ++ intro H. discriminate H.
           ++ intros [NP _]. exfalso. exact (NP HS).
    + (* sigma_pres refused *)
      split.
      * intro J. split.
        -- intro H. discriminate H.
        -- intros [_ H]. discriminate H.
      * split.
        -- intro e. split.
           ++ intro H. injection H as H'.
              split; [exact HS | subst; reflexivity].
           ++ intros [_ H]. injection H as H'. subst. reflexivity.
        -- intros d h. split.
           ++ intro H. discriminate H.
           ++ intros [NP _]. exfalso. exact (NP HS).
  - (* the schema expressions differ: refused before sigma_pres *)
    assert (NP : ~ sch_rx_same XF XI).
    { intro HP.
      pose proof (proj2 (sck_sch_rx_sameb_correct TE IM OK OV NM RT OX TE_eq_dec
                    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) HP)
        as H'.
      rewrite H' in E. discriminate E. }
    simpl.
    split.
    + intro J. split.
      * intro H. discriminate H.
      * intros [HP _]. exfalso. exact (NP HP).
    + split.
      * intro e. split.
        -- intro H. discriminate H.
        -- intros [HP _]. exfalso. exact (NP HP).
      * intros d h. split.
        -- intro H. injection H as E1 E2.
           split; [exact NP | split; [exact (eq_sym E1) | exact (eq_sym E2)]].
        -- intros [_ [Ed Eh]]. subst. reflexivity.
Qed.

Definition sigma_checked_spec_proof : sigma_checked_spec :=
  sck_sigma_checked_spec.
