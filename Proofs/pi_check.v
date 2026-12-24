(* Proofs for piece pi-check. Statements: Spec/pi_check.v.
   For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix pck_) are above the proofs. Reuses the proved
   lemma Proofs.sigma_check.sch_rx_sameb_correct_proof (the check's
   comparison decides sch_rx_same). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.pi_check Spec.pi_inst Spec.sigma_check.
From CqlCoq Require Import Proofs.sigma_check.

(* ------------------------------------------------------------------ *)
(* pi_check accepts exactly when the schema expressions are the same.  *)
(* ------------------------------------------------------------------ *)

Lemma pck_pi_check_correct : pi_check_correct.
Proof.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XF XI.
  unfold pi_check.
  destruct (sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XF XI) eqn:E.
  - pose proof (proj1 (sch_rx_sameb_correct_proof TE IM OK OV NM RT OX TE_eq_dec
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
      pose proof (proj2 (sch_rx_sameb_correct_proof TE IM OK OV NM RT OX TE_eq_dec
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

Definition pi_check_correct_proof : pi_check_correct :=
  pck_pi_check_correct.

(* ------------------------------------------------------------------ *)
(* pi_checked: the check first, then pi_inst.                          *)
(* ------------------------------------------------------------------ *)

Lemma pck_pi_checked_spec : pi_checked_spec.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dI dY fuel size M IP XF XI.
  cbv zeta.
  unfold pi_checked, pi_check.
  destruct (sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XF XI) eqn:E.
  - pose proof (proj1 (sch_rx_sameb_correct_proof TE IM OK OV NM RT OX TE_eq_dec
                  IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) E)
      as HS.
    simpl.
    destruct (pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP)
      as [P0|w0] eqn:EP.
    + split.
      * intro P. split.
        -- intro H. injection H as H'. subst. split; [exact HS | reflexivity].
        -- intros [_ H]. injection H as H'. subst. reflexivity.
      * split.
        -- intro w. split.
           ++ intro H. discriminate H.
           ++ intros [_ H]. discriminate H.
        -- intros d h. split.
           ++ intro H. discriminate H.
           ++ intros [NP _]. exfalso. exact (NP HS).
    + split.
      * intro P. split.
        -- intro H. discriminate H.
        -- intros [_ H]. discriminate H.
      * split.
        -- intro w. split.
           ++ intro H. injection H as H'. subst. split; [exact HS | reflexivity].
           ++ intros [_ H]. injection H as H'. subst. reflexivity.
        -- intros d h. split.
           ++ intro H. discriminate H.
           ++ intros [NP _]. exfalso. exact (NP HS).
  - assert (NP : ~ sch_rx_same XF XI).
    { intro HP.
      pose proof (proj2 (sch_rx_sameb_correct_proof TE IM OK OV NM RT OX TE_eq_dec
                    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI) HP)
        as H'.
      rewrite H' in E. discriminate E. }
    simpl.
    split.
    + intro P. split.
      * intro H. discriminate H.
      * intros [HP _]. exfalso. exact (NP HP).
    + split.
      * intro w. split.
        -- intro H. discriminate H.
        -- intros [HP _]. exfalso. exact (NP HP).
      * intros d h. split.
        -- intro H. injection H as E1 E2.
           split; [exact NP | split; [exact (eq_sym E1) | exact (eq_sym E2)]].
        -- intros [_ [Ed Eh]]. subst. reflexivity.
Qed.

Definition pi_checked_spec_proof : pi_checked_spec :=
  pck_pi_checked_spec.
