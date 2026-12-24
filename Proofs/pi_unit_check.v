(* Proofs for piece pi-unit-check. Statements: Spec/pi_unit_check.v.
   For each proposition <thm>, a closed proof <thm>_proof.
   Reuses the proved comparison lemmas of Proofs.sigma_check
   (sch_rx_sameb_correct_proof) and Proofs.base_map_comp
   (sch_equalsb_correct_proof). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.pi_unit_check.
From CqlCoq Require Proofs.sigma_check Proofs.base_map_comp.

(* ------------------------------------------------------------------ *)
(* pi_unit_check: the two tests, case by case.                          *)
(* ------------------------------------------------------------------ *)

Lemma puc_check_spec : pi_unit_check_spec.
Proof.
  unfold pi_unit_check_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    java_tys obj_test TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec XT XJ M JP Hw1 Hw2 Hw3.
  cbv zeta.
  unfold pi_unit_check.
  pose proof (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                OX_eq_dec XT XJ) as H1.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Obj_eq_dec (Spec.base_mapping.map_dst M) (Spec.base_instance.inst_sch JP))
    as H2.
  destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
              NM_eq_dec RT_eq_dec OX_eq_dec XT XJ) eqn:E1.
  - destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst M)
                (Spec.base_instance.inst_sch JP)) eqn:E2.
    + (* both tests pass *)
      cbn.
      split; [| split].
      * intro Hn. exfalso. apply Hn. exact (proj1 H1 eq_refl).
      * intros _ Hne. exfalso. apply Hne. exact (proj1 H2 eq_refl).
      * intros _ _. reflexivity.
    + (* test 2 refuses *)
      cbn.
      split; [| split].
      * intro Hn. exfalso. apply Hn. exact (proj1 H1 eq_refl).
      * intros _ _. reflexivity.
      * intros _ He. discriminate (proj2 H2 He).
  - (* test 1 refuses *)
    cbn.
    split; [| split].
    + intros _. reflexivity.
    + intros Hs. discriminate (proj2 H1 Hs).
    + intros Hs. discriminate (proj2 H1 Hs).
Qed.

Definition pi_unit_check_spec_proof : pi_unit_check_spec := puc_check_spec.

(* ------------------------------------------------------------------ *)
(* pi_unit_checked: the check in front of pi_unit.                      *)
(* ------------------------------------------------------------------ *)

Lemma puc_checked_spec : pi_unit_checked_spec.
Proof.
  unfold pi_unit_checked_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    java_tys obj_test cls_enum TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    dJ dK dY fuel size XT XJ M JP Hw1 Hw2 Hw3.
  cbv zeta.
  unfold pi_unit_checked.
  destruct (@Spec.pi_unit_check.pi_unit_check TE IM OK OV NM RT OX V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 GenJ SkJ Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
              NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XJ M JP) eqn:Ec.
  (* one case per answer of pi_unit_check: pucr_ok, pucr_type_refused,
     pucr_eval_refused. A mismatched constructor is a contradiction; the
     accepted case reduces to pi_unit itself. *)
  all: (cbn; split; [| split]; intros; first [congruence | reflexivity]).
Qed.

Definition pi_unit_checked_spec_proof : pi_unit_checked_spec := puc_checked_spec.
