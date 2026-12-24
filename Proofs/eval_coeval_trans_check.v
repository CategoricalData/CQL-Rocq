(* Proofs for piece eval-coeval-trans-check. Statements:
   Spec/eval_coeval_trans_check.v. For each proposition <thm>,
   a closed proof <thm>_proof. Reuses the proved lemmas
   Proofs.sigma_check.sch_rx_sameb_correct_proof (sch_rx_sameb decides
   sch_rx_same) and Proofs.base_map_comp.sch_equalsb_correct_proof
   (sch_equalsb decides sch_equals). No axioms. *)

From Stdlib Require Import Bool.
From CqlCoq Require Import Spec.eval_coeval_trans_check.
From CqlCoq Require Spec.base_instance Spec.base_transform Spec.rel_query
  Spec.base_map_comp Spec.sigma_check.
From CqlCoq Require Proofs.sigma_check Proofs.base_map_comp.

(* ------------------------------------------------------------------ *)
(* coeval_trans_check_spec                                              *)
(* ------------------------------------------------------------------ *)

(* Case order after `destruct E1; destruct E2`: (E1,E2) = (t,t), (t,f),
   (f,t), (f,f). E1 is test 2 (sch_equalsb), E2 is test 1 (sch_rx_sameb). *)
Definition coeval_trans_check_spec_proof : coeval_trans_check_spec.
Proof.
  unfold coeval_trans_check_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    XH XQ Q h.
  cbv zeta.
  unfold coeval_trans_check, coeval_trans_value_check.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.rel_query.q_dst Q)) as Hc.
  pose proof (Proofs.sigma_check.sch_rx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XH XQ) as Hw.
  destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
              Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
              (Spec.rel_query.q_dst Q)) eqn:E1;
  destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:E2;
  rewrite ?E1 in Hc; rewrite ?E2 in Hw; cbn.
  - (* t,t: both tests pass *)
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + intros _. reflexivity.
    + intro H. exfalso. apply H. exact (proj1 Hc eq_refl).
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ H. exfalso. apply H. exact (proj1 Hc eq_refl).
    + intros _ _. reflexivity.
  - (* t,f: test 2 passes, test 1 refuses *)
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + intros _. reflexivity.
    + intro H. exfalso. apply H. exact (proj1 Hc eq_refl).
    + intros _. reflexivity.
    + intros H _. discriminate (proj2 Hw H).
    + intros H _. discriminate (proj2 Hw H).
  - (* f,t: test 2 refuses, test 1 passes *)
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + intro H. discriminate (proj2 Hc H).
    + intros _. reflexivity.
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ _. reflexivity.
    + intros _ H. discriminate (proj2 Hc H).
  - (* f,f: both refuse *)
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + intro H. discriminate (proj2 Hc H).
    + intros _. reflexivity.
    + intros _. reflexivity.
    + intros H _. discriminate (proj2 Hw H).
    + intros H _. discriminate (proj2 Hw H).
Qed.

(* ------------------------------------------------------------------ *)
(* coeval_trans_check_names_not_resolved                                *)
(* ------------------------------------------------------------------ *)

Definition coeval_trans_check_names_not_resolved_proof :
    coeval_trans_check_names_not_resolved.
Proof.
  unfold coeval_trans_check_names_not_resolved.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    n XQ Q h Hne.
  unfold coeval_trans_check.
  pose proof (Proofs.sigma_check.sch_rx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec (Spec.sigma_check.rx_other n) XQ) as Hw.
  destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
              (Spec.sigma_check.rx_other n) XQ) eqn:E.
  - exfalso.
    pose proof (proj1 Hw eq_refl) as S.
    destruct XQ as [x | o]; cbn in S.
    + contradiction.
    + subst o. apply Hne. reflexivity.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* coeval_trans_check_src_only                                          *)
(* ------------------------------------------------------------------ *)

Definition coeval_trans_check_src_only_proof : coeval_trans_check_src_only.
Proof.
  unfold coeval_trans_check_src_only.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Gen2' Sk2' Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    XH XQ Q h h' Hsrc.
  unfold coeval_trans_check, coeval_trans_value_check.
  rewrite Hsrc.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* coeval_trans_with_check_spec                                         *)
(* ------------------------------------------------------------------ *)

(* Case order as in coeval_trans_check_spec: (E1,E2) = (t,t), (t,f),
   (f,t), (f,f). *)
Definition coeval_trans_with_check_spec_proof : coeval_trans_with_check_spec.
Proof.
  unfold coeval_trans_with_check_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
    XH XQ Q h o fuel reduction fast c1 c2 T1 A1 T2 A2.
  cbv zeta.
  unfold coeval_trans_with_check, coeval_trans_check, coeval_trans_value_check.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.rel_query.q_dst Q)) as Hc.
  pose proof (Proofs.sigma_check.sch_rx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XH XQ) as Hw.
  destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
              Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
              (Spec.rel_query.q_dst Q)) eqn:E1;
  destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:E2;
  rewrite ?E1 in Hc; rewrite ?E2 in Hw; cbn.
  - (* t,t: both pass, the checked evaluation runs *)
    refine (conj _ (conj _ _)).
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ H. exfalso. apply H. exact (proj1 Hc eq_refl).
    + intros _ _. reflexivity.
  - (* t,f: test 1 refuses *)
    refine (conj _ (conj _ _)).
    + intros _. reflexivity.
    + intros H _. discriminate (proj2 Hw H).
    + intros H _. discriminate (proj2 Hw H).
  - (* f,t: test 2 refuses *)
    refine (conj _ (conj _ _)).
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ _. reflexivity.
    + intros _ H. discriminate (proj2 Hc H).
  - (* f,f: test 1 refuses first *)
    refine (conj _ (conj _ _)).
    + intros _. reflexivity.
    + intros H _. discriminate (proj2 Hw H).
    + intros H _. discriminate (proj2 Hw H).
Qed.
