(* Proofs for piece eval-trans-check. Statements: Spec/eval_trans_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Reuses the proved lemmas of Proofs.base_transform_shape
   (sch_xp_sameb_correct_proof) and Proofs.base_map_comp
   (sch_equalsb_correct_proof). No axioms. *)

From Stdlib Require Import Bool.
From CqlCoq Require Import Spec.eval_trans_check.
From CqlCoq Require Spec.base_transform_shape Spec.base_map_comp
  Spec.base_instance Spec.base_transform Spec.rel_query Spec.eval_trans.
From CqlCoq Require Proofs.base_transform_shape Proofs.base_map_comp.

(* ------------------------------------------------------------------ *)
(* Helper: the boolean equality of a decision is correct.              *)
(* ------------------------------------------------------------------ *)

Lemma etc_dec_eqb_iff {A : Type} (d : forall x y : A, {x = y} + {x <> y})
    (x y : A) :
  Spec.base_transform_shape.dec_eqb d x y = true <-> x = y.
Proof.
  unfold Spec.base_transform_shape.dec_eqb.
  destruct (d x y) as [e | n].
  - split; [ intros _; exact e | intros _; reflexivity ].
  - split; [ intro H; discriminate H | intro H; contradiction ].
Qed.

(* ------------------------------------------------------------------ *)
(* sch_wx_sameb_correct                                                 *)
(* ------------------------------------------------------------------ *)

Definition sch_wx_sameb_correct_proof : sch_wx_sameb_correct.
Proof.
  unfold sch_wx_sameb_correct.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec a b.
  destruct a as [n1 | x1 | o1]; destruct b as [n2 | x2 | o2];
    unfold sch_wx_sameb, sch_wx_same.
  - (* name, name *)
    exact (etc_dec_eqb_iff NM_eq_dec n1 n2).
  - (* name, literal *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* name, other *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* literal, name *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* literal, literal *)
    exact (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
             TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
             NM_eq_dec RT_eq_dec x1 x2).
  - (* literal, other *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* other, name *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* other, literal *)
    split; [ intro H; discriminate H | intro H; contradiction ].
  - (* other, other *)
    exact (etc_dec_eqb_iff OX_eq_dec o1 o2).
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_check_spec                                                *)
(* ------------------------------------------------------------------ *)

(* Case order after `destruct E1; destruct E2`: (E1,E2) = (t,t), (t,f),
   (f,t), (f,f). E1 is test 2 (sch_equalsb), E2 is test 1 (sch_wx_sameb). *)
Definition eval_trans_check_spec_proof : eval_trans_check_spec.
Proof.
  unfold eval_trans_check_spec.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XH XQ IH Q h.
  cbv zeta.
  unfold eval_trans_check, eval_trans_value_check.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.rel_query.q_src Q)) as Hc.
  pose proof (sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XH XQ) as Hw.
  destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
              Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
              (Spec.rel_query.q_src Q)) eqn:E1;
  destruct (sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XH XQ) eqn:E2;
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
(* eval_trans_check_names_not_resolved                                  *)
(* ------------------------------------------------------------------ *)

Definition eval_trans_check_names_not_resolved_proof :
    eval_trans_check_names_not_resolved.
Proof.
  unfold eval_trans_check_names_not_resolved.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    n XQ IH Q h Hne.
  unfold eval_trans_check.
  pose proof (sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec (wx_var n) XQ) as Hw.
  destruct (sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec (wx_var n) XQ) eqn:E.
  - exfalso.
    pose proof (proj1 Hw eq_refl) as S.
    destruct XQ as [m | x | o]; cbn in S.
    + subst m. apply Hne. reflexivity.
    + contradiction.
    + contradiction.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_check_src_only                                            *)
(* ------------------------------------------------------------------ *)

Definition eval_trans_check_src_only_proof : eval_trans_check_src_only.
Proof.
  unfold eval_trans_check_src_only.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Gen2' Sk2' Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XH XQ IH Q h h' Hsrc.
  unfold eval_trans_check, eval_trans_value_check.
  rewrite Hsrc.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_with_check_spec                                           *)
(* ------------------------------------------------------------------ *)

(* Case order as in eval_trans_check_spec: (E1,E2) = (t,t), (t,f), (f,t),
   (f,f). *)
Definition eval_trans_with_check_spec_proof : eval_trans_with_check_spec.
Proof.
  unfold eval_trans_with_check_spec.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
    XH XQ IH Q h T1 A1 q1 T2 A2 q2.
  cbv zeta.
  unfold eval_trans_with_check, eval_trans_check, eval_trans_value_check.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.rel_query.q_src Q)) as Hc.
  pose proof (sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec XH XQ) as Hw.
  destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
              Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
              (Spec.rel_query.q_src Q)) eqn:E1;
  destruct (sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec OX_eq_dec XH XQ) eqn:E2;
  rewrite ?E1 in Hc; rewrite ?E2 in Hw; cbn.
  - (* t,t: both pass, the checked evaluation runs *)
    refine (conj _ (conj _ _)).
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ H. exfalso. apply H. exact (proj1 Hc eq_refl).
    + intros _ _. reflexivity.
  - (* t,f: type refusal *)
    refine (conj _ (conj _ _)).
    + intros _. reflexivity.
    + intro H. discriminate (proj2 Hw H).
    + intro H. discriminate (proj2 Hw H).
  - (* f,t: evaluation refusal *)
    refine (conj _ (conj _ _)).
    + intro H. exfalso. apply H. exact (proj1 Hw eq_refl).
    + intros _ _. reflexivity.
    + intros _ H. discriminate (proj2 Hc H).
  - (* f,f: both refuse; the type refusal comes first *)
    refine (conj _ (conj _ _)).
    + intros _. reflexivity.
    + intro H. discriminate (proj2 Hw H).
    + intro H. discriminate (proj2 Hw H).
Qed.

