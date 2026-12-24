(* Proofs for piece eval-trans-dst-check. Statements: Spec/eval_trans_dst_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Reuses the proved lemmas of Proofs.eval_trans_check (sch_wx_sameb_correct_proof)
   and Proofs.base_map_comp (sch_equalsb_correct_proof). No axioms. *)

From Stdlib Require Import List Bool.
From CqlCoq Require Import Spec.eval_trans_dst_check.
From CqlCoq Require Spec.base_map_comp Spec.base_transform_shape Spec.eval_inst
  Spec.eval_trans Spec.eval_trans_check Spec.base_transform Spec.base_instance
  Spec.rel_query Spec.base_typeside.
From CqlCoq Require Proofs.base_map_comp Proofs.eval_trans_check.

(* ------------------------------------------------------------------ *)
(* Helpers: symmetry of the parts of Schema.equals.                     *)
(* ------------------------------------------------------------------ *)

Lemma etdc_same_elems_sym {K : Type} (l1 l2 : list K) :
  Spec.base_transform_shape.same_elems l1 l2 ->
  Spec.base_transform_shape.same_elems l2 l1.
Proof.
  unfold Spec.base_transform_shape.same_elems.
  intros H x. destruct (H x) as [A B]. split; assumption.
Qed.

Lemma etdc_same_map_sym {K X : Type} (l1 l2 : list (K * X)) :
  Spec.base_transform_shape.same_map l1 l2 ->
  Spec.base_transform_shape.same_map l2 l1.
Proof.
  unfold Spec.base_transform_shape.same_map.
  intros H k v. destruct (H k v) as [A B]. split; assumption.
Qed.

Lemma etdc_ts_eq_same_sym V Ty Sym Obj
    (e1 e2 : Spec.base_typeside.ts_eq V Ty Sym Obj) :
  Spec.base_transform_shape.ts_eq_same e1 e2 ->
  Spec.base_transform_shape.ts_eq_same e2 e1.
Proof.
  unfold Spec.base_transform_shape.ts_eq_same.
  intros [M [L R]].
  split; [ exact (etdc_same_map_sym _ _ M) | split; symmetry; assumption ].
Qed.

(* ------------------------------------------------------------------ *)
(* sch_equals_sym_for_line74                                            *)
(* ------------------------------------------------------------------ *)

Definition sch_equals_sym_for_line74_proof : sch_equals_sym_for_line74.
Proof.
  unfold sch_equals_sym_for_line74.
  intros V Ty En Sym Fk Att Obj S1 S2 H.
  unfold Spec.base_map_comp.sch_equals in H |- *.
  destruct H as [H1 [H2 [H3 [H4 H5]]]].
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - exact (etdc_same_elems_sym _ _ H1).
  - exact (etdc_same_map_sym _ _ H2).
  - exact (etdc_same_map_sym _ _ H3).
  - unfold Spec.base_transform_shape.ts_same, Spec.base_transform_shape.ts_eqs_same
      in H4 |- *.
    destruct H4 as [[E1 E2] [M S]].
    refine (conj _ (conj _ _)).
    + split.
      * intros x Hx. destruct (E2 x Hx) as [y [Hy Hxy]].
        exists y. split; [ exact Hy | exact (etdc_ts_eq_same_sym _ _ _ _ _ _ Hxy) ].
      * intros x Hx. destruct (E1 x Hx) as [y [Hy Hxy]].
        exists y. split; [ exact Hy | exact (etdc_ts_eq_same_sym _ _ _ _ _ _ Hxy) ].
    + exact (etdc_same_map_sym _ _ M).
    + exact (etdc_same_elems_sym _ _ S).
  - symmetry. exact H5.
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_dst_value_check_spec                                      *)
(* ------------------------------------------------------------------ *)

Definition eval_trans_dst_value_check_spec_proof : eval_trans_dst_value_check_spec.
Proof.
  unfold eval_trans_dst_value_check_spec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec Q h.
  cbv zeta.
  unfold eval_trans_dst_value_check.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.rel_query.q_src Q)
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))) as Hc.
  destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.rel_query.q_src Q)
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))) eqn:E.
  - split.
    + intros _. reflexivity.
    + intro H. exfalso. apply H. apply (proj1 Hc).
      first [ reflexivity | exact E ].
  - split.
    + intro H. exfalso.
      pose proof (proj2 Hc H) as Hb. congruence.
    + intros _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_dst_checked_spec                                          *)
(* ------------------------------------------------------------------ *)

Definition eval_trans_dst_checked_spec_proof : eval_trans_dst_checked_spec.
Proof.
  unfold eval_trans_dst_checked_spec.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec Cls java_tys obj_test XH XQ IH Q h T1 A1 q1 T2 A2 q2.
  cbv zeta.
  unfold eval_trans_dst_checked, Spec.eval_trans_check.eval_trans_with_check,
    Spec.eval_trans_check.eval_trans_check, Spec.eval_trans_check.eval_trans_value_check,
    eval_trans_dst_value_check.
  pose proof (Proofs.eval_trans_check.sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec XH XQ) as Hsw.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.rel_query.q_src Q)) as Hse.
  pose proof (Proofs.base_map_comp.sch_equalsb_correct_proof
    V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    (Spec.rel_query.q_src Q)
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))) as Hsd.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - (* 1. not the same expressions: type refusal *)
    intro Hn.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
    + exfalso. apply Hn. apply (proj1 Hsw).
      first [ reflexivity | exact Ew ].
    + simpl. reflexivity.
  - (* 2. same expressions, test 2 refuses *)
    intros Hs Hne.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
    + destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec
        (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
        (Spec.rel_query.q_src Q)) eqn:Ee.
      * exfalso. apply Hne. apply (proj1 Hse).
        first [ reflexivity | exact Ee ].
      * simpl. reflexivity.
    + exfalso. pose proof (proj2 Hsw Hs) as Hb. congruence.
  - (* 3. test 2 passes, eval_Q(I1) stops *)
    intros why Hs Hq He.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
    + destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec
        (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
        (Spec.rel_query.q_src Q)) eqn:Ee.
      * rewrite He. simpl. reflexivity.
      * exfalso. pose proof (proj2 Hse Hq) as Hb. congruence.
    + exfalso. pose proof (proj2 Hsw Hs) as Hb. congruence.
  - (* 4. test 2 passes, eval_Q(I1) built, line 75 refuses *)
    intros o1 Hs Hq He Hnd.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
    + destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec
        (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
        (Spec.rel_query.q_src Q)) eqn:Ee.
      * rewrite He.
        destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Obj_eq_dec
          (Spec.rel_query.q_src Q)
          (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))) eqn:Ed.
        -- exfalso. apply Hnd. apply (proj1 Hsd).
           first [ reflexivity | exact Ed ].
        -- simpl. reflexivity.
      * exfalso. pose proof (proj2 Hse Hq) as Hb. congruence.
    + exfalso. pose proof (proj2 Hsw Hs) as Hb. congruence.
  - (* 5. both pass, the answer is eval_trans_with_check *)
    intros Hs Hq Hd.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
    + destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec
        (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
        (Spec.rel_query.q_src Q)) eqn:Ee.
      * pose proof (proj2 Hsd Hd) as Ed. rewrite Ed.
        destruct (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          Gen1 Sk1 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
          Q T1 A1 q1) as [o1 | why] eqn:He.
        -- simpl. reflexivity.
        -- unfold Spec.eval_trans.eval_trans_checked, Spec.eval_trans.eval_trans,
             Spec.eval_trans.et_bind, Spec.eval_trans.et_of_src.
           rewrite He. simpl. reflexivity.
      * exfalso. pose proof (proj2 Hse Hq) as Hb. congruence.
    + exfalso. pose proof (proj2 Hsw Hs) as Hb. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* eval_trans_dst_checked_conservative                                  *)
(* ------------------------------------------------------------------ *)

Definition eval_trans_dst_checked_conservative_proof :
    eval_trans_dst_checked_conservative.
Proof.
  unfold eval_trans_dst_checked_conservative.
  intros TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec Cls java_tys obj_test XH XQ IH Q h T1 A1 q1 T2 A2 q2.
  cbv zeta.
  unfold eval_trans_dst_checked, Spec.eval_trans_check.eval_trans_with_check,
    Spec.eval_trans_check.eval_trans_check, Spec.eval_trans_check.eval_trans_value_check,
    eval_trans_dst_value_check.
  destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec XH XQ) eqn:Ew.
  - destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
      (Spec.rel_query.q_src Q)) eqn:Ee.
    + destruct (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen1 Sk1 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Q T1 A1 q1) as [o1 | why] eqn:He.
      * destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Obj_eq_dec
          (Spec.rel_query.q_src Q)
          (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))) eqn:Ed.
        -- simpl. intros _. reflexivity.
        -- simpl. intro H. exfalso. eapply H. reflexivity.
      * intros _.
        unfold Spec.eval_trans.eval_trans_checked, Spec.eval_trans.eval_trans,
          Spec.eval_trans.et_bind, Spec.eval_trans.et_of_src.
        rewrite He. simpl. reflexivity.
    + simpl. intros _. reflexivity.
  - simpl. intros _. reflexivity.
Qed.
