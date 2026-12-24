(* Proofs for piece rel-delta-query-check. Statements: Spec/rel_delta_query_check.v
  . For each proposition <thm> of the spec, a closed proof <thm>_proof.
   Reuses the proved lemma Proofs.eval_trans_check.sch_wx_sameb_correct_proof
   (the computed schema-expression comparison answers exactly sch_wx_same).
   No axioms. *)

From CqlCoq Require Import Spec.rel_delta_query_check.
From CqlCoq Require Spec.eval_trans_check Spec.rel_delta_query.
From CqlCoq Require Proofs.eval_trans_check.

(* ------------------------------------------------------------------ *)
(* rdqc_type_spec                                                       *)
(* ------------------------------------------------------------------ *)

Theorem rdqc_type_spec_proof : Spec.rel_delta_query_check.rdqc_type_spec.
Proof.
  unfold Spec.rel_delta_query_check.rdqc_type_spec.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec tF tQ.
  cbv zeta.
  unfold Spec.rel_delta_query_check.rdqc_type.
  assert (Hw : Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (snd tF) (fst tQ) = true
    <-> Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)).
  { exact (Proofs.eval_trans_check.sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec (snd tF) (fst tQ)). }
  revert Hw.
  destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (snd tF) (fst tQ))
    eqn:E; intro Hw.
  - split.
    + intro H. exfalso. exact (H (proj1 Hw eq_refl)).
    + intro H. reflexivity.
  - split.
    + intro H. reflexivity.
    + intro H. exfalso. discriminate (proj2 Hw H).
Qed.

(* ------------------------------------------------------------------ *)
(* rel_delta_query_check_spec                                           *)
(* ------------------------------------------------------------------ *)

Theorem rel_delta_query_check_spec_proof :
    Spec.rel_delta_query_check.rel_delta_query_check_spec.
Proof.
  unfold Spec.rel_delta_query_check.rel_delta_query_check_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y tF tQ F Q.
  cbv zeta.
  unfold Spec.rel_delta_query_check.rel_delta_query_check,
    Spec.rel_delta_query_check.rdqc_type.
  assert (Hw : Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (snd tF) (fst tQ) = true
    <-> Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)).
  { exact (Proofs.eval_trans_check.sch_wx_sameb_correct_proof
    TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec (snd tF) (fst tQ)). }
  revert Hw.
  destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (snd tF) (fst tQ))
    eqn:E; intro Hw.
  - cbn beta iota.
    split.
    + intro H. exfalso. exact (H (proj1 Hw eq_refl)).
    + intro H. reflexivity.
  - cbn beta iota.
    split.
    + intro H. reflexivity.
    + intro H. exfalso. discriminate (proj2 Hw H).
Qed.

(* ------------------------------------------------------------------ *)
(* rel_delta_query_check_names                                          *)
(* ------------------------------------------------------------------ *)

Theorem rel_delta_query_check_names_proof :
    Spec.rel_delta_query_check.rel_delta_query_check_names.
Proof.
  unfold Spec.rel_delta_query_check.rel_delta_query_check_names.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y sF tQt n XQ F Q.
  cbv zeta.
  split.
  - intro Hne.
    unfold Spec.rel_delta_query_check.rel_delta_query_check,
      Spec.rel_delta_query_check.rdqc_type.
    cbn [fst snd].
    assert (Hw : Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
      OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (Spec.eval_trans_check.wx_var n) XQ
      = true
      <-> Spec.eval_trans_check.sch_wx_same (Spec.eval_trans_check.wx_var n) XQ).
    { exact (Proofs.eval_trans_check.sch_wx_sameb_correct_proof
      TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec (Spec.eval_trans_check.wx_var n) XQ). }
    revert Hw.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
                OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
                (Spec.eval_trans_check.wx_var n) XQ) eqn:E; intro Hw.
    + exfalso.
      pose proof (proj1 Hw eq_refl) as S.
      destruct XQ as [m | x | o]; cbn in S.
      * subst m. apply Hne. reflexivity.
      * contradiction.
      * contradiction.
    + reflexivity.
  - unfold Spec.rel_delta_query_check.rel_delta_query_check,
      Spec.rel_delta_query_check.rdqc_type.
    cbn [fst snd].
    assert (Hw : Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
      OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)
      (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n) = true
      <-> Spec.eval_trans_check.sch_wx_same (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)
            (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)).
    { exact (Proofs.eval_trans_check.sch_wx_sameb_correct_proof
      TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)
      (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)). }
    revert Hw.
    destruct (Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
                OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
                (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)
                (@Spec.eval_trans_check.wx_var TE IM OK OV NM RT OX n)) eqn:E; intro Hw.
    + reflexivity.
    + exfalso.
      discriminate (proj2 Hw eq_refl).
Qed.
