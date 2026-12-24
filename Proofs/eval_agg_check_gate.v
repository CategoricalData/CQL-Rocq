(* Proofs for the two propositions agc_gate and agc_switch of
   Spec/eval_agg_check.v (piece eval-agg-check).
   agc_gate: with allow_aggregation_unsafe false, an aggregating query
   is refused by the gate (age_gate).
   agc_switch: dont_validate_unsafe on gives never agc_ok; off gives
   never agc_skipped.
   No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_agg_query Spec.eval_agg_check.

(* A query with a nonempty list of aggregate clauses has hasAgg true:
   its return clauses end with those aggregates, as inr entries. *)
Lemma agc_has_agg_of_aggs
  (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type)
  (A : Spec.eval_agg_query.agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  Spec.eval_agg_query.aq_aggs A <> [] ->
  Spec.eval_agg_query.aq_has_agg A = true.
Proof.
  intros H.
  unfold Spec.eval_agg_query.aq_has_agg, Spec.eval_agg_query.aq_ret_clauses.
  rewrite existsb_app. apply orb_true_iff. right.
  destruct (Spec.eval_agg_query.aq_aggs A) as [|p l] eqn:E.
  - exfalso. apply H. reflexivity.
  - simpl. reflexivity.
Qed.

Lemma agc_gate_step : Spec.eval_agg_check.agc_gate.
Proof.
  unfold Spec.eval_agg_check.agc_gate, Spec.eval_agg_check.agc_gate_prop.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
         src_java_tys dst_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.
  intros remove fk_dv q_dv A Hne.
  assert (Hh : Spec.eval_agg_query.aq_has_agg A = true)
    by (apply agc_has_agg_of_aggs; exact Hne).
  unfold Spec.eval_agg_check.eval_agg_check.
  rewrite Hh.
  reflexivity.
Qed.

Lemma agc_switch_step : Spec.eval_agg_check.agc_switch.
Proof.
  unfold Spec.eval_agg_check.agc_switch, Spec.eval_agg_check.agc_switch_prop.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
         src_java_tys dst_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.
  intros allow_agg remove fk_dv A.
  split.
  - unfold Spec.eval_agg_check.eval_agg_check.
    repeat match goal with
    | |- context [ match ?e with _ => _ end ] => destruct e eqn:?
    end;
    intro H; discriminate H.
  - unfold Spec.eval_agg_check.eval_agg_check.
    repeat match goal with
    | |- context [ match ?e with _ => _ end ] => destruct e eqn:?
    end;
    intro H; discriminate H.
Qed.

Definition agc_gate_proof : Spec.eval_agg_check.agc_gate := agc_gate_step.
Definition agc_switch_proof : Spec.eval_agg_check.agc_switch := agc_switch_step.
