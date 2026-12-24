(* Proofs for piece base-decide-free. Statements: Spec/base_decide_free.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Uses term_eqb_correct_proof from piece base-term (Proofs/base_term.v). *)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Proofs.base_term.

Lemma free_refuses_iff_eqs_proof : free_refuses_iff_eqs.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th.
  unfold free_decider.
  destruct th as [tys syms eqs].
  cbn [kb_eqs].
  destruct eqs as [|e l].
  - split.
    + intros [why H]. cbn in H. discriminate H.
    + intro H. exfalso. apply H. reflexivity.
  - split.
    + intros _ Hc. discriminate Hc.
    + intros _. exists (dr_cannot free_refusal_msg). reflexivity.
Qed.

Lemma free_refusal_reason_proof : free_refusal_reason.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th why H.
  unfold free_decider in H.
  destruct th as [tys syms eqs].
  cbn [kb_eqs] in H.
  destruct eqs as [|e l].
  - cbn in H. discriminate H.
  - cbn in H. injection H as Hw. symmetry. exact Hw.
Qed.

Lemma free_built_decides_proof : free_built_decides.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th q c lhs rhs H.
  unfold free_decider in H.
  destruct th as [tys syms eqs].
  cbn [kb_eqs] in H.
  destruct eqs as [|e l].
  - cbn in H. injection H as Hq. subst q.
    unfold free_question, answer_decided.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs); reflexivity.
  - cbn in H. discriminate H.
Qed.

Lemma free_equal_iff_same_proof : free_equal_iff_same.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th q c lhs rhs H.
  unfold free_decider in H.
  destruct th as [tys syms eqs].
  cbn [kb_eqs] in H.
  destruct eqs as [|e l].
  - cbn in H. injection H as Hq. subst q.
    unfold free_question. cbv beta.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) eqn:E.
    all: pose proof (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) as Hc.
    + split.
      * intros _. exact (proj1 Hc E).
      * intros _. reflexivity.
    + split.
      * intro Hd. discriminate Hd.
      * intro Heq. assert (Ht := proj2 Hc Heq). congruence.
  - cbn in H. discriminate H.
Qed.

Lemma free_not_equal_iff_different_proof : free_not_equal_iff_different.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th q c lhs rhs H.
  unfold free_decider in H.
  destruct th as [tys syms eqs].
  cbn [kb_eqs] in H.
  destruct eqs as [|e l].
  - cbn in H. injection H as Hq. subst q.
    unfold free_question. cbv beta.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) eqn:E.
    all: pose proof (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) as Hc.
    + split.
      * intro Hd. discriminate Hd.
      * intro Hne. exfalso. apply Hne. exact (proj1 Hc E).
    + split.
      * intros _ Heq. assert (Ht := proj2 Hc Heq). congruence.
      * intros _. reflexivity.
  - cbn in H. discriminate H.
Qed.

Lemma free_ignores_context_proof : free_ignores_context.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel th c c' lhs rhs.
  unfold decide, ask, free_decider.
  destruct th as [tys syms eqs].
  cbn [kb_eqs].
  destruct eqs as [|e l]; reflexivity.
Qed.

Lemma free_ignores_fuel_proof : free_ignores_fuel.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec fuel fuel' th c lhs rhs.
  unfold decide, ask, free_decider.
  destruct th as [tys syms eqs].
  cbn [kb_eqs].
  destruct eqs as [|e l]; reflexivity.
Qed.
