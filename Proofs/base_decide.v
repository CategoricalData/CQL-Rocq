(* Proofs for piece base-decide. Statements: Spec/base_decide.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Every proof is complete and closed under the global context.
   Uses term_eqb_correct from piece base-term (Proofs/base_term.v). *)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Proofs.base_term.

Lemma ask_refused_undecided_proof : ask_refused_undecided.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj why c lhs rhs.
  reflexivity.
Qed.

Lemma same_term_first_refl_proof : same_term_first_refl.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec q c t.
  unfold same_term_first.
  simpl.
  pose proof (proj2 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                       V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec t t) eq_refl) as Ht.
  rewrite Ht.
  reflexivity.
Qed.

Lemma same_term_first_other_proof : same_term_first_other.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec q c lhs rhs Hne.
  unfold same_term_first.
  simpl.
  destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) eqn:E.
  - exfalso. apply Hne.
    exact (proj1 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs) E).
  - reflexivity.
Qed.

