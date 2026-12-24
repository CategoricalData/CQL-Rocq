(* Proof of the step ecl_w2_question (sub-step of ecl_s_w2, piece
   eval-comp-law). The statement is in
   Proofs/eval_comp_law_path_iface.v and is not changed here.

   Idea: an entity-sort question of the result. Both sides read with
   eval_intoX are rows, so each side is of entity sort (eval_at_type
   gives Some false: only generators and foreign keys read as rows),
   and eval_question answers by row equality, eval_row_eqb, which
   agrees with equality of rows (evf_row_eqb_iff). *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_collage Spec.base_transform.
From CqlCoq Require Import Proofs.eval_comp_law_path_iface.
From CqlCoq Require Proofs.eval_inst_valid_fks.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Theorem ecl_w2_question_proof : ecl_w2_question.
Proof.
  intros until o12.
  intros Hctx l r' X Y HX HY.
  destruct l; try (cbn [E.eval_intoX] in HX; discriminate).
  all: destruct r'; try (cbn [E.eval_intoX] in HY; discriminate).
  all: cbv beta iota delta [E.eval_question E.eval_at_type].
  all: rewrite HX, HY.
  all: cbv beta iota.
  all: destruct (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         X Y) eqn:Eb.
  all: simpl.
  all: pose proof (Proofs.eval_inst_valid_fks.evf_row_eqb_iff V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         X Y) as Hiff.
  all: split.
  all: first
    [ (intros _; exact (proj1 Hiff Eb))
    | (intros _; reflexivity)
    | (intro H; discriminate H)
    | (intro H; pose proof (proj2 Hiff H) as E2; congruence) ].
Qed.

Print Assumptions ecl_w2_question_proof.
