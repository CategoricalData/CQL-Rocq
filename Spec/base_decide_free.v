(* Piece base-decide-free: CQL's free decider (FreeProver), in the
   common form of a decider (Spec.base_decide).
   Building it refuses a theory that has any equation, with CQL's
   message; once built, it answers "equal" when the two terms are the
   same term and "not equal" otherwise. It reads neither the context nor
   the step limit.
   Not here: the rest of CQL's wrapper KBtoDP (its first step is
   base_decide's same_term_first), the simplification of the collage,
   external values, the triviality check, and the choice of this decider
   under `auto`.
   Sources: CQL `FreeProver.java`, `DPKB.java`, `KBTheory.java`,
   `Collage.toKB`, `Term.equals`/`equals2`.*)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.

(* CQL's message when the free decider refuses a theory
   (FreeProver's constructor). *)
Definition free_refusal_msg : string :=
  "not an empty theory, as required by free proving strategy"%string.

(* ------------------------------------------------------------------ *)
(* The theory the decider is built from.                               *)
(* ------------------------------------------------------------------ *)

Section FreeDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.

  (* One equation of a theory: CQL's
     Triple<Map<V, T>, KBExp<C, V>, KBExp<C, V>>, a context and two
     terms (KBTheory.eqs; Collage.toKB builds it from Eq's ctx, lhs,
     rhs). *)
  Definition kb_eq : Type := (dp_ctx V Ty En * tm * tm)%type.

  (* CQL's KBTheory<Chc<Ty, En>, Head<...>, String>, without its
     expression factory:
       kb_tys   the sorts             (KBTheory.tys)
       kb_syms  the symbol table: each head with its argument sorts and
                result sort           (KBTheory.syms)
       kb_eqs   the equations         (KBTheory.eqs)
     The free decider reads only kb_eqs. *)
  Record kb_theory : Type := mk_kb_theory {
    kb_tys  : list srt;
    kb_syms : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt));
    kb_eqs  : list kb_eq
  }.

  (* ---------------------------------------------------------------- *)
  (* The decider.                                                      *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* FreeProver.eq: lhs.equals(rhs). CQL's terms are hash-consed, so
     this is the structural comparison equals2, which is term_eqb.
     The context is not read. *)
  Definition free_question : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    fun _ lhs rhs =>
      if term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs
      then d_equal
      else d_not_equal.

  (* The FreeProver constructor: a theory with at least one equation is
     refused with CQL's message; otherwise the decider is built. The step
     limit is not read. *)
  Definition free_decider
      : decider V Ty En Sym Fk Att Gen Sk Obj kb_theory :=
    fun _ th =>
      match kb_eqs th with
      | [] => built_ok free_question
      | _ :: _ =>
          built_refused (dr_cannot free_refusal_msg)
      end.

End FreeDecider.

Arguments mk_kb_theory {V Ty En Sym Fk Att Gen Sk Obj} kb_tys kb_syms kb_eqs.
Arguments kb_tys {V Ty En Sym Fk Att Gen Sk Obj} k.
Arguments kb_syms {V Ty En Sym Fk Att Gen Sk Obj} k.
Arguments kb_eqs {V Ty En Sym Fk Att Gen Sk Obj} k.
Arguments free_question {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec _ lhs rhs.
Arguments free_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec _ th.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_free.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* Building refuses exactly when the theory has an equation. *)
Definition free_refuses_iff_eqs : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (exists why,
       free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel th
       = built_refused why)
    <-> kb_eqs th <> [].

(* A refusal carries CQL's message, as a "cannot" reason (never "out of
   steps"). *)
Definition free_refusal_reason : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (why : decide_reason),
    free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel th
    = built_refused why ->
    why = dr_cannot free_refusal_msg.

(* Once built, the decider decides every question: it never answers
   "did not decide". *)
Definition free_built_decides : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel th
    = built_ok q ->
    answer_decided (q c lhs rhs) = true.

(* Once built, the answer is "equal" exactly when the two terms are the
   same term. *)
Definition free_equal_iff_same : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel th
    = built_ok q ->
    (q c lhs rhs = d_equal <-> lhs = rhs).

(* Once built, the answer is "not equal" exactly when the two terms are
   different terms. *)
Definition free_not_equal_iff_different : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel th
    = built_ok q ->
    (q c lhs rhs = d_not_equal <-> lhs <> rhs).

(* The answer does not depend on the context of the question. *)
Definition free_ignores_context : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c c' : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    decide (free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec) fuel th c lhs rhs
    = decide (free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                           Gen_eq_dec Sk_eq_dec Obj_eq_dec) fuel th c' lhs rhs.

(* The answer does not depend on the step limit. *)
Definition free_ignores_fuel : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel fuel' : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    decide (free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec) fuel th c lhs rhs
    = decide (free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                           Gen_eq_dec Sk_eq_dec Obj_eq_dec) fuel' th c lhs rhs.
