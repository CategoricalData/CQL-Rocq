(* Piece base-decide: the equation decider, its common form.
   The question every decider is asked (are two terms equal, in a context,
   under the equations the decider was built from), the three answers
   (equal, not equal, did not decide), and the shape of a decider.
   No concrete decider is here, no choice among deciders, and no claim
   that any answer is correct.
   Sources: paper 10-impl.tex "Solving Word
   Problems", paper Def. 4.16, Lean `Provable`, CQL `DP.java`,
   `CqlProver.java`, `KBtoDP.java`, `DPKB.java` and CQL's provers.*)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.

(* ------------------------------------------------------------------ *)
(* The context of a question.                                          *)
(* ------------------------------------------------------------------ *)

(* CQL: Map<String, Chc<Ty, En>>. Each variable is given a sort, which
   is a type (inl, CQL's Chc left) or an entity (inr, CQL's Chc right).
   Written as a list of (variable, sort) pairs. CQL's `null` context is
   the empty list. *)
Definition dp_ctx (V Ty En : Type) : Type := list (V * (Ty + En)).

(* ------------------------------------------------------------------ *)
(* The answers.                                                        *)
(* ------------------------------------------------------------------ *)

(* Why a decider did not decide. CQL throws a RuntimeException with a
   message in each such case; running out of time is one of them.
     dr_out_of_steps   the step limit ran out (CQL: the `timeout`
                       option, the interrupted-thread check)
     dr_cannot msg     the decider cannot answer this question, or
                       cannot be built for these equations, with CQL's
                       kind of message *)
Inductive decide_reason : Type :=
| dr_out_of_steps
| dr_cannot (msg : string).

(* The three answers to one question.
     d_equal          CQL: eq returns true
     d_not_equal      CQL: eq returns false
     d_undecided why  CQL: eq (or building the decider) throws.
   "Did not decide" is never "not equal". *)
Inductive decide_answer : Type :=
| d_equal
| d_not_equal
| d_undecided (why : decide_reason).

(* Did the answer decide? *)
Definition answer_decided (a : decide_answer) : bool :=
  match a with
  | d_equal | d_not_equal => true
  | d_undecided _ => false
  end.

(* ------------------------------------------------------------------ *)
(* The question and the shape of a decider.                            *)
(* ------------------------------------------------------------------ *)

Section Decider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* The question, once the equations are fixed: CQL's
     eq(ctx, lhs, rhs). *)
  Definition question_fn : Type :=
    dp_ctx V Ty En -> tm -> tm -> decide_answer.

  (* Building a decider from the equations can itself refuse (CQL:
     a strategy's constructor throws, or `auto` finds no strategy). *)
  Inductive built : Type :=
  | built_ok (q : question_fn)
  | built_refused (why : decide_reason).

  (* A decider: given a step limit and the equations (any type Th; what
     a theory is belongs to another piece), it is either built, giving
     its question function, or it refuses. The one step limit is the
     only bound; a decider that always stops may ignore it. *)
  Variable Th : Type.

  Definition decider : Type := nat -> Th -> built.

  (* Asking a built (or refused) decider one question. A refusal at
     build time is the answer "did not decide", with its reason. *)
  Definition ask (b : built) (c : dp_ctx V Ty En) (lhs rhs : tm)
      : decide_answer :=
    match b with
    | built_ok q => q c lhs rhs
    | built_refused why => d_undecided why
    end.

  (* Build with a step limit and equations, then ask. *)
  Definition decide (d : decider) (fuel : nat) (th : Th)
      (c : dp_ctx V Ty En) (lhs rhs : tm) : decide_answer :=
    ask (d fuel th) c lhs rhs.

  (* The first step CQL's shared wrapper (KBtoDP.eq) takes before any
     strategy is consulted: if the two terms are the same term, the
     answer is "equal". Otherwise the question goes to the strategy.
     The wrapper's other steps (simplification, reduction of external
     values, the check of new external values, the retry) are not
     here. *)
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Definition same_term_first (q : question_fn) : question_fn :=
    fun c lhs rhs =>
      if term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec lhs rhs
      then d_equal
      else q c lhs rhs.

End Decider.

Arguments built_ok {V Ty En Sym Fk Att Gen Sk Obj} q.
Arguments built_refused {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments ask {V Ty En Sym Fk Att Gen Sk Obj} b c lhs rhs.
Arguments decide {V Ty En Sym Fk Att Gen Sk Obj Th} d fuel th c lhs rhs.
Arguments same_term_first {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec q c lhs rhs.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* A decider that refuses to be built answers "did not decide", with
   the same reason, to every question. It never says "not equal". *)
Definition ask_refused_undecided : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (why : decide_reason) (c : dp_ctx V Ty En)
         (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    ask (@built_refused V Ty En Sym Fk Att Gen Sk Obj why) c lhs rhs
    = d_undecided why.

(* With the shared first step, a term asked against itself is "equal",
   whatever the strategy behind it would say. *)
Definition same_term_first_refl : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (t : term V Ty Sym Fk Att Gen Sk Obj),
    same_term_first V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec q c t t = d_equal.

(* On two different terms the shared first step passes the question on
   unchanged. *)
Definition same_term_first_other : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    lhs <> rhs ->
    same_term_first V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec q c lhs rhs
    = q c lhs rhs.
