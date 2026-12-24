(* Piece base-typeside: the data of a typeside, equational part.
   A typeside is its types, its function symbols (each with argument
   types and result type; a constant is a symbol with no argument types)
   and its equations (each a context of typed variables and two terms).
   This file is the data only. Checking a typeside (declared types,
   both sides of one sort,...) is another piece; so are the decider and
   the external (Java/JavaScript) types, parsers and functions.
   Sources: paper Defs. `def:signature`,
   `def:context`, `def:alg_equations`, `def:alg_theory_presentation`;
   Lean `Signature`, `Equation`; CQL `TypeSide.java` fields, constructor
   and `initial`, `TyExpRaw`, `TyExpEmpty`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term.

Section BaseTypeside.

  (* What a typeside is built from. Any four types.
       V    names of variables in an equation's context (CQL: String)
       Ty   types                                         (CQL: Ty)
       Sym  function symbols                              (CQL: Sym)
       Obj  external values. LEFT OPEN, as in base_term.v: a typeside
            term may hold one (CQL: Term.Obj); what they are belongs to
            the external piece. *)
  Variables V Ty Sym Obj : Type.

  (* ---------------------------------------------------------------- *)
  (* Terms and contexts of a typeside.                                 *)
  (* ---------------------------------------------------------------- *)

  (* A typeside term: a term of base_term.v with no foreign keys,
     attributes, generators or labelled nulls.
     CQL: Term<Ty, Void, Sym, Void, Void, Void, Void>; Void is
     Empty_set, a type with no values. *)
  Definition ts_term : Type :=
    term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj.

  (* The context of an equation: each variable with its type.
     CQL: Map<String, Ty>. Written as a list of (variable, type); the
     same shape as the type context `ctxt` of base_term_type.v. *)
  Definition ts_ctx : Type := list (V * Ty).

  (* ---------------------------------------------------------------- *)
  (* The data.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* One equation  forall ctx. lhs = rhs.
     CQL: Triple<Map<String, Ty>, Term, Term>, fields first, second,
     third. As in CQL there is no sort field; the common sort of the two
     sides is computed by the check. *)
  Record ts_eq : Type := Build_ts_eq {
    ts_eq_ctx : ts_ctx;
    ts_eq_lhs : ts_term;
    ts_eq_rhs : ts_term
  }.

  (* A typeside.
       ts_sig  the types and the function symbols, as a signature of
               base_sig.v: sig_sorts = CQL's tys, sig_syms = CQL's syms
               (symbol |-> (argument types, result type)). Constants are
               the symbols whose argument list is empty.
       ts_eqs  the equations. CQL: eqs. *)
  Record typeside : Type := Build_typeside {
    ts_sig : base_sig Ty Sym;
    ts_eqs : list ts_eq
  }.

  (* The empty typeside: no types, no symbols, no equations.
     CQL: TypeSide.initial, the value of the typeside expression
     `empty`. *)
  Definition ts_empty : typeside :=
    Build_typeside (Build_base_sig [] []) [].

End BaseTypeside.

Arguments ts_term V Ty Sym Obj : clear implicits.
Arguments ts_ctx V Ty : clear implicits.
Arguments ts_eq V Ty Sym Obj : clear implicits.
Arguments Build_ts_eq {V Ty Sym Obj} _ _ _.
Arguments ts_eq_ctx {V Ty Sym Obj} _.
Arguments ts_eq_lhs {V Ty Sym Obj} _.
Arguments ts_eq_rhs {V Ty Sym Obj} _.
Arguments typeside V Ty Sym Obj : clear implicits.
Arguments Build_typeside {V Ty Sym Obj} _ _.
Arguments ts_sig {V Ty Sym Obj} _.
Arguments ts_eqs {V Ty Sym Obj} _.
Arguments ts_empty {V Ty Sym Obj}.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_typeside.v). Statements only.         *)
(* ------------------------------------------------------------------ *)

(* The signature part of the empty typeside is a well-formed signature. *)
Definition ts_empty_sig_wf : Prop :=
  forall (V Ty Sym Obj : Type),
    base_sig_wf (ts_sig (@ts_empty V Ty Sym Obj)).
