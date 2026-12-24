(* Shared helpers for the examples of piece base-typeside. Not an example
   by itself; the other base_typeside_*.v files import it.
   Nothing here is used by the spec; nothing here is trusted by it.

   Contents
   1. Short builders for typeside terms over string names.
   2. side_sorts: the sort of each side of each equation, found by
      term_type of Spec/base_term_type.v, with the equation's own context
      ts_eq_ctx passed as the type context and no entities. This tests
      that the context can be passed to term_type as it is. It is NOT the
      check of a typeside (that is
      piece base-typeside-check); it only lets the examples show what is
      in the data.
   3. no_schema: a term has no attribute, foreign key, generator or
      labelled null. Proved true of every typeside term. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* Equality test on the empty type. *)
Definition empty_dec : forall x y : Empty_set, {x = y} + {x <> y}.
Proof. intros []. Defined.

(* Equality test on CQL-style symbols (name with type). *)
Definition key_dec : forall x y : cql_sym string string, {x = y} + {x <> y}.
Proof. unfold cql_sym. repeat decide equality. Defined.

(* ------------------------------------------------------------------ *)
(* 1. Builders. Variables, types and external values are strings; the  *)
(*    symbol type Sym is left open (bare names or cql_sym).            *)
(* ------------------------------------------------------------------ *)

Section Builders.
  Variable Sym : Type.
  Local Abbreviation TT := (ts_term string string Sym string).

  Definition v (x : string) : TT := t_var _ _ _ _ _ _ _ _ x.
  Definition ap (f : Sym) (args : list TT) : TT := t_sym _ _ _ _ _ _ _ _ f args.
  Definition ob (o ty : string) : TT := t_obj _ _ _ _ _ _ _ _ o ty.
End Builders.

Arguments v {Sym} x.
Arguments ap {Sym} f args.
Arguments ob {Sym} o ty.

(* ------------------------------------------------------------------ *)
(* 2. The sorts of the two sides of each equation.                     *)
(* ------------------------------------------------------------------ *)

(* A stand-in for the Java class test: only java.lang.String exists and
   every value is an instance of it. *)
Definition jtest (c : string) (o : string) : obj_verdict :=
  if string_dec c "java.lang.String" then obj_ok else obj_no_class.

Section Sorts.
  Variable Sym : Type.
  Variable Sym_dec : forall x y : Sym, {x = y} + {x <> y}.

  Local Abbreviation TS := (typeside string string Sym string).
  Local Abbreviation TT := (ts_term string string Sym string).
  Local Abbreviation RES :=
    (type_result string string Empty_set Sym Empty_set Empty_set Empty_set
                 Empty_set string string).

  (* The declarations a typeside gives to term_type: its signature, the
     external types passed in, and nothing of a schema. *)
  Definition decls_of (T : TS) (java : list (string * string))
    : term_decls string Empty_set Sym Empty_set Empty_set Empty_set Empty_set
                 string :=
    Build_term_decls (ts_sig T) java [] [] [] [] [].

  Definition side_type (T : TS) (java : list (string * string))
             (ctx : list (string * string)) (t : TT) : RES :=
    term_type jtest (decls_of T java) ctx [] string_dec string_dec empty_dec
              Sym_dec empty_dec empty_dec empty_dec empty_dec t.

  (* For each equation, in order: (sort of lhs, sort of rhs), each in its
     own context. *)
  Definition side_sorts (T : TS) (java : list (string * string))
    : list (RES * RES) :=
    map (fun e => (side_type T java (ts_eq_ctx e) (ts_eq_lhs e),
                   side_type T java (ts_eq_ctx e) (ts_eq_rhs e)))
        (ts_eqs T).

  (* Both sides have a sort and it is the same sort. *)
  Definition same_sort (r : RES * RES) : bool :=
    match r with
    | (type_ok s1, type_ok s2) => sort_eqb string_dec empty_dec s1 s2
    | _ => false
    end.

  Definition all_same_sort (T : TS) (java : list (string * string)) : bool :=
    forallb same_sort (side_sorts T java).

  (* The signature check of base_sig.v on the signature part. *)
  Definition sig_check (T : TS) := base_sig_check string_dec Sym_dec (ts_sig T).
End Sorts.

Arguments decls_of {Sym} T java.
Arguments side_type {Sym} Sym_dec T java ctx t.
Arguments side_sorts {Sym} Sym_dec T java.
Arguments same_sort {Sym} r.
Arguments all_same_sort {Sym} Sym_dec T java.
Arguments sig_check {Sym} Sym_dec T.

(* ------------------------------------------------------------------ *)
(* 3. A typeside term holds nothing of a schema or an instance.        *)
(* ------------------------------------------------------------------ *)

Fixpoint no_schema {V Ty Sym Fk Att Gen Sk Obj : Type}
         (t : term V Ty Sym Fk Att Gen Sk Obj) : bool :=
  match t with
  | t_var _ _ _ _ _ _ _ _ _ => true
  | t_obj _ _ _ _ _ _ _ _ _ _ => true
  | t_sym _ _ _ _ _ _ _ _ _ args =>
      (fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : bool :=
         match l with
         | [] => true
         | a :: l' => no_schema a && go l'
         end) args
  | t_att _ _ _ _ _ _ _ _ _ _ | t_fk _ _ _ _ _ _ _ _ _ _
  | t_gen _ _ _ _ _ _ _ _ _ | t_sk _ _ _ _ _ _ _ _ _ => false
  end.

Lemma ts_term_no_schema :
  forall (V Ty Sym Obj : Type) (t : ts_term V Ty Sym Obj), no_schema t = true.
Proof.
  intros V Ty Sym Obj. unfold ts_term.
  fix F 1. intros t.
  destruct t as [x | f args | a arg | k arg | g | s | o ty]; simpl.
  - reflexivity.
  - revert args. fix G 1. intros [| a l]; simpl.
    + reflexivity.
    + rewrite (F a). apply G.
  - destruct a.
  - destruct k.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.
