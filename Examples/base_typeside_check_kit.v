(* Shared helpers for the examples and comparison examples of piece
   base-typeside-check. Not an example by itself; the other
   base_typeside_check_*.v files
   import it. Nothing here is used by the spec; nothing here is trusted
   by it.

   Contents
   1. The check with everything a string: variables, types, external
      values and classes are strings; symbols are either bare names
      (string) or CQL's symbols, a name with its type (cql_sym string
      string, built by sig_of_decls as the TyExpRaw constructor does).
   2. A printer of the check's answer in the comparison line
      format: "accepted", or "error <what>". *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_typeside_check Examples.base_typeside_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The check, instantiated.                                         *)
(* ------------------------------------------------------------------ *)

(* Bare-name symbols. *)
Definition TSs := typeside string string string string.
Definition RESs := ts_check_result string string string string string.

(* jtest is base_typeside_kit's stand-in for the Java class test: only
   java.lang.String exists and every value is an instance of it. *)
Definition chk_s (java : list (string * string)) (T : TSs) : RESs :=
  ts_check java jtest string_dec string_dec string_dec T.

(* CQL symbols (name, (argument types, result type)). *)
Definition CS := cql_sym string string.
Definition TSc := typeside string string CS string.
Definition RESc := ts_check_result string string CS string string.

Definition chk_c (java : list (string * string)) (T : TSc) : RESc :=
  ts_check java jtest string_dec string_dec key_dec T.

(* A CQL symbol from its declaration. *)
Definition sy (n : string) (args : list string) (res : string) : CS :=
  (n, (args, res)).

(* ------------------------------------------------------------------ *)
(* 2. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition join (l : list string) : string :=
  match l with
  | [] => ""
  | a :: l' => fold_left (fun acc s => acc ++ "," ++ s) l' a
  end.

Section Show.
  Variable Sym : Type.
  Variable show_sym : Sym -> string.

  Local Abbreviation TT := (ts_term string string Sym string).

  Fixpoint show_tm (t : TT) : string :=
    match t with
    | t_var _ _ _ _ _ _ _ _ x => x
    | t_obj _ _ _ _ _ _ _ _ o ty => o ++ "@" ++ ty
    | t_sym _ _ _ _ _ _ _ _ f args =>
        show_sym f ++
        match args with
        | [] => ""
        | _ => "(" ++
               (fix go (l : list TT) : string :=
                  match l with
                  | [] => ""
                  | [a] => show_tm a
                  | a :: l' => show_tm a ++ "," ++ go l'
                  end) args ++ ")"
        end
    | t_att _ _ _ _ _ _ _ _ a _ => match a with end
    | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
    | t_gen _ _ _ _ _ _ _ _ g => match g with end
    | t_sk _ _ _ _ _ _ _ _ s => match s with end
    end.

  Definition show_eq (e : ts_eq string string Sym string) : string :=
    show_tm (ts_eq_lhs e) ++ " = " ++ show_tm (ts_eq_rhs e).

  Definition show_reason
      (r : type_reason string string Empty_set Sym Empty_set Empty_set
                       Empty_set Empty_set string string) : string :=
    match r with
    | tr_var_collision x => "variable collision " ++ x
    | tr_var_unbound x => "variable unbound " ++ x
    | tr_obj_type_undeclared o ty =>
        "external value " ++ o ++ " of undeclared external type " ++ ty
    | tr_obj_no_class o ty c => "no class " ++ c
    | tr_obj_not_instance o ty c =>
        o ++ " not an instance of " ++ c
    | tr_sym_undeclared f =>
        "symbol undeclared " ++ show_sym f
    | tr_sym_arity f _ _ =>
        "wrong number of arguments to " ++ show_sym f
    | tr_sym_arg_sort f _ _ want =>
        "argument of " ++ show_sym f ++ " should have type " ++ want
    | tr_result_type_undeclared ty =>
        "result type undeclared " ++ ty
    | _ => "schema-level reason (impossible on a typeside term)"
    end.

  Definition show_error (e : ts_error string string Sym string string)
    : string :=
    match e with
    | tse_sig s =>
        match s with
        | sig_sym_conflict f _ _ => "symbol " ++ show_sym f ++ " given two types"
        | sig_result_undeclared f t =>
            "on symbol " ++ show_sym f ++ " the return type " ++ t
            ++ " is not declared"
        | sig_arg_undeclared f t =>
            "on symbol " ++ show_sym f ++ " the argument type " ++ t
            ++ " is not declared"
        end
    | tse_dup_var e x => "in " ++ show_eq e ++ " duplicate bound variable " ++ x
    | tse_ctx_undeclared e x ty =>
        "in " ++ show_eq e ++ " context gives " ++ x ++ " the undeclared type "
        ++ ty
    | tse_lhs e w r =>
        "in " ++ show_eq e ++ " lhs: at " ++ show_tm w ++ ": " ++ show_reason r
    | tse_rhs e w r =>
        "in " ++ show_eq e ++ " rhs: at " ++ show_tm w ++ ": " ++ show_reason r
    | tse_sorts_differ e l r =>
        "in " ++ show_eq e ++ " lhs type is " ++ l ++ " but rhs type is " ++ r
    end.

  Definition show_result (r : ts_check_result string string Sym string string)
    : list string :=
    match r with
    | ts_ok => ["accepted"]
    | ts_bad e => ["error " ++ show_error e]
    end.
End Show.

Arguments show_tm {Sym} show_sym t.
Arguments show_eq {Sym} show_sym e.
Arguments show_error {Sym} show_sym e.
Arguments show_result {Sym} show_sym r.

Definition show_s : RESs -> list string := show_result (fun s => s).
Definition show_c : RESc -> list string := show_result (fun s : CS => fst s).
