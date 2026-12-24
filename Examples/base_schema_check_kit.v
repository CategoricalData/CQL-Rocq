(* Shared helpers for the examples and comparison examples of piece
   base-schema-check. Not an example by itself; the other
   base_schema_check_*.v files
   import it. Nothing here is used by the spec; nothing here is trusted
   by it.

   Contents
   1. The check with CQL's encoding: variables, types, entities, typeside
      symbols, external values and classes are strings; a foreign key and
      an attribute are (source entity, name), as CQL's Fk.Fk(en, name) and
      Att.Att(en, name) (SchExpRaw.conv1 / conv2).
   2. Builders: typeside terms and equations; schema terms come from
      Examples/base_schema_kit.v (sv, sc, sap, sfk, satt, sob, mkeq).
   3. A printer of the check's answer in the comparison line format:
      "accepted", or "error <what>". *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_typeside_check Spec.base_schema.
From CqlCoq Require Examples.base_typeside_check_kit.
From CqlCoq Require Export Examples.base_schema_kit.
From CqlCoq Require Import Spec.base_schema_check.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The check, instantiated.                                         *)
(* ------------------------------------------------------------------ *)

Abbreviation K := (string * string)%type.   (* (source entity, name) *)
Abbreviation SCH := (schema string string string string K K string).
Abbreviation STM := (sch_term string string string K K string).
Abbreviation SEQ := (sch_eq string string string string K K string).
Abbreviation RES :=
  (sch_check_result string string string string K K string string).
Abbreviation ERR := (sch_error string string string string K K string string).

(* jtest (base_schema_kit): only java.lang.String and java.lang.Integer
   exist; every value is an instance. *)
Definition chk (java : list (string * string)) (S : SCH) : RES :=
  sch_check java jtest string_dec string_dec string_dec string_dec
            pair_dec pair_dec S.

(* The same check with global foreign key / attribute names (Fk = Att =
   string): NOT CQL's encoding; used to show what that choice does. *)
Abbreviation SCHg := (schema string string string string string string string).
Definition chk_g (java : list (string * string)) (S : SCHg) :=
  sch_check java jtest string_dec string_dec string_dec string_dec
            string_dec string_dec S.

(* ------------------------------------------------------------------ *)
(* 2. Builders.                                                        *)
(* ------------------------------------------------------------------ *)

Abbreviation TTM := (ts_term string string string string).
Definition tv (x : string) : TTM := t_var _ _ _ _ _ _ _ _ x.
Definition tap (f : string) (args : list TTM) : TTM := t_sym _ _ _ _ _ _ _ _ f args.
Definition teq (ctx : list (string * string)) (l r : TTM)
  : ts_eq string string string string := Build_ts_eq ctx l r.

(* Constants: each name gets ([], ty). *)
Definition consts (ty : string) (names : list string)
  : list (string * (list string * string)) :=
  map (fun n => (n, ([], ty))) names.

(* Foreign key / attribute declarations "name: src -> tgt". *)
Definition fkd (n src tgt : string) : K * (string * string) := ((src, n), (src, tgt)).
Definition attd (n src ty : string) : K * (string * string) := ((src, n), (src, ty)).

Definition mk_sch (T : TS) (ens : list string)
  (fks : list (K * (string * string))) (atts : list (K * (string * string)))
  (eqs : list SEQ) : SCH := Build_schema T ens fks atts eqs.

(* ------------------------------------------------------------------ *)
(* 3. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Fixpoint show_stm (t : STM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o ty => o ++ "@" ++ ty
  | t_att _ _ _ _ _ _ _ _ a u => show_stm u ++ "." ++ snd a
  | t_fk _ _ _ _ _ _ _ _ k u => show_stm u ++ "." ++ snd k
  | t_sym _ _ _ _ _ _ _ _ f args =>
      f ++
      match args with
      | [] => ""
      | _ => "(" ++
             (fix go (l : list STM) : string :=
                match l with
                | [] => ""
                | [a] => show_stm a
                | a :: l' => show_stm a ++ "," ++ go l'
                end) args ++ ")"
      end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  | t_sk _ _ _ _ _ _ _ _ s => match s with end
  end.

Definition show_srt (s : sort string string) : string :=
  match s with s_ty t => t | s_en e => e end.

Definition show_seq (e : SEQ) : string :=
  "forall " ++ sch_eq_var e ++ ":" ++ sch_eq_en e ++ ", "
  ++ show_stm (sch_eq_lhs e) ++ " = " ++ show_stm (sch_eq_rhs e).

Definition show_reason
    (r : type_reason string string string string K K Empty_set Empty_set
                     string string) : string :=
  match r with
  | tr_var_collision x => "variable collision " ++ x
  | tr_var_unbound x => "variable unbound " ++ x
  | tr_obj_type_undeclared o ty =>
      "external value " ++ o ++ " of undeclared external type " ++ ty
  | tr_obj_no_class o ty c => "no class " ++ c
  | tr_obj_not_instance o ty c => o ++ " not an instance of " ++ c
  | tr_sym_undeclared f => "symbol undeclared " ++ f
  | tr_sym_arity f _ _ => "wrong number of arguments to " ++ f
  | tr_sym_arg_sort f _ got want =>
      "argument of " ++ f ++ " has sort " ++ show_srt got
      ++ ", should have type " ++ want
  | tr_att_undeclared a => "attribute undeclared " ++ snd a
  | tr_att_arg_sort a got want =>
      "attribute " ++ snd a ++ " applied to sort " ++ show_srt got
      ++ ", wants " ++ want
  | tr_fk_arg_is_type k got =>
      "foreign key " ++ snd k ++ " applied to type " ++ got
  | tr_fk_undeclared k => "foreign key undeclared " ++ snd k
  | tr_fk_arg_sort k got want =>
      "foreign key " ++ snd k ++ " applied to entity " ++ got
      ++ ", wants " ++ want
  | tr_gen_undeclared g => match g with end
  | tr_sk_undeclared s => match s with end
  | tr_result_type_undeclared ty => "result type undeclared " ++ ty
  | tr_result_entity_undeclared en => "result entity undeclared " ++ en
  end.

Definition show_pair (p : string * string) : string :=
  "(" ++ fst p ++ ", " ++ snd p ++ ")".

Definition show_err (e : ERR) : string :=
  match e with
  | sche_ts te =>
      "typeside: " ++ Examples.base_typeside_check_kit.show_error (fun s => s) te
  | sche_fk_conflict k was now =>
      "foreign key " ++ snd k ++ " on " ++ fst k ++ " was " ++ show_pair was
      ++ " now is " ++ show_pair now
  | sche_att_conflict a was now =>
      "attribute " ++ snd a ++ " on " ++ fst a ++ " was " ++ show_pair was
      ++ " now is " ++ show_pair now
  | sche_att_type_undeclared a ty =>
      "on attribute " ++ snd a ++ ", the target type " ++ ty ++ " is not declared"
  | sche_att_entity_undeclared a en =>
      "on attribute " ++ snd a ++ ", the source entity " ++ en ++ " is not declared"
  | sche_fk_target_undeclared k en =>
      "on foreign key " ++ snd k ++ ", the target entity " ++ en ++ " is not declared"
  | sche_fk_source_undeclared k en =>
      "on foreign key " ++ snd k ++ ", the source entity " ++ en ++ " is not declared"
  | sche_eq_entity_undeclared e =>
      "in schema equation " ++ show_seq e ++ ", context sort " ++ sch_eq_en e
      ++ " is not a declared entity"
  | sche_lhs e w r =>
      "in schema equation " ++ show_seq e ++ " lhs: at " ++ show_stm w ++ ": "
      ++ show_reason r
  | sche_rhs e w r =>
      "in schema equation " ++ show_seq e ++ " rhs: at " ++ show_stm w ++ ": "
      ++ show_reason r
  | sche_sorts_differ e l r =>
      "in schema equation " ++ show_seq e ++ " : lhs sort is " ++ show_srt l
      ++ " but rhs sort is " ++ show_srt r
  end.

Definition show (r : RES) : list string :=
  match r with
  | sch_ok => ["accepted"]
  | sch_bad e => ["error " ++ show_err e]
  end.

(* Is the answer "accepted"? *)
Definition okb (r : RES) : bool := match r with sch_ok => true | _ => false end.

(* The typeside of the small comparison examples:
   typeside Ty = literal { types String Int constants a: String one: Int } *)
Definition small_ts : TS :=
  mk_ts ["String"; "Int"] [("a", ([], "String")); ("one", ([], "Int"))] [].
