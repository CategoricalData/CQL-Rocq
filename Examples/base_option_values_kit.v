(* Shared helpers for the examples of piece base-option-values.
   Not an example by itself.

   Contents
   1. The one-entity CQL program every comparison file uses:
        typeside Ty = empty
        schema S = literal: Ty { entities A }
        instance I = literal: S { generators a: A  [options...] }
      as Spec values (the option blocks are the only part the piece reads).
   2. Printing the piece's answer in the comparison line format:
      `accepted`, or one `error <text>` line.  ove_unmodelled (not CQL's
      answer) is printed as `unmodelled...`, a line outside the
      comparison format, so it can never pass as a match.
   3. The input lines of a program-level options block, for `input`
      (Show/cql_input.v has no block for the program's own options). *)

From Stdlib Require Import List String Ascii ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_mapping_eqs Spec.base_option_values
  Examples.base_saturate_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

(* 1. The program *)
Definition ov_Ty : TS := ts0.
Definition ov_S : SCH := Build_schema ov_Ty ["A"] [] [] [].
Definition ov_I : IP := Build_inst_pres ov_S [("a", "A")] [] [].

(* 2. Printing *)
Definition ov_where_text (w : ov_where) : string :=
  match w with ovw_program => "program block" | ovw_expression => "expression block" end.

Definition ov_err_lines (e : ov_error) : list string :=
  match e with
  | ove_two_bindings w k v old =>
      ["error Two distinct bindings for " ++ k ++ ": " ++ v ++ " and " ++ old ++ " (" ++ ov_where_text w ++ ")"]
  | ove_unknown_option w k => ["error No option named " ++ k ++ " (" ++ ov_where_text w ++ ")"]
  | ove_not_bool w k v => ["error " ++ k ++ ": neither true nor false: " ++ v ++ " (" ++ ov_where_text w ++ ")"]
  | ove_bad_number w k v => ["error " ++ k ++ ": bad number: " ++ v ++ " (" ++ ov_where_text w ++ ")"]
  | ove_bad_char w k v => ["error " ++ k ++ ": expected a character: " ++ v ++ " (" ++ ov_where_text w ++ ")"]
  | ove_bad_prover w k v => ["error " ++ k ++ ": no such prover: " ++ v ++ " (" ++ ov_where_text w ++ ")"]
  | ove_unmodelled w k v => ["unmodelled " ++ k ++ " = " ++ v]
  end.

(* Only the program's block: ov_read_program. *)
Definition ov_answer_program (prog : opt_block) : list string :=
  match ov_read_program prog with
  | ovr_ok _ => ["accepted"]
  | ovr_err e => ov_err_lines e
  end.

(* An expression (here the instance I) with its own block, under the
   program's block: ov_expr_options. *)
Definition ov_answer_expr (prog own : opt_block) : list string :=
  match ov_expr_options prog own with
  | ovr_ok _ => ["accepted"]
  | ovr_err e => ov_err_lines e
  end.

(* 3. The program's top-level options block as input lines.  The header
   (program_options) is not part of the input format, so those examples
   are read by hand. *)
Definition program_options_lines (prog : opt_block) : list string :=
  ci_sx ["program_options"] :: map show_cql_extra (cql_options prog).
