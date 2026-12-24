(* Shared helpers for the nested-expression comparisons of piece
   base-option-values.  Not an example by itself.

   The CQL program those files share:
     typeside Ty = empty
     schema S = literal: Ty { entities A }
     schema T = literal: Ty { entities B }
     mapping F = literal: S -> T { entity A -> B }
     instance I = literal: S { generators a: A }
   and then one line that holds the expression under test, for example
     transform t = counit F (sigma F I { options <own> })

   1. The Spec values for Ty, S, I (from the first kit) and T, F.
   2. ov_answer_nested: the piece's ov_expr_options_nested printed as
      `accepted` or one `error` line (same printer as ov_answer_expr).
   3. Input lines for the parts no Spec value holds (the transform, the
      sigma and its own block, an identity mapping).  Show/cql_input.v
      has no block for them, so these lines are for a hand check. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_mapping Spec.base_mapping_eqs Spec.base_option_values
  Examples.base_saturate_kit Examples.base_option_values_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

(* 1. The program *)
Definition ov_T : SCH := Build_schema ov_Ty ["B"] [] [] [].
Definition ov_F := Build_mapping ov_S ov_T [("A", "B")] [] [].

(* 2. Printing the nested answer *)
Definition ov_answer_nested (prog own : opt_block) : list string :=
  match ov_expr_options_nested prog own with
  | ovr_ok _ => ["accepted"]
  | ovr_err e => ov_err_lines e
  end.

(* 3. Input lines for what no Spec value holds.  `head` is the
   expression as written, word by word (for example ["sigma"; "F"; "I"]);
   `within` the place it is written, word by word (for example
   ["transform"; "t"; "counit"; "F"]), or [] for a top-level
   declaration; then the expression's own options. *)
Definition expr_lines (head within : list string) (own : opt_block) : list string :=
  ci_sx (["expression"] ++ map ci_q head
         ++ (match within with [] => [] | _ => [ci_sx ("within" :: map ci_q within)] end))
  :: map show_cql_extra (cql_options own).
