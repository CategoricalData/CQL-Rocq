(* Inputs for the query-check examples of piece eval-coeval-chain.
   Values only.
   il_*  Q1: S -> T with an ill-sorted
         WHERE (from a:A b:B where a = b, A and B distinct entities);
         Q2: T -> U keeps t0; J on U has one row.
   pe_*  Q1: S -> T does not respect T's path equation x.f = x.g: the
         clause of f sends b to b1, that of g sends b to b2; Q2: T -> U
         keeps t0 (from y:t0); J on U has one row. *)
From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_schema Spec.rel_query
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_comp_law_data.
Import ListNotations.
Open Scope string_scope.

Definition il_S : SCH := sch0 ["A"; "B"] [] [].
Definition il_T : SCH := sch0 ["t0"] [] [].
Definition il_U : SCH := sch0 ["u0"] [] [].
Definition il_Q1 : QRY :=
  Build_query il_S il_T [("t0", blk [ent "a" "A"; ent "b" "B"] [(gen "a", gen "b")])] [] [].
Definition il_Q2 : QRY := Build_query il_T il_U [("u0", blk [ent "x" "t0"] [])] [] [].
Definition il_J : IP := mk_inst il_U [("j0", "u0")] [] [].

Definition pe_S : SCH := sch0 ["A"; "B"] [] [].
Definition pe_T : SCH :=
  sch0 ["t0"; "t1"] [("f", ("t0", "t1")); ("g", ("t0", "t1"))]
    [seq "x" "t0" (spath "x" ["f"]) (spath "x" ["g"])].
Definition pe_U : SCH := sch0 ["u0"] [] [].
Definition pe_Q1 : QRY := Build_query pe_S pe_T
  [("t1", blk [ent "b" "B"] []); ("t0", blk [ent "b1" "B"; ent "b2" "B"] [])] []
  [("f", clause [("b", gen "b1")] []); ("g", clause [("b", gen "b2")] [])].
Definition pe_Q2 : QRY := Build_query pe_T pe_U [("u0", blk [ent "y" "t0"] [])] [] [].
Definition pe_J : IP := mk_inst pe_U [("j0", "u0")] [] [].

(* q2_*  Q2: T -> U does not respect U's path equation x.f = x.g
         (f's b to b1, g's b to b2); Q1: S -> T is the identity-shaped
         t -> {from x:s}; J on U: j0 at u0, j1 at u1, j0.f = j1. *)
Definition q2_S : SCH := sch0 ["s"] [] [].
Definition q2_T : SCH := sch0 ["t"] [] [].
Definition q2_U : SCH :=
  sch0 ["u0"; "u1"] [("f", ("u0", "u1")); ("g", ("u0", "u1"))]
    [seq "x" "u0" (spath "x" ["f"]) (spath "x" ["g"])].
Definition q2_Q1 : QRY := Build_query q2_S q2_T [("t", blk [ent "x" "s"] [])] [] [].
Definition q2_Q2 : QRY := Build_query q2_T q2_U
  [("u1", blk [ent "b" "t"] []); ("u0", blk [ent "b1" "t"; ent "b2" "t"] [])] []
  [("f", clause [("b", gen "b1")] []); ("g", clause [("b", gen "b2")] [])].
Definition q2_J : IP := mk_inst q2_U [("j0", "u0"); ("j1", "u1")] []
  [ieq (fk "f" (gen "j0")) (gen "j1")].

(* dup_*  a block with a repeated FROM variable: t0 -> {from a:A a:A} *)
Definition dup_Q1 : QRY :=
  Build_query il_S il_T [("t0", blk [ent "a" "A"; ent "a" "A"] [])] [] [].
(* dupd_*  the same name at two entities: t0 -> {from a:A a:B} *)
Definition dupd_Q1 : QRY :=
  Build_query il_S il_T [("t0", blk [ent "a" "A"; ent "a" "B"] [])] [] [].
