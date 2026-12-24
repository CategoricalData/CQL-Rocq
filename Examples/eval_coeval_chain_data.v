(* Named inputs for the examples of piece eval-coeval-chain. Values only. The schemas and queries are reused from
   eval_comp_law_data (piece eval-comp-law); the instances J here are on
   the target U of the second query, as co-eval needs.

   cb_J   on cb_S (s, s0, ss: s0 -> s): two s0 rows a1, a2 both sent
          to b1, and a second s row b2 that nothing reaches.
   cb_J0  the empty instance on cb_S.
   one_J  three rows on one table (Q1 = Q2 = one_Q).
   pr_J   two rows on pr_R (Q1 = pr_Q1 product, Q2 = pr_Q2 diagonal).
   no_J   on no_U (k: c -> d): two c rows both at d1, a d row d2 that
          no c reaches.
   e0_J   empty schema, empty instance. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_schema Spec.rel_query
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_comp_law_data.
Import ListNotations.
Open Scope string_scope.

Definition cb_J : IP := mk_inst cb_S
  [("a1", "s0"); ("a2", "s0"); ("b1", "s"); ("b2", "s")] []
  [ieq (fk "ss" (gen "a1")) (gen "b1"); ieq (fk "ss" (gen "a2")) (gen "b1")].
Definition cb_J0 : IP := mk_inst cb_S [] [] [].

Definition one_J : IP := mk_inst one_S [("a1", "a"); ("a2", "a"); ("a3", "a")] [] [].
Definition pr_J : IP := mk_inst pr_R [("r1", "r"); ("r2", "r")] [] [].
Definition no_J : IP := mk_inst no_U
  [("c1", "c"); ("c2", "c"); ("d1", "d"); ("d2", "d")] []
  [ieq (fk "k" (gen "c1")) (gen "d1"); ieq (fk "k" (gen "c2")) (gen "d1")].
Definition e0_J : IP := mk_inst e0_S [] [] [].

(* one s row only, nothing in s0 *)
Definition cb_J1 : IP := mk_inst cb_S [("b1", "s")] [] [].
(* one s0 row sent to the one s row *)
Definition cb_J2 : IP := mk_inst cb_S [("a1", "s0"); ("b1", "s")] []
  [ieq (fk "ss" (gen "a1")) (gen "b1")].
