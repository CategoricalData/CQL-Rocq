(* Examples for piece rel-delta-eq-eval: which
   inputs of Examples/rel_delta_eq_eval_cases.v meet the well-formedness
   hypotheses (sch_wf of S and T, map_wf of F, inst_wf of J), read
   through the checkers (sch_check, map_check, inst_check; each
   is proved equivalent to its Prop in Proofs/). Cls = unit,
   java_tys = [], obj_test accepts every value (no Java types used).
   Every case meets all four. dup_S's hypotheses are proved, not only computed, in
   Examples/rel_delta_eq_eval_dup_s.v. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_term_type Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit.
From CqlCoq Require Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Examples.rel_delta_eq_eval_cases.
Import ListNotations.
Open Scope string_scope.

Module C := Examples.rel_delta_eq_eval_cases.

Definition jt : list (string * unit) := [].
Definition ot : unit -> string -> obj_verdict := fun _ _ => obj_ok.

Definition schk (S : SCH) := Spec.base_schema_check.sch_check jt ot sd sd sd sd sd sd S.
Definition mchk (F : MP) := Spec.base_mapping_check.map_check jt ot "v" sd sd sd sd sd sd sd sd sd sd F.
Definition ichk (I : IP) := Spec.base_instance_check.inst_check jt ot sd sd sd sd sd sd sd sd I.

Definition is_sch_ok (S : SCH) := match schk S with Spec.base_schema_check.sch_ok => true | _ => false end.
Definition is_map_ok (F : MP) := match mchk F with Spec.base_mapping_check.map_ok => true | _ => false end.
Definition is_inst_ok (I : IP) := match ichk I with Spec.base_instance_check.inst_ok => true | _ => false end.

(* (S wf, T wf, F wf, J wf) *)
Definition wf4 (F : MP) (J : IP) : bool * bool * bool * bool :=
  (is_sch_ok (map_src F), is_sch_ok (map_dst F), is_map_ok F, is_inst_ok J).

Compute [("one", wf4 C.F1 C.J1); ("merge", wf4 C.F2 C.J1); ("not_onto", wf4 C.F3 C.J3);
         ("empty_src", wf4 C.F4 C.J1); ("empty_J", wf4 C.F1 C.J5);
         ("empty_entity", wf4 C.F6 C.J6); ("deep2", wf4 C.F7 C.J7); ("deep3", wf4 C.F7b C.J7);
         ("ts_eq", wf4 C.F8 C.J8); ("dup_T", wf4 C.F9 C.J9); ("dup_S", wf4 C.F9b C.J1);
         ("fk_cycle", wf4 C.F11 C.J11); ("two_fks", wf4 C.F12 C.J12); ("inst_null", wf4 C.F1 C.J13)].
Compute ("dup_T T", schk C.T9).
Compute ("dup_S S", schk C.S9).
