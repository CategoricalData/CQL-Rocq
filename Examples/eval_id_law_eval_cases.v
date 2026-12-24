(* Examples for piece eval-id-law, eval half (eval_id_iso). Each example is a named instance presentation I; the
   statement's hypotheses are computed (saturate_inst with decider d,
   talg_of on inst_collage I, eval_inst of query_id "v" (inst_sch I))
   and the conclusion is read with Examples.eval_id_law_kit.iso_b under
   the named bijection f e x = mk_eval_row e [("v", inl x)].
   eval_id_check returns (kind of run, evo_talg o = A as lists,
   (rows part, fks part, atts part)). *)
From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_id_law Spec.base_decide_auto
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_id_law_kit.
Import ListNotations.
Open Scope string_scope.

(* I's own decider for eval's WHERE questions (the identity query asks
   none; any q will do). *)
Definition qeq : QF := fun _ _ _ => d_equal.
Definition qne : QF := fun _ _ _ => d_not_equal.

(* A syntactic decider: "equal" exactly for the same term (wrong in
   general: it says "not equal" to provably equal terms). *)
Definition dsyn : DEC := fun _ _ => built_ok (fun _ l r =>
  if Spec.base_term.term_eqb string_dec string_dec string_dec string_dec string_dec
       string_dec string_dec string_dec l r then d_equal else d_not_equal).

(* the automatic decider (completion where needed), proved right in
   Proofs.base_decide_auto *)
Definition dauto : DEC := fun fuel Z =>
  auto_decider sd sd sd sd sd sd sd sd sd fuel (col_to_kb Z).

Definition run (d : DEC) (I : IP) := eval_id_check "v" d 200 qeq I.

(* --- empty_schema: no entities, no generators --- *)
Definition S_empty : SCH := mk_sch ts_empty [] [] [] [].
Definition I_empty_schema : IP := mk_inst S_empty [] [] [].
Compute ("empty_schema", run dcong I_empty_schema).

(* --- empty_inst: one entity with an attribute, no generators --- *)
Definition TyS : TS := mk_ts ["String"] [("c", ([], "String")); ("d", ([], "String"))] [].
Definition S_one : SCH := mk_sch TyS ["A"] [] [("n", ("A", "String"))] [].
Definition I_empty_inst : IP := mk_inst S_one [] [] [].
Compute ("empty_inst", run dcong I_empty_inst).

(* --- one_table: a1 with n = c, a2 with no value given --- *)
Definition I_one : IP := mk_inst S_one [("a1", "A"); ("a2", "A")] []
  [ieq (att "n" (gen "a1")) (con "c")].
Compute ("one_table", run dcong I_one, eval_id_sizes "v" dcong 200 qeq I_one).

(* --- merge: X -g-> Y; x1 = x2 merged by an equation, both to y1; y2
   not hit (g not onto); y1.yn = c, y2.yn a labelled null s --- *)
Definition S_xy : SCH := mk_sch TyS ["X"; "Y"] [("g", ("X", "Y"))] [("yn", ("Y", "String"))] [].
Definition I_merge : IP := mk_inst S_xy [("x1", "X"); ("x2", "X"); ("y1", "Y"); ("y2", "Y")]
  [("s", "String")]
  [ieq (gen "x1") (gen "x2"); ieq (fk "g" (gen "x1")) (gen "y1");
   ieq (att "yn" (gen "y1")) (con "c"); ieq (att "yn" (gen "y2")) (sk "s")].
Compute ("merge", run dcong I_merge, eval_id_sizes "v" dcong 200 qeq I_merge).

(* --- implicit_rows: no fk equation at all, so g(x1) is a new row of Y --- *)
Definition I_implicit : IP := mk_inst S_xy [("x1", "X")] [] [].
Compute ("implicit_rows", run dcong I_implicit, eval_id_sizes "v" dcong 200 qeq I_implicit).

(* --- path_eqs: All_Syntax.cql s3 cut down (no observation equation,
   plain Nat with zero, String with constant Al), instance i13 --- *)
Definition Ty4 : TS := mk_ts ["String"; "Nat"] [("zero", ([], "Nat")); ("Al", ([], "String"))] [].
Definition s3 : SCH := mk_sch Ty4 ["Employee"; "Department"]
  [("manager", ("Employee", "Employee")); ("worksIn", ("Employee", "Department"));
   ("secretary", ("Department", "Employee"))]
  [("ename", ("Employee", "String")); ("age", ("Employee", "Nat"));
   ("cummulative_age", ("Employee", "Nat")); ("dname", ("Department", "String"))]
  [seq "x" "Employee" (spath "x" ["manager"; "manager"]) (spath "x" ["manager"]);
   seq "x" "Employee" (spath "x" ["manager"; "worksIn"]) (spath "x" ["worksIn"]);
   seq "x" "Department" (spath "x" ["secretary"; "worksIn"]) (svar "x")].
Definition i13 : IP := mk_inst s3 [("e", "Employee")] []
  [ieq (path "e" ["manager"]) (gen "e");
   ieq (path "e" ["worksIn"; "secretary"]) (gen "e");
   ieq (att "ename" (gen "e")) (con "Al");
   ieq (att "ename" (path "e" ["manager"])) (con "Al")].
Compute ("path_eqs_i13 dcong", run dcong i13).
Compute ("path_eqs_i13", run dauto i13, eval_id_sizes "v" dauto 200 qeq i13).

(* --- path_eqs_open: s3 with two employees and no instance equations:
   the schema's path equations alone shape the rows --- *)
Definition i_open : IP := mk_inst s3 [("e1", "Employee"); ("e2", "Employee")] [] [].
Compute ("path_eqs_open", run dauto i_open, eval_id_sizes "v" dauto 200 qeq i_open).

(* --- wrong deciders (the eval half allows any d) --- *)
Compute ("merge dsyn", run dsyn I_merge, eval_id_sizes "v" dsyn 200 qeq I_merge).
Compute ("merge dall_eq", run dall_eq I_merge, eval_id_sizes "v" dall_eq 200 qeq I_merge).
Compute ("merge dall_ne", run dall_ne I_merge).
Compute ("merge dnever", run dnever I_merge).
Compute ("i13 dsyn (fuel 200)", run dsyn i13).
Compute ("i13 dall_eq", run dall_eq i13, eval_id_sizes "v" dall_eq 200 qeq i13).
Compute ("merge dfree (refuses: equations)", run dfree I_merge).
(* a wrong question function q *)
Compute ("merge q = not equal", eval_id_check "v" dcong 200 qne I_merge).

(* --- duplicate keys in the schema (read by first entry) --- *)
Definition S_dup_en : SCH := mk_sch TyS ["A"; "A"] [] [("n", ("A", "String"))] [].
Definition I_dup_en : IP := mk_inst S_dup_en [("a1", "A")] [] [ieq (att "n" (gen "a1")) (con "c")].
Compute ("dup_entity", run dcong I_dup_en, eval_id_sizes "v" dcong 200 qeq I_dup_en).

Definition S_dup_fk : SCH := mk_sch TyS ["X"; "Y"] [("g", ("X", "Y")); ("g", ("X", "X"))] [] [].
Definition I_dup_fk : IP := mk_inst S_dup_fk [("x1", "X"); ("y1", "Y")] []
  [ieq (fk "g" (gen "x1")) (gen "y1")].
Compute ("dup_fk dcong", run dcong I_dup_fk).
Compute ("dup_fk dsyn", run dsyn I_dup_fk, eval_id_sizes "v" dsyn 200 qeq I_dup_fk).

Definition S_dup_att : SCH := mk_sch TyS ["A"] [] [("n", ("A", "String")); ("n", ("A", "Nat"))] [].
Definition I_dup_att : IP := mk_inst S_dup_att [("a1", "A")] [] [].
Compute ("dup_att", run dcong I_dup_att).
Compute ("dup_att dsyn", run dsyn I_dup_att).

(* --- ill-formed schema: a foreign key / attribute whose source is not
   an entity of sch_ens; the instance has a generator there --- *)
Definition S_bad_fk : SCH := mk_sch TyS ["A"] [("k", ("B", "A"))] [] [].
Definition I_bad_fk : IP := mk_inst S_bad_fk [("b", "B")] [] [].
Compute ("nonentity_fk dcong", run dcong I_bad_fk).
Compute ("nonentity_fk dfree", run dfree I_bad_fk, eval_id_sizes "v" dfree 200 qeq I_bad_fk).
Definition S_bad_att : SCH := mk_sch TyS ["A"] [] [("m", ("B", "String"))] [].
Definition I_bad_att : IP := mk_inst S_bad_att [("b", "B")] [] [].
Compute ("nonentity_att dfree", run dfree I_bad_att).
(* target not an entity: eval has no block for B *)
Definition S_bad_tgt : SCH := mk_sch TyS ["A"] [("k", ("A", "B"))] [] [].
Definition I_bad_tgt : IP := mk_inst S_bad_tgt [("a", "A")] [] [].
Compute ("nonentity_target dfree", run dfree I_bad_tgt).
(* a generator of a sort that is not an entity, nothing else *)
Definition I_stray : IP := mk_inst S_one [("a1", "A"); ("b", "B")] [] [].
Compute ("stray_gen dcong", run dcong I_stray).
Compute ("stray_gen dfree", run dfree I_stray).
(* an attribute into a type the typeside does not have *)
Definition S_bad_ty : SCH := mk_sch TyS ["A"] [] [("n", ("A", "Nope"))] [].
Definition I_bad_ty : IP := mk_inst S_bad_ty [("a1", "A")] [] [].
Compute ("bad_att_type dcong", run dcong I_bad_ty).
Compute ("bad_att_type dfree", run dfree I_bad_ty).

(* why the s3 runs stop *)
Definition stop_of (d : DEC) (I : IP) : string :=
  match sat d 200 I with run_stop w => stop_str w | _ => "ok" end.
Compute ("i13 stop", stop_of dcong i13, stop_of dsyn i13, stop_of (fun f Z => dcong 5000 Z) i13).
Compute ("i_open stop", stop_of dcong i_open, stop_of dauto i_open, stop_of dauto i13).
Compute ("nonentity_fk dcong stop", stop_of dcong I_bad_fk).
Compute ("stray_gen dcong stop", stop_of dcong I_stray).
Compute ("merge dnever stop", stop_of dnever I_merge).
