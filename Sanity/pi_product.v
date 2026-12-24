(* Pi on instances (Spec/pi_inst.v): along a mapping into a one-entity
   schema, Pi is the limit of the instance (as in the paper, Pi_F(I)(c) is
   the set of cones over I restricted to c/F). Here with no attributes
   except in the last example.
   1. A, B (no foreign keys) both to C: the product. 2 * 3 = 6 rows.
   2. The same with B empty: 2 * 0 = 0 rows.
   3. The empty schema to C: the empty product, one row.
   4. A --f--> C <--g-- B, all three to X, f and g to the empty path: the
      pullback, the pairs (a, b) with f(a) = g(b).
   5. Pi along the identity mapping gives back the instance.
   The last argument 3 of pi is the term-size bound of the search for
   attribute values (CQL's toCoQuery_max_term_size); no example here has
   a value to search for. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_term Spec.base_map_id Spec.pi_inst
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts [] [] [].
Definition S2 : SCH := mk_sch Ty ["A"; "B"] [] [] [].
Definition T1 : SCH := mk_sch Ty ["C"] [] [] [].
Definition F : MP := mk_map S2 T1 [("A", "C"); ("B", "C")] [] [].

(* 1. a1, a2 : A (rows 0, 1) and b1, b2, b3 : B (rows 2, 3, 4). *)
Definition I : IP :=
  mk_inst S2 [("a1", "A"); ("a2", "A"); ("b1", "B"); ("b2", "B"); ("b3", "B")] [] [].

Example product_size : n_rows (pi dIauto dYauto 50 3 F I) = [("C", 6)].
Proof. vm_compute. reflexivity. Qed.

(* Each row of the result is a choice of one A row and one B row. *)
Example product_rows : show_pi dIauto dYauto 50 3 F I =
  ["part C"; "  gen A.0 : A"; "  gen B.0 : B";
   "  row [A.0->0, B.0->2] nulls []"; "  row [A.0->0, B.0->3] nulls []";
   "  row [A.0->0, B.0->4] nulls []"; "  row [A.0->1, B.0->2] nulls []";
   "  row [A.0->1, B.0->3] nulls []"; "  row [A.0->1, B.0->4] nulls []";
   "values: none listed"; "declared: "; "instance PI"; "entity C";
   "row C.0"; "row C.1"; "row C.2"; "row C.3"; "row C.4"; "row C.5"].
Proof. vm_compute. reflexivity. Qed.

(* 2. *)
Definition Ie : IP := mk_inst S2 [("a1", "A"); ("a2", "A")] [] [].
Example product_with_empty : cmp_pi "P" dIauto dYauto 50 3 F Ie = ["instance P"; "entity C"].
Proof. vm_compute. reflexivity. Qed.

(* 3. *)
Definition S0 : SCH := mk_sch Ty [] [] [] [].
Definition F0 : MP := mk_map S0 T1 [] [] [].
Definition I0 : IP := mk_inst S0 [] [] [].
Example empty_product : cmp_pi "P" dIauto dYauto 50 3 F0 I0 = ["instance P"; "entity C"; "row C.0"].
Proof. vm_compute. reflexivity. Qed.

(* 4. Rows: a1 0, c1 1, a2 2, c2 3, b1 4, b2 5, with f(a1) = c1, f(a2) = c2,
   g(b1) = g(b2) = c1. The pullback is {(a1, b1), (a1, b2)} over c1. *)
Definition Csp : SCH := mk_sch Ty ["A"; "B"; "C"] [("f", ("A", "C")); ("g", ("B", "C"))] [] [].
Definition X1 : SCH := mk_sch Ty ["X"] [] [] [].
Definition G : MP := mk_map Csp X1 [("A", "X"); ("B", "X"); ("C", "X")]
  [("f", ("X", [])); ("g", ("X", []))] [].
Definition K : IP :=
  mk_inst Csp [("a1", "A"); ("a2", "A"); ("b1", "B"); ("b2", "B"); ("c1", "C"); ("c2", "C")] []
  [ieq (fk "f" (gen "a1")) (gen "c1"); ieq (fk "f" (gen "a2")) (gen "c2");
   ieq (fk "g" (gen "b1")) (gen "c1"); ieq (fk "g" (gen "b2")) (gen "c1")].

Example pullback : show_pi dIauto dYauto 50 3 G K =
  ["part X"; "  gen A.0 : A"; "  gen B.0 : B"; "  gen C.0 : C";
   "  eq A.0.f = C.0"; "  eq B.0.g = C.0";
   "  row [A.0->0, B.0->4, C.0->1] nulls []";
   "  row [A.0->0, B.0->5, C.0->1] nulls []"; "values: none listed";
   "declared: "; "instance PI"; "entity X"; "row X.0"; "row X.1"].
Proof. vm_compute. reflexivity. Qed.

(* 5. On A --f--> B with x : B -> Bool: a1, a2 : A, b : B, f(a1) = f(a2) = b,
   x(b) = tt. *)
Definition Ty2 : TS := mk_ts ["Bool"] [("tt", ([], "Bool")); ("ff", ([], "Bool"))] [].
Definition SAB : SCH := mk_sch Ty2 ["A"; "B"] [("f", ("A", "B"))] [("x", ("B", "Bool"))] [].
Definition J : IP := mk_inst SAB [("a1", "A"); ("a2", "A"); ("b", "B")] []
  [ieq (fk "f" (gen "a1")) (gen "b"); ieq (fk "f" (gen "a2")) (gen "b");
   ieq (att "x" (gen "b")) (con "tt")].

Example J_tables : cmp_ta "J" dIauto 50 J =
  ["instance J"; "entity A"; "fk f -> B"; "row 0 | 1"; "row 2 | 1";
   "entity B"; "att x"; "row 1 | ?1.x"].
Proof. vm_compute. reflexivity. Qed.

(* Two A rows into one B row whose x is tt: J again. *)
Example pi_identity : cmp_pi "P" dIauto dYauto 50 3 (map_id "v" SAB) J =
  ["instance P"; "entity A"; "fk f -> B"; "row A.0 | B.0";
   "row A.1 | B.0"; "entity B"; "att x"; "row B.0 | tt"].
Proof. vm_compute. reflexivity. Qed.
