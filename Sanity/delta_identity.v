(* Delta on instances (Spec/delta_inst.v) along two simple mappings.
   1. The identity mapping (Spec/base_map_id.v) on S = A --f--> B with
      x : B -> Bool. I has a1, a2, a3 : A and b1, b2 : B with a1.f = a2.f = b1;
      a3.f is not given, so saturation adds the row a3.f to B.
      Known fact: Delta along the identity gives back I's tables, row for
      row (B has three rows: b1, a3.f, b2).
   2. G : (X --g--> Y) -> (one entity C) sending X and Y to C and g to the
      empty path. J has two C rows.
      Known fact: Delta_G(J)(X) = J(C) = Delta_G(J)(Y), and g acts as the
      identity J(id_C). *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.delta_inst Spec.base_map_id
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["Bool"] [("tt", ([], "Bool")); ("ff", ([], "Bool"))] [].
Definition S : SCH := mk_sch Ty ["A"; "B"] [("f", ("A", "B"))] [("x", ("B", "Bool"))] [].
Definition I : IP := mk_inst S
  [("a1", "A"); ("a2", "A"); ("a3", "A"); ("b1", "B"); ("b2", "B")] []
  [ieq (fk "f" (gen "a1")) (gen "b1"); ieq (fk "f" (gen "a2")) (gen "b1");
   ieq (att "x" (gen "b1")) (con "tt"); ieq (att "x" (gen "b2")) (con "ff")].

(* First I's own tables (rows 0 a1, 1 b1, 2 a2, 3 a3, 4 a3.f, 5 b2), then
   Delta along the identity, rows named entity.row. *)
Example delta_id : cmp_delta "I" "D" dcong 50 (map_id "v" S) I =
  ["instance I"; "entity A"; "fk f -> B"; "row 0 | 1"; "row 2 | 1";
   "row 3 | 4"; "entity B"; "att x"; "row 1 | ?1.x"; "row 4 | ?4.x";
   "row 5 | ?5.x";
   "instance D"; "entity A"; "fk f -> B";
   "row A.0 | B.1"; "row A.2 | B.1"; "row A.3 | B.4"; "entity B";
   "att x"; "row B.1 | ?1.x"; "row B.4 | ?4.x"; "row B.5 | ?5.x"].
Proof. vm_compute. reflexivity. Qed.

Definition E : TS := mk_ts [] [] [].
Definition XY : SCH := mk_sch E ["X"; "Y"] [("g", ("X", "Y"))] [] [].
Definition C1 : SCH := mk_sch E ["C"] [] [] [].
Definition G : MP := mk_map XY C1 [("X", "C"); ("Y", "C")] [("g", ("C", []))] [].
Definition J : IP := mk_inst C1 [("c1", "C"); ("c2", "C")] [] [].

(* Two X rows and two Y rows, one per C row, and g sends X.i to Y.i. *)
Example delta_collapse : cmp_delta "J" "D" dcong 50 G J =
  ["instance J"; "entity C"; "row 0"; "row 1";
   "instance D"; "entity X"; "fk g -> Y"; "row X.0 | Y.0"; "row X.1 | Y.1";
   "entity Y"; "row Y.0"; "row Y.1"].
Proof. vm_compute. reflexivity. Qed.
