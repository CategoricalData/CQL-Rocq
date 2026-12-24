(* The unit eta : I -> Delta_F(Sigma_F(I)) of Sigma -| Delta (Spec/sd_unit.v).
   F sends A and B to one entity C, and the attribute x : A -> Bool to
   y : C -> Bool. B has no attribute.
   I: a1, a2 : A with x(a1) = tt, and b1 : B.
   Known facts: Sigma_F(I)(C) is the disjoint union {a1, a2, b1}; Delta of
   that has those three rows at A and again at B; eta sends each generator
   to its own copy (a1 to A.0, a2 to A.1, b1 to B.2), and each x cell of I to
   the y cell of its row. The y cell of b1's row is a fresh null of Sigma,
   since B has no attribute to give it a value. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.sd_unit
  Examples.base_schema_check_kit Examples.base_mapping_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sd_unit_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["Bool"] (consts "Bool" ["tt"; "ff"]) [].
Definition S2 : SCH := mk_sch Ty ["A"; "B"] [] [attd "x" "A" "Bool"] [].
Definition T1 : SCH := mk_sch Ty ["C"] [] [attd "y" "C" "Bool"] [].
Definition F : MAP := mk_map S2 T1 [("A", "C"); ("B", "C")] []
  [(("A", "x"), lam "v" "C" (satt ("C", "y") (sv "v")))].
Definition I : IP := mk_inst S2 [("a1", "A"); ("a2", "A"); ("b1", "B")] []
  [(at_ ("A", "x") (gn "a1"), ap "tt" [])].
Example unit_ok : kind_sd (sdu dv_def dauto 200 F I) = "ok".
Proof. vm_compute. reflexivity. Qed.

(* The transform, in CQL's comparison format: its source I, its target
   Delta_F(Sigma_F(I)), the image of each row and of each attribute cell. *)
Example unit_transform : sdu_cmp "eta" dv_def dauto 200 F I =
  ["transform eta"; "side src"; "entity A"; "att x"; "row 0 | ?0.x";
   "row 1 | ?1.x"; "entity B"; "row 2"; "side dst"; "entity A"; "att x";
   "row A.0 | ?0.y"; "row A.1 | ?1.y"; "row A.2 | ?2.y"; "entity B";
   "row B.0"; "row B.1"; "row B.2"; "map A 0 -> A.0"; "map A 1 -> A.1";
   "map B 2 -> B.2"; "nullmap ?0.x -> ?0.y"; "nullmap ?1.x -> ?1.y"].
Proof. vm_compute. reflexivity. Qed.

(* The images of the generators, as the transform stores them. *)
Example unit_gens : sdu_show dv_def dauto 200 F I =
  ["gen a1 -> ROW:A.0"; "gen a2 -> ROW:A.1"; "gen b1 -> ROW:B.2";
   "delta rows: 6"].
Proof. vm_compute. reflexivity. Qed.
