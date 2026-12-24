(* The counit epsilon : Sigma_F(Delta_F(J)) -> J of Sigma -| Delta
   (Spec/sd_counit.v).
   F sends A and B to one entity C, and x : A -> Bool to y : C -> Bool.
   B has no attribute.
   J: c1, c2 : C with y(c1) = tt.
   Known facts: Delta_F(J) has c1, c2 at A and again at B; Sigma_F of that
   is the disjoint union, 4 rows of C; epsilon is the fold map, sending the
   A copy and the B copy of each c_i to c_i, and each y cell to the y cell
   of J at the image row. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.sd_counit
  Examples.base_schema_check_kit Examples.base_mapping_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sd_counit_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["Bool"] (consts "Bool" ["tt"; "ff"]) [].
Definition S2 : SCH := mk_sch Ty ["A"; "B"] [] [attd "x" "A" "Bool"] [].
Definition T1 : SCH := mk_sch Ty ["C"] [] [attd "y" "C" "Bool"] [].
Definition F : MAP := mk_map S2 T1 [("A", "C"); ("B", "C")] []
  [(("A", "x"), lam "v" "C" (satt ("C", "y") (sv "v")))].
Definition J : IP := mk_inst T1 [("c1", "C"); ("c2", "C")] []
  [(at_ ("C", "y") (gn "c1"), ap "tt" [])].
Example counit_ok : kind_sdc (sdcp dv_def dauto 200 dv_def kauto 200 F J) = "ok".
Proof. vm_compute. reflexivity. Qed.

(* Source rows 0, 1 come from the A copy, 2, 3 from the B copy. The
   nullmap lines ?j0.y, ?j1.y are J's own cells, carried through Delta as
   labelled nulls. *)
Example counit_transform : sdc_cmp "eps" dv_def dauto 200 dv_def kauto 200 F J =
  ["transform eps"; "side src"; "entity C"; "att y"; "row 0 | ?0.y";
   "row 1 | ?1.y"; "row 2 | ?2.y"; "row 3 | ?3.y"; "side dst";
   "entity C"; "att y"; "row 0 | ?0.y"; "row 1 | ?1.y"; "map C 0 -> 0";
   "map C 1 -> 1"; "map C 2 -> 0"; "map C 3 -> 1";
   "nullmap ?j0.y -> ?0.y"; "nullmap ?j1.y -> ?1.y";
   "nullmap ?0.y -> ?0.y"; "nullmap ?1.y -> ?1.y";
   "nullmap ?2.y -> ?0.y"; "nullmap ?3.y -> ?1.y"].
Proof. vm_compute. reflexivity. Qed.

(* The images of the generators of Sigma's presentation (the rows of
   Delta_F(J)) and of its labelled nulls. *)
Example counit_gens : sdc_show dv_def dauto 200 dv_def kauto 200 F J =
  ["gen A.0 -> c1"; "gen A.1 -> c2"; "gen B.0 -> c1"; "gen B.1 -> c2";
   "sk ?0.y -> c1.y"; "sk ?1.y -> c2.y"; "delta rows: 4";
   "sigma rows: 4"].
Proof. vm_compute. reflexivity. Qed.
