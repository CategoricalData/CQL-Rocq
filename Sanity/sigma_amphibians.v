(* Sigma on instances (Spec/sigma_tables.v), on CQL's amphibians example
   (the Sigma example shipped with CQL).
   C: Amphibian with IsAL to LandAnimal and IsAW to WaterAnimal, each entity
      with one String attribute.
   D: the same with a new entity yAnimal, foreign keys yIsALL, yIsAWW into it,
      and the path equation yIsAL.yIsALL = yIsAW.yIsAWW on yAmphibian.
   F : C -> D the inclusion. I: 2 amphibians, 5 land animals, 4 water
   animals, amphibian a1 being land animal l1 and water animal w2, a2 being
   l2 and w3.
   Known fact: Sigma_F(I) keeps the 2, 5 and 4 rows and has 7 animals:
   one per land or water animal, 9 in all, with l1 ~ w2 and l2 ~ w3 merged
   by the path equation. *)

From Stdlib Require Import List String ZArith.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_diverge_guard Spec.base_talg Spec.sigma_pres Spec.sigma_tables
  Examples.base_schema_check_kit Examples.base_mapping_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS :=
  mk_ts ["String"] (consts "String" ["gecko"; "frog"; "human"; "cow"; "horse"; "dolphin"; "fish"]) [].
Definition C : SCH :=
  mk_sch Ty ["Amphibian"; "LandAnimal"; "WaterAnimal"]
    [fkd "IsAL" "Amphibian" "LandAnimal"; fkd "IsAW" "Amphibian" "WaterAnimal"]
    [attd "attA" "Amphibian" "String"; attd "attL" "LandAnimal" "String";
     attd "attW" "WaterAnimal" "String"] [].
Definition D : SCH :=
  mk_sch Ty ["yAmphibian"; "yLandAnimal"; "yWaterAnimal"; "yAnimal"]
    [fkd "yIsAL" "yAmphibian" "yLandAnimal"; fkd "yIsAW" "yAmphibian" "yWaterAnimal";
     fkd "yIsALL" "yLandAnimal" "yAnimal"; fkd "yIsAWW" "yWaterAnimal" "yAnimal"]
    [attd "yattA" "yAmphibian" "String"; attd "yattL" "yLandAnimal" "String";
     attd "yattW" "yWaterAnimal" "String"]
    [peq "yAmphibian" [("yAmphibian", "yIsAL"); ("yLandAnimal", "yIsALL")]
                      [("yAmphibian", "yIsAW"); ("yWaterAnimal", "yIsAWW")]].
Definition F : MAP :=
  mk_map C D
    [("Amphibian", "yAmphibian"); ("LandAnimal", "yLandAnimal"); ("WaterAnimal", "yWaterAnimal")]
    [(("Amphibian", "IsAL"), ("yAmphibian", [("yAmphibian", "yIsAL")]));
     (("Amphibian", "IsAW"), ("yAmphibian", [("yAmphibian", "yIsAW")]))]
    [(("Amphibian", "attA"), dotted D "yAmphibian" ["yattA"]);
     (("LandAnimal", "attL"), dotted D "yLandAnimal" ["yattL"]);
     (("WaterAnimal", "attW"), dotted D "yWaterAnimal" ["yattW"])].
Definition c (s : string) : TM := ap s [].
Definition I : IP :=
  mk_inst C
    [("a1", "Amphibian"); ("a2", "Amphibian");
     ("l1", "LandAnimal"); ("l2", "LandAnimal"); ("l3", "LandAnimal");
     ("l4", "LandAnimal"); ("l5", "LandAnimal");
     ("w1", "WaterAnimal"); ("w2", "WaterAnimal"); ("w3", "WaterAnimal"); ("w4", "WaterAnimal")]
    []
    [(at_ ("Amphibian", "attA") (gn "a1"), c "gecko"); (at_ ("Amphibian", "attA") (gn "a2"), c "frog");
     (at_ ("LandAnimal", "attL") (gn "l1"), c "gecko"); (at_ ("LandAnimal", "attL") (gn "l2"), c "frog");
     (at_ ("LandAnimal", "attL") (gn "l3"), c "human"); (at_ ("LandAnimal", "attL") (gn "l4"), c "cow");
     (at_ ("LandAnimal", "attL") (gn "l5"), c "horse"); (at_ ("WaterAnimal", "attW") (gn "w1"), c "fish");
     (at_ ("WaterAnimal", "attW") (gn "w2"), c "gecko"); (at_ ("WaterAnimal", "attW") (gn "w3"), c "frog");
     (at_ ("WaterAnimal", "attW") (gn "w4"), c "dolphin");
     (fk ("Amphibian", "IsAL") (gn "a1"), gn "l1"); (fk ("Amphibian", "IsAL") (gn "a2"), gn "l2");
     (fk ("Amphibian", "IsAW") (gn "a1"), gn "w2"); (fk ("Amphibian", "IsAW") (gn "a2"), gn "w3")].
Definition r : SGR := sgt dv_def dauto 200 F I.

Example amph_sizes : sgt_sizes F r =
  [("yAmphibian", 2); ("yLandAnimal", 5); ("yWaterAnimal", 4); ("yAnimal", 7)].
Proof. vm_compute. reflexivity. Qed.

(* The rows with a representative each. Land animal 1 is l1 (= a1.yIsAL)
   and water animal 3 is w2 (= a1.yIsAW); both reach animal 2. The type
   algebra has one generator per attribute cell (2 + 5 + 4) and one
   equation per value given in I. *)
Example amph_rows : sgt_show F r =
  ["yAmphibian 0 = gen:a1 yIsAL->1 yIsAW->3";
   "yLandAnimal 1 = gen:a1.yIsAL yIsALL->2";
   "yAnimal 2 = gen:a1.yIsAL.yIsALL";
   "yWaterAnimal 3 = gen:a1.yIsAW yIsAWW->2";
   "yAmphibian 4 = gen:a2 yIsAL->5 yIsAW->7";
   "yLandAnimal 5 = gen:a2.yIsAL yIsALL->6";
   "yAnimal 6 = gen:a2.yIsAL.yIsALL";
   "yWaterAnimal 7 = gen:a2.yIsAW yIsAWW->6";
   "yLandAnimal 8 = gen:l3 yIsALL->9"; "yAnimal 9 = gen:l3.yIsALL";
   "yLandAnimal 10 = gen:l4 yIsALL->11"; "yAnimal 11 = gen:l4.yIsALL";
   "yLandAnimal 12 = gen:l5 yIsALL->13"; "yAnimal 13 = gen:l5.yIsALL";
   "yWaterAnimal 14 = gen:w1 yIsAWW->15"; "yAnimal 15 = gen:w1.yIsAWW";
   "yWaterAnimal 16 = gen:w4 yIsAWW->17"; "yAnimal 17 = gen:w4.yIsAWW";
   "talg: 11 generators, 11 equations"].
Proof. vm_compute. reflexivity. Qed.

(* The same tables in CQL's comparison format. *)
Example amph_tables : sgt_cmp "J" F r =
  ["instance J"; "entity yAmphibian"; "fk yIsAL -> yLandAnimal";
   "fk yIsAW -> yWaterAnimal"; "row 0 | 1 | 3"; "row 4 | 5 | 7";
   "entity yLandAnimal"; "fk yIsALL -> yAnimal"; "row 1 | 2";
   "row 5 | 6"; "row 8 | 9"; "row 10 | 11"; "row 12 | 13";
   "entity yWaterAnimal"; "fk yIsAWW -> yAnimal"; "row 3 | 2";
   "row 7 | 6"; "row 14 | 15"; "row 16 | 17"; "entity yAnimal"; "row 2";
   "row 6"; "row 9"; "row 11"; "row 13"; "row 15"; "row 17"].
Proof. vm_compute. reflexivity. Qed.
