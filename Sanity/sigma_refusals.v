(* Sigma (Spec/sigma_tables.v) where the answer is infinite.
   F includes {A} into the loop schema A --g--> A with no equation; I has
   one row a. Sigma_F(I) is the free model a, a.g, a.g.g, ...: infinite.
   Known fact: no finite table is right here, so Sigma must refuse.
   With CQL's default options the divergence guard (Spec/base_diverge_guard.v)
   refuses before saturating; with the guard off, saturation runs out of
   steps. *)

From Stdlib Require Import List String ZArith.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_diverge_guard Spec.base_talg Spec.sigma_pres Spec.sigma_tables
  Examples.base_schema_check_kit Examples.base_mapping_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

Definition E : TS := mk_ts [] [] [].
Definition A1 : SCH := mk_sch E ["A"] [] [] [].
Definition L : SCH := mk_sch E ["A"] [fkd "g" "A" "A"] [] [].
Definition Inc : MAP := mk_map A1 L [("A", "A")] [] [].
Definition I : IP := mk_inst A1 [("a", "A")] [] [].

Example sigma_guard : sgt_cmp "J" Inc (sgt dv_def dauto 200 Inc I) =
  ["error may diverge at foreign key A.g"].
Proof. vm_compute. reflexivity. Qed.

Example sigma_out_of_steps : sgt_cmp "J" Inc (sgt dv_off dauto 30 Inc I) =
  ["error saturation out of steps"].
Proof. vm_compute. reflexivity. Qed.
