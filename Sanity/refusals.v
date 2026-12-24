(* Refusals: inputs that the definitions must reject rather than answer.
   Delta (Spec/delta_inst.v) along a mapping that leaves an entity or a
   foreign key without an image; saturation (Spec/base_saturate.v) of an
   instance whose equation names an undeclared generator, or whose
   generator has an undeclared entity; and a decider that refuses.
   Schemas: S = A --f--> B and T = one entity C; J has one row c.
   Known fact: a mapping must send every entity and foreign key, and an
   instance must be well-sorted. The last example shows that with a
   complete mapping the same J gives an answer. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.delta_inst
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit.
Import ListNotations.
Open Scope string_scope.

Definition E : TS := mk_ts [] [] [].
Definition S : SCH := mk_sch E ["A"; "B"] [("f", ("A", "B"))] [] [].
Definition T : SCH := mk_sch E ["C"] [] [] [].
Definition J : IP := mk_inst T [("c", "C")] [] [].

Example delta_no_entity_image :
  cmp_delta "J" "D" dcong 50 (mk_map S T [("A", "C")] [("f", ("C", []))] []) J =
  ["error delta: entity B has no image"].
Proof. vm_compute. reflexivity. Qed.

Example delta_no_fk_image :
  cmp_delta "J" "D" dcong 50 (mk_map S T [("A", "C"); ("B", "C")] [] []) J =
  ["error delta: foreign key f has no image"].
Proof. vm_compute. reflexivity. Qed.

Example delta_complete :
  cmp_delta "J" "D" dcong 50 (mk_map S T [("A", "C"); ("B", "C")] [("f", ("C", []))] []) J =
  ["instance J"; "entity C"; "row 0"; "instance D"; "entity A";
   "fk f -> B"; "row A.0 | B.0"; "entity B"; "row B.0"].
Proof. vm_compute. reflexivity. Qed.

(* c = zz, with zz not declared. *)
Definition Bad_gen : IP := mk_inst T [("c", "C")] [] [ieq (gen "c") (gen "zz")].
Example sat_undeclared_gen : sat_cmp "B" dcong 50 Bad_gen =
  ["error decider refused: the theory is not well-sorted"].
Proof. vm_compute. reflexivity. Qed.

(* c : Nope, with Nope not an entity of T. *)
Definition Bad_en : IP := mk_inst T [("c", "Nope")] [] [].
Example sat_undeclared_entity : sat_cmp "B" dcong 50 Bad_en =
  ["error decider refused: the theory is not well-sorted"].
Proof. vm_compute. reflexivity. Qed.

(* A decider that refuses every theory: saturation reports it. *)
Example sat_decider_refuses : sat_cmp "J" drefuse 50 J =
  ["error decider refused: refused by test decider"].
Proof. vm_compute. reflexivity. Qed.
