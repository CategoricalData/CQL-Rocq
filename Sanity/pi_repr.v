(* The representable instance y(en) (Spec/pi_repr.v): the instance with one
   generator v of entity en and no equations, saturated.
   Schema: the employees schema of the paper and of CQL, without attributes:
     manager : Employee -> Employee,  worksIn : Employee -> Department,
     secretary : Department -> Employee,
     manager.worksIn = worksIn,  secretary.worksIn = id,
     manager.manager = manager.
   Known fact (Yoneda): the rows of y(en) at entity e are the paths en -> e
   modulo the equations. From Department: v, v.secretary,
   v.secretary.manager. From Employee: v, v.manager, v.worksIn,
   v.worksIn.secretary, v.worksIn.secretary.manager. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.pi_repr
  Examples.base_saturate_kit Examples.base_talg_kit.
Import ListNotations.
Open Scope string_scope.

(* Each line reads "entity row = representative fk->row". *)
Definition rep (d : DEC) (fuel : nat) (S : SCH) (g en : string) : list string :=
  match repr_tables string_dec string_dec string_dec d fuel S g en with
  | rr_ok T => show_run S (run_ok T)
  | rr_stop (rs_not_entity e) => ["not an entity: " ++ e]
  | rr_stop (rs_sat w) => show_run S (run_stop w)
  end.

Definition Ty : TS := mk_ts [] [] [].
Definition Emp : SCH := mk_sch Ty ["Employee"; "Department"]
  [("manager", ("Employee", "Employee")); ("worksIn", ("Employee", "Department"));
   ("secretary", ("Department", "Employee"))] []
  [seq "v" "Employee" (spath "v" ["manager"; "worksIn"]) (spath "v" ["worksIn"]);
   seq "v" "Department" (spath "v" ["secretary"; "worksIn"]) (svar "v");
   seq "v" "Employee" (spath "v" ["manager"; "manager"]) (spath "v" ["manager"])].
(* One Department row, two Employee rows; worksIn of each is v. *)
Example y_department : rep dmon 200 Emp "v" "Department" =
  ["Department 0 = v secretary->1";
   "Employee 1 = v.secretary manager->2 worksIn->0";
   "Employee 2 = v.secretary.manager manager->2 worksIn->0"].
Proof. vm_compute. reflexivity. Qed.

(* Four Employee rows, one Department row. The Department row is written
   v.manager.worksIn, which equals v.worksIn. *)
Example y_employee : rep dmon 200 Emp "v" "Employee" =
  ["Employee 0 = v manager->1 worksIn->2";
   "Employee 1 = v.manager manager->1 worksIn->2";
   "Department 2 = v.manager.worksIn secretary->3";
   "Employee 3 = v.manager.worksIn.secretary manager->4 worksIn->2";
   "Employee 4 = v.manager.worksIn.secretary.manager manager->4 worksIn->2"].
Proof. vm_compute. reflexivity. Qed.

(* y is built only at entities of the schema. *)
Example y_not_entity : rep dmon 200 Emp "v" "Nobody" = ["not an entity: Nobody"].
Proof. vm_compute. reflexivity. Qed.

(* The congruence-closure decider handles ground equations only; the
   schema's equations hold for all v, so it refuses, and so does y. *)
Example y_cong_refuses : rep dcong 200 Emp "v" "Employee" =
  ["STOP decider refused: Congruence closure does not work with universal quantification."].
Proof. vm_compute. reflexivity. Qed.
