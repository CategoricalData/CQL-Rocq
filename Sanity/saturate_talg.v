(* Saturation (Spec/base_saturate.v) and the type algebra
   (Spec/base_talg.v) on small instances.
   Schema S:   A --f--> B,   attribute x : B -> Bool,   no equations.
   Saturation must give the free model of the entity side: one row per
   generator, one more row of B for each a.f that no equation identifies
   with another, and rows merged exactly when an equation says so. The
   type algebra must have one generator per (row, attribute) cell and
   per labelled null, and the instance's attribute equations rewritten
   onto those generators.
   A schema equation g.g = g on a loop E --g--> E gives a finite model; with
   no equation the model is infinite and saturation must stop at its step
   limit. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Examples.base_saturate_kit Examples.base_talg_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["Bool"] [("tt", ([], "Bool")); ("ff", ([], "Bool"))] [].
Definition S : SCH := mk_sch Ty ["A"; "B"] [("f", ("A", "B"))] [("x", ("B", "Bool"))] [].

(* Each line of show_run reads "entity row = representative fk->row". *)

(* Two A generators, nothing else: B gets the two rows a1.f and a2.f. *)
Definition I0 : IP := mk_inst S [("a1", "A"); ("a2", "A")] [] [].
Example I0_rows : show_run S (sat dcong 50 I0) =
  ["A 0 = a1 f->1"; "B 1 = a1.f"; "A 2 = a2 f->3"; "B 3 = a2.f"].
Proof. vm_compute. reflexivity. Qed.

(* The equation a1.f = a2.f merges the two B rows into one. *)
Definition I1 : IP := mk_inst S [("a1", "A"); ("a2", "A")] []
  [ieq (fk "f" (gen "a1")) (fk "f" (gen "a2"))].
Example I1_rows : show_run S (sat dcong 50 I1) =
  ["A 0 = a1 f->1"; "B 1 = a1.f"; "A 2 = a2 f->1"].
Proof. vm_compute. reflexivity. Qed.

(* A B generator b with a1.f = b: b and a1.f are one row (row 1), a2.f
   is another. Attribute values: b.x = tt, a2.f.x = n, n a labelled null. *)
Definition I2 : IP := mk_inst S [("a1", "A"); ("a2", "A"); ("b", "B")] [("n", "Bool")]
  [ieq (fk "f" (gen "a1")) (gen "b"); ieq (att "x" (gen "b")) (con "tt");
   ieq (att "x" (fk "f" (gen "a2"))) (sk "n")].
Example I2_rows : show_run S (sat dcong 50 I2) =
  ["A 0 = a1 f->1"; "B 1 = a1.f"; "A 2 = a2 f->3"; "B 3 = a2.f"].
Proof. vm_compute. reflexivity. Qed.

Definition gen_row (I : IP) (g : string) : option nat :=
  match sat dcong 50 I with
  | run_ok T => sat_gen string_dec string_dec T g
  | run_stop _ => None
  end.
Example I2_gen_rows : map (gen_row I2) ["a1"; "a2"; "b"] = [Some 0; Some 2; Some 1].
Proof. vm_compute. reflexivity. Qed.

(* The type algebra of I2: the null n and one generator per B row for x
   (written inr (row, x)), with the two attribute equations moved onto
   them. *)
Example I2_talg : show_ta (ta dcong 50 I2) =
  ["gen n : Bool"; "gen inr (1, x) : Bool"; "gen inr (3, x) : Bool";
   "eq inr (1, x) = tt"; "eq inr (3, x) = n"].
Proof. vm_compute. reflexivity. Qed.

(* The type algebra of I0: two free cells, no equations. *)
Example I0_talg : show_ta (ta dcong 50 I0) =
  ["gen inr (1, x) : Bool"; "gen inr (3, x) : Bool"].
Proof. vm_compute. reflexivity. Qed.

(* The loop with g.g = g: rows e and e.g, and e.g.g is e.g again. *)
Definition SL : SCH := mk_sch Ty ["E"] [("g", ("E", "E"))] []
  [seq "v" "E" (spath "v" ["g"; "g"]) (spath "v" ["g"])].
Definition IL : IP := mk_inst SL [("e", "E")] [] [].
Example loop_rows : show_run SL (sat dmon 50 IL) = ["E 0 = e g->1"; "E 1 = e.g g->1"].
Proof. vm_compute. reflexivity. Qed.

(* The loop with no equation: e, e.g, e.g.g, ... never ends. *)
Definition SL0 : SCH := mk_sch Ty ["E"] [("g", ("E", "E"))] [] [].
Definition IL0 : IP := mk_inst SL0 [("e", "E")] [] [].
Example loop_free_stops : show_run SL0 (sat dcong 50 IL0) = ["STOP saturation out of steps"].
Proof. vm_compute. reflexivity. Qed.
