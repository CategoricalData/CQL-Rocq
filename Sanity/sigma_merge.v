(* Sigma on instances (Spec/sigma_tables.v, from the presentation of
   Spec/sigma_pres.v), on three small mappings.
   1. A span B1 <-f- A -g-> B2 sent to one entity C, f and g to the empty
      path. I has a : A, p, q : B1, r : B2 with f(a) = p, g(a) = r.
      Known fact: Sigma here is the pushout, the disjoint union of all
      generators with a = p and a = r: C has two rows, {a, p, r} and {q}.
   2. The inclusion of {A} into A --f--> B with x : B -> Bool, on two A rows.
      Known fact: Sigma adds freely: one new B row a.f for each a, and each
      new x cell is a fresh labelled null (a generator of the type algebra
      with no equation).
   3. The identity mapping. Known fact: Sigma gives back the instance. *)

From Stdlib Require Import List String ZArith.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_diverge_guard Spec.base_talg Spec.sigma_pres Spec.sigma_tables
  Spec.base_map_id
  Examples.base_schema_check_kit Examples.base_mapping_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

(* The type algebra of a result, written briefly: a generator for the
   cell a of row x as ?x.a, a labelled null as its name. *)
Definition tg_str (y : talg_gen string K) : string :=
  match y with inl s => s | inr (x, (_, a)) => "?" ++ nat_str x ++ "." ++ a end.
Definition tt_str (t : term string string string Empty_set Empty_set Empty_set
                          (talg_gen string K) string) : string :=
  match t with
  | t_sk _ _ _ _ _ _ _ _ y => tg_str y
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | _ => "(other term)"
  end.
Definition talg_lines (r : SGR) : list string :=
  match r with
  | sgt_ok o =>
      map (fun p => "gen " ++ tg_str (fst p) ++ " : " ++ snd p) (talg_sks (sgt_out_talg o))
      ++ map (fun e => "eq " ++ tt_str (fst e) ++ " = " ++ tt_str (snd e)) (talg_eqs (sgt_out_talg o))
  | sgt_stop _ => ["stopped"]
  end.

(* 1. The pushout. *)
Definition E : TS := mk_ts [] [] [].
Definition Span : SCH := mk_sch E ["A"; "B1"; "B2"] [fkd "f" "A" "B1"; fkd "g" "A" "B2"] [] [].
Definition C1 : SCH := mk_sch E ["C"] [] [] [].
Definition P : MAP := mk_map Span C1 [("A", "C"); ("B1", "C"); ("B2", "C")]
  [(("A", "f"), ("C", [])); (("A", "g"), ("C", []))] [].
Definition I : IP := mk_inst Span [("a", "A"); ("p", "B1"); ("q", "B1"); ("r", "B2")] []
  [(fk ("A", "f") (gn "a"), gn "p"); (fk ("A", "g") (gn "a"), gn "r")].

(* The presentation Sigma builds: every generator now in C, the equations
   carried along with f and g erased. *)
Example pushout_pres : show_sres (sp P I) =
  ["schema entities: C"; "gen a : C"; "gen p : C"; "gen q : C"; "gen r : C";
   "eq gen:a = gen:p"; "eq gen:a = gen:r"].
Proof. vm_compute. reflexivity. Qed.

(* Its tables: two rows, named by a representative. *)
Example pushout_rows : sgt_show P (sgt dv_def dauto 200 P I) =
  ["C 0 = gen:a"; "C 1 = gen:q"; "talg: 0 generators, 0 equations"].
Proof. vm_compute. reflexivity. Qed.

Example pushout_size : sgt_sizes P (sgt dv_def dauto 200 P I) = [("C", 2)].
Proof. vm_compute. reflexivity. Qed.

(* 2. Free extension along an inclusion. *)
Definition Ty : TS := mk_ts ["Bool"] (consts "Bool" ["tt"; "ff"]) [].
Definition A1 : SCH := mk_sch Ty ["A"] [] [] [].
Definition AB : SCH := mk_sch Ty ["A"; "B"] [fkd "f" "A" "B"] [attd "x" "B" "Bool"] [].
Definition Inc : MAP := mk_map A1 AB [("A", "A")] [] [].
Definition I2 : IP := mk_inst A1 [("a1", "A"); ("a2", "A")] [] [].

Example free_rows : sgt_show Inc (sgt dv_def dauto 200 Inc I2) =
  ["A 0 = gen:a1 f->1"; "B 1 = gen:a1.f"; "A 2 = gen:a2 f->3";
   "B 3 = gen:a2.f"; "talg: 2 generators, 0 equations"].
Proof. vm_compute. reflexivity. Qed.

(* Two fresh nulls, nothing said about them. *)
Example free_nulls : talg_lines (sgt dv_def dauto 200 Inc I2) =
  ["gen ?1.x : Bool"; "gen ?3.x : Bool"].
Proof. vm_compute. reflexivity. Qed.

(* 3. Along the identity, on an instance of AB with a1.f = b, b.x = tt and
   a2.f not given. B has two rows: b (written by its representative a1.f)
   and the new row a2.f. *)
Definition I3 : IP := mk_inst AB [("a1", "A"); ("a2", "A"); ("b", "B")] []
  [(fk ("A", "f") (gn "a1"), gn "b"); (at_ ("B", "x") (gn "b"), ap "tt" [])].

Example id_rows : sgt_show (map_id "v" AB) (sgt dv_def dauto 200 (map_id "v" AB) I3) =
  ["A 0 = gen:a1 f->1"; "B 1 = gen:a1.f"; "A 2 = gen:a2 f->3";
   "B 3 = gen:a2.f"; "talg: 2 generators, 1 equations"].
Proof. vm_compute. reflexivity. Qed.

Example id_talg : talg_lines (sgt dv_def dauto 200 (map_id "v" AB) I3) =
  ["gen ?1.x : Bool"; "gen ?3.x : Bool"; "eq ?1.x = tt"].
Proof. vm_compute. reflexivity. Qed.
