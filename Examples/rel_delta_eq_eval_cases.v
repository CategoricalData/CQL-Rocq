(* Examples for piece rel-delta-eq-eval: small and
   degenerate inputs, each run through both halves of the statement by
   Examples.rel_delta_eq_eval_kit (half_eval, half_coeval). The results
   are read by Compute; the main ones are fixed by
   the lemmas at the end (vm_compute). Evidence on one input, not
   proofs. *)
From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_diverge_guard
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit Examples.eval_coeval_kit
  Examples.rel_delta_eq_eval_kit.
From CqlCoq Require Examples.rel_toquery_kit.
Import ListNotations.
Open Scope string_scope.

(* runs: J by the congruence decider (fuel 200); toCoQuery with CQL's
   prover auto for y(e) (fuel 200); coeval with the auto decider, fuel
   200, talg_reduction 0, require_consistency false, fast check on;
   eval's q: J's own decider (never asked: toQuery has no WHERE). *)
Definition HE (F : MP) (J : IP) := half_eval "v" dcong 200 (qJ dcong 200 J) F J.
Definition HC (F : MP) (J : IP) :=
  half_coeval [] dcong 200 dYauto 200 dv_def dautoC 200 0%Z false true F J.
Definition SZ (F : MP) (J : IP) :=
  (sizes_eval "v" dcong 200 (qJ dcong 200 J) F J,
   sizes_coeval dcong 200 dYauto 200 dv_def dautoC 200 0%Z false true F J).
Definition SHOW (F : MP) (J : IP) :=
  show_coeval dcong 200 dYauto 200 dv_def dautoC 200 0%Z false true F J.

Definition Ty : TS := mk_ts ["String"] [("c", ([], "String")); ("d", ([], "String"))] [].

(* ---- one: one table, two rows, one value known, one a null ---- *)
Definition S1 : SCH := mk_sch Ty ["A"] [] [("n", ("A", "String"))] [].
Definition T1 : SCH := mk_sch Ty ["X"] [] [("p", ("X", "String"))] [].
Definition F1 : MP := mk_map S1 T1 [("A", "X")] [] [("n", ai "x" "X" (satt "p" (svar "x")))].
Definition J1 : IP := mk_inst T1 [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- merge: A -k-> B both sent to X, k to the empty path ---- *)
Definition S2 : SCH := mk_sch Ty ["A"; "B"] [("k", ("A", "B"))]
  [("na", ("A", "String")); ("nb", ("B", "String"))] [].
Definition F2 : MP := mk_map S2 T1 [("A", "X"); ("B", "X")] [("k", ("X", []))]
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")))].

(* ---- not_onto: rel_toquery_kit's ow_F (k -> g.h, l -> identity,
        n -> f(x.p, x.g.h.q); W, Y have no preimage) ---- *)
Definition F3 : MP := Examples.rel_toquery_kit.ow_F.
Definition J3 : IP := mk_inst Examples.rel_toquery_kit.ow_T
  [("x1", "X"); ("x2", "X"); ("y1", "Y"); ("z1", "Z"); ("w1", "W")] []
  [ieq (fk "g" (gen "x1")) (gen "y1"); ieq (fk "h" (gen "y1")) (gen "z1");
   ieq (att "p" (gen "x1")) (con "c"); ieq (att "q" (gen "z1")) (con "c")].

(* ---- empty_src: S has no entities ---- *)
Definition S4 : SCH := mk_sch Ty [] [] [] [].
Definition F4 : MP := mk_map S4 T1 [] [] [].

(* ---- empty_J: J has no rows ---- *)
Definition J5 : IP := mk_inst T1 [] [] [].

(* ---- empty_entity: F hits an entity Y with no rows ---- *)
Definition S6 : SCH := mk_sch Ty ["A"; "B"] [] [("na", ("A", "String")); ("nb", ("B", "String"))] [].
Definition T6 : SCH := mk_sch Ty ["X"; "Y"] [] [("p", ("X", "String")); ("r", ("Y", "String"))] [].
Definition F6 : MP := mk_map S6 T6 [("A", "X"); ("B", "Y")] []
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "y" "Y" (satt "r" (svar "y")))].
Definition J6 : IP := mk_inst T6 [("x1", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- deep2 / deep3: the size-3 search of toCoQuery. Typeside h, g
        with g(h(x)) = x; n -> h(h(x.p)) needs g(g(v.n)) (size 4) to
        name x.p back, n -> h(h(h(x.p))) needs size 5 ---- *)
Definition Tyh : TS := mk_ts ["String"]
  [("c", ([], "String")); ("h", (["String"], "String")); ("g", (["String"], "String"))]
  [tseq [("x", "String")] (tapp "g" [tapp "h" [tvar "x"]]) (tvar "x")].
Definition S7 : SCH := mk_sch Tyh ["A"] [] [("n", ("A", "String"))] [].
Definition T7 : SCH := mk_sch Tyh ["X"] [] [("p", ("X", "String"))] [].
Definition F7 : MP := mk_map S7 T7 [("A", "X")] []
  [("n", ai "x" "X" (sapp "h" [sapp "h" [satt "p" (svar "x")]]))].
Definition F7b : MP := mk_map S7 T7 [("A", "X")] []
  [("n", ai "x" "X" (sapp "h" [sapp "h" [sapp "h" [satt "p" (svar "x")]]]))].
Definition J7 : IP := mk_inst T7 [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- ts_eq: a typeside equation h(c) = d; n -> h(x.p) with x1.p = c:
        is delta's value h(c) or d, and is eval's the same term? ---- *)
Definition Tye : TS := mk_ts ["String"]
  [("c", ([], "String")); ("d", ([], "String")); ("h", (["String"], "String"))]
  [tseq [] (tapp "h" [tcon "c"]) (tcon "d")].
Definition S8 : SCH := mk_sch Tye ["A"] [] [("n", ("A", "String"))] [].
Definition T8 : SCH := mk_sch Tye ["X"] [] [("p", ("X", "String"))] [].
Definition F8 : MP := mk_map S8 T8 [("A", "X")] [] [("n", ai "x" "X" (sapp "h" [satt "p" (svar "x")]))].
Definition J8 : IP := mk_inst T8 [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- dup_T / dup_S: an entity named twice ---- *)
Definition T9 : SCH := mk_sch Ty ["X"; "X"] [] [("p", ("X", "String"))] [].
Definition F9 : MP := mk_map S1 T9 [("A", "X")] [] [("n", ai "x" "X" (satt "p" (svar "x")))].
Definition J9 : IP := mk_inst T9 [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].
Definition S9 : SCH := mk_sch Ty ["A"; "A"] [] [("n", ("A", "String"))] [].
Definition F9b : MP := mk_map S9 T1 [("A", "X")] [] [("n", ai "x" "X" (satt "p" (svar "x")))].

(* ---- fk_cycle: T has f: X -> X with f.f = id; S's k: A -> A goes to
        f.f (= identity in T), S's l: A -> A goes to f ---- *)
Definition T11 : SCH := mk_sch Ty ["X"] [("f", ("X", "X"))] [("p", ("X", "String"))]
  [seq "v" "X" (spath "v" ["f"; "f"]) (svar "v")].
Definition S11 : SCH := mk_sch Ty ["A"] [("k", ("A", "A")); ("l", ("A", "A"))] [("n", ("A", "String"))] [].
Definition F11 : MP := mk_map S11 T11 [("A", "X")] [("k", ("X", ["f"; "f"])); ("l", ("X", ["f"]))]
  [("n", ai "x" "X" (satt "p" (spath "x" ["f"])))].
Definition J11 : IP := mk_inst T11 [("x1", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- two_fks: k1, k2: A -> B both sent to f; a row y2 not hit ---- *)
Definition T12 : SCH := mk_sch Ty ["X"; "Y"] [("f", ("X", "Y"))] [("r", ("Y", "String"))] [].
Definition S12 : SCH := mk_sch Ty ["A"; "B"] [("k1", ("A", "B")); ("k2", ("A", "B"))]
  [("nb", ("B", "String"))] [].
Definition F12 : MP := mk_map S12 T12 [("A", "X"); ("B", "Y")] [("k1", ("X", ["f"])); ("k2", ("X", ["f"]))]
  [("nb", ai "y" "Y" (satt "r" (svar "y")))].
Definition J12 : IP := mk_inst T12 [("x1", "X"); ("y1", "Y"); ("y2", "Y")] []
  [ieq (fk "f" (gen "x1")) (gen "y1"); ieq (att "r" (gen "y2")) (con "d")].

(* ---- inst_null: J declares a labelled null s1 and two values equal ---- *)
Definition J13 : IP := mk_inst T1 [("x1", "X"); ("x2", "X"); ("x3", "X")] [("s1", "String")]
  [ieq (att "p" (gen "x1")) (sk "s1"); ieq (att "p" (gen "x2")) (att "p" (gen "x3"))].

Compute ("one", HE F1 J1, HC F1 J1, SZ F1 J1).
Compute ("merge", HE F2 J1, HC F2 J1, SZ F2 J1).
Compute ("not_onto", HE F3 J3, HC F3 J3, SZ F3 J3).
Compute ("empty_src", HE F4 J1, HC F4 J1).
Compute ("empty_J", HE F1 J5, HC F1 J5).
Compute ("empty_entity", HE F6 J6, HC F6 J6, SZ F6 J6).
Compute ("deep2", HE F7 J7, HC F7 J7).
Compute ("deep2 coeval", SHOW F7 J7).
Compute ("deep3", HE F7b J7, HC F7b J7).
Compute ("ts_eq", HE F8 J8, HC F8 J8).
Compute ("dup_T", HE F9 J9, HC F9 J9, SZ F9 J9).
Compute ("dup_S", HE F9b J1, HC F9b J1, SZ F9b J1).
Compute ("fk_cycle", HE F11 J11, HC F11 J11, SZ F11 J11).
Compute ("two_fks", HE F12 J12, HC F12 J12, SZ F12 J12).
Compute ("inst_null", HE F1 J13, HC F1 J13).
Compute ("q_never", half_eval "v" dcong 200 qnever F1 J1).
Compute ("fk_cycle auto", half_eval "v" dIauto 200 (qJ dIauto 200 J11) F11 J11,
         half_coeval [] dIauto 200 dYauto 200 dv_def dautoC 200 0%Z false true F11 J11,
         sizes_coeval dIauto 200 dYauto 200 dv_def dautoC 200 0%Z false true F11 J11).

(* ---------------- the main results ---------------- *)
(* eval half passes: both finish, both keep J's type algebra, the toQuery
   bijection f_tq passes on rows, fks and atts, and the search finds one. *)
Definition ev_pass (r : string * bool * bool * (bool * bool * bool) * (nat * bool)) : bool :=
  match r with
  | (k, a, b, (i1, i2, i3), (_, s)) => String.eqb k "both finish" && a && b && i1 && i2 && i3 && s
  end.
(* co-eval half passes: both finish, delta keeps J's type algebra, the
   search finds a bijection, and the type-side check keeps types with no
   disagreeing pair. (The "atoms not hit" count is not used.) *)
Definition cv_pass (r : string * bool * (nat * bool)
      * (bool * (nat * list (string * string * string * string)) * (nat * nat))) : bool :=
  match r with
  | (k, a, (_, s), (t, (_, dis), _)) =>
      String.eqb k "both finish" && a && s && t && (match dis with [] => true | _ => false end)
  end.

Lemma one_pass : ev_pass (HE F1 J1) = true /\ cv_pass (HC F1 J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma merge_pass : ev_pass (HE F2 J1) = true /\ cv_pass (HC F2 J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma not_onto_pass : ev_pass (HE F3 J3) = true /\ cv_pass (HC F3 J3) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma empty_src_pass : ev_pass (HE F4 J1) = true /\ cv_pass (HC F4 J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma empty_J_pass : ev_pass (HE F1 J5) = true /\ cv_pass (HC F1 J5) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma empty_entity_pass : ev_pass (HE F6 J6) = true /\ cv_pass (HC F6 J6) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma deep2_pass : ev_pass (HE F7 J7) = true /\ cv_pass (HC F7 J7) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma deep3_pass : ev_pass (HE F7b J7) = true /\ cv_pass (HC F7b J7) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma ts_eq_pass : ev_pass (HE F8 J8) = true /\ cv_pass (HC F8 J8) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dup_T_pass : ev_pass (HE F9 J9) = true /\ cv_pass (HC F9 J9) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma inst_null_pass : ev_pass (HE F1 J13) = true /\ cv_pass (HC F1 J13) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma q_never_pass : ev_pass (half_eval "v" dcong 200 qnever F1 J1) = true.
Proof. vm_compute. reflexivity. Qed.
(* dup_S: the eval half passes, the co-eval half's search finds no bijection *)
Lemma dup_S_eval_pass : ev_pass (HE F9b J1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dup_S_coeval_fails : cv_pass (HC F9b J1) = false.
Proof. vm_compute. reflexivity. Qed.
