(* Examples for piece rel-delta-eq-eval:
   inputs that list something twice, aimed at the co-eval half and its
   hypothesis List.NoDup (sch_ens S). Each one repeats a declaration exactly
   (the same line twice), which every checker passes over (CQL
   holds declarations as sets), so every hypothesis that the checkers
   decide is met. Run through both halves with half_eval / half_coeval
   (Examples.rel_delta_eq_eval_kit, through the cases file's HE, HC, SZ)
   and through the four well-formedness checks (wf file's wf4). The
   main results are fixed by the lemmas at the end
   (vm_compute). Evidence on one input each, not proofs of the claim.
     dupatt_S   S lists its attribute n twice
     dupfk_S    S2 with k listed twice
     dupeq_S    S has k: A -> A with the equation v.k = v listed twice;
                T11 (f.f = id), k -> f.f
     dupatt_T   T lists its attribute p twice
     dupfk_T    T12 with f listed twice (F12 into it)
     dupen_T_S  both S and T repeat nothing but T repeats X and S
                reaches X twice (A, B -> X) - merge into a repeated name
     dupgen_J   J1 with generator x1 listed twice
     dupsk_J    J13 with null s1 listed twice
     dupeqn_J   J1 with its one equation listed twice
     dupimg_en  F1 with the entity image A -> X listed twice
     dupimg_att F1 with the attribute image of n listed twice
     dupimg_fk  F2 with the foreign-key image of k listed twice
     dupty      the typeside lists String twice, c twice
     dupall     S, T, F, J all repeat their declarations at once *)
From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_diverge_guard
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit Examples.eval_coeval_kit
  Examples.rel_delta_eq_eval_kit.
From CqlCoq Require Examples.rel_delta_eq_eval_cases Examples.rel_delta_eq_eval_wf.
Import ListNotations.
Open Scope string_scope.

Module C := Examples.rel_delta_eq_eval_cases.
Module W := Examples.rel_delta_eq_eval_wf.

Definition n_img := ("n", ai "x" "X" (satt "p" (svar "x"))).

(* ---- dupatt_S ---- *)
Definition Sa : SCH := mk_sch C.Ty ["A"] [] [("n", ("A", "String")); ("n", ("A", "String"))] [].
Definition Fa : MP := mk_map Sa C.T1 [("A", "X")] [] [n_img].

(* ---- dupfk_S ---- *)
Definition Sk : SCH := mk_sch C.Ty ["A"; "B"] [("k", ("A", "B")); ("k", ("A", "B"))]
  [("na", ("A", "String")); ("nb", ("B", "String"))] [].
Definition Fk : MP := mk_map Sk C.T1 [("A", "X"); ("B", "X")] [("k", ("X", []))]
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")))].

(* ---- dupeq_S ---- *)
Definition Se : SCH := mk_sch C.Ty ["A"] [("k", ("A", "A"))] [("n", ("A", "String"))]
  [seq "v" "A" (spath "v" ["k"]) (svar "v"); seq "v" "A" (spath "v" ["k"]) (svar "v")].
Definition Fe : MP := mk_map Se C.T11 [("A", "X")] [("k", ("X", ["f"; "f"]))] [n_img].

(* ---- dupatt_T ---- *)
Definition Ta : SCH := mk_sch C.Ty ["X"] [] [("p", ("X", "String")); ("p", ("X", "String"))] [].
Definition FaT : MP := mk_map C.S1 Ta [("A", "X")] [] [n_img].
Definition Ja : IP := mk_inst Ta [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- dupfk_T ---- *)
Definition Tk : SCH := mk_sch C.Ty ["X"; "Y"] [("f", ("X", "Y")); ("f", ("X", "Y"))]
  [("r", ("Y", "String"))] [].
Definition FkT : MP := mk_map C.S12 Tk [("A", "X"); ("B", "Y")]
  [("k1", ("X", ["f"])); ("k2", ("X", ["f"]))] [("nb", ai "y" "Y" (satt "r" (svar "y")))].
Definition Jk : IP := mk_inst Tk [("x1", "X"); ("y1", "Y"); ("y2", "Y")] []
  [ieq (fk "f" (gen "x1")) (gen "y1"); ieq (att "r" (gen "y2")) (con "d")].

(* ---- dupen_T_S: merge (S2 -> T) into a target that lists X twice ---- *)
Definition Fm : MP := mk_map C.S2 C.T9 [("A", "X"); ("B", "X")] [("k", ("X", []))]
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")))].

(* ---- dupgen_J, dupsk_J, dupeqn_J ---- *)
Definition Jg : IP := mk_inst C.T1 [("x1", "X"); ("x1", "X"); ("x2", "X")] []
  [ieq (att "p" (gen "x1")) (con "c")].
Definition Js : IP := mk_inst C.T1 [("x1", "X"); ("x2", "X"); ("x3", "X")]
  [("s1", "String"); ("s1", "String")]
  [ieq (att "p" (gen "x1")) (sk "s1"); ieq (att "p" (gen "x2")) (att "p" (gen "x3"))].
Definition Jq : IP := mk_inst C.T1 [("x1", "X"); ("x2", "X")] []
  [ieq (att "p" (gen "x1")) (con "c"); ieq (att "p" (gen "x1")) (con "c")].

(* ---- dupimg_en, dupimg_att, dupimg_fk ---- *)
Definition Fie : MP := mk_map C.S1 C.T1 [("A", "X"); ("A", "X")] [] [n_img].
Definition Fia : MP := mk_map C.S1 C.T1 [("A", "X")] [] [n_img; n_img].
Definition Fif : MP := mk_map C.S2 C.T1 [("A", "X"); ("B", "X")] [("k", ("X", [])); ("k", ("X", []))]
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")))].

(* ---- dupty ---- *)
Definition Tyd : TS := mk_ts ["String"; "String"]
  [("c", ([], "String")); ("c", ([], "String")); ("d", ([], "String"))] [].
Definition Sy : SCH := mk_sch Tyd ["A"] [] [("n", ("A", "String"))] [].
Definition Ty_ : SCH := mk_sch Tyd ["X"] [] [("p", ("X", "String"))] [].
Definition Fy : MP := mk_map Sy Ty_ [("A", "X")] [] [n_img].
Definition Jy : IP := mk_inst Ty_ [("x1", "X"); ("x2", "X")] [] [ieq (att "p" (gen "x1")) (con "c")].

(* ---- dupall: S = A -k-> B (k, na, nb twice), T = X (twice) with p
        twice, F with every image twice, J with x1, its equation twice ---- *)
Definition Sall : SCH := mk_sch C.Ty ["A"; "B"] [("k", ("A", "B")); ("k", ("A", "B"))]
  [("na", ("A", "String")); ("na", ("A", "String")); ("nb", ("B", "String")); ("nb", ("B", "String"))] [].
Definition Tall : SCH := mk_sch C.Ty ["X"; "X"] [] [("p", ("X", "String")); ("p", ("X", "String"))] [].
Definition Fall : MP := mk_map Sall Tall [("A", "X"); ("B", "X"); ("A", "X"); ("B", "X")]
  [("k", ("X", [])); ("k", ("X", []))]
  [("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")));
   ("na", ai "x" "X" (satt "p" (svar "x"))); ("nb", ai "x" "X" (satt "p" (svar "x")))].
Definition Jall : IP := mk_inst Tall [("x1", "X"); ("x1", "X"); ("x2", "X")] [("s1", "String"); ("s1", "String")]
  [ieq (att "p" (gen "x1")) (con "c"); ieq (att "p" (gen "x1")) (con "c");
   ieq (att "p" (gen "x2")) (sk "s1")].

(* the auto decider for J where T has an equation (dupeq_S), as fk_cycle *)
Definition HEa (F : MP) (J : IP) := half_eval "v" dIauto 200 (qJ dIauto 200 J) F J.
Definition HCa (F : MP) (J : IP) :=
  half_coeval [] dIauto 200 dYauto 200 dv_def dautoC 200 0%Z false true F J.

Compute [("dupatt_S", W.wf4 Fa C.J1); ("dupfk_S", W.wf4 Fk C.J1); ("dupeq_S", W.wf4 Fe C.J11);
         ("dupatt_T", W.wf4 FaT Ja); ("dupfk_T", W.wf4 FkT Jk); ("dupen_T_S", W.wf4 Fm C.J9);
         ("dupgen_J", W.wf4 C.F1 Jg); ("dupsk_J", W.wf4 C.F1 Js); ("dupeqn_J", W.wf4 C.F1 Jq);
         ("dupimg_en", W.wf4 Fie C.J1); ("dupimg_att", W.wf4 Fia C.J1); ("dupimg_fk", W.wf4 Fif C.J1);
         ("dupty", W.wf4 Fy Jy); ("dupall", W.wf4 Fall Jall)].

Compute ("dupatt_S", C.HE Fa C.J1, C.HC Fa C.J1, C.SZ Fa C.J1).
Compute ("dupfk_S", C.HE Fk C.J1, C.HC Fk C.J1, C.SZ Fk C.J1).
Compute ("dupeq_S", HEa Fe C.J11, HCa Fe C.J11).
Compute ("dupatt_T", C.HE FaT Ja, C.HC FaT Ja, C.SZ FaT Ja).
Compute ("dupfk_T", C.HE FkT Jk, C.HC FkT Jk, C.SZ FkT Jk).
Compute ("dupen_T_S", C.HE Fm C.J9, C.HC Fm C.J9, C.SZ Fm C.J9).
Compute ("dupgen_J", C.HE C.F1 Jg, C.HC C.F1 Jg, C.SZ C.F1 Jg).
Compute ("dupsk_J", C.HE C.F1 Js, C.HC C.F1 Js, C.SZ C.F1 Js).
Compute ("dupeqn_J", C.HE C.F1 Jq, C.HC C.F1 Jq).
Compute ("dupimg_en", C.HE Fie C.J1, C.HC Fie C.J1, C.SZ Fie C.J1).
Compute ("dupimg_att", C.HE Fia C.J1, C.HC Fia C.J1).
Compute ("dupimg_fk", C.HE Fif C.J1, C.HC Fif C.J1, C.SZ Fif C.J1).
Compute ("dupty", C.HE Fy Jy, C.HC Fy Jy).
Compute ("dupall", C.HE Fall Jall, C.HC Fall Jall, C.SZ Fall Jall).
Compute ("dupall coeval", C.SHOW Fall Jall).

(* The same results, fixed as lemmas (computed, closed). [ev_pass]: both
   eval runs finish, iso holds and a bijection is found; [cv_pass]: the
   co-eval run finishes, a bijection is found, types kept, nothing left
   over (see Examples/rel_delta_eq_eval_cases.v). *)
Lemma dupatt_S_pass : C.ev_pass (C.HE Fa C.J1) = true /\ C.cv_pass (C.HC Fa C.J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupfk_S_pass : C.ev_pass (C.HE Fk C.J1) = true /\ C.cv_pass (C.HC Fk C.J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupeq_S_pass : C.ev_pass (HEa Fe C.J11) = true /\ C.cv_pass (HCa Fe C.J11) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupatt_T_pass : C.ev_pass (C.HE FaT Ja) = true /\ C.cv_pass (C.HC FaT Ja) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupfk_T_pass : C.ev_pass (C.HE FkT Jk) = true /\ C.cv_pass (C.HC FkT Jk) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupen_T_S_pass : C.ev_pass (C.HE Fm C.J9) = true /\ C.cv_pass (C.HC Fm C.J9) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupgen_J_pass : C.ev_pass (C.HE C.F1 Jg) = true /\ C.cv_pass (C.HC C.F1 Jg) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupsk_J_pass : C.ev_pass (C.HE C.F1 Js) = true /\ C.cv_pass (C.HC C.F1 Js) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupeqn_J_pass : C.ev_pass (C.HE C.F1 Jq) = true /\ C.cv_pass (C.HC C.F1 Jq) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupimg_en_pass : C.ev_pass (C.HE Fie C.J1) = true /\ C.cv_pass (C.HC Fie C.J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupimg_att_pass : C.ev_pass (C.HE Fia C.J1) = true /\ C.cv_pass (C.HC Fia C.J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupimg_fk_pass : C.ev_pass (C.HE Fif C.J1) = true /\ C.cv_pass (C.HC Fif C.J1) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupty_pass : C.ev_pass (C.HE Fy Jy) = true /\ C.cv_pass (C.HC Fy Jy) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma dupall_pass : C.ev_pass (C.HE Fall Jall) = true /\ C.cv_pass (C.HC Fall Jall) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* the four checker results (schema S, schema T, mapping, instance) are
   true on every case; each S here lists its entities once, so the new
   NoDup (sch_ens S) hypothesis holds too *)
Lemma dups_wf4 : List.map (fun p => W.wf4 (fst p) (snd p))
  [(Fa, C.J1); (Fk, C.J1); (Fe, C.J11); (FaT, Ja); (FkT, Jk); (Fm, C.J9);
   (C.F1, Jg); (C.F1, Js); (C.F1, Jq); (Fie, C.J1); (Fia, C.J1); (Fif, C.J1);
   (Fy, Jy); (Fall, Jall)]
  = List.repeat (true, true, true, true) 14.
Proof. vm_compute. reflexivity. Qed.
