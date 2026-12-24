(* Unit-side helpers for the examples of piece sd-valid. Not an example by itself. Nothing here is used by the spec.

   Builds on Examples/sd_unit_kit.v (sdu = Spec.sd_unit.sd_unit over
   strings, CQL's encoding: a foreign key / attribute is (entity, name)).

   1. The target deciders for the unit's transform (Gen2 = delta_row
      string, Sk2 = talg_gen string K):
        udp_auto fuel o   `auto` built on the collage of
                          dlo_pres (sdu_out_delta o) (the default of
                          CQL's prover on delta_M(sigma_M(I)));
        udp_yes           answers "equal" to everything: meets the dp
                          hypothesis of conclusion (2) trivially;
        udp_no, udp_refused  do NOT meet it (degenerate tests).
   2. ucheck b dp o: tf_check of the spec with java_tys = [], the
      written schema X0 on both sides, switch b.
   3. uresp o: the computed form of conclusion (1)
      (Examples/sd_valid_lemmas.v resp_auto_b; true implies
      tf_respects_eqs by respects_by_auto).
   4. ureport: one line per check, for `Compute`.
   5. Tactics proving the hypotheses of sd_unit_valid on an example
      (from the proved check-correctness theorems). *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_auto
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_check
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_saturate_correct Spec.base_talg Spec.base_diverge_guard Spec.delta_inst Spec.sd_unit Spec.sigma_tables Spec.delta_inst_sat Spec.sd_valid
  Proofs.base_schema_check Proofs.base_mapping_check Proofs.base_instance_check.
From CqlCoq Require Export Examples.sd_unit_kit Examples.sd_valid_lemmas Examples.sd_valid_rkit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Definition udrow := delta_row_eq_dec string_dec.
Definition utg2 := talg_gen_eq_dec pair_dec string_dec.

Abbreviation SX := (sch_xp string string string string string string).
(* The written schema, the same on both sides (schema literal: Ty with
   nothing else; its content does not matter as long as both sides are
   the same: tf_shape_check compares XS with XD). *)
Definition X0 : SX := Build_sch_xp "Ty" [] [] [] [] [] [] [].
Definition X1 : SX := Build_sch_xp "Ty2" ["imp"] [("opt", "1")] ["E"] [] [] [] [].

Abbreviation UDPB := (built string string string string K K DROW TG2 string).
Abbreviation UTF := (transform string string string string K K string string DROW TG2 string).
Abbreviation UKR := (tf_check_result string string string string K K string string DROW TG2 string string).

Definition utarget (o : SDO) := dlo_pres (sdu_out_delta o).

Definition udp_auto (fuel : nat) (o : SDO) : UDPB :=
  auto_decider string_dec string_dec string_dec pair_dec pair_dec udrow utg2
    string_dec string_dec fuel (col_to_kb (inst_collage (utarget o))).
Definition udp_yes : UDPB := built_ok (fun _ _ _ => d_equal).
Definition udp_no : UDPB := built_ok (fun _ _ _ => d_not_equal).
Definition udp_refused : UDPB := built_refused (dr_cannot "refused when built").

Definition ucheckX (X : SX) (b : bool) (dp : UDPB) (o : SDO) : UKR :=
  tf_check [] jtest string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec udrow utg2 string_dec
    string_dec string_dec string_dec string_dec string_dec string_dec
    X X b dp (sdu_out_trans o).
Definition ucheck := ucheckX X0.

Definition uresp (fuel : nat) (o : SDO) : bool :=
  resp_auto_b string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec udrow utg2 string_dec fuel (utarget o) (sdu_out_trans o).

Definition ustr (r : UKR) : string := tfk_str (fun g => g) (fun s => s) r.

Definition sch_okb (S : SCH) : bool :=
  match sch_check [] jtest string_dec string_dec string_dec string_dec pair_dec pair_dec S with
  | sch_ok => true | _ => false end.
Definition map_okb (M : MAP) : bool :=
  match map_check [] jtest "v" string_dec string_dec string_dec string_dec pair_dec pair_dec
          string_dec pair_dec pair_dec string_dec M with
  | map_ok => true | _ => false end.

Definition bstr (b : bool) : string := if b then "true" else "false".

(* The report: hypotheses (computed), the run, conclusion (1) by `auto`,
   conclusion (2) for b = false / true and dp = auto / yes, and the two
   deciders that do not meet the dp hypothesis. *)
Definition ureport (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : list string :=
  ["hyp sch_wf src: " ++ bstr (sch_okb (map_src M));
   "hyp sch_wf dst: " ++ bstr (sch_okb (map_dst M));
   "hyp map_wf: " ++ bstr (map_okb M);
   "hyp inst_wf I: " ++ bstr (iokb (ichk I));
   "hyp respects (map_eqs_check off, auto, fuel 1000): " ++ rcheck_str (rcheck M)]
  ++ match sdu dv d fuel M I with
     | sdu_stop w => ["run: STOP " ++ sdstop_str w]
     | sdu_ok o =>
         ["run: sdu_ok";
          "(1) respects (auto, fuel 1000): " ++ bstr (uresp 1000 o);
          "(2) b=false dp=auto: " ++ ustr (ucheck false (udp_auto 1000 o) o);
          "(2) b=true  dp=auto: " ++ ustr (ucheck true (udp_auto 1000 o) o);
          "(2) b=false dp=yes:  " ++ ustr (ucheck false udp_yes o);
          "(2) b=true  dp=yes:  " ++ ustr (ucheck true udp_yes o);
          "(2) b=false X1 dp=auto: " ++ ustr (ucheckX X1 false (udp_auto 1000 o) o);
          "(x) b=false dp=no (hyp fails): " ++ ustr (ucheck false udp_no o);
          "(x) b=false dp=refused (hyp fails): " ++ ustr (ucheck false udp_refused o);
          "(x) b=true  dp=no (hyp fails): " ++ ustr (ucheck true udp_no o)]
     end.

(* Tactics for the hypotheses. *)
Ltac sch_wf_by_check :=
  apply (proj1 (sch_check_correct_proof _ _ _ _ _ _ _ _ _ _
                  string_dec string_dec string_dec string_dec pair_dec pair_dec _));
  vm_compute; reflexivity.
Ltac map_ok_by_check :=
  unfold sdv_mapping_ok; split; [sch_wf_by_check|]; split; [sch_wf_by_check|];
  split; [reflexivity|];
  apply (proj1 (map_check_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  string_dec string_dec string_dec string_dec pair_dec pair_dec
                  string_dec pair_dec pair_dec string_dec _));
  vm_compute; reflexivity.
Ltac inst_wf_by_check :=
  apply (proj1 (inst_check_correct_proof _ _ _ _ _ _ _ _ _ _ _ _
                  string_dec string_dec string_dec string_dec pair_dec pair_dec
                  string_dec string_dec _));
  vm_compute; reflexivity.

(* sdv_decider_right for dauto, Sigma's decider in the unit. *)
Lemma dauto_right :
  sdv_decider_right string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec string_dec string_dec dauto.
Proof. exact (auto_sdv_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.

(* Comparison printer for the unit. CQL never validates the unit (its
   validate call is commented out), so CQL's answer is "accepted" whenever
   the unit builds; ours runs tf_check with b and the auto decider. *)
Definition uval_cmp (dv : diverge_opts) (d : DEC2) (fuel : nat) (b : bool)
    (M : MAP) (I : IP) : list string :=
  match sdu dv d fuel M I with
  | sdu_stop w => ["error " ++ sdstop_str w]
  | sdu_ok o =>
      match ucheck b (udp_auto 1000 o) o with
      | tfk_eqs tfc_ok => ["accepted"]
      | tfk_eqs tfc_types_only => ["accepted"]
      | r => ["error " ++ ustr r]
      end
  end.

(* The comparison runs
   the declarations in CQL's order with the spec's own functions.
     1. F's declaration: Spec.base_mapping_eqs.map_literal_eqs_check
        prog_opts map_opts (auto on T, fuel 1000) (mcheck, sd_valid_rkit);
        lit_checked eqs_ok / eqs_skipped pass, anything else is "error".
     2. the unit declaration: Spec.sd_valid.sdv_unit_checked with
        dpS so = auto on Sigma's collage (sgt_out_col so), fuel 1000;
        pre = post = no complaint; dv, d, fuel as given.
     3. sua_ok b o: CQL never runs the unit's validate, so its answer is
        "accepted"; ours also runs tf_check with that b and dp = auto on
        the target (conclusion (2)); a failure there prints "error". *)
Abbreviation DSR1 := (Spec.delta_inst_sat.dsat_result string string string string K K string K K
                        string string string string).
Definition dsat_str {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type}
    (r : Spec.delta_inst_sat.dsat_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E) : string :=
  match r with
  | dsat_ok _ => "dsat_ok"
  | dsat_opt_err _ => "dsat_opt_err"
  | dsat_map_refused _ => "dsat_map_refused"
  | dsat_delta_stop _ => "dsat_delta_stop"
  | dsat_pre_refused _ => "dsat_pre_refused"
  | dsat_unsat (se_not_satisfied _ _ _ _) => "dsat_unsat se_not_satisfied (Algebra does not satisfy equation)"
  | dsat_unsat (se_undecided _ _ _ _ _) => "dsat_unsat se_undecided"
  | dsat_unsat (se_no_rows _ _) => "dsat_unsat se_no_rows"
  | dsat_post_refused _ => "dsat_post_refused"
  end.

Definition no_complaint : DOUT2 -> option string := fun _ => None.
Definition dpS_auto (fuel : nat)
    (so : sigma_tables_out string string string string K K string string string)
  : built string string string string K K string string string :=
  dauto fuel (inst_collage (sgt_out_pres so)).
(* Note: an earlier draft of this kit used sgt_out_col so, the
   collage saturation ran on; that collage has an empty signature (the
   schema is added by saturate itself), so auto_decider refused it ("the
   theory is not well-sorted") and every gate question was undecided.
   Sigma's result's decider, as CQL holds it (InitialAlgebra over the
   result's presentation), is the decider of the result's own collage. *)

Abbreviation UANS := (sdv_unit_answer string string string string K K string K K
                        string string string string).
Definition uchecked (prog_opts own_opts : list (string * string))
    (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : UANS :=
  sdv_unit_checked string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec
    (dpS_auto 1000) no_complaint no_complaint prog_opts own_opts dv d fuel
    (Spec.base_talg_simplify.ts_written_order (inst_eqs I)) M I.

Definition uans_str (a : UANS) : string :=
  match a with
  | sua_options e => "sua_options " ++ swe_str e
  | sua_stop w => "sua_stop " ++ sdstop_str w
  | sua_sigma (Spec.sigma_consistency.sc_refused _) =>
      "sua_sigma sc_refused (Not necessarily conservative over the typeside)"
  | sua_sigma _ => "sua_sigma sc_stop"
  | sua_refused r => "sua_refused " ++ dsat_str r
  | sua_ok b o => "sua_ok " ++ bstr b
  end.

Definition uval_run (prog_opts map_opts own_opts : list (string * string))
    (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : list string :=
  let mc := mcheck prog_opts map_opts M in
  if negb (mcheck_ok mc) then ["error mapping F: " ++ mcheck_str mc]
  else
  match uchecked prog_opts own_opts dv d fuel M I with
  | sua_ok b o =>
      match ucheck b (udp_auto 1000 o) o with
      | tfk_eqs tfc_ok => ["accepted"]
      | tfk_eqs tfc_types_only => ["accepted"]
      | r => ["error unit built but tf_check: " ++ ustr r]
      end
  | a => ["error " ++ uans_str a]
  end.
