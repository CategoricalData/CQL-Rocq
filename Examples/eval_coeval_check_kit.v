(* Shared helpers for the examples of piece eval-coeval-check. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings.

   Contents
   1. The spec's coeval_checked with string_dec as every decider
      (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
:= string): cchk XJ XQ JS JT JA Q.
      lit x = rx_lit x (a schema literal as written, CQL SchExpRaw);
      nm s = rx_other ("var " ++ s) (a schema name, CQL SchExpVar s).
      Other classes would be other prefixes of the OX string; only names
      are used here.
   2. Written schemas: xp ts opts S peqs builds the sch_xp record a.cql
      literal writes for the record schema S (entities, keys, attributes
      from S, path equations given as written, no imports, no
      observation equations).
   3. cec_with d f XJ XQ Q J (cec_of: d = dcong): J's tables and type algebra from the saturate / talg kits (decider d, fuel f), then
      coeval_checked with JS:= inst_sch J. Kit limit: J is saturated
      before the call (the spec takes JT, JA as inputs), so a J that does
      not saturate stops here even where CQL's test 1 would refuse first.
   4. Printing: the three answers in readable form, and in the
      comparison format (refusals as `error...`; cec_ran as
      eval_coeval_pres_kit.cmp_ce_j prints the co-eval). *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_coeval_pres Spec.base_transform_shape
  Spec.sigma_check Spec.eval_coeval_check
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Show.cql_input.
From CqlCoq Require Spec.base_map_comp.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. The spec on strings *)
Abbreviation SXP := (Spec.base_transform_shape.sch_xp string string string string string string).
Abbreviation RX := (Spec.sigma_check.sch_rx string string string string string string string).
Abbreviation CCR :=
  (coeval_checked_result string string string string string string string
     string string string string string string string string string string string).

Definition lit (x : SXP) : RX := Spec.sigma_check.rx_lit x.
Definition nm (s : string) : RX := Spec.sigma_check.rx_other ("var " ++ s).

Definition cchk (XJ XQ : RX) (JS : SCH) (JT : TB) (JA : TA) (Q : QRY) : CCR :=
  coeval_checked sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
    XJ XQ JS JT JA Q.

Definition rxb (a b : RX) : bool :=
  Spec.sigma_check.sch_rx_sameb sd sd sd sd sd sd sd a b.

Definition schb (S1 S2 : SCH) : bool :=
  Spec.base_map_comp.sch_equalsb sd sd sd sd sd sd sd S1 S2.

(* 2. Written schemas *)
Definition xp (ts : string) (opts : list (string * string)) (S : SCH)
    (peqs : list (list string * list string)) : SXP :=
  Spec.base_transform_shape.Build_sch_xp ts [] opts (sch_ens S) (sch_fks S) peqs
    (sch_atts S) [].

(* A path equation of the record, en.k1...kn = en.l1...lm, variable "_"
   (as the input check reads path equations). *)
Definition pe (en : string) (l r : list string) : SEQ :=
  seq "_" en (spath "_" l) (spath "_" r).

(* 3. Running the check on J given as a presentation *)
Inductive ccrun : Type :=
| cc_sat (w : STOP)
| cc_talg (w : TSTOP)
| cc_res (T : TB) (A : TA) (r : CCR).

Definition cec_with (d : DEC) (f : nat) (XJ XQ : RX) (Q : QRY) (J : IP) : ccrun :=
  match sat d f J with
  | run_stop w => cc_sat w
  | run_ok T =>
      match ta d f J with
      | ta_stop w => cc_talg w
      | ta_ok A => cc_res T A (cchk XJ XQ (inst_sch J) T A Q)
      end
  end.

(* Congruence decider (schemas without equations). *)
Definition cec_of (f : nat) (XJ XQ : RX) (Q : QRY) (J : IP) : ccrun :=
  cec_with dcong f XJ XQ Q J.

(* As cec_with, but with JS given separately (to model a caller whose
   schema value for J is not the one J was built over). *)
Definition cec_js (d : DEC) (f : nat) (XJ XQ : RX) (JS : SCH) (Q : QRY) (J : IP) : ccrun :=
  match sat d f J with
  | run_stop w => cc_sat w
  | run_ok T =>
      match ta d f J with
      | ta_stop w => cc_talg w
      | ta_ok A => cc_res T A (cchk XJ XQ JS T A Q)
      end
  end.

(* 4. Printing *)
Definition show_rx (a : RX) : string :=
  match a with
  | Spec.sigma_check.rx_lit x => "literal : " ++ Spec.base_transform_shape.sxp_ts x ++ " {...}"
  | Spec.sigma_check.rx_other o => o
  end.

Definition kind (r : ccrun) : string :=
  match r with
  | cc_sat _ => "stop: J saturation"
  | cc_talg _ => "stop: J type algebra"
  | cc_res _ _ (cec_type_refused _ _) => "cec_type_refused"
  | cc_res _ _ (cec_eval_refused _ _) => "cec_eval_refused"
  | cc_res _ _ (cec_ran (ce_ok _)) => "cec_ran ce_ok"
  | cc_res _ _ (cec_ran (ce_err e)) => "cec_ran ce_err " ++ err_str e
  end.

Definition show_cc (r : ccrun) : list string :=
  match r with
  | cc_sat w => ["STOP J saturation: " ++ stop_str w]
  | cc_talg w => ["STOP J type algebra: " ++ tstop_str w]
  | cc_res _ _ (cec_type_refused h t) =>
      ["cec_type_refused: Schema of instance is " ++ show_rx h
       ++ " but target of query is " ++ show_rx t]
  | cc_res _ _ (cec_eval_refused t h) =>
      ["cec_eval_refused: target of query (" ++ nat_str (List.length (sch_eqs t))
       ++ " eqs) is not Schema.equals to the instance's schema ("
       ++ nat_str (List.length (sch_eqs h)) ++ " eqs)"]
  | cc_res _ _ (cec_ran r) => "cec_ran:" :: rshow r
  end.

(* Comparison lines: refusals as `error`; cec_ran (ce_ok P) printed as
   cmp_ce_j prints it (J at its own options jopts, then the co-eval at
   copts); cec_ran (ce_err e) as `error`. *)
Definition cmp_cc_with (d : DEC) (jname cname : string) (f : nat) (J : IP)
    (jopts copts : list (string * string)) (r : ccrun) : list string :=
  match r with
  | cc_sat w => ["error J saturation: " ++ stop_str w]
  | cc_talg w => ["error J type algebra: " ++ tstop_str w]
  | cc_res _ _ (cec_type_refused h t) =>
      ["error Schema of instance is " ++ show_rx h ++ " but target of query is " ++ show_rx t]
  | cc_res _ _ (cec_eval_refused _ _) =>
      ["error In co-eval instance, target of query is not the instance's schema"]
  | cc_res _ _ (cec_ran (ce_err e)) => ["error " ++ err_str e]
  | cc_res _ _ (cec_ran (ce_ok P)) =>
      let I := to_ip P in
      cmp_ts jname d f J (written J) jopts ++ cmp_ts cname d f I (written I) copts
  end.

Definition cmp_cc (jname cname : string) (f : nat) (J : IP)
    (jopts copts : list (string * string)) (r : ccrun) : list string :=
  cmp_cc_with dcong jname cname f J jopts copts r.

(* An instance block whose schema is written inline (instance NAME =
   literal: literal: Ty {...} {...}): printed like instance_block,
   with the inline schema's own options (sxp_opts of its written form)
   as a separate marked line, so a by-hand reading sees them. *)
Definition inline_note (who : string) (x : SXP) : list string :=
  [ci_sx ["inline_schema_of"; ci_q who; ci_q (Spec.base_transform_shape.sxp_ts x)]]
  ++ map (fun p => ci_sx ["inline_schema_option"; ci_q who; ci_q (fst p); ci_q (snd p)])
         (Spec.base_transform_shape.sxp_opts x).

(* A path equation of the record from its written form
   (en:: path1, en:: path2), so that a caller can build the
   schema value and the written literal from one list. *)
Definition pe_w (w : list string * list string) : SEQ :=
  match w with
  | (en :: l, _ :: r) => pe en l r
  | _ => pe "" [] []
  end.
