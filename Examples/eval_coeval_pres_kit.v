(* Shared helpers for the examples of piece eval-coeval-pres. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings.

   Contents
   1. ce: the spec's coeval_pres with string_dec as every decider, on
      J's tables and type algebra as base_saturate / base_talg compute
      them for a presentation J (Examples.base_saturate_kit.sat,
      Examples.base_talg_kit.ta), congruence decider.
   2. A one-to-one renaming of the result's generators (v, j, t) and
      labelled nulls (inl (v, j, t), inr y) to strings, so that the
      presentation is an ordinary string presentation (IP) that the
      saturate / talg / talg-simplify kits can saturate and print:
        (v, j, t)          ->  "v@j@t"
        inl (v, j, t)      ->  "v@j@t"
        inr (inl s)        ->  "J:s"       (J's labelled null s)
        inr (inr (x, a))   ->  "J:x.a"     (J's value x.a)
      (Generators and nulls live in different namespaces of an inst_pres,
      so "v@j@t" as both is no clash.) The equations are renamed in
      place, in the spec's order.
   3. Printing: a readable listing (gen / sk / eq lines, terms printed by
      Show.cql_input.show_term), error texts, and the comparison format
      (J as base_talg_kit.cmp_ta prints it, co-eval saturated and its
      type algebra simplified as base_talg_simplify_kit.cmp_ts does it,
      equations in the spec's order, talg_reduction read from the
      co-eval's options). *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_coeval_pres
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. The spec on strings *)
Abbreviation CG := (ce_gen string string).
Abbreviation CK := (ce_sk string string string string).
Abbreviation CP := (inst_pres string string string string string string CG CK string).
Abbreviation CR := (coeval_result string string string string string string string string string string string).
Abbreviation CE := (coeval_error string string string string string string string string string).

(* coeval_pres itself, every decider string_dec. *)
Definition cev (JS : SCH) (T : TB) (A : TA) (Q : QRY) : CR :=
  coeval_pres string string string string string string string string string
    string string string sd sd sd sd sd sd sd sd sd sd JS T A Q.

(* J given as a presentation: its tables and type algebra (congruence
   decider, fuel f), then coeval_pres with J's schema. *)
Inductive crun : Type :=
| cr_sat (w : STOP)
| cr_talg (w : TSTOP)
| cr_res (T : TB) (A : TA) (r : CR).

Definition ce_of (f : nat) (Q : QRY) (J : IP) : crun :=
  match sat dcong f J with
  | run_stop w => cr_sat w
  | run_ok T =>
      match ta dcong f J with
      | ta_stop w => cr_talg w
      | ta_ok A => cr_res T A (cev (inst_sch J) T A Q)
      end
  end.

(* 2. Renaming to strings *)
Definition gname (g : CG) : string :=
  match g with (v, j, t) => v ++ "@" ++ nat_str j ++ "@" ++ t end.
Definition kname (k : CK) : string :=
  match k with
  | inl g => gname g
  | inr (inl s) => "J:" ++ s
  | inr (inr (x, a)) => "J:" ++ nat_str x ++ "." ++ a
  end.

Definition rn (u : term string string string string string CG CK string) : TM :=
  ce_term_map (fun k => k) (fun a => a) gname kname u.

Definition to_ip (P : CP) : IP :=
  Build_inst_pres (inst_sch P)
    (map (fun p => (gname (fst p), snd p)) (inst_gens P))
    (map (fun p => (kname (fst p), snd p)) (inst_sks P))
    (map (fun e => ieq (rn (ieq_lhs e)) (rn (ieq_rhs e))) (inst_eqs P)).

(* 3. Printing *)
Definition tst : TM -> string :=
  show_term (fun s => s) (fun s => s) (fun s => s) (fun s => s) (fun s => s)
            (fun s => s) (fun s => s) (fun s => s).

Definition miss_str (m : QMISS) : string :=
  match m with
  | qm_not_fk k => "not a foreign key " ++ k
  | qm_no_block e => "no block " ++ e
  | qm_no_fk k => "no clause " ++ k
  end.

Definition err_str (e : CE) : string :=
  match e with
  | ce_no_block t => "ce_no_block " ++ t
  | ce_fk_missing k m => "ce_fk_missing " ++ k ++ " (" ++ miss_str m ++ ")"
  | ce_fk_no_gen_image k v => "ce_fk_no_gen_image " ++ k ++ " " ++ v
  | ce_fk_gen_image_shape k v u => "ce_fk_gen_image_shape " ++ k ++ " " ++ v ++ " " ++ tst u
  | ce_fk_no_sk_image k v => "ce_fk_no_sk_image " ++ k ++ " " ++ v
  | ce_no_fk_row k j => "ce_no_fk_row " ++ k ++ " " ++ nat_str j
  | ce_no_return a => "ce_no_return " ++ a
  | ce_no_att_value j a => "ce_no_att_value " ++ nat_str j ++ " " ++ a
  end.

(* Readable: the presentation after renaming, in the spec's order. *)
Definition pshow (I : IP) : list string :=
  map (fun p => "gen " ++ fst p ++ " : " ++ snd p) (inst_gens I)
  ++ map (fun p => "sk " ++ fst p ++ " : " ++ snd p) (inst_sks I)
  ++ map (fun e => "eq " ++ tst (ieq_lhs e) ++ " = " ++ tst (ieq_rhs e)) (inst_eqs I).

Definition rshow (r : CR) : list string :=
  match r with
  | ce_ok P => pshow (to_ip P)
  | ce_err e => ["ERR " ++ err_str e]
  end.

Definition cshow_run (r : crun) : list string :=
  match r with
  | cr_sat w => ["STOP J saturation: " ++ stop_str w]
  | cr_talg w => ["STOP J type algebra: " ++ tstop_str w]
  | cr_res _ _ r => rshow r
  end.

Definition show_ce (f : nat) (Q : QRY) (J : IP) : list string := cshow_run (ce_of f Q J).

(* Counts: generators, labelled nulls, equations. *)
Definition counts (f : nat) (Q : QRY) (J : IP) : option (nat * nat * nat) :=
  match ce_of f Q J with
  | cr_res _ _ (ce_ok P) => Some (List.length (inst_gens P), List.length (inst_sks P), List.length (inst_eqs P))
  | _ => None
  end.

(* Comparison lines: J as cmp_ta prints it (J must have
   talg_reduction = 0 in the.cql file), then the co-eval instance:
   the renamed presentation saturated (congruence decider, fuel f) and
   its type algebra simplified with the co-eval's talg_reduction
   (cmp_ts), equations in the spec's order. *)
Definition cmp_ce (jname cname : string) (f : nat) (Q : QRY) (J : IP)
    (copts : list (string * string)) : list string :=
  match ce_of f Q J with
  | cr_sat w => ["error J saturation: " ++ stop_str w]
  | cr_talg w => ["error J type algebra: " ++ tstop_str w]
  | cr_res _ _ (ce_err e) => ["error " ++ err_str e]
  | cr_res _ _ (ce_ok P) =>
      let I := to_ip P in
      cmp_ta jname dcong f J ++ cmp_ts cname dcong f I (written I) copts
  end.

(* Input line for `instance NAME = coeval Q J { options... }`. *)
Definition coeval_line (name qname jname : string) (xs : list cql_extra) : list string :=
  ci_sx ["instance"; ci_q name; ci_q "coeval"; ci_q qname; ci_q jname] :: map show_cql_extra xs.

(* As cmp_ce, but J printed the way CQL prints it at J's own options
   jopts (cmp_ts: type algebra simplified with J's talg_reduction).
   coeval_pres is still given base_talg's unsimplified type algebra, as
   the statement says. For J at CQL's default talg_reduction. *)
Definition cmp_ce_j (jname cname : string) (f : nat) (Q : QRY) (J : IP)
    (jopts copts : list (string * string)) : list string :=
  match ce_of f Q J with
  | cr_sat w => ["error J saturation: " ++ stop_str w]
  | cr_talg w => ["error J type algebra: " ++ tstop_str w]
  | cr_res _ _ (ce_err e) => ["error " ++ err_str e]
  | cr_res _ _ (ce_ok P) =>
      let I := to_ip P in
      cmp_ts jname dcong f J (written J) jopts ++ cmp_ts cname dcong f I (written I) copts
  end.
