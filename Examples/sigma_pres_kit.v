(* Shared helpers for the examples of piece sigma-pres. Not an example by
   itself; the other sigma_pres_*.v files import it.
   Nothing here is used by the spec; nothing here is trusted by it.

   Contents
   1. Instance presentations in CQL's encoding (as in base_translate_kit:
      strings everywhere, a foreign key or attribute is the pair
      (source entity, name), CQL's Fk.Fk(en, s) / Att.Att(en, s)).
   2. The spec's function, instantiated: `sp M I`.
   3. The instance check of base-instance-check, instantiated, so an
      example can show that its input I is well formed over S and that
      the answer J is well formed over T (that check is not part of this
      piece; it is used only to show that assumptions can be met).
   4. Printing a presentation and an error, one line per item, in CQL's
      notation (gen:x for a generator, ?n for a labelled null). *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate
  Spec.base_instance Spec.base_instance_check Spec.base_mapping_check
  Spec.sigma_pres.
From CqlCoq Require Export Examples.base_translate_kit.
From CqlCoq Require Export Examples.base_mapping_check_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. Presentations.                                                   *)
(* ------------------------------------------------------------------ *)

(* inst_pres V Ty En Sym Fk Att Gen Sk Obj *)
Abbreviation IP := (inst_pres string string string string K K string string string).
Abbreviation IEQ := (inst_eq string string string K K string string string).
Abbreviation SRES :=
  (sigma_result string string string string K K string K K string string string).
Abbreviation SERR :=
  (sigma_error string string string string K K string string string).

Definition mk_inst (S : SCH) (gens : list (string * string))
  (sks : list (string * string)) (eqs : list (TM * TM)) : IP :=
  Build_inst_pres S gens sks (map (fun p => Build_inst_eq (fst p) (snd p)) eqs).

Definition ieq (l r : TM) : IEQ := Build_inst_eq l r.

(* ------------------------------------------------------------------ *)
(* 2. The spec's function.                                             *)
(* ------------------------------------------------------------------ *)

Definition sp (M : MAP) (I : IP) : SRES :=
  sigma_pres string_dec string_dec pair_dec pair_dec M I.

Definition ok_pres (r : SRES) : option IP :=
  match r with sp_ok J => Some J | sp_err _ => None end.

(* ------------------------------------------------------------------ *)
(* 3. The instance check (base-instance-check), instantiated.          *)
(* ------------------------------------------------------------------ *)

Abbreviation ICR :=
  (inst_check_result string string string string K K string string string string).

Definition ichk (I : IP) : ICR :=
  inst_check [] jtest string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec I.

Definition iokb (r : ICR) : bool :=
  match r with inst_ok => true | inst_bad _ => false end.

(* ------------------------------------------------------------------ *)
(* 4. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition st (t : TM) : string := base_translate_kit.show_tm ["+"] t.

Definition show_pres (J : IP) : list string :=
  map (fun p => "gen " ++ fst p ++ " : " ++ snd p) (inst_gens J)
  ++ map (fun p => "null " ++ fst p ++ " : " ++ snd p) (inst_sks J)
  ++ map (fun q => "eq " ++ st (ieq_lhs q) ++ " = " ++ st (ieq_rhs q)) (inst_eqs J).

Definition show_serr (e : SERR) : string :=
  match e with
  | se_no_en_image g en => "error: generator " ++ g ++ " has entity " ++ en
                           ++ ", which has no image"
  | se_eq_lhs q te => "error: left side of " ++ st (ieq_lhs q) ++ " = "
                      ++ st (ieq_rhs q) ++ ": " ++ base_translate_kit.show_err te
  | se_eq_rhs q te => "error: right side of " ++ st (ieq_lhs q) ++ " = "
                      ++ st (ieq_rhs q) ++ ": " ++ base_translate_kit.show_err te
  end.

Definition show_sres (r : SRES) : list string :=
  match r with
  | sp_ok J => ("schema entities: " ++
                 (fix j (l : list string) : string :=
                    match l with [] => "" | [a] => a | a :: l' => a ++ " " ++ j l' end)
                 (sch_ens (inst_sch J))) :: show_pres J
  | sp_err e => [show_serr e]
  end.
