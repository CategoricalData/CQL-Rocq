(* Shared helpers for the examples of piece sigma-tables. Not an example
   by itself; the other sigma_tables_*.v files
   import it. Nothing here is used by the spec; nothing here is trusted
   by it.

   Contents
   1. The spec's function sigma_tables, instantiated in CQL's encoding
      (strings everywhere; a foreign key or attribute is the pair
      (source entity, name), as in sigma_pres_kit / sigma_check_kit):
        sgt o d fuel M I.
   2. Deciders on the target collage: the spec deciders (auto, free,
      congruence, monoidal) run on col_to_kb of the collage saturation
      hands them, and small hand-made deciders for degenerate tests
      (refuses, never decides, "equal" to everything, "not equal" to
      everything). Copied in shape from
      base_saturate_kit (whose carriers are plain strings, not K).
   3. The divergence options used: CQL's defaults, diverge_warn = false,
      diverge_limit = 0.
   4. Printing: the format compared with CQL's output (instance,
      entity, fk, row lines over map_dst M, or one `error` line), and a
      readable listing with each row's representative.
   5. Boolean checks of the propositions on one concrete run (they
      compute; they are not proofs), and the least fuel that finishes. *)

From Stdlib Require Import List String Bool PeanoNat Ascii ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_monoidal
  Spec.base_decide_auto Spec.base_typeside Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_diverge_guard Spec.base_talg
  Spec.sigma_pres Spec.sigma_tables.
From CqlCoq Require Export Examples.sigma_check_shared_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The spec's function.                                             *)
(* ------------------------------------------------------------------ *)

Abbreviation COL2 := (collage string string string string K K string string string).
Abbreviation DEC2 := (decider string string string string K K string string string COL2).
Abbreviation QF2 := (question_fn string string string string K K string string string).
Abbreviation SGR :=
  (sigma_tables_result string string string string K K string K K string string string).
Abbreviation SGO := (sigma_tables_out string string string string K K string string string).
Abbreviation TB2 := (sat_tables string string string string K K string string string).
Abbreviation STOP2 := (sat_stop string string string string K K string string string).
Abbreviation TSTOP2 := (talg_stop string string string string K K string string string).

(* sigma_tables V En1 Fk1 Att1 Ty Sym En2 Fk2 Att2 Gen Sk Obj tests *)
Definition sgt (o : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : SGR :=
  sigma_tables string_dec string_dec pair_dec pair_dec string_dec string_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec o d fuel M I.

(* ------------------------------------------------------------------ *)
(* 2. Deciders.                                                        *)
(* ------------------------------------------------------------------ *)

(* V Ty Sym Fk Att Gen Sk Obj En *)
Definition dauto : DEC2 := fun fuel Z =>
  auto_decider string_dec string_dec string_dec pair_dec pair_dec string_dec
    string_dec string_dec string_dec fuel (col_to_kb Z).
Definition dcong : DEC2 := fun fuel Z =>
  cong_decider string_dec string_dec string_dec pair_dec pair_dec string_dec
    string_dec string_dec string_dec fuel (col_to_kb Z).
Definition dmon : DEC2 := fun fuel Z =>
  monoidal_decider string_dec string_dec string_dec pair_dec pair_dec string_dec
    string_dec string_dec string_dec fuel (col_to_kb Z).
Definition dfree : DEC2 := fun fuel Z =>
  free_decider string_dec string_dec string_dec pair_dec pair_dec string_dec
    string_dec string_dec fuel (col_to_kb Z).

Definition stf (q : QF2) : QF2 :=
  same_term_first string_dec string_dec string_dec pair_dec pair_dec string_dec
    string_dec string_dec q.

(* CQL prover = fail: built; every question other than a term against
   itself (KBtoDP answers that first) throws. *)
Definition dfail : DEC2 := fun _ _ =>
  built_ok (stf (fun _ _ _ => d_undecided (dr_cannot "fail prover"))).
Definition drefuse : DEC2 := fun _ _ => built_refused (dr_cannot "refused by test decider").
Definition dnever : DEC2 := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "never")).
Definition dall_eq : DEC2 := fun _ _ => built_ok (fun _ _ _ => d_equal).
Definition dall_ne : DEC2 := fun _ _ => built_ok (fun _ _ _ => d_not_equal).

(* ------------------------------------------------------------------ *)
(* 3. Divergence options.                                              *)
(* ------------------------------------------------------------------ *)

Definition dv_def : diverge_opts := diverge_opts_default.          (* true, 32 *)
Definition dv_off : diverge_opts := mk_diverge_opts false 32%Z.    (* diverge_warn = false *)
Definition dv_lim0 : diverge_opts := mk_diverge_opts true 0%Z.     (* diverge_limit = 0 *)
Definition dv_lim1 : diverge_opts := mk_diverge_opts true 1%Z.     (* diverge_limit = 1 *)

(* ------------------------------------------------------------------ *)
(* 4. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Fixpoint nat_str_aux (k n : nat) (acc : string) : string :=
  match k with
  | O => acc
  | S k' =>
      let d := Nat.modulo n 10 in
      let acc' := String (ascii_of_nat (48 + d)) acc in
      if Nat.ltb n 10 then acc' else nat_str_aux k' (Nat.div n 10) acc'
  end.
Definition nat_str (n : nat) : string := nat_str_aux 20 n "".

Definition opt_str (o : option nat) : string :=
  match o with Some y => nat_str y | None => "?" end.

Definition tm (t : TM) : string := base_translate_kit.show_tm [] t.

Definition reason_str (r : decide_reason) : string :=
  match r with dr_out_of_steps => "decider out of steps" | dr_cannot m => m end.

Definition sat_stop_str (w : STOP2) : string :=
  match w with
  | ss_out_of_steps => "saturation out of steps"
  | ss_refused r => "decider refused: " ++ reason_str r
  | ss_undecided l r why => "undecided " ++ tm l ++ " = " ++ tm r ++ ": " ++ reason_str why
  | ss_variable e => "variable in equation " ++ tm (ceq_lhs e) ++ " = " ++ tm (ceq_rhs e)
  | ss_no_row en t => "no row of " ++ en ++ " for " ++ tm t
  end.

Definition talg_stop_str (w : TSTOP2) : string :=
  match w with
  | ta_sat w' => "type algebra: " ++ sat_stop_str w'
  | ta_variable e => "type algebra: variable in " ++ tm (ceq_lhs e) ++ " = " ++ tm (ceq_rhs e)
  | ta_entity_term t => "type algebra: entity term " ++ tm t
  | ta_no_row t => "type algebra: no row for " ++ tm t
  | ta_no_repr x => "type algebra: no representative for row " ++ nat_str x
  end.

Definition stop_str (r : sigma_tables_stop string string string string K K string K K string string string) : string :=
  match r with
  | sgt_pres e => "presentation: " ++ show_serr e
  | sgt_diverge k => "may diverge at foreign key " ++ fst k ++ "." ++ snd k
  | sgt_sat w => sat_stop_str w
  | sgt_talg w => talg_stop_str w
  end.

Definition ffrom (sc : SCH) (e : string) : list (K * string) :=
  fks_from string_dec pair_dec sc e.

(* The format compared with CQL's output, over M's target. *)
Definition sgt_cmp (name : string) (M : MAP) (r : SGR) : list string :=
  let sc := map_dst M in
  match r with
  | sgt_stop w => ["error " ++ stop_str w]
  | sgt_ok o =>
      let T := sgt_out_tables o in
      ("instance " ++ name) ::
      flat_map (fun e =>
        let fs := ffrom sc e in
        ("entity " ++ e)
        :: map (fun p => "fk " ++ snd (fst p) ++ " -> " ++ snd p) fs
        ++ map (fun x => "row " ++ nat_str x ++
                 String.concat "" (map (fun p => " | " ++ opt_str (sat_fk pair_dec T (fst p) x)) fs))
               (sat_en string_dec T e))
        (sch_ens sc)
  end.

(* Readable: each row with entity, representative and foreign keys;
   then the type algebra's sizes. *)
Definition sgt_show (M : MAP) (r : SGR) : list string :=
  let sc := map_dst M in
  match r with
  | sgt_stop w => ["STOP " ++ stop_str w]
  | sgt_ok o =>
      let T := sgt_out_tables o in
      map (fun p => match p with (x, (e, t)) =>
             e ++ " " ++ nat_str x ++ " = " ++ tm t ++
             String.concat "" (map (fun q => " " ++ snd (fst q) ++ "->" ++ opt_str (sat_fk pair_dec T (fst q) x)) (ffrom sc e))
           end) (sat_rows T)
      ++ ["talg: " ++ nat_str (List.length (talg_sks (sgt_out_talg o))) ++ " generators, "
          ++ nat_str (List.length (talg_eqs (sgt_out_talg o))) ++ " equations"]
  end.

(* Row counts per entity of M's target, or the stop text. *)
Definition sgt_sizes (M : MAP) (r : SGR) : list (string * nat) :=
  match r with
  | sgt_stop _ => []
  | sgt_ok o => map (fun e => (e, List.length (sat_en string_dec (sgt_out_tables o) e)))
                    (sch_ens (map_dst M))
  end.

(* ------------------------------------------------------------------ *)
(* 5. Boolean checks.                                                  *)
(* ------------------------------------------------------------------ *)

Definition kind (r : SGR) : string :=
  match r with
  | sgt_ok _ => "ok"
  | sgt_stop (sgt_pres _) => "pres"
  | sgt_stop (sgt_diverge _) => "diverge"
  | sgt_stop (sgt_sat _) => "sat"
  | sgt_stop (sgt_talg _) => "talg"
  end.

Definition is_ok (r : SGR) : bool := match r with sgt_ok _ => true | _ => false end.

(* sigma_tables_gen_rows on one run: every generator (first entry) has a
   row, of the image of its entity. *)
Definition chk_gen_rows (M : MAP) (I : IP) (r : SGR) : bool :=
  match r with
  | sgt_stop _ => true
  | sgt_ok o =>
      let T := sgt_out_tables o in
      forallb (fun ge =>
        match en_img M (snd ge), sat_gen pair_dec string_dec T (fst ge) with
        | Some e', Some x =>
            existsb (fun row => match row with (y, (e2, _)) =>
                       andb (Nat.eqb x y) (String.eqb e' e2) end) (sat_rows T)
        | _, _ => false
        end) (first_keys string_dec (inst_gens I))
  end.

(* The least fuel up to `upto` with which the run is not "out of steps". *)
Fixpoint least_fuel_from (o : diverge_opts) (d : DEC2) (M : MAP) (I : IP) (f k : nat) : option nat :=
  match k with
  | O => None
  | S k' =>
      match sgt o d f M I with
      | sgt_stop (sgt_sat ss_out_of_steps) => least_fuel_from o d M I (S f) k'
      | _ => Some f
      end
  end.

(* ------------------------------------------------------------------ *)
(* 6. Input lines that no block holds.                                 *)
(* ------------------------------------------------------------------ *)

(* Options of the.cql file that sit on no literal block: the program's
   top-level `options` and the sigma expression's `{ options... }`.
   The input check has no block for either (nor for `sigma`); they are
   printed as bare `extra` lines so that `input` records them. *)
Definition opt_lines (kvs : list (string * string)) : list string :=
  map show_cql_extra (cql_options kvs).

(* ------------------------------------------------------------------ *)
(* 7. The parts the propositions name, instantiated.                   *)
(* ------------------------------------------------------------------ *)

Definition dguard (o : diverge_opts) (sc : SCH) (C : COL2) :=
  diverge_guard string_dec pair_dec string_dec o sc C.
Definition satu (d : DEC2) (fuel : nat) (sc : SCH) (C : COL2) :=
  saturate string_dec pair_dec string_dec d fuel sc C.
Definition sguard (o : diverge_opts) (d : DEC2) (fuel : nat) (sc : SCH) (C : COL2) :=
  saturate_guarded string_dec pair_dec string_dec o d fuel sc C.
Definition talg2 (sc : SCH) (C : COL2) (T : TB2) :=
  talg_of string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec string_dec sc C T.

(* The right side of sigma_tables_ok_iff at one input and one output. *)
Definition ok_parts (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP)
    (o : SGO) : Prop :=
  sp M I = sp_ok (sgt_out_pres o) /\
  sgt_out_col o = sigma_collage (sgt_out_pres o) /\
  dguard dv (map_dst M) (sgt_out_col o) = run_ok dv_ok /\
  satu d fuel (map_dst M) (sgt_out_col o) = run_ok (sgt_out_tables o) /\
  talg2 (map_dst M) (sgt_out_col o) (sgt_out_tables o) = ta_ok (sgt_out_talg o).

(* The right side of sigma_tables_diverge_iff at one input. *)
Definition div_parts (dv : diverge_opts) (M : MAP) (I : IP) (k : K) : Prop :=
  exists J, sp M I = sp_ok J /\
            dguard dv (map_dst M) (sigma_collage J) = run_ok (dv_may_diverge k).

(* The right side of sigma_tables_sat_stop_iff at one input. *)
Definition sat_parts (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP)
    (w : STOP2) : Prop :=
  exists J, sp M I = sp_ok J /\
            sguard dv d fuel (map_dst M) (sigma_collage J) = gr_run (run_stop w).

(* The presentation, when sigma_pres builds it (for the exists J). *)
Definition pres_of (M : MAP) (I : IP) : IP :=
  match sp M I with sp_ok J => J | sp_err _ => I end.

(* The stop reasons of one run, for stating the propositions on it. *)
Definition sat_of (r : SGR) : option STOP2 :=
  match r with sgt_stop (sgt_sat w) => Some w | _ => None end.
Definition div_of (r : SGR) : option K :=
  match r with sgt_stop (sgt_diverge k) => Some k | _ => None end.
Definition pres_err_of (M : MAP) (I : IP) : option SERR :=
  match sp M I with sp_err e => Some e | sp_ok _ => None end.
