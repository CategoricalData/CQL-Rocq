(* Shared helpers for the examples of piece base-saturate. Not an example
   by itself; the other base_saturate_*.v files import it. Nothing here is used by the
   spec. All nine carriers are strings.

   Contents
   1. Short names for the types, and term / equation builders.
   2. Deciders on a collage: the spec deciders (free, congruence,
      monoidal) run on col_to_kb of the collage saturation hands them, and
      small hand-made deciders for degenerate tests (refuses, says
      "equal" to everything, "not equal" to everything, never decides,
      CQL's prover = fail).
   3. sat: the spec's saturate_inst with string tests.
   4. Printing: the comparison format (instance,
      entity, fk, row lines, or one `error` line), and a readable listing
      with the representative of every row.
   5. Boolean checks of the five propositions of the spec on one concrete
      run (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat Ascii.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_monoidal
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and builders *)
Abbreviation TM := (term string string string string string string string string).
Abbreviation STM := (sch_term string string string string string string).
Abbreviation COL := (collage string string string string string string string string string).
Abbreviation CEQ := (col_eq string string string string string string string string string).
Abbreviation SCH := (schema string string string string string string string).
Abbreviation TS := (typeside string string string string).
Abbreviation IP := (inst_pres string string string string string string string string string).
Abbreviation DEC := (decider string string string string string string string string string COL).
Abbreviation QF := (question_fn string string string string string string string string string).
Abbreviation TB := (sat_tables string string string string string string string string string).
Abbreviation STOP := (sat_stop string string string string string string string string string).
Abbreviation RUN := (sat_run string string string string string string string string string TB).

Definition gen (g : string) : TM := t_gen _ _ _ _ _ _ _ _ g.
Definition fk (k : string) (t : TM) : TM := t_fk _ _ _ _ _ _ _ _ k t.
Definition var (x : string) : TM := t_var _ _ _ _ _ _ _ _ x.
Definition att (a : string) (t : TM) : TM := t_att _ _ _ _ _ _ _ _ a t.
Definition con (f : string) : TM := t_sym _ _ _ _ _ _ _ _ f [].
Definition sk (s : string) : TM := t_sk _ _ _ _ _ _ _ _ s.
(* CQL dot syntax a.k1.k2 *)
Definition path (g : string) (ks : list string) : TM := fold_left (fun t k => fk k t) ks (gen g).

Definition svar (x : string) : STM := t_var _ _ _ _ _ _ _ _ x.
Definition sfk (k : string) (t : STM) : STM := t_fk _ _ _ _ _ _ _ _ k t.
Definition spath (x : string) (ks : list string) : STM := fold_left (fun t k => sfk k t) ks (svar x).

Definition ieq (l r : TM) := Build_inst_eq l r.
Definition ts0 : TS := ts_empty.

(* A schema over the empty typeside, no attributes. *)
Definition sch0 (ens : list string) (fks : list (string * (string * string)))
    (eqs : list (sch_eq string string string string string string string)) : SCH :=
  Build_schema ts0 ens fks [] eqs.

(* 2. Deciders on a collage *)
Definition dfree : DEC := fun fuel Z =>
  free_decider string_dec string_dec string_dec string_dec string_dec string_dec
    string_dec string_dec fuel (col_to_kb Z).

Definition dcong : DEC := fun fuel Z =>
  cong_decider string_dec string_dec string_dec string_dec string_dec string_dec
    string_dec string_dec string_dec fuel (col_to_kb Z).

Definition dmon : DEC := fun fuel Z =>
  monoidal_decider string_dec string_dec string_dec string_dec string_dec string_dec
    string_dec string_dec string_dec fuel (col_to_kb Z).

(* KBtoDP's first step: the same term is equal (Spec.base_decide). *)
Definition stf (q : QF) : QF :=
  same_term_first string_dec string_dec string_dec string_dec string_dec string_dec
    string_dec string_dec q.

(* CQL prover = fail: built; every question (other than a term against
   itself, which KBtoDP answers first) throws. *)
Definition dfail : DEC := fun _ _ =>
  built_ok (stf (fun _ _ _ => d_undecided (dr_cannot "fail prover"))).
(* refuses to be built *)
Definition drefuse : DEC := fun _ _ => built_refused (dr_cannot "refused by test decider").
Definition drefuse_steps : DEC := fun _ _ => built_refused dr_out_of_steps.
(* says "equal" to everything *)
Definition dall_eq : DEC := fun _ _ => built_ok (fun _ _ _ => d_equal).
(* says "not equal" to everything, even a term against itself *)
Definition dall_ne : DEC := fun _ _ => built_ok (fun _ _ _ => d_not_equal).
(* never decides anything *)
Definition dnever : DEC := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "never")).
(* answers by the step limit: "did not decide (out of steps)" when the
   limit is below 5, otherwise the congruence decider's answer *)
Definition dlimited : DEC := fun fuel Z =>
  if Nat.ltb fuel 5 then built_ok (fun _ _ _ => d_undecided dr_out_of_steps) else dcong fuel Z.

(* 3. Saturation *)
Definition sat (d : DEC) (fuel : nat) (I : IP) : RUN :=
  saturate_inst string_dec string_dec string_dec d fuel I.

Definition the_q (d : DEC) (fuel : nat) (I : IP) : option QF :=
  match sat_en_collage (inst_sch I) (inst_collage I) with
  | run_stop _ => None
  | run_ok Z => match d fuel Z with built_ok q => Some q | built_refused _ => None end
  end.

(* 4. Printing *)
Fixpoint nat_str_aux (k n : nat) (acc : string) : string :=
  match k with
  | O => acc
  | S k' =>
      let d := Nat.modulo n 10 in
      let acc' := String (ascii_of_nat (48 + d)) acc in
      if Nat.ltb n 10 then acc' else nat_str_aux k' (Nat.div n 10) acc'
  end.
Definition nat_str (n : nat) : string := nat_str_aux 20 n "".

Fixpoint tshow (t : TM) : string :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => g
  | t_fk _ _ _ _ _ _ _ _ k a => tshow a ++ "." ++ k
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_att _ _ _ _ _ _ _ _ a x => tshow x ++ "." ++ a
  | t_sym _ _ _ _ _ _ _ _ f _ => f ++ "(..)"
  | t_sk _ _ _ _ _ _ _ _ s => "sk:" ++ s
  | t_obj _ _ _ _ _ _ _ _ o _ => "obj:" ++ o
  end.

Definition reason_str (r : decide_reason) : string :=
  match r with dr_out_of_steps => "decider out of steps" | dr_cannot m => m end.

Definition stop_str (w : STOP) : string :=
  match w with
  | ss_out_of_steps => "saturation out of steps"
  | ss_refused r => "decider refused: " ++ reason_str r
  | ss_undecided l r why => "undecided " ++ tshow l ++ " = " ++ tshow r ++ ": " ++ reason_str why
  | ss_variable e => "variable in equation " ++ tshow (ceq_lhs e) ++ " = " ++ tshow (ceq_rhs e)
  | ss_no_row en t => "no row of " ++ en ++ " for " ++ tshow t
  end.

Definition ffrom (sc : SCH) (e : string) : list (string * string) :=
  fks_from string_dec string_dec sc e.

Definition opt_str (o : option nat) : string :=
  match o with Some y => nat_str y | None => "?" end.

(* The comparison format. *)
Definition cmp_lines (name : string) (sc : SCH) (r : RUN) : list string :=
  match r with
  | run_stop w => ["error " ++ stop_str w]
  | run_ok T =>
      ("instance " ++ name) ::
      flat_map (fun e =>
        let fs := ffrom sc e in
        ("entity " ++ e)
        :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
        ++ map (fun x => "row " ++ nat_str x ++
                 String.concat "" (map (fun p => " | " ++ opt_str (sat_fk string_dec T (fst p) x)) fs))
               (sat_en string_dec T e))
        (sch_ens sc)
  end.

Definition sat_cmp (name : string) (d : DEC) (fuel : nat) (I : IP) : list string :=
  cmp_lines name (inst_sch I) (sat d fuel I).

(* Readable: each row with its representative and its foreign keys. *)
Definition show_run (sc : SCH) (r : RUN) : list string :=
  match r with
  | run_stop w => ["STOP " ++ stop_str w]
  | run_ok T =>
      map (fun p => match p with (x, (e, t)) =>
             e ++ " " ++ nat_str x ++ " = " ++ tshow t ++
             String.concat "" (map (fun q => " " ++ fst q ++ "->" ++ opt_str (sat_fk string_dec T (fst q) x)) (ffrom sc e))
           end) (sat_rows T)
  end.

Definition is_stop (r : RUN) : bool := match r with run_stop _ => true | _ => false end.
Definition rows_count (r : RUN) : option nat :=
  match r with run_ok T => Some (List.length (sat_rows T)) | run_stop _ => None end.

(* The least fuel up to `upto` with which saturation finishes. *)
Fixpoint least_fuel_from (d : DEC) (I : IP) (f k : nat) : option nat :=
  match k with
  | O => None
  | S k' => if is_stop (sat d f I) then least_fuel_from d I (S f) k' else Some f
  end.

(* 5. Boolean checks of the five propositions on one run *)
Definition ans_is_equal (a : decide_answer) : bool := match a with d_equal => true | _ => false end.
Definition ans_is_ne (a : decide_answer) : bool := match a with d_not_equal => true | _ => false end.

Definition teqb (t u : TM) : bool :=
  term_eqb string_dec string_dec string_dec string_dec string_dec string_dec string_dec string_dec t u.

(* saturate_rows_not_equal *)
Definition chk_rows_ne (q : QF) (T : TB) : bool :=
  forallb (fun r1 => forallb (fun r2 =>
    match r1, r2 with
    | (x, (e1, tx)), (y, (e2, ty)) =>
        if String.eqb e1 e2 && Nat.ltb x y then ans_is_ne (q [] ty tx) else true
    end) (sat_rows T)) (sat_rows T).

(* saturate_nfs_established *)
Definition chk_nfs (q : QF) (T : TB) : bool :=
  forallb (fun p => match p with (t, x) =>
    existsb (fun r => match r with (x', (_, tx)) =>
      Nat.eqb x x' && (teqb t tx || ans_is_equal (q [] t tx)) end) (sat_rows T) end)
    (sat_nfs T).

(* saturate_fk_total *)
Definition chk_fk_total (sc : SCH) (T : TB) : bool :=
  forallb (fun r => match r with (x, (en, _)) =>
    forallb (fun f => match f with (k, (e1, e2)) =>
      if String.eqb e1 en then
        match sat_fk string_dec T k x with
        | Some y => existsb (fun r' => match r' with (y', (e', _)) => Nat.eqb y y' && String.eqb e' e2 end) (sat_rows T)
        | None => false
        end
      else true end)
      (first_keys string_dec (sch_fks sc)) end) (sat_rows T).

(* saturate_gens_have_rows *)
Definition chk_gens (C : COL) (T : TB) : bool :=
  forallb (fun g => match g with (gn, en) =>
    match sat_gen string_dec string_dec T gn with
    | Some x => existsb (fun r => match r with (x', (e', _)) => Nat.eqb x x' && String.eqb e' en end) (sat_rows T)
    | None => false
    end end) (first_keys string_dec (col_gens C)).

(* All four checks on tables, plus: saturate_build_refused on a refusal. *)
Definition chk_all (d : DEC) (fuel : nat) (I : IP) : bool :=
  match sat d fuel I, the_q d fuel I with
  | run_ok T, Some q =>
      chk_rows_ne q T && chk_nfs q T && chk_fk_total (inst_sch I) T
      && chk_gens (inst_collage I) T
  | run_ok _, None => false     (* tables without a built decider: impossible *)
  | run_stop _, _ => true       (* nothing claimed *)
  end.
