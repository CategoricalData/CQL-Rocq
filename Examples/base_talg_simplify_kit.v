(* Shared helpers for the examples of piece base-talg-simplify. Not an example by itself.
   Nothing here is used by
   the spec. All carriers are strings.

   Contents
   1. Builders for type algebras given directly (generators, equations).
   2. simp / simp_inst: the spec's talg_simplify and talg_simplify_inst
      with string tests; red_of: the value of talg_reduction read from
      the same options list the.cql file is checked against.
   3. Printing: terms as CQL writes a cell (Term.toString: a binary
      symbol infix "(a f b)", others "f(a, b)", an external value as its
      text, a null ?name); a readable listing of a result; the
      comparison format.
   4. Boolean checks of the four propositions of the spec on one
      concrete run (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat ZArith Ascii.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_talg_simplify
  Examples.base_saturate_kit Examples.base_talg_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Abbreviation TSR := (ts_result string string string string string string).
Abbreviation TSRUN := (ts_run string string string string string string).
Abbreviation TSSTOP := (ts_stop string string string string string string).
Abbreviation TSIRUN := (tsi_run string string string string string string string string string).

(* 1. Type algebras given directly *)
Definition nl (s : string) : TTM := t_sk _ _ _ _ _ _ _ _ (inl s).          (* labelled null s *)
Definition cell (x : nat) (a : string) : TTM := t_sk _ _ _ _ _ _ _ _ (inr (x, a)).  (* cell x.a *)
Definition fn (f : string) (xs : list TTM) : TTM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition cn (f : string) : TTM := t_sym _ _ _ _ _ _ _ _ f [].
Definition ob (o ty : string) : TTM := t_obj _ _ _ _ _ _ _ _ o ty.
Definition tv (x : string) : TTM := t_var _ _ _ _ _ _ _ _ x.
Definition gnl (s ty : string) : TGEN * string := (inl s, ty).
Definition gcell (x : nat) (a ty : string) : TGEN * string := (inr (x, a), ty).
Definition mkA (gs : list (TGEN * string)) (es : list (TTM * TTM)) : TA := mk_talg gs es.

(* 2. Running the spec *)
Definition simp (A : TA) (red : Z) : TSRUN := talg_simplify sd sd sd sd sd sd A red.

Definition simp_inst (d : DEC) (fuel : nat) (I : IP) (order : list nat) (red : Z) : TSIRUN :=
  talg_simplify_inst sd sd sd sd sd sd sd sd sd d fuel I order red.

(* The written order of an instance's equations (the spec's
   ts_written_order), the order every comparison file passes. *)
Definition written (I : IP) : list nat := ts_written_order (inst_eqs I).

Fixpoint nats_str (o : list nat) : string :=
  match o with [] => "" | [x] => nat_str x | x :: o' => nat_str x ++ "," ++ nats_str o' end.

(* talg_reduction as CQL reads it (Integer.parseInt; a leading '-'
   allowed), default ts_reduction_default when the option is absent.
   A text that is not a number gives None (CQL: NumberFormatException). *)
Definition digit (c : ascii) : option Z :=
  let n := nat_of_ascii c in
  if andb (Nat.leb 48 n) (Nat.leb n 57) then Some (Z.of_nat (n - 48)) else None.
Fixpoint digits (s : string) (acc : Z) : option Z :=
  match s with
  | EmptyString => Some acc
  | String c s' => match digit c with Some d => digits s' (acc * 10 + d)%Z | None => None end
  end.
Definition parse_int (s : string) : option Z :=
  match s with
  | EmptyString => None
  | String "-" EmptyString => None
  | String "-" s' => option_map Z.opp (digits s' 0)
  | _ => digits s 0
  end.
Fixpoint lookup_opt (k : string) (kvs : list (string * string)) : option string :=
  match kvs with
  | [] => None
  | (k', v) :: kvs' => if String.eqb k k' then Some v else lookup_opt k kvs'
  end.
Definition red_of (kvs : list (string * string)) : option Z :=
  match lookup_opt "talg_reduction" kvs with
  | None => Some ts_reduction_default
  | Some v => parse_int v
  end.

(* 3. Printing *)
Fixpoint cshow (gs : TGEN -> string) (t : TTM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ cshow gs a ++ " " ++ f ++ " " ++ cshow gs b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map (cshow gs) xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => gs y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition eqs_str (es : list (TTM * TTM)) : string :=
  String.concat "; " (map (fun e => cshow gen_null (fst e) ++ " = " ++ cshow gen_null (snd e)) es).

Definition tsstop_str (w : TSSTOP) : string :=
  match w with
  | ts_contradiction cs => "Contradictions: " ++ eqs_str cs
  | ts_out_of_fuel => "out of fuel"
  end.

(* Readable: remaining generators, remaining equations, definitions. *)
Definition show_res (R : TSR) : list string :=
  map (fun p => "gen " ++ gen_null (fst p) ++ " : " ++ snd p) (talg_sks (ts_talg R))
  ++ map (fun e => "eq " ++ cshow gen_null (fst e) ++ " = " ++ cshow gen_null (snd e)) (talg_eqs (ts_talg R))
  ++ map (fun p => "def " ++ gen_null (fst p) ++ " := " ++ cshow gen_null (snd p)) (ts_defs R).

Definition show_run (r : TSRUN) : list string :=
  match r with
  | ts_ok R => show_res R
  | ts_fail w => ["STOP " ++ tsstop_str w]
  end.

Definition show_irun (r : TSIRUN) : list string :=
  match r with
  | tsi_ok R => show_res R
  | tsi_bad_order o => ["STOP bad order [" ++ nats_str o ++ "]"]
  | tsi_talg_stop w => ["STOP talg: " ++ tstop_str w]
  | tsi_simp_stop w => ["STOP " ++ tsstop_str w]
  end.

Definition vstr (R : TSR) (x : nat) (a : string) : string :=
  match ts_att_value sd sd R x a with
  | Some t => cshow gen_null t
  | None => "none"
  end.

(* The comparison format: rows and foreign keys
   from the saturated tables (of the instance with its equations in
   `order`, the one talg_simplify_inst saturates), each attribute cell
   the value ts_att_value gives. An unreadable talg_reduction, a bad
   order, a stop in building the type algebra or in simplifying gives
   one `error` line. *)
Definition cmp_ts (name : string) (d : DEC) (fuel : nat) (I : IP) (order : list nat)
    (opts : list (string * string)) : list string :=
  let sc := inst_sch I in
  match red_of opts with
  | None => ["error talg_reduction is not a number"]
  | Some red =>
  match ts_inst_in_order order I with
  | None => ["error bad order [" ++ nats_str order ++ "]"]
  | Some I' =>
  match sat d fuel I', simp_inst d fuel I order red with
  | run_stop w, _ => ["error saturation: " ++ stop_str w]
  | _, tsi_bad_order o => ["error bad order [" ++ nats_str o ++ "]"]
  | _, tsi_talg_stop w => ["error " ++ tstop_str w]
  | _, tsi_simp_stop w => ["error " ++ tsstop_str w]
  | run_ok T, tsi_ok R =>
      ("instance " ++ name) ::
      flat_map (fun e =>
        let fs := ffrom sc e in
        let as_ := atts_of sc e in
        ("entity " ++ e)
        :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
        ++ map (fun p => "att " ++ fst p) as_
        ++ map (fun x => "row " ++ nat_str x ++
                 String.concat "" (map (fun p => " | " ++ opt_str (sat_fk sd T (fst p) x)) fs) ++
                 String.concat "" (map (fun p => " | " ++ vstr R x (fst p)) as_))
               (sat_en sd T e))
        (sch_ens sc)
  end end end.

(* 4. Boolean checks of the four propositions on one run *)
Definition gmem (y : TGEN) (gs : list (TGEN * string)) : bool := ts_mem sd sd y gs.
Definition defined (R : TSR) (y : TGEN) : bool :=
  match ts_lookup sd sd (ts_defs R) y with Some _ => true | None => false end.
Definition occ (y : TGEN) (t : TTM) : bool := ts_occurs sd sd y t.

(* talg_simplify_partition, on the generators of A and the extra probes *)
Definition chk_partition (A : TA) (R : TSR) (probes : list TGEN) : bool :=
  forallb (fun y => Bool.eqb (gmem y (talg_sks A)) (gmem y (talg_sks (ts_talg R)) || defined R y))
    (map fst (talg_sks A) ++ probes).

(* talg_simplify_removed_gone, for every defined generator and every
   value of a generator of A or a probe *)
Definition chk_gone (A : TA) (R : TSR) (probes : list TGEN) : bool :=
  forallb (fun p => let y := fst p in
    negb (gmem y (talg_sks (ts_talg R)))
    && forallb (fun e => negb (occ y (fst e)) && negb (occ y (snd e))) (talg_eqs (ts_talg R))
    && forallb (fun z => match ts_value sd sd R z with Some t => negb (occ y t) | None => true end)
         (map fst (talg_sks A) ++ probes))
    (ts_defs R).

Definition chk_all (A : TA) (red : Z) (probes : list TGEN) : bool :=
  match simp A red with
  | ts_ok R => chk_partition A R probes && chk_gone A R probes
  | ts_fail ts_out_of_fuel => false          (* talg_simplify_never_out_of_fuel broken *)
  | ts_fail (ts_contradiction _) => true
  end.

(* talg_simplify_no_rounds on one input: reduction <= 0 gives A back
   with no definitions *)
Definition chk_no_rounds (A : TA) (red : Z) : bool :=
  match simp A red with
  | ts_ok R => implb (Z.leb red 0) (Nat.eqb (List.length (ts_defs R)) 0
                 && Nat.eqb (List.length (talg_sks (ts_talg R))) (List.length (talg_sks A))
                 && Nat.eqb (List.length (talg_eqs (ts_talg R))) (List.length (talg_eqs A)))
  | ts_fail _ => negb (Z.leb red 0)
  end.

(* Same outcome?  Used to compare runs with different talg_reduction. *)
Definition tseqb (e f : TTM * TTM) : bool := tteqb (fst e) (fst f) && tteqb (snd e) (snd f).
Definition same_res (R1 R2 : TSR) : bool :=
  Nat.eqb (List.length (talg_sks (ts_talg R1))) (List.length (talg_sks (ts_talg R2)))
  && forallb (fun p => gmem (fst p) (talg_sks (ts_talg R2))) (talg_sks (ts_talg R1))
  && Nat.eqb (List.length (talg_eqs (ts_talg R1))) (List.length (talg_eqs (ts_talg R2)))
  && forallb (fun e => existsb (tseqb e) (talg_eqs (ts_talg R2))) (talg_eqs (ts_talg R1))
  && Nat.eqb (List.length (ts_defs R1)) (List.length (ts_defs R2))
  && forallb (fun p => match ts_lookup sd sd (ts_defs R2) (fst p) with
                       | Some t => tteqb t (snd p) | None => false end) (ts_defs R1).
Definition same_run (r1 r2 : TSRUN) : bool :=
  match r1, r2 with
  | ts_ok R1, ts_ok R2 => same_res R1 R2
  | ts_fail (ts_contradiction _), ts_fail (ts_contradiction _) => true
  | _, _ => false
  end.
