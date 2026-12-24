(* Shared helpers for the examples of piece base-talg. Not an example by itself; the other base_talg_*.v files
   import it. Nothing here
   is used by the spec. All nine carriers are strings.

   Contents
   1. Short names, builders for typesides, schemas and instances with
      attributes (on top of Examples.base_saturate_kit).
   2. ta / ta_of: the spec's talg_inst and talg_of with string tests.
   3. Printing: generators as CQL prints them ("inr (x, att)"), the
      equations, and the comparison format (each
      attribute cell is talg_att_value, a null written ?x.att).
   4. Boolean checks of the four propositions of the spec on one
      concrete run (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Examples.base_saturate_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and builders *)
Abbreviation TA := (talg string string string string string string).
Abbreviation TTM := (talg_term string string string string string string).
Abbreviation TGEN := (talg_gen string string).
Abbreviation TRUN := (ta_run string string string string string string string string string TA).
Abbreviation TSTOP := (talg_stop string string string string string string string string string).
Abbreviation TSTM := (ts_term string string string string).
Abbreviation SEQ := (sch_eq string string string string string string string).

(* typeside terms *)
Definition tcon (f : string) : TSTM := t_sym _ _ _ _ _ _ _ _ f [].
Definition tapp (f : string) (xs : list TSTM) : TSTM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition tvar (x : string) : TSTM := t_var _ _ _ _ _ _ _ _ x.
Definition tseq (ctx : list (string * string)) (l r : TSTM) := Build_ts_eq ctx l r.
Definition mk_ts (tys : list string) (syms : list (string * (list string * string)))
    (eqs : list (ts_eq string string string string)) : TS :=
  Build_typeside (Build_base_sig tys syms) eqs.

(* schema terms *)
Definition sapp (f : string) (xs : list STM) : STM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition satt (a : string) (t : STM) : STM := t_att _ _ _ _ _ _ _ _ a t.
Definition scon (f : string) : STM := t_sym _ _ _ _ _ _ _ _ f [].
Definition seq (v en : string) (l r : STM) : SEQ := Build_sch_eq v en l r.
Definition mk_sch (ts : TS) (ens : list string) (fks : list (string * (string * string)))
    (atts : list (string * (string * string))) (eqs : list SEQ) : SCH :=
  Build_schema ts ens fks atts eqs.

(* instance terms *)
Definition app (f : string) (xs : list TM) : TM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition obj (o ty : string) : TM := t_obj _ _ _ _ _ _ _ _ o ty.
Definition mk_inst (sc : SCH) (gens : list (string * string)) (sks : list (string * string))
    (eqs : list (inst_eq string string string string string string string string)) : IP :=
  Build_inst_pres sc gens sks eqs.

(* 2. The type algebra *)
Abbreviation sd := string_dec.

Definition ta (d : DEC) (fuel : nat) (I : IP) : TRUN :=
  talg_inst sd sd sd sd sd sd sd sd sd d fuel I.

Definition ta_of (sc : SCH) (C : COL) (T : TB) : TRUN :=
  talg_of sd sd sd sd sd sd sd sd sd sc C T.

Definition tteqb (t u : TTM) : bool := talg_term_eqb sd sd sd sd sd sd t u.

(* 3. Printing *)
Definition gen_str (y : TGEN) : string :=
  match y with
  | inl s => s
  | inr (x, a) => "inr (" ++ nat_str x ++ ", " ++ a ++ ")"
  end.

(* a generator as a labelled null of the comparison format: ?s or ?x.att *)
Definition gen_null (y : TGEN) : string :=
  match y with
  | inl s => "?" ++ s
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ a
  end.

Fixpoint ttshow (gs : TGEN -> string) (t : TTM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map (ttshow gs) xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => gs y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition tstop_str (w : TSTOP) : string :=
  match w with
  | ta_sat s => "saturation: " ++ stop_str s
  | ta_variable e => "variable in " ++ tshow (ceq_lhs e) ++ " = " ++ tshow (ceq_rhs e)
  | ta_entity_term t => "entity term where a type term was expected: " ++ tshow t
  | ta_no_row t => "no row for " ++ tshow t
  | ta_no_repr x => "no representative for row " ++ nat_str x
  end.

(* Readable: generators with types, then equations as CQL prints them. *)
Definition show_ta (r : TRUN) : list string :=
  match r with
  | ta_stop w => ["STOP " ++ tstop_str w]
  | ta_ok A =>
      map (fun p => "gen " ++ gen_str (fst p) ++ " : " ++ snd p) (talg_sks A)
      ++ map (fun e => "eq " ++ ttshow gen_str (fst e) ++ " = " ++ ttshow gen_str (snd e)) (talg_eqs A)
  end.

Definition atts_of (sc : SCH) (e : string) : list (string * string) :=
  atts_from sd sd sc e.

Definition val_str (A : TA) (x : nat) (a : string) : string :=
  match talg_att_value sd sd A x a with
  | Some t => ttshow gen_null t
  | None => "none"
  end.

(* The comparison format: rows from the saturated
   tables, foreign keys from them, each attribute cell the value
   talg_att_value gives (with talg_reduction = 0, the generator x.att). *)
Definition cmp_ta (name : string) (d : DEC) (fuel : nat) (I : IP) : list string :=
  let sc := inst_sch I in
  match sat d fuel I, ta d fuel I with
  | run_stop w, _ => ["error saturation: " ++ stop_str w]
  | _, ta_stop w => ["error " ++ tstop_str w]
  | run_ok T, ta_ok A =>
      ("instance " ++ name) ::
      flat_map (fun e =>
        let fs := ffrom sc e in
        let as_ := atts_of sc e in
        ("entity " ++ e)
        :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
        ++ map (fun p => "att " ++ fst p) as_
        ++ map (fun x => "row " ++ nat_str x ++
                 String.concat "" (map (fun p => " | " ++ opt_str (sat_fk sd T (fst p) x)) fs) ++
                 String.concat "" (map (fun p => " | " ++ val_str A x (fst p)) as_))
               (sat_en sd T e))
        (sch_ens sc)
  end.

(* 4. Boolean checks of the four propositions on one run *)
Definition gen_ty_eqb (p q : TGEN * string) : bool :=
  (if talg_gen_eq_dec sd sd (fst p) (fst q) then true else false) && String.eqb (snd p) (snd q).
Definition in_sks (p : TGEN * string) (A : TA) : bool := existsb (gen_ty_eqb p) (talg_sks A).

(* talg_of_null_gens *)
Definition chk_null_gens (C : COL) (A : TA) : bool :=
  forallb (fun p => in_sks (inl (fst p), snd p) A) (first_keys sd (col_sks C)).

(* talg_of_att_gens *)
Definition chk_att_gens (sc : SCH) (T : TB) (A : TA) : bool :=
  forallb (fun en =>
    forallb (fun x =>
      forallb (fun q => match q with (att, (en', ty)) =>
        if String.eqb en en' then in_sks (inr (x, att), ty) A else true end)
        (first_keys sd (sch_atts sc)))
      (sat_en sd T en))
    (sch_ens sc).

(* talg_of_eqs_nontrivial *)
Definition chk_nontrivial (A : TA) : bool :=
  forallb (fun e => negb (tteqb (fst e) (snd e))) (talg_eqs A).

(* talg_att_value_spec, on the given (row, attribute) pairs: Some exactly
   for generators, and then the generator itself. *)
Definition chk_value_spec (A : TA) (probes : list (nat * string)) : bool :=
  forallb (fun p => match p with (x, a) =>
    let isg := existsb (fun q => if talg_gen_eq_dec sd sd (fst q) (inr (x, a)) then true else false) (talg_sks A) in
    match talg_att_value sd sd A x a with
    | Some t => isg && tteqb t (t_sk _ _ _ _ _ _ _ _ (inr (x, a)))
    | None => negb isg
    end end) probes.

(* All rows 0..n with every attribute name of the schema, and one name
   that is not an attribute. *)
Definition probes (sc : SCH) (n : nat) : list (nat * string) :=
  flat_map (fun x => map (fun a => (x, a)) ("nonesuch" :: map fst (sch_atts sc))) (List.seq 0 n).

Definition chk_all_ta (d : DEC) (fuel : nat) (I : IP) : bool :=
  match sat d fuel I, ta d fuel I with
  | run_ok T, ta_ok A =>
      chk_null_gens (inst_collage I) A && chk_att_gens (inst_sch I) T A
      && chk_nontrivial A && chk_value_spec A (probes (inst_sch I) (S (List.length (sat_rows T))))
  | _, ta_stop _ => true
  | run_stop _, ta_ok _ => false   (* talg_inst gave a result where saturation stopped *)
  end.

Definition is_ok (r : TRUN) : bool := match r with ta_ok _ => true | _ => false end.
Definition n_gens (r : TRUN) : option nat :=
  match r with ta_ok A => Some (List.length (talg_sks A)) | _ => None end.
Definition n_eqs (r : TRUN) : option nat :=
  match r with ta_ok A => Some (List.length (talg_eqs A)) | _ => None end.
