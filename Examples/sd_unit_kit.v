(* Shared helpers for the examples of piece sd-unit.
   Not an example by itself; the other sd_unit_*.v files import it. Nothing here is used by the spec; nothing here is
   trusted by it.

   Contents
   1. The spec's function sd_unit in CQL's encoding (strings everywhere; a
      foreign key or attribute is (source entity, name), as in
      sigma_tables_kit / sigma_pres_kit): sdu o d fuel M I.
   2. The source side, for printing only: I saturated and its type algebra
      (base_saturate / base_talg on I, with the same decider and fuel).
   3. Printing: the transform lines of the comparison format
        transform / side src / side dst / map / nullmap
      or one `error` line.
        side src  I's tables (rows of saturate_inst I; attribute cells the
                  generator x.att of I's type algebra, as CQL prints with
                  talg_reduction = 0).
        side dst  sdu_out_delta (dlo_rows, dlo_fks, dlo_atts).
        map       one line per source row x: the image of x computed the
                  way CQL's Transform.repr does: x's representative term
                  (a generator followed by foreign keys), the generator
                  sent by tf_gens, then the foreign keys followed in the
                  target's tables. In addition, for every generator g of I
                  a line for g's own row with tf_gen_img g: if that image
                  is not the row's image, the row gets two different
                  `map` lines and the comparison refuses the output
                  ("row mapped twice"); identical lines are printed once.
        nullmap   one line per generator of I's type algebra: a labelled
                  null s of I goes to tf_sk_img s (the spec's image); a
                  generator x.att goes to the target's value of att at the
                  image of x (CQL's Transform.reprT; computed here by the
                  printer from the row map and the target's cells, not by
                  the spec).
   4. Boolean checks of the two propositions on one run, and of the
      shape of the transform (they compute; they are not proofs).
   5. Input lines that no Show block holds (the unit line, top-level
      options). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_diverge_guard Spec.base_talg
  Spec.base_transform Spec.sigma_tables Spec.delta_inst Spec.sd_unit.
From CqlCoq Require Export Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The spec's function.                                             *)
(* ------------------------------------------------------------------ *)

(* V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj *)
Abbreviation SDR := (sd_unit_result string string string string K K string K K string string string).
Abbreviation SDO := (sd_unit_out string string string string K K string K K string string string).
Abbreviation SDSTOP := (sd_unit_stop string string string string K K string K K string string string).
Abbreviation DOUT2 := (delta_out string string string string K K string K string).
Abbreviation DROW := (delta_row string).
Abbreviation TG2 := (talg_gen string K).
Abbreviation TA2 := (talg string string string string K string).
Abbreviation TTM2 := (talg_term string string string string K string).
(* A term of the target delta_M(sigma_M(I)). *)
(* A term of the sigma tables (a row's representative). *)
Abbreviation STM := (term string string string K K string string string).
Abbreviation DTM := (term string string string K K DROW TG2 string).

Definition sdu (o : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : SDR :=
  sd_unit string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec o d fuel M I.

(* ------------------------------------------------------------------ *)
(* 2. The source side (printing only).                                 *)
(* ------------------------------------------------------------------ *)

Definition src_sat (d : DEC2) (fuel : nat) (I : IP) :=
  saturate_inst string_dec pair_dec string_dec d fuel I.
Definition src_talg (d : DEC2) (fuel : nat) (I : IP) :=
  talg_inst string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec string_dec d fuel I.

(* ------------------------------------------------------------------ *)
(* 3. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition sdstop_str (w : SDSTOP) : string :=
  match w with
  | sdu_sigma why => "sigma: " ++ stop_str why
  | sdu_delta _ => "delta stopped"
  | sdu_no_row g => "no row for generator " ++ g
  | sdu_no_sk_value s => "no value for labelled null " ++ s
  end.

Definition kind_sd (r : SDR) : string :=
  match r with
  | sdu_ok _ => "ok"
  | sdu_stop (sdu_sigma w) => "sigma:" ++ kind (sgt_stop w)
  | sdu_stop (sdu_delta _) => "delta"
  | sdu_stop (sdu_no_row _) => "no_row"
  | sdu_stop (sdu_no_sk_value _) => "no_sk_value"
  end.

Definition gnull (y : TG2) : string :=
  match y with
  | inl s => "?" ++ s
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ snd a
  end.

Definition row_s (r : DROW) : string := fst r ++ "." ++ nat_str (snd r).

(* A value as CQL writes a cell: binary symbol infix "(a f b)", other
   symbols "f(a, b)", constants and external values as their text, a
   labelled null as ?name. Foreign keys, attributes and row generators
   never occur in a value; they are printed visibly if they ever do. *)
Definition symf (f : string) (xs : list string) : string :=
  match xs with
  | [] => f
  | [a; b] => "(" ++ a ++ " " ++ f ++ " " ++ b ++ ")"
  | _ => f ++ "(" ++ String.concat ", " xs ++ ")"
  end.
Definition vshow2 (t : TTM2) : string :=
  term_fold (fun x => "VAR:" ++ x) (fun o _ => o) symf
    (fun (k : Empty_set) _ => match k with end) (fun (a : Empty_set) _ => match a with end)
    (fun (g : Empty_set) => match g with end) gnull t.
Definition dshow (t : DTM) : string :=
  term_fold (fun x => "VAR:" ++ x) (fun o _ => o) symf
    (fun k x => "FK:" ++ x ++ "." ++ snd k) (fun a x => "ATT:" ++ x ++ "." ++ snd a)
    (fun r => "ROW:" ++ row_s r) gnull t.

(* Target cells. *)
Definition dfk (o : DOUT2) (r : DROW) (k : K) : option DROW :=
  match key_lookup (delta_row_eq_dec string_dec) r (dlo_fks o) with
  | Some fs => key_lookup pair_dec k fs
  | None => None
  end.
Definition datt (o : DOUT2) (r : DROW) (a : K) : option TTM2 :=
  match key_lookup (delta_row_eq_dec string_dec) r (dlo_atts o) with
  | Some vs => key_lookup pair_dec a vs
  | None => None
  end.
Definition orow (o : option DROW) : string :=
  match o with Some r => row_s r | None => "none" end.
Definition oval (o : option TTM2) : string :=
  match o with Some v => vshow2 v | None => "none" end.

Definition fks_of (S : SCH) (e : string) : list (K * string) := fks_from string_dec pair_dec S e.
Definition atts_of2 (S : SCH) (e : string) : list (K * string) := atts_from string_dec pair_dec S e.

Definition dst_lines (S : SCH) (o : DOUT2) : list string :=
  flat_map (fun e =>
    let fs := fks_of S e in
    let as_ := atts_of2 S e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ snd (fst p) ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ snd (fst p)) as_
    ++ map (fun r => "row " ++ row_s r ++
             String.concat "" (map (fun p => " | " ++ orow (dfk o r (fst p))) fs) ++
             String.concat "" (map (fun p => " | " ++ oval (datt o r (fst p))) as_))
           (map fst (filter (fun p => String.eqb (snd p) e) (dlo_rows o))))
    (sch_ens S).

(* Source cells: I's tables and type algebra. *)
Definition src_att_str (A : TA2) (x : nat) (a : K) : string :=
  match talg_att_value pair_dec string_dec A x a with
  | Some t => vshow2 t
  | None => "none"
  end.

Definition src_lines (S : SCH) (T : TB2) (A : TA2) : list string :=
  flat_map (fun e =>
    let fs := fks_of S e in
    let as_ := atts_of2 S e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ snd (fst p) ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ snd (fst p)) as_
    ++ map (fun x => "row " ++ nat_str x ++
             String.concat "" (map (fun p => " | " ++ opt_str (sat_fk pair_dec T (fst p) x)) fs) ++
             String.concat "" (map (fun p => " | " ++ src_att_str A x (fst p)) as_))
           (sat_en string_dec T e))
    (sch_ens S).

(* The image of a source term (a generator followed by foreign keys):
   tf_gen_img of the generator, then the foreign keys in the target. *)
Definition img_gen (o : SDO) (g : string) : option DROW :=
  match tf_gen_img string_dec (sdu_out_trans o) g with
  | Some (t_gen _ _ _ _ _ _ _ _ r) => Some r
  | _ => None
  end.
Fixpoint img_tm (o : SDO) (t : STM) : option DROW :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => img_gen o g
  | t_fk _ _ _ _ _ _ _ _ k a =>
      match img_tm o a with Some r => dfk (sdu_out_delta o) r k | None => None end
  | _ => None
  end.
Definition img_row (o : SDO) (T : TB2) (x : nat) : option DROW :=
  match sat_repr T x with Some t => img_tm o t | None => None end.

Definition ostr (o : option DROW) : string :=
  match o with Some r => row_s r | None => "NOIMAGE" end.

Definition row_ent (T : TB2) (x : nat) : string :=
  match find (fun p => Nat.eqb (fst p) x) (sat_rows T) with
  | Some (_, (e, _)) => e
  | None => "NOENTITY"
  end.

Fixpoint dedup (l : list string) : list string :=
  match l with
  | [] => []
  | a :: l' => let r := dedup l' in if existsb (String.eqb a) r then r else a :: r
  end.

(* One line per source row (by representative), plus one per generator
   (by tf_gen_img) at its row; identical lines kept once. *)
Definition map_lines (o : SDO) (T : TB2) (I : IP) : list string :=
  dedup (
    map (fun p => "map " ++ fst (snd p) ++ " " ++ nat_str (fst p) ++ " -> " ++ ostr (img_row o T (fst p)))
        (sat_rows T)
    ++ map (fun ge =>
              match sat_gen pair_dec string_dec T (fst ge) with
              | Some x => "map " ++ row_ent T x ++ " " ++ nat_str x ++ " -> " ++ ostr (img_gen o (fst ge))
              | None => "map NOROW " ++ fst ge ++ " -> " ++ ostr (img_gen o (fst ge))
              end)
           (first_keys string_dec (inst_gens I))).

Definition null_line (o : SDO) (T : TB2) (y : TG2) : string :=
  "nullmap " ++ gnull y ++ " -> " ++
  match y with
  | inl s => match tf_sk_img string_dec (sdu_out_trans o) s with
             | Some t => dshow t
             | None => "NOIMAGE"
             end
  | inr (x, a) => match img_row o T x with
                  | Some r => oval (datt (sdu_out_delta o) r a)
                  | None => "NOIMAGE"
                  end
  end.

Definition null_lines (o : SDO) (T : TB2) (A : TA2) : list string :=
  map (fun p => null_line o T (fst p)) (talg_sks A).

(* The comparison lines for `transform NAME = unit M I`. *)
Definition sdu_cmp (name : string) (dv : diverge_opts) (d : DEC2) (fuel : nat)
    (M : MAP) (I : IP) : list string :=
  match sdu dv d fuel M I with
  | sdu_stop w => ["error " ++ sdstop_str w]
  | sdu_ok o =>
      match src_sat d fuel I, src_talg d fuel I with
      | run_ok T, ta_ok A =>
          ("transform " ++ name) :: "side src" :: src_lines (map_src M) T A
          ++ "side dst" :: dst_lines (map_src M) (sdu_out_delta o)
          ++ map_lines o T I ++ null_lines o T A
      | _, _ => ["PRINTING: the source I does not saturate with this decider and fuel"]
      end
  end.

(* Readable: the transform's generator and null images, as the spec
   gives them. *)
Definition sdu_show (dv : diverge_opts) (d : DEC2) (fuel : nat) (M : MAP) (I : IP) : list string :=
  match sdu dv d fuel M I with
  | sdu_stop w => ["STOP " ++ sdstop_str w]
  | sdu_ok o =>
      map (fun p => "gen " ++ fst p ++ " -> " ++ dshow (snd p)) (tf_gens (sdu_out_trans o))
      ++ map (fun p => "sk " ++ fst p ++ " -> " ++ dshow (snd p)) (tf_sks (sdu_out_trans o))
      ++ ["delta rows: " ++ nat_str (List.length (dlo_rows (sdu_out_delta o)))]
  end.

(* ------------------------------------------------------------------ *)
(* 4. Boolean checks on one run.                                       *)
(* ------------------------------------------------------------------ *)

Definition is_ok_sd (r : SDR) : bool := match r with sdu_ok _ => true | _ => false end.

Definition dtm_eqb (t u : DTM) : bool :=
  term_eqb string_dec string_dec string_dec pair_dec pair_dec
    (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec) string_dec t u.

(* sd_unit_gen_img on one run: tf_src = I (checked by its generator,
   null and equation counts and generator list), tf_dst = dlo_pres, and
   each generator (g, e) (first entry) goes to t_gen (e, x) with x =
   sat_gen of g in the sigma tables. *)
Definition chk_gen_img (I : IP) (r : SDR) : bool :=
  match r with
  | sdu_stop _ => true
  | sdu_ok o =>
      let tf := sdu_out_trans o in
      let J := sgt_out_tables (sdu_out_sigma o) in
      Nat.eqb (List.length (inst_gens (tf_src tf))) (List.length (inst_gens I))
      && forallb (fun pq => String.eqb (fst (fst pq)) (fst (snd pq)) && String.eqb (snd (fst pq)) (snd (snd pq)))
           (combine (inst_gens (tf_src tf)) (inst_gens I))
      && Nat.eqb (List.length (inst_sks (tf_src tf))) (List.length (inst_sks I))
      && Nat.eqb (List.length (inst_eqs (tf_src tf))) (List.length (inst_eqs I))
      && Nat.eqb (List.length (inst_gens (tf_dst tf))) (List.length (inst_gens (dlo_pres (sdu_out_delta o))))
      && forallb (fun ge =>
           match sat_gen pair_dec string_dec J (fst ge), tf_gen_img string_dec tf (fst ge) with
           | Some x, Some t => dtm_eqb t (t_gen _ _ _ _ _ _ _ _ (snd ge, x))
           | _, _ => false
           end) (first_keys string_dec (inst_gens I))
  end.

(* sd_unit_sk_img on one run. *)
Definition chk_sk_img (I : IP) (r : SDR) : bool :=
  match r with
  | sdu_stop _ => true
  | sdu_ok o =>
      forallb (fun sk =>
        match tf_sk_img string_dec (sdu_out_trans o) (fst sk) with
        | Some t => dtm_eqb t (t_sk _ _ _ _ _ _ _ _ (inl (fst sk)))
        | None => false
        end) (first_keys string_dec (inst_sks I))
  end.

(* Every image of a generator is a generator of the target presentation,
   of the same entity as in I; every null image is a null of the target. *)
Definition chk_targets (r : SDR) : bool :=
  match r with
  | sdu_stop _ => true
  | sdu_ok o =>
      let P := dlo_pres (sdu_out_delta o) in
      forallb (fun p => match snd p with
                        | t_gen _ _ _ _ _ _ _ _ rw =>
                            existsb (fun q => if delta_row_eq_dec string_dec rw (fst q) then true else false) (inst_gens P)
                        | _ => false end) (tf_gens (sdu_out_trans o))
      && forallb (fun p => match snd p with
                        | t_sk _ _ _ _ _ _ _ _ y =>
                            existsb (fun q => if talg_gen_eq_dec pair_dec string_dec y (fst q) then true else false) (inst_sks P)
                        | _ => false end) (tf_sks (sdu_out_trans o))
  end.

(* Naturality-like sanity (sd-valid's business, checked here only as a
   probe): generators equal in I's tables get the same image, and the
   row map commutes with every foreign key of S. *)
Definition oeqr (a b : option DROW) : bool :=
  match a, b with
  | Some x, Some y => if delta_row_eq_dec string_dec x y then true else false
  | None, None => true
  | _, _ => false
  end.
Definition chk_rows_consistent (d : DEC2) (fuel : nat) (M : MAP) (I : IP) (r : SDR) : bool :=
  match r, src_sat d fuel I with
  | sdu_stop _, _ => true
  | sdu_ok o, run_ok T =>
      forallb (fun ge =>
        match sat_gen pair_dec string_dec T (fst ge) with
        | Some x => oeqr (img_gen o (fst ge)) (img_row o T x)
        | None => false
        end) (first_keys string_dec (inst_gens I))
      && forallb (fun p =>
           let x := fst p in
           forallb (fun kk =>
             oeqr (match sat_fk pair_dec T (fst kk) x with Some y => img_row o T y | None => None end)
                  (match img_row o T x with Some s => dfk (sdu_out_delta o) s (fst kk) | None => None end))
             (fks_of (map_src M) (fst (snd p))))
         (sat_rows T)
  | sdu_ok _, run_stop _ => false
  end.

Definition chk_all_sd (d : DEC2) (fuel : nat) (M : MAP) (I : IP) (r : SDR) : bool :=
  chk_gen_img I r && chk_sk_img I r && chk_targets r && chk_rows_consistent d fuel M I r.

(* ------------------------------------------------------------------ *)
(* 5. Input lines no block holds.                                      *)
(* ------------------------------------------------------------------ *)

(* transform NAME = unit MAPPING INSTANCE  [{ options... }]
   Show/cql_input.v has no transform block; this line follows the
   documented style so it can be read by hand. *)
Definition unit_transform_line (name mname iname : string) (xs : list cql_extra) : list string :=
  ci_sx ["transform"; ci_q name; ci_sx ["unit"; ci_q mname; ci_q iname]] :: map show_cql_extra xs.
