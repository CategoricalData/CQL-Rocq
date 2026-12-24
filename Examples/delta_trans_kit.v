(* Shared helpers for the examples of piece delta-trans. Not an example by itself.
   Nothing here
   is used by the spec. All carriers are strings; the source schema's
   foreign keys and attributes are a type K1 left open (strings, or
   (entity, name) pairs for CQL's built-in Delta.cql), as in
   Examples/delta_inst_kit.v, which this file builds on.

   Contents
   1. Short names: transforms, the run and stop types, builders.
   2. dts / dtc: the spec's delta_trans_sat and delta_trans with string
      tests.
   3. Printing: the transform lines of the comparison format (transform,
      side src, side dst, map, nullmap), or one `error` line; the input
      lines of a literal transform for the input check.
   4. Boolean checks on one run (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.delta_trans
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and builders *)
Abbreviation TF := (transform string string string string string string
                      string string string string string).
Definition mk_tf (J1 J2 : IP) (gens : list (string * TM)) (sks : list (string * TM)) : TF :=
  Build_transform J1 J2 gens sks.

Abbreviation DTOUTg K1 := (delta_trans_out string string string string K1 K1 string string string string).
Abbreviation DTRUNg K1 := (delta_trans_run string string string string K1 K1 string string string
                            string string string string string (DTOUTg K1)).
Abbreviation DTSTOPg K1 := (delta_trans_stop string string string string K1 K1 string string string
                             string string string string string).
(* A term of delta_M(J2)'s presentation (the images live here). *)
Abbreviation D2TMg K1 := (term string string string K1 K1 DROW TGEN string).

Section Generic.
Variable K1 : Type.
Variable K1_dec : forall x y : K1, {x = y} + {x <> y}.
Variable k1_str : K1 -> string.

(* 2. The spec's functions *)
Definition dts (d1 : DEC) (f1 : nat) (d2 : DEC) (f2 : nat) (M : MPg K1) (h : TF) : DTRUNg K1 :=
  delta_trans_sat string string string string K1 K1 string string string string string string string string
    sd sd sd sd K1_dec K1_dec sd sd sd sd sd sd sd sd d1 f1 d2 f2 M h.

Definition dtc (M : MPg K1) (h : TF) (J1 : TB) (A1 : TA) (J2 : TB) (A2 : TA) : DTRUNg K1 :=
  delta_trans string string string string K1 K1 string string string string string string string string
    sd sd sd sd K1_dec K1_dec sd sd sd sd sd sd sd sd M h J1 A1 J2 A2.

(* 3. Printing *)
Definition tfm_str (m : tf_missing string string) : string :=
  match m with
  | tfm_gen g => "generator " ++ g ++ " has no image"
  | tfm_sk s => "labelled null " ++ s ++ " has no image"
  end.

Definition dts_str (w : DTSTOPg K1) : string :=
  match w with
  | dts_src why => "source side: " ++ dstop_str K1 k1_str why
  | dts_dst why => "target side: " ++ dstop_str K1 k1_str why
  | dts_missing m => "missing: " ++ tfm_str m
  | dts_bad_repr t => "bad representative " ++ tshow t
  | dts_sat_src w => "saturating source: " ++ stop_str w
  | dts_talg_src w => "type algebra of source: " ++ tstop_str w
  | dts_sat_dst w => "saturating target: " ++ stop_str w
  | dts_talg_dst w => "type algebra of target: " ++ tstop_str w
  end.

Definition dtr_str (r : DTRUNg K1) : string :=
  match r with dtr_ok _ => "ok" | dtr_stop w => dts_str w end.

(* A value of delta_M(J2)'s presentation, as CQL writes a cell (the same
   rule as delta_inst_kit.vshow): binary symbol infix "(a f b)", other
   symbols "f(a, b)", constants and external values as their text, a
   type-algebra generator as a labelled null (?n, ?row.att). A row
   generator, a foreign key or an attribute never occurs in an image of a
   null (dt_convert); they are printed visibly if they ever did. *)
Fixpoint d2show (t : D2TMg K1) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ d2show a ++ " " ++ f ++ " " ++ d2show b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map d2show xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => gen_null y
  | t_gen _ _ _ _ _ _ _ _ r => "ROW:" ++ row_str r
  | t_fk _ _ _ _ _ _ _ _ k x => "FK:" ++ d2show x ++ "." ++ k1_str k
  | t_att _ _ _ _ _ _ _ _ a x => "ATT:" ++ d2show x ++ "." ++ k1_str a
  end.

(* The image of a row: a generator (en, x') of delta_M(J2). *)
Definition img_row (t : D2TMg K1) : option DROW :=
  match t with t_gen _ _ _ _ _ _ _ _ r => Some r | _ => None end.

(* The lines of one side: out_lines without its "instance" header. *)
Definition side_lines (S : SCHg K1) (o : DOUTg K1) : list string :=
  tl (out_lines K1 K1_dec k1_str "side" S o).

Definition map_lines (o : DTOUTg K1) : list string :=
  map (fun p => "map " ++ fst (fst p) ++ " " ++ row_str (fst p) ++ " -> " ++
                match img_row (snd p) with Some r => row_str r | None => "NOTAROW:" ++ d2show (snd p) end)
      (tf_gens (dto_trans o)).

Definition null_lines (o : DTOUTg K1) : list string :=
  map (fun p => "nullmap " ++ gen_null (fst p) ++ " -> " ++ d2show (snd p)) (tf_sks (dto_trans o)).

Definition trans_lines (name : string) (S : SCHg K1) (o : DTOUTg K1) : list string :=
  ("transform " ++ name) :: "side src" :: side_lines S (dto_src o)
  ++ "side dst" :: side_lines S (dto_dst o) ++ map_lines o ++ null_lines o.

(* Comparison lines: h's two instances (as base_talg_kit prints them)
   and delta_M(h); or one error line. *)
Definition cmp_dt (n1 n2 dn : string) (d1 : DEC) (f1 : nat) (d2 : DEC) (f2 : nat)
    (M : MPg K1) (h : TF) : list string :=
  match dts d1 f1 d2 f2 M h with
  | dtr_ok o => cmp_ta n1 d1 f1 (tf_src h) ++ cmp_ta n2 d2 f2 (tf_dst h) ++ trans_lines dn (map_src M) o
  | dtr_stop w => ["error " ++ dts_str w]
  end.

(* Only delta_M(h) (no input instances). *)
Definition show_dt (d1 : DEC) (f1 : nat) (d2 : DEC) (f2 : nat) (M : MPg K1) (h : TF) : list string :=
  match dts d1 f1 d2 f2 M h with
  | dtr_ok o => trans_lines "result" (map_src M) o
  | dtr_stop w => ["STOP " ++ dts_str w]
  end.

(* 4. Checks on one run *)
Definition is_ok (r : DTRUNg K1) : bool := match r with dtr_ok _ => true | _ => false end.

Definition row_eqb (r s : DROW) : bool := if delta_row_eq_dec sd r s then true else false.

(* The transform's tf_src / tf_dst are the presentations of dto_src /
   dto_dst: same generator and null lists (checked by length and
   membership). *)
Definition gen_keys (P : inst_pres string string string string K1 K1 DROW TGEN string) : list DROW :=
  map fst (inst_gens P).

(* Every generator of delta_M(J1) has exactly one image, in order, and
   the image is a generator of delta_M(J2) of the same entity. *)
Definition chk_gens (o : DTOUTg K1) : bool :=
  let P1 := dlo_pres (dto_src o) in
  let P2 := dlo_pres (dto_dst o) in
  Nat.eqb (List.length (tf_gens (dto_trans o))) (List.length (inst_gens P1))
  && forallb (fun pq => match pq with ((g, _), (g', t)) =>
        row_eqb g g' &&
        match img_row t with
        | Some r => String.eqb (fst r) (fst g) && existsb (row_eqb r) (gen_keys P2)
        | None => false
        end end)
     (combine (inst_gens P1) (tf_gens (dto_trans o))).

(* Every labelled null of delta_M(J1) has exactly one image, in order. *)
Definition chk_sks (o : DTOUTg K1) : bool :=
  let P1 := dlo_pres (dto_src o) in
  Nat.eqb (List.length (tf_sks (dto_trans o))) (List.length (inst_sks P1))
  && forallb (fun pq => if talg_gen_eq_dec sd sd (fst (fst pq)) (fst (snd pq)) then true else false)
       (combine (inst_sks P1) (tf_sks (dto_trans o))).

(* The image of every null uses only nulls of delta_M(J2). *)
Fixpoint d2_sks (t : D2TMg K1) : list TGEN :=
  match t with
  | t_sk _ _ _ _ _ _ _ _ y => [y]
  | t_sym _ _ _ _ _ _ _ _ _ xs => flat_map d2_sks xs
  | _ => []
  end.
Definition chk_sk_targets (o : DTOUTg K1) : bool :=
  let ks := map fst (inst_sks (dlo_pres (dto_dst o))) in
  forallb (fun p => forallb (fun y => existsb (fun z => if talg_gen_eq_dec sd sd y z then true else false) ks)
                     (d2_sks (snd p))) (tf_sks (dto_trans o)).

(* The row map commutes with foreign keys: for each source row r and
   source foreign key k, image(r.k) = image(r).k in delta_M(J2). *)
Definition img_of (o : DTOUTg K1) (r : DROW) : option DROW :=
  match find (fun p => row_eqb (fst p) r) (tf_gens (dto_trans o)) with
  | Some (_, t) => img_row t
  | None => None
  end.
Definition fk_of (o : DOUTg K1) (r : DROW) (k : K1) : option DROW :=
  match key_lookup (delta_row_eq_dec sd) r (dlo_fks o) with
  | Some fs => key_lookup K1_dec k fs
  | None => None
  end.
Definition oeq (a b : option DROW) : bool :=
  match a, b with Some x, Some y => row_eqb x y | None, None => true | _, _ => false end.
Definition chk_fk_commute (S : SCHg K1) (o : DTOUTg K1) : bool :=
  forallb (fun p =>
    let r := fst p in
    forallb (fun kk =>
      let k := fst kk in
      oeq (match fk_of (dto_src o) r k with Some r' => img_of o r' | None => None end)
          (match img_of o r with Some s => fk_of (dto_dst o) s k | None => None end))
      (fks_from sd K1_dec S (snd p)))
    (dlo_rows (dto_src o)).

Definition chk_all (S : SCHg K1) (r : DTRUNg K1) : bool :=
  match r with
  | dtr_ok o => chk_gens o && chk_sks o && chk_sk_targets o && chk_fk_commute S o
  | dtr_stop _ => false
  end.

End Generic.

(* Plain string names (the usual case). *)
Definition dts_s := dts string sd.
Definition dtc_s := dtc string sd.
Definition cmp_dt_s := cmp_dt string sd (fun s : string => s).
Definition show_dt_s := show_dt string sd (fun s : string => s).
Definition dtr_s := dtr_str string (fun s : string => s).
Definition chk_all_s := chk_all string sd.
Definition is_ok_dt := is_ok string.

(* (entity, name) keys on the source side, printed by name. *)
Definition cmp_dt_q := cmp_dt QK qk_dec snd.
Definition show_dt_q := show_dt QK qk_dec snd.
Definition dts_q := dts QK qk_dec.
Definition chk_all_q := chk_all QK qk_dec.

(* Input lines of a literal transform for the input check.
   Show/cql_input.v has no transform_block; these lines follow the
   documented style so they can be read by hand:
     (transform "h" "J1" "J2")
     (gen "a1" <term>)      one per generator image
     (sk "n" <term>)        one per labelled-null image
   The two instances are given as instance_block of tf_src h and
   tf_dst h (the very values the transform holds). *)
Definition tm_show : TM -> string :=
  show_term str_id str_id str_id str_id str_id str_id str_id str_id.

Definition transform_lines (name srcn dstn : string) (xs : list cql_extra) (h : TF) : list string :=
  List.concat [
    [ci_sx ["transform"; ci_q name; ci_q srcn; ci_q dstn]];
    map (fun p => ci_sx ["gen"; ci_q (fst p); tm_show (snd p)]) (tf_gens h);
    map (fun p => ci_sx ["sk"; ci_q (fst p); tm_show (snd p)]) (tf_sks h);
    map show_cql_extra xs ].

(* transform NAME = delta MAPPING TRANSFORM *)
Definition delta_transform_line (name mname hname : string) : list string :=
  [ci_sx ["transform"; ci_q name; ci_sx ["delta"; ci_q mname; ci_q hname]]].
