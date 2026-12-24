(* Shared helpers for the examples of piece delta-inst. Not an example by itself.
   Nothing here
   is used by the spec. All carriers are strings.

   Contents
   1. Short names: mappings, attribute images, the run type.
   2. dl: the spec's delta_inst with string tests, on the tables and type
      algebra that base_saturate / base_talg compute for a presentation
      (via Examples.base_saturate_kit.sat and Examples.base_talg_kit.ta).
   3. Printing: the comparison format (instance,
      entity, fk, att, row lines, or one `error` line), with each result
      row (en, x) written en.x and each value written as CQL writes a
      cell (vshow; a generator x.a as the null ?x.a).
   4. Small boolean checks on one run (they compute; they are not
      proofs). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.delta_inst
  Examples.base_saturate_kit Examples.base_talg_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and builders.
   The source schema's foreign keys and attributes are a type K1 left
   open: plain strings (MP, the usual case) or (entity, name) pairs (MPQ),
   as CQL keys them, for a source schema where two entities have an
   attribute of the same name (CQL's built-in Delta.cql). The target
   schema and the instance J have string names. *)
Abbreviation QK := (string * string)%type.
Definition qk_dec (x y : QK) : {x = y} + {x <> y}.
Proof. decide equality; apply string_dec. Defined.

Abbreviation MPg K1 := (mapping string string string string K1 K1 string string string string).
Abbreviation MP := (MPg string).
Abbreviation MPQ := (MPg QK).
Abbreviation SCHg K1 := (schema string string string string K1 K1 string).
Abbreviation SCHQ := (SCHg QK).
Abbreviation AI := (att_image string string string string string string string).
Abbreviation DROW := (delta_row string).
Abbreviation DOUTg K1 := (delta_out string string string string K1 K1 string string string).
Abbreviation DOUT := (DOUTg string).
Abbreviation DRUNg K1 := (delta_run string string string string K1 K1 string string string
                       string string string (DOUTg K1)).
Abbreviation DSTOPg K1 := (delta_stop string string string string K1 K1 string string string
                        string string string).

(* lambda v:en. t *)
Definition ai (v en : string) (t : STM) : AI := Build_att_image v en t.
Definition mk_map (S T : SCH) (ens : list (string * string))
    (fks : list (string * (string * list string))) (atts : list (string * AI)) : MP :=
  Build_mapping S T ens fks atts.
Definition mk_mapq (S : SCHQ) (T : SCH) (ens : list (string * string))
    (fks : list (QK * (string * list string))) (atts : list (QK * AI)) : MPQ :=
  Build_mapping S T ens fks atts.
(* A source schema with qualified names; no equations (enough here). *)
Definition mk_schq (ts : TS) (ens : list string) (fks : list (QK * (string * string)))
    (atts : list (QK * (string * string))) : SCHQ :=
  Build_schema ts ens fks atts [].

Section Generic.
Variable K1 : Type.
Variable K1_dec : forall x y : K1, {x = y} + {x <> y}.
Variable k1_str : K1 -> string.

(* 2. Delta *)
Definition dlg (M : MPg K1) (J : TB) (A : TA) : DRUNg K1 :=
  delta_inst string string string string K1 K1 string string string string string string
    sd sd sd sd K1_dec K1_dec sd sd sd sd sd sd M J A.

(* Delta of the instance presented by I (saturated with decider d and
   fuel f, type algebra from base_talg). *)
Inductive drun_all : Type :=
| da_sat (w : STOP)
| da_talg (w : TSTOP)
| da_delta (w : DSTOPg K1)
| da_ok (T : TB) (A : TA) (o : DOUTg K1).

Definition delta_ofg (d : DEC) (fuel : nat) (M : MPg K1) (I : IP) : drun_all :=
  match sat d fuel I with
  | run_stop w => da_sat w
  | run_ok T =>
      match ta d fuel I with
      | ta_stop w => da_talg w
      | ta_ok A =>
          match dlg M T A with
          | dl_stop w => da_delta w
          | dl_ok o => da_ok T A o
          end
      end
  end.

(* 3. Printing *)
Definition row_str (r : DROW) : string := fst r ++ "." ++ nat_str (snd r).

Definition sstshow (t : STM) : string := tshow (col_sch_lift t).

Fixpoint ttm2show (t : TM) : string :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => g
  | t_fk _ _ _ _ _ _ _ _ k a => ttm2show a ++ "." ++ k
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_att _ _ _ _ _ _ _ _ a x => ttm2show x ++ "." ++ a
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map ttm2show xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ s => "sk:" ++ s
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  end.

Definition dstop_str (w : DSTOPg K1) : string :=
  match w with
  | ds_no_en_img en => "entity " ++ en ++ " has no image"
  | ds_no_fk_img k => "foreign key " ++ k1_str k ++ " has no image"
  | ds_no_fk_src k => "foreign key " ++ k1_str k ++ " is not in the source schema"
  | ds_no_att_img a => "attribute " ++ k1_str a ++ " has no image"
  | ds_no_fk_row k x => "no row for " ++ k ++ " at row " ++ nat_str x
  | ds_no_repr x => "no representative for row " ++ nat_str x
  | ds_no_row_of t => "no row for term " ++ ttm2show t
  | ds_no_att_value x a => "no value for " ++ nat_str x ++ "." ++ a
  | ds_no_sk_value s => "no value for null " ++ s
  | ds_bad_att_term t => "bad attribute term " ++ sstshow t
  | ds_bad_value y => "variable in value " ++ ttshow gen_str y
  | ds_bad_term t => "bad term " ++ ttm2show t
  end.

Definition fk_val (o : DOUTg K1) (r : DROW) (k : K1) : string :=
  match key_lookup (delta_row_eq_dec sd) r (dlo_fks o) with
  | None => "none"
  | Some fs => match key_lookup K1_dec k fs with Some y => row_str y | None => "none" end
  end.

(* A value as CQL writes a cell (Term.toString): a binary symbol infix
   "(a f b)", others "f(a, b)", an external value as its text, a
   generator x.a as the null ?x.a. The same rule as cshow in
   Examples/base_talg_simplify_kit.v. *)
Fixpoint vshow (t : TTM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ vshow a ++ " " ++ f ++ " " ++ vshow b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map vshow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => gen_null y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition att_val (o : DOUTg K1) (r : DROW) (a : K1) : string :=
  match key_lookup (delta_row_eq_dec sd) r (dlo_atts o) with
  | None => "none"
  | Some vs => match key_lookup K1_dec a vs with Some v => vshow v | None => "none" end
  end.

(* The result as instance lines: entities of S in order, their foreign
   keys and attributes, one row line per result row of that entity, the
   cells read from dlo_fks / dlo_atts. *)
Definition out_lines (name : string) (S : SCHg K1) (o : DOUTg K1) : list string :=
  ("instance " ++ name) ::
  flat_map (fun e =>
    let fs := fks_from sd K1_dec S e in
    let as_ := atts_from sd K1_dec S e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ k1_str (fst p) ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ k1_str (fst p)) as_
    ++ map (fun r => "row " ++ row_str r ++
             String.concat "" (map (fun p => " | " ++ fk_val o r (fst p)) fs) ++
             String.concat "" (map (fun p => " | " ++ att_val o r (fst p)) as_))
           (map fst (filter (fun p => String.eqb (snd p) e) (dlo_rows o))))
    (sch_ens S).

Definition da_str (r : drun_all) : string :=
  match r with
  | da_sat w => "saturation: " ++ stop_str w
  | da_talg w => "type algebra: " ++ tstop_str w
  | da_delta w => "delta: " ++ dstop_str w
  | da_ok _ _ _ => "ok"
  end.

(* Comparison lines: the input instance (as base_talg_kit prints it),
   then the delta instance; or one error line. *)
Definition cmp_deltag (jname dname : string) (d : DEC) (fuel : nat) (M : MPg K1) (I : IP) : list string :=
  match delta_ofg d fuel M I with
  | da_ok _ _ o => cmp_ta jname d fuel I ++ out_lines dname (map_src M) o
  | r => ["error " ++ da_str r]
  end.

(* Readable: rows, then the presentation's equations. *)
Definition tm1show (t : term string string string K1 K1 DROW (talg_gen string string) string) : string :=
  term_fold
    (fun x => "var:" ++ x) (fun o _ => o)
    (fun f xs => match xs with [] => f | _ => f ++ "(" ++ String.concat "," xs ++ ")" end)
    (fun k x => x ++ "." ++ k1_str k) (fun a x => x ++ "." ++ k1_str a)
    (fun g => row_str g) (fun s => gen_null s) t.

Definition show_out (S : SCHg K1) (o : DOUTg K1) : list string :=
  out_lines "result" S o
  ++ map (fun p => "gen " ++ row_str (fst p) ++ " : " ++ snd p) (inst_gens (dlo_pres o))
  ++ map (fun p => "sk " ++ gen_null (fst p) ++ " : " ++ snd p) (inst_sks (dlo_pres o))
  ++ map (fun e => "eq " ++ tm1show (ieq_lhs e) ++ " = " ++ tm1show (ieq_rhs e)) (inst_eqs (dlo_pres o)).

Definition show_deltag (d : DEC) (fuel : nat) (M : MPg K1) (I : IP) : list string :=
  match delta_ofg d fuel M I with
  | da_ok _ _ o => show_out (map_src M) o
  | r => ["STOP " ++ da_str r]
  end.

(* 4. Checks on one run *)
Definition n_rows (r : drun_all) : option nat :=
  match r with da_ok _ _ o => Some (List.length (dlo_rows o)) | _ => None end.

(* Each result row of entity e is (e, x) with x a row of J at M(e), and
   their number is the number of J's rows at M(e) (delta_en). *)
Definition chk_rows (M : MPg K1) (r : drun_all) : bool :=
  match r with
  | da_ok T _ o =>
      forallb (fun e =>
        match map_en_img sd M e with
        | None => false
        | Some e2 =>
            let mine := filter (fun p => String.eqb (snd p) e) (dlo_rows o) in
            Nat.eqb (List.length mine) (List.length (sat_en sd T e2))
            && forallb (fun p => String.eqb (fst (fst p)) e
                                 && existsb (Nat.eqb (snd (fst p))) (sat_en sd T e2)) mine
        end) (sch_ens (map_src M))
  | _ => false
  end.

(* The type algebra is J's, unchanged, and the result's labelled nulls are
   its generators. *)
Definition chk_talg (r : drun_all) : bool :=
  match r with
  | da_ok _ A o =>
      Nat.eqb (List.length (talg_sks (dlo_talg o))) (List.length (talg_sks A))
      && forallb (fun p => existsb (gen_ty_eqb p) (talg_sks A)) (talg_sks (dlo_talg o))
      && forallb (fun p => existsb (gen_ty_eqb p) (talg_sks A)) (inst_sks (dlo_pres o))
      && Nat.eqb (List.length (inst_sks (dlo_pres o))) (List.length (talg_sks A))
  | _ => false
  end.

Definition is_da_ok (r : drun_all) : bool := match r with da_ok _ _ _ => true | _ => false end.

End Generic.

Arguments da_sat {K1} w.
Arguments da_talg {K1} w.
Arguments da_delta {K1} w.
Arguments da_ok {K1} T A o.

(* Plain string names (the usual case). *)
Definition dl := dlg string sd.
Definition delta_of := delta_ofg string sd.
Definition cmp_delta := cmp_deltag string sd (fun s : string => s).
Definition show_delta := show_deltag string sd (fun s : string => s).
Definition dstop_s := dstop_str string (fun s : string => s).
Definition da_s := da_str string (fun s : string => s).
Definition chk_rows_s := chk_rows string.
Definition chk_talg_s := chk_talg string.
Definition is_ok_s := is_da_ok string.
Definition n_rows_s := n_rows string.

(* (entity, name) keys on the source side, printed by name (CQL's
   Fk / Att, which print their name). *)
Definition cmp_deltaq := cmp_deltag QK qk_dec snd.
Definition show_deltaq := show_deltag QK qk_dec snd.
Definition delta_ofq := delta_ofg QK qk_dec.
