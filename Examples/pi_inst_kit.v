(* Shared helpers for the examples of piece pi-inst.
   Not an example by itself; the other pi_inst_*.v files import it.
   Nothing here is
   used by the spec. All thirteen carriers are strings (Cls too); y(t)'s
   generator is unit and its labelled nulls Empty_set, as the spec fixes.

   Contents
   1. Short names and deciders:
        dIauto  I's decider: the auto decider (free, congruence,
                monoidal, else refuse) on the collage it is given (CQL's
                prover default, auto);
        dYauto  the same for the y(t) (generator unit, no nulls);
        dYrefuse, dYall_eq  degenerate deciders for y(t).
   2. pij java dI dY fuel size M I = the spec's pi_inst with string tests,
      external types java, class test jtest2 (base_schema_kit's jtest,
      plus java.lang.Boolean with values true and false, and
      java.lang.Void with none) and class listing jenum (CQL's
      TypeSide.enumerate: java.lang.Boolean lists true, false;
      java.lang.Void lists nothing; catdata.Unit lists "unit"; every
      other class, java.lang.String included, cannot be listed).
      pije java enum... takes the class listing as an argument.
   3. Printing: the comparison format (one
      `instance` block, entities of T in order, `fk`/`att` lines, one
      `row` line per row, or one `error` line), and a readable listing
      (Delta_M(y(t)), the null plan, each row's assignment).
      A value cell: the spec returns alpha's image as a raw term of I
      (not normalised). CQL prints a cell through I's type algebra with
      its default talg_reduction, which shows a constant when the value
      is provably one. The printer does the same by asking I's built
      decider (dI fuel (pi_dec_collage I (po_declared o)), the one the spec checks with)
      whether the value equals each constant of the typeside, in the
      typeside's order, then each closed term (no generator, null,
      attribute) on either side of I's equations: the first "equal"
      prints that value as CQL writes it; if none, "?" followed by the
      raw term (the comparison matches any ?-value with
      CQL's ?N). This is printing only.
      A value that is no constant is printed as the first
      generator of I's type algebra (labelled nulls of I, then x.att for
      every row x of saturated I) that the decider says it equals, so
      two equal values print as the same ?-word (CQL prints the type
      algebra's normal form, and the raw comparison rule matches nulls
      one-to-one).
   4. Boolean checks of the five propositions of the spec on one run
      (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_check Spec.base_decide_auto Spec.pi_repr
  Spec.delta_inst Spec.pi_inst Spec.base_term_type
  Examples.base_schema_kit Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and deciders *)
Abbreviation POUT := (pi_out string string string string string string string string
                        string string string string).
Abbreviation PSTOP := (pi_stop string string string string string string string string
                         string string string string string).
Abbreviation PRUN := (pi_run string string string string string string string string
                        string string string string string POUT).
Abbreviation PPART := (pi_part string string string string string string string string
                         string string string string).
Abbreviation PELEM := (pi_elem string string string string string string string string
                         string string).
Abbreviation YGEN := (talg_gen Empty_set string).
Abbreviation COLY := (collage string string string string string string unit Empty_set string).
Abbreviation DECY := (decider string string string string string string unit Empty_set string COLY).
Abbreviation DTM := (term string string string string string DROW YGEN string).
Abbreviation DPI := (built string string string string string string string string string).

Definition dIauto : DEC := fun fuel Z =>
  auto_decider sd sd sd sd sd sd sd sd sd fuel (col_to_kb Z).
Definition dYauto : DECY := fun fuel Z =>
  auto_decider sd sd sd sd sd pi_unit_eq_dec empty_dec sd sd fuel (col_to_kb Z).
Definition dYrefuse : DECY := fun _ _ => built_refused (dr_cannot "refused by test decider").
Definition dYall_eq : DECY := fun _ _ => built_ok (fun _ _ _ => d_equal).

Definition ygen_dec := pi_ygen_eq_dec (Att2:=string) sd.
Definition row_dec := pi_row_eq_dec (En1:=string) sd.

(* 2. Pi *)
Definition jtest2 (c : string) (o : string) : obj_verdict :=
  if string_dec c "java.lang.Boolean" then
    (if string_dec o "true" then obj_ok else if string_dec o "false" then obj_ok
     else jtest c o)
  else jtest c o.
Definition jenum (c : string) : option (list string) :=
  if string_dec c "java.lang.Boolean" then Some ["true"; "false"]
  else if string_dec c "java.lang.Void" then Some []
  else if string_dec c "catdata.Unit" then Some ["unit"]
  else None.
Definition pije (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : PRUN :=
  pi_inst java jtest2 enum sd sd sd sd sd sd sd sd sd sd sd sd dI dY fuel size M I.
Definition pij (java : list (string * string)) (dI : DEC) (dY : DECY) (fuel size : nat)
    (M : MP) (I : IP) : PRUN :=
  pije java jenum dI dY fuel size M I.
Definition pi (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : PRUN :=
  pij [] dI dY fuel size M I.

(* 3. Printing *)
Definition ygen_str (g : YGEN) : string :=
  match g with
  | inl e => match e with end
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ a
  end.

Definition dshow (t : DTM) : string :=
  term_fold
    (fun x => "var:" ++ x) (fun o _ => o)
    (fun f xs => match xs with [] => f | _ => f ++ "(" ++ String.concat "," xs ++ ")" end)
    (fun k x => x ++ "." ++ k) (fun a x => x ++ "." ++ a)
    (fun g => row_str g) (fun s => ygen_str s) t.

(* Full I-term printer (base_saturate_kit's tshow abbreviates symbols). *)
Fixpoint ishow (t : TM) : string :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => g
  | t_fk _ _ _ _ _ _ _ _ k a => ishow a ++ "." ++ k
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_att _ _ _ _ _ _ _ _ a x => ishow x ++ "." ++ a
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map ishow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ s => "sk:" ++ s
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  end.

Definition cerr_str (e : tfc_error string string string string string string DROW YGEN
                              string string string string) : string :=
  match e with
  | tce_trans q _ _ => "cannot translate " ++ dshow (ieq_lhs q) ++ " = " ++ dshow (ieq_rhs q)
  | tce_dst_type q _ _ _ => "no target sort for " ++ dshow (ieq_lhs q) ++ " = " ++ dshow (ieq_rhs q)
  | tce_two_types q _ _ => "two types in " ++ dshow (ieq_lhs q) ++ " = " ++ dshow (ieq_rhs q)
  | tce_src_type q _ _ _ => "no source sort for " ++ dshow (ieq_lhs q) ++ " = " ++ dshow (ieq_rhs q)
  | tce_source_types q _ _ => "(Source) different types in " ++ dshow (ieq_lhs q)
  | tce_source_target q _ _ => "(Source/Target) different types in " ++ dshow (ieq_lhs q)
  | tce_not_provable q l r => "not provable " ++ ishow l ++ " = " ++ ishow r
  | tce_undecided q l r why => "undecided " ++ ishow l ++ " = " ++ ishow r ++ ": " ++ reason_str why
  end.

Definition pstop_str (w : PSTOP) : string :=
  match w with
  | pis_inst_sat s => "saturating I: " ++ stop_str s
  | pis_inst_no_repr x => "row " ++ nat_str x ++ " of I has no representative"
  | pis_repr t (rs_not_entity _) => "y(" ++ t ++ "): not an entity"
  | pis_repr t (rs_sat s) =>
      "y(" ++ t ++ "): saturation stopped: " ++
      match s with
      | ss_out_of_steps => "out of steps"
      | ss_refused r => "decider refused: " ++ reason_str r
      | ss_undecided _ _ r => "undecided: " ++ reason_str r
      | ss_variable _ => "variable"
      | ss_no_row _ _ => "no row"
      end
  | pis_talg t _ => "type algebra of y(" ++ t ++ ") stopped"
  | pis_delta t w =>
      "Delta of y(" ++ t ++ ") stopped: " ++
      match w with
      | ds_no_en_img en => "entity " ++ en ++ " has no image"
      | ds_no_fk_img k => "foreign key " ++ k ++ " has no image"
      | ds_no_fk_src k => "foreign key " ++ k ++ " is not in the source"
      | ds_no_att_img a => "attribute " ++ a ++ " has no image"
      | ds_no_fk_row k x => "no row for " ++ k ++ " at " ++ nat_str x
      | ds_no_repr x => "no representative for " ++ nat_str x
      | ds_no_row_of _ => "no row of a term"
      | ds_no_att_value x a => "no value for " ++ nat_str x ++ "." ++ a
      | ds_no_sk_value _ => "no value for a null"
      | ds_bad_att_term _ => "bad attribute term"
      | ds_bad_value _ => "bad value"
      | ds_bad_term _ => "bad term"
      end
  | pis_fix_undecided t g u why => "fixing null " ++ ygen_str g ++ " at " ++ t ++ ": undecided " ++ ygen_str g ++ " = " ++ dshow u ++ ": " ++ reason_str why
  | pis_null_no_type t g => "free null " ++ ygen_str g ++ " has no type at " ++ t
  | pis_null_unchosen t g => "free null " ++ ygen_str g ++ " got no value at " ++ t
  | pis_null_image t g _ => "no image for null " ++ ygen_str g ++ " at " ++ t
  | pis_cannot_list ty c => "Cannot enumerate: " ++ c ++ " (type " ++ ty ++ ")"
  | pis_bad_value ty c o v => "listed value " ++ o ++ " of " ++ c ++ " (type " ++ ty ++ ") fails the class test: " ++
      match v with obj_ok => "ok" | obj_no_class => "no such class" | obj_not_instance => "not an instance" end
  | pis_list_no_type ty => "listing values: no type " ++ ty
  | pis_list_undecided u v why => "listing values: undecided " ++ ishow u ++ " = " ++ ishow v ++ ": " ++ reason_str why
  | pis_list_out_of_steps => "listing values: out of steps"
  | pis_fk_undecided t k why => "fk " ++ k ++ " of " ++ t ++ ": undecided: " ++ reason_str why
  | pis_fk_no_null_image t k g => "fk " ++ k ++ " of " ++ t ++ ": no image for null " ++ ygen_str g
  | pis_check t e => "check at " ++ t ++ ": " ++ cerr_str e
  | pis_types_only t => "check skipped its second pass at " ++ t
  | pis_no_gen_row t => "generator of y(" ++ t ++ ") has no row"
  | pis_no_y_repr t x => "row " ++ nat_str x ++ " of y(" ++ t ++ ") has no representative"
  | pis_fk_no_entity t k t' => "fk " ++ k ++ " of " ++ t ++ " leads to " ++ t' ++ ", not computed"
  | pis_fk_no_row t k x => "fk " ++ k ++ " of " ++ t ++ ": no row for " ++ nat_str x
  | pis_fk_no_image t k _ => "fk " ++ k ++ " of " ++ t ++ ": no image"
  | pis_fk_no_match t k j => "fk " ++ k ++ " of row " ++ t ++ "." ++ nat_str j ++ " matches no row"
  | pis_att_no_value t a j => "no value of " ++ a ++ " at row " ++ t ++ "." ++ nat_str j
  end.

(* A short tag of the answer. *)
Definition prun_tag (r : PRUN) : string :=
  match r with
  | pi_ok _ => "ok"
  | pi_fail w =>
      match w with
      | pis_inst_sat _ => "pis_inst_sat" | pis_inst_no_repr _ => "pis_inst_no_repr"
      | pis_repr _ _ => "pis_repr" | pis_talg _ _ => "pis_talg"
      | pis_delta _ _ => "pis_delta" | pis_fix_undecided _ _ _ _ => "pis_fix_undecided"
      | pis_null_no_type _ _ => "pis_null_no_type" | pis_null_unchosen _ _ => "pis_null_unchosen"
      | pis_cannot_list _ _ => "pis_cannot_list" | pis_list_no_type _ => "pis_list_no_type"
      | pis_bad_value _ _ _ _ => "pis_bad_value"
      | pis_list_undecided _ _ _ => "pis_list_undecided"
      | pis_list_out_of_steps => "pis_list_out_of_steps"
      | pis_fk_undecided _ _ _ => "pis_fk_undecided"
      | pis_fk_no_null_image _ _ _ => "pis_fk_no_null_image"
      | pis_null_image _ _ _ => "pis_null_image" | pis_check _ _ => "pis_check"
      | pis_types_only _ => "pis_types_only" | pis_no_gen_row _ => "pis_no_gen_row"
      | pis_no_y_repr _ _ => "pis_no_y_repr" | pis_fk_no_entity _ _ _ => "pis_fk_no_entity"
      | pis_fk_no_row _ _ _ => "pis_fk_no_row" | pis_fk_no_image _ _ _ => "pis_fk_no_image"
      | pis_fk_no_match _ _ _ => "pis_fk_no_match" | pis_att_no_value _ _ _ => "pis_att_no_value"
      end
  end.

Definition sn_dec (x y : string * nat) : {x = y} + {x <> y}.
Proof. decide equality; [apply Nat.eq_dec | apply string_dec]. Defined.

Definition cell_row (p : string * nat) : string := fst p ++ "." ++ nat_str (snd p).

(* The constants of I's typeside, in order. *)
Definition consts_of (I : IP) : list string :=
  map fst (filter (fun p => match fst (snd p) with [] => true | _ => false end)
                  (sig_syms (ts_sig (sch_ts (inst_sch I))))).

Definition is_equal (a : decide_answer) : bool :=
  match a with d_equal => true | _ => false end.

(* A closed term of I (no generator, null, foreign key, attribute or
   variable): a value CQL could print. *)
Fixpoint closedb (t : TM) : bool :=
  match t with
  | t_sym _ _ _ _ _ _ _ _ _ xs => forallb closedb xs
  | t_obj _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end.

(* A closed term as CQL writes a cell (as delta_inst_kit's vshow): a
   binary symbol infix "(a f b)", others "f(a, b)", constants bare. *)
Fixpoint cshow (t : TM) : string :=
  match t with
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ cshow a ++ " " ++ f ++ " " ++ cshow b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map cshow xs) ++ ")"
  | _ => ishow t
  end.

(* The values a cell is compared with: the constants of I's typeside, in
   order, then the closed terms on either side of I's equations, in
   order. *)
Definition cands_of (I : IP) : list TM :=
  map con (consts_of I)
  ++ filter closedb (flat_map (fun e => [ieq_lhs e; ieq_rhs e]) (inst_eqs I)).

(* The generators of I's type algebra as terms of I: I's labelled
   nulls, then x.att for every row x of saturated I (in sat_en order per
   entity of I's schema) and every attribute leaving its entity. *)
Definition talg_terms_of (I : IP) (IT : TB) : list TM :=
  map (fun p => sk (fst p)) (inst_sks I)
  ++ flat_map (fun en =>
       flat_map (fun x =>
         match sat_repr IT x with
         | Some u => map (fun p => att (fst p) u)
                         (atts_from sd sd (inst_sch I) en)
         | None => []
         end) (sat_en sd IT en))
     (sch_ens (inst_sch I)).

(* A value as CQL prints a cell of its simplified type algebra: a closed
   term as itself; a symbol applied to non-closed arguments with each
   argument printed the same way (CQL substitutes the normal forms of
   the generators but does not rewrite the applied symbol: two_free prints
   not(tt), not ff); a generator or null as the first constant or closed
   equation side it equals, else the first equal type-algebra generator,
   else itself. *)
Definition vstr_leaf (dp : DPI) (cs gs : list TM) (v : TM) : string :=
  match find (fun c => is_equal (ask dp [] v c)) cs with
  | Some c => cshow c
  | None =>
      match find (fun g => is_equal (ask dp [] v g)) gs with
      | Some g => "?" ++ ishow g
      | None => "?" ++ ishow v
      end
  end.
Fixpoint vstr_g (dp : DPI) (cs gs : list TM) (v : TM) {struct v} : string :=
  if closedb v then cshow v else
  match v with
  | t_sym _ _ _ _ _ _ _ _ f [a; b] =>
      "(" ++ vstr_g dp cs gs a ++ " " ++ f ++ " " ++ vstr_g dp cs gs b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f ((_ :: _) as xs) =>
      f ++ "(" ++ String.concat ", " (map (vstr_g dp cs gs) xs) ++ ")"
  | _ => vstr_leaf dp cs gs v
  end.
Definition vstr (dp : DPI) (cs : list TM) (v : TM) : string := vstr_g dp cs [] v.

Definition fk_cell (o : POUT) (r : string * nat) (k : string) : string :=
  match key_lookup sn_dec r (po_fks o) with
  | None => "none"
  | Some fs => match key_lookup sd k fs with Some y => cell_row y | None => "none" end
  end.

Definition att_cell (dp : DPI) (cs gs : list TM) (o : POUT) (r : string * nat) (a : string)
    : string :=
  match key_lookup sn_dec r (po_atts o) with
  | None => "none"
  | Some vs => match key_lookup sd a vs with Some v => vstr_g dp cs gs v | None => "none" end
  end.

Definition out_lines (name : string) (fuel : nat) (dI : DEC) (M : MP) (I : IP) (o : POUT)
    : list string :=
  let dp := dI fuel (pi_dec_collage I (po_declared o)) in
  let cs := cands_of I in
  let gs := match sat dI fuel I with run_ok IT => talg_terms_of I IT | run_stop _ => [] end in
  ("instance " ++ name) ::
  flat_map (fun P =>
    let t := pp_en P in
    let fs := fks_from sd sd (map_dst M) t in
    let as_ := atts_from sd sd (map_dst M) t in
    ("entity " ++ t)
    :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ fst p) as_
    ++ map (fun j => "row " ++ cell_row (t, j) ++
             String.concat "" (map (fun p => " | " ++ fk_cell o (t, j) (fst p)) fs) ++
             String.concat "" (map (fun p => " | " ++ att_cell dp cs gs o (t, j) (fst p)) as_))
           (List.seq 0 (List.length (pp_elems P))))
    (po_parts o).

(* Comparison lines for `instance name = pi M I`: only the pi instance
   (the comparison compares the instances printed). *)
Definition cmp_pije (java : list (string * string)) (enum : string -> option (list string))
    (name : string) (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dI dY fuel size M I with
  | pi_ok o => out_lines name fuel dI M I o
  | pi_fail w => ["error " ++ pstop_str w]
  end.
Definition cmp_pij (java : list (string * string)) := cmp_pije java jenum.
Definition cmp_pi := cmp_pij [].

(* Readable: per part, Delta_M(y(t))'s generators, nulls, equations, the
   plan, and each row's assignment. *)
Definition assign_str (a : list (DROW * nat)) : string :=
  String.concat ", " (map (fun p => row_str (fst p) ++ "->" ++ nat_str (snd p)) a).

Definition part_lines (P : PPART) : list string :=
  let D := dlo_pres (pp_delta P) in
  ("part " ++ pp_en P)
  :: map (fun p => "  gen " ++ row_str (fst p) ++ " : " ++ snd p) (inst_gens D)
  ++ map (fun p => "  sk " ++ ygen_str (fst p) ++ " : " ++ snd p) (inst_sks D)
  ++ map (fun e => "  eq " ++ dshow (ieq_lhs e) ++ " = " ++ dshow (ieq_rhs e)) (inst_eqs D)
  ++ map (fun p => "  plan " ++ ygen_str (fst p) ++ " := " ++
                   match snd p with Some u => dshow u | None => "free" end) (pp_plan P)
  ++ map (fun e => "  row [" ++ assign_str (pe_assign e) ++ "] nulls [" ++
                   String.concat ", " (map (fun q => ygen_str (fst q) ++ "->" ++ nat_str (snd q))
                                           (pe_nulls e)) ++ "]") (pp_elems P).

Definition values_lines (o : POUT) : list string :=
  match po_values o with
  | None => ["values: none listed"]
  | Some vs => map (fun p => "values " ++ fst p ++ ": " ++ String.concat ", " (map ishow (snd p))) vs
  end
  ++ ["declared: " ++ String.concat ", " (map (fun p => fst p ++ " : " ++ snd p) (po_declared o))].

Definition show_pije (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dI dY fuel size M I with
  | pi_ok o => flat_map part_lines (po_parts o) ++ values_lines o ++ out_lines "PI" fuel dI M I o
  | pi_fail w => ["STOP " ++ pstop_str w]
  end.
Definition show_pij (java : list (string * string)) := show_pije java jenum.
Definition show_pi := show_pij [].

Definition n_rows (r : PRUN) : list (string * nat) :=
  match r with
  | pi_ok o => map (fun P => (pp_en P, List.length (pp_elems P))) (po_parts o)
  | pi_fail _ => []
  end.

(* 4. Checks on one run *)
Definition dteqb (t u : DTM) : bool :=
  term_eqb sd sd sd sd sd row_dec ygen_dec sd t u.
Definition ieqs_eqb (es fs : list (inst_eq string string string string string DROW YGEN string))
    : bool :=
  Nat.eqb (List.length es) (List.length fs)
  && forallb (fun p => dteqb (ieq_lhs (fst p)) (ieq_lhs (snd p))
                       && dteqb (ieq_rhs (fst p)) (ieq_rhs (snd p))) (combine es fs).
Definition iieqs_eqb (es fs : list (inst_eq string string string string string string string string))
    : bool :=
  Nat.eqb (List.length es) (List.length fs)
  && forallb (fun p => teqb (ieq_lhs (fst p)) (ieq_lhs (snd p))
                       && teqb (ieq_rhs (fst p)) (ieq_rhs (snd p))) (combine es fs).
Definition sgens_eqb (xs ys : list (string * string)) : bool :=
  Nat.eqb (List.length xs) (List.length ys)
  && forallb (fun p => String.eqb (fst (fst p)) (fst (snd p)) && String.eqb (snd (fst p)) (snd (snd p)))
             (combine xs ys).
Definition dgens_eqb (xs ys : list (DROW * string)) : bool :=
  Nat.eqb (List.length xs) (List.length ys)
  && forallb (fun p => (if row_dec (fst (fst p)) (fst (snd p)) then true else false)
                       && String.eqb (snd (fst p)) (snd (snd p))) (combine xs ys).
Definition dsks_eqb (xs ys : list (YGEN * string)) : bool :=
  Nat.eqb (List.length xs) (List.length ys)
  && forallb (fun p => (if ygen_dec (fst (fst p)) (fst (snd p)) then true else false)
                       && String.eqb (snd (fst p)) (snd (snd p))) (combine xs ys).

(* pi_parts_are_entities *)
Definition chk_parts (M : MP) (r : PRUN) : bool :=
  match r with
  | pi_ok o =>
      Nat.eqb (List.length (po_parts o)) (List.length (sch_ens (map_dst M)))
      && forallb (fun p => String.eqb (fst p) (snd p))
                 (combine (map pp_en (po_parts o)) (sch_ens (map_dst M)))
  | pi_fail _ => false
  end.

(* pi_rows_pass_check: source is the part's Delta presentation (compared
   on generators, nulls and equations; the schema is not compared),
   target is I (generators, nulls, equations), and the check says ok. *)
Definition chk_pass (java : list (string * string)) (dI : DEC) (fuel : nat) (I : IP)
    (r : PRUN) : bool :=
  match r with
  | pi_ok o =>
      forallb (fun P =>
        let D := dlo_pres (pp_delta P) in
        forallb (fun a =>
          let T := pe_tf a in
          dgens_eqb (inst_gens (tf_src T)) (inst_gens D)
          && dsks_eqb (inst_sks (tf_src T)) (inst_sks D)
          && ieqs_eqb (inst_eqs (tf_src T)) (inst_eqs D)
          && sgens_eqb (inst_gens (tf_dst T)) (inst_gens I)
          && sgens_eqb (inst_sks (tf_dst T)) (inst_sks I)
          && iieqs_eqb (inst_eqs (tf_dst T)) (inst_eqs I)
          && match tf_eqs_check java jtest2 sd sd sd sd sd sd row_dec ygen_dec sd sd false
                     (dI fuel (pi_dec_collage I (po_declared o))) T with
             | tfc_ok => true
             | _ => false
             end) (pp_elems P)) (po_parts o)
  | pi_fail _ => false
  end.

(* pi_rows_gens_are_rows *)
Definition chk_gens_rows (dI : DEC) (fuel : nat) (I : IP) (r : PRUN) : bool :=
  match sat dI fuel I, r with
  | run_ok IT, pi_ok o =>
      forallb (fun P =>
        forallb (fun a =>
          forallb (fun g =>
            match key_lookup row_dec (fst g) (pe_assign a) with
            | None => false
            | Some i =>
                existsb (Nat.eqb i) (sat_en sd IT (snd g))
                && match sat_repr IT i, tf_gen_img row_dec (pe_tf a) (fst g) with
                   | Some u, Some u' => teqb u u'
                   | _, _ => false
                   end
            end) (inst_gens (dlo_pres (pp_delta P))))
          (pp_elems P)) (po_parts o)
  | _, _ => false
  end.

Fixpoint assign_eqb (a b : list (DROW * nat)) : bool :=
  match a, b with
  | [], [] => true
  | (r, i) :: a', (s, j) :: b' =>
      (if row_dec r s then true else false) && Nat.eqb i j && assign_eqb a' b'
  | _, _ => false
  end.

Fixpoint nulls_eqb (a b : list (YGEN * nat)) : bool :=
  match a, b with
  | [], [] => true
  | (g, i) :: a', (h, j) :: b' =>
      (if ygen_dec g h then true else false) && Nat.eqb i j && nulls_eqb a' b'
  | _, _ => false
  end.

Definition key_eqb (a b : list (DROW * nat) * list (YGEN * nat)) : bool :=
  assign_eqb (fst a) (fst b) && nulls_eqb (snd a) (snd b).

Fixpoint nodupb (l : list (list (DROW * nat) * list (YGEN * nat))) : bool :=
  match l with
  | [] => true
  | a :: l' => negb (existsb (key_eqb a) l') && nodupb l'
  end.

(* pi_rows_distinct: no two rows with the same (pe_assign, pe_nulls). *)
Definition chk_distinct (r : PRUN) : bool :=
  match r with
  | pi_ok o => forallb (fun P => nodupb (map (fun a => (pe_assign a, pe_nulls a)) (pp_elems P)))
                       (po_parts o)
  | pi_fail _ => false
  end.

(* All four checks on an answer (the sat-stop proposition is checked
   separately: it is about runs that stop). *)
Definition chk_all_pije (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : bool :=
  let r := pije java enum dI dY fuel size M I in
  chk_parts M r && chk_pass java dI fuel I r && chk_gens_rows dI fuel I r && chk_distinct r.
Definition chk_all_pij (java : list (string * string)) := chk_all_pije java jenum.
Definition chk_all_pi := chk_all_pij [].

(* pi_inst_sat_stop_passed on one run: if saturating I stops, the answer
   is pis_inst_sat with the same reason (compared as printed text). *)
Definition chk_sat_stop (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : bool :=
  match sat dI fuel I with
  | run_ok _ => true
  | run_stop w =>
      match pi dI dY fuel size M I with
      | pi_fail (pis_inst_sat w') => String.eqb (stop_str w) (stop_str w')
      | _ => false
      end
  end.

Definition sat_stopped (dI : DEC) (fuel : nat) (I : IP) : bool :=
  match sat dI fuel I with run_stop _ => true | run_ok _ => false end.

(* Which decider auto picks on I's collage, before and after
   the external values are declared (pi_dec_collage). *)
Definition choice_str (c : option auto_choice) : string :=
  match c with
  | Some ac_free => "free" | Some ac_congruence => "congruence"
  | Some ac_monoidal => "monoidal" | None => "none"
  end.
Definition dec_choice (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : string :=
  let before := choice_str (auto_choose (col_to_kb (inst_collage I))) in
  match pije java enum dI dY fuel size M I with
  | pi_ok o => before ++ " -> " ++ choice_str (auto_choose (col_to_kb (pi_dec_collage I (po_declared o))))
               ++ " (declared " ++ nat_str (List.length (po_declared o)) ++ ")"
  | pi_fail w => before ++ " -> (stopped: " ++ prun_tag (pi_fail w) ++ ")"
  end.
