(* Shared helpers for the examples of piece sd-counit.
   Not an example by itself; the other sd_counit_*.v files import it. Nothing here is used by the spec; nothing here is
   trusted by it.

   Contents
   1. The spec's functions in CQL's encoding (strings everywhere; a
      foreign key or attribute is (source entity, name), as in
      sigma_tables_kit): sdcp (sd_counit_pres, J as a presentation) and
      sdc (sd_counit, J's tables and type algebra passed in).
   2. Deciders for the counit's Sigma, whose collage has generators
      delta_row string (= string * nat) and labelled nulls
      talg_gen string K: the spec deciders over col_to_kb, and small
      hand-made ones for degenerate tests.
   3. J's tables and type algebra, recomputed for printing (the same
      saturate_inst_guarded and talg_of the spec's wrapper uses).
   4. Printing: the transform lines of the comparison format
        transform / side src / side dst / map / nullmap
      or one `error` line.
        side src  sdo_sigma's tables (entities of T); every attribute cell
                  printed as talg_att_value gives it (the cell's own
                  generator x.att, as CQL prints with talg_reduction = 0).
        side dst  J's tables and type algebra, the same way.
        map       one line per source row x, computed the way CQL's
                  Transform.repr does: x's representative (sat_repr of
                  the Sigma tables), tf_apply of sdo_trans, then the row
                  of that J-term in J's tables (talg_nf). In addition, for
                  every generator r of the source presentation a line for
                  r's own row with tf_gen_img r: if the two disagree, the
                  row gets two different `map` lines and the
                  comparison refuses the output ("row mapped
                  twice"); identical lines are printed once.
        nullmap   one line per generator of the source's type algebra
                  (sgt_out_talg): inl y starts from the term y, inr (x, a)
                  from a(repr x); tf_apply of sdo_trans, then trans_x in J
                  (CQL's Transform.reprT, then J's type algebra).
      Null names: target  inl s -> ?s,  inr (x, a) -> ?x.a
                  source  inl (inl s) -> ?j.s, inl (inr (x, a)) -> ?jx.a
                          (the nulls of delta_F(J): J's type-algebra
                          generators), inr (x, a) -> ?x.a (Sigma's cells).
   5. Boolean checks of the three propositions on one run (they compute;
      they are not proofs).
   6. The input line for `transform NAME = counit M J { options... }`. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_monoidal
  Spec.base_decide_auto Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_diverge_guard Spec.base_talg Spec.base_transform
  Spec.sigma_tables Spec.delta_inst Spec.sd_counit.
From CqlCoq Require Export Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The spec's functions.                                            *)
(* ------------------------------------------------------------------ *)

(* V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj *)
Abbreviation SCR := (sd_counit_run string string string string K K string K K string string string
                       (sd_counit_out string string string string K K string K K string string string)).
Abbreviation SCO := (sd_counit_out string string string string K K string K K string string string).
Abbreviation SCSTOP := (sd_counit_stop string string string string K K string K K string string string).
Abbreviation DROW := (delta_row string).
Abbreviation TG2 := (talg_gen string K).
Abbreviation KG := (talg_gen TG2 K).
(* The counit's Sigma: collage, decider, tables, type algebra. *)
Abbreviation COL3 := (collage string string string string K K DROW TG2 string).
Abbreviation DEC3 := (decider string string string string K K DROW TG2 string COL3).
Abbreviation KTB := (sat_tables string string string string K K DROW TG2 string).
Abbreviation KTA := (talg string string string TG2 K string).
Abbreviation KTM := (term string string string K K DROW TG2 string).
(* J's side. *)
Abbreviation TA2 := (talg string string string string K string).
Abbreviation JTM := (term string string string K K string string string).

Definition drow_dec := delta_row_eq_dec string_dec.
Definition tg2_dec := talg_gen_eq_dec pair_dec string_dec.

Definition sdc (dv : diverge_opts) (d : DEC3) (fuel : nat) (M : MAP) (JP : IP)
    (JT : TB2) (JA : TA2) : SCR :=
  sd_counit string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec dv d fuel M JP JT JA.

Definition sdcp (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat)
    (dv : diverge_opts) (d : DEC3) (fuel : nat) (M : MAP) (JP : IP) : SCR :=
  sd_counit_pres string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec
    dvJ dJ fuelJ dv d fuel M JP.

(* ------------------------------------------------------------------ *)
(* 2. Deciders for the counit's Sigma.                                 *)
(* ------------------------------------------------------------------ *)

(* V Ty Sym Fk Att Gen Sk Obj En *)
Definition kauto : DEC3 := fun fuel Z =>
  auto_decider string_dec string_dec string_dec pair_dec pair_dec drow_dec tg2_dec
    string_dec string_dec fuel (col_to_kb Z).
Definition kcong : DEC3 := fun fuel Z =>
  cong_decider string_dec string_dec string_dec pair_dec pair_dec drow_dec tg2_dec
    string_dec string_dec fuel (col_to_kb Z).
Definition kfree : DEC3 := fun fuel Z =>
  free_decider string_dec string_dec string_dec pair_dec pair_dec drow_dec tg2_dec
    string_dec fuel (col_to_kb Z).
Definition krefuse : DEC3 := fun _ _ => built_refused (dr_cannot "refused by test decider").
Definition knever : DEC3 := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "never")).
Definition kall_eq : DEC3 := fun _ _ => built_ok (fun _ _ _ => d_equal).

(* ------------------------------------------------------------------ *)
(* 3. J's tables and type algebra (printing only).                     *)
(* ------------------------------------------------------------------ *)

Definition jsat (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat) (JP : IP) :=
  saturate_inst_guarded string_dec pair_dec string_dec dvJ dJ fuelJ JP.
Definition jtalg (JP : IP) (JT : TB2) :=
  talg_of string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec string_dec (inst_sch JP) (inst_collage JP) JT.

(* J's tables and algebra, when both finish. *)
Definition jboth (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat) (JP : IP)
    : option (TB2 * TA2) :=
  match jsat dvJ dJ fuelJ JP with
  | gr_run (run_ok JT) =>
      match jtalg JP JT with ta_ok JA => Some (JT, JA) | ta_stop _ => None end
  | _ => None
  end.

(* ------------------------------------------------------------------ *)
(* 4. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition row_s (r : DROW) : string := fst r ++ "." ++ nat_str (snd r).

Definition jnull (y : TG2) : string :=
  match y with
  | inl s => "?" ++ s
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ snd a
  end.
Definition knull (y : KG) : string :=
  match y with
  | inl (inl s) => "?j." ++ s
  | inl (inr (x, a)) => "?j" ++ nat_str x ++ "." ++ snd a
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ snd a
  end.

(* A value as CQL writes a cell: binary symbol infix "(a f b)", other
   symbols "f(a, b)", constants and external values as their text, a
   labelled null by the namer given. *)
Definition symf (f : string) (xs : list string) : string :=
  match xs with
  | [] => f
  | [a; b] => "(" ++ a ++ " " ++ f ++ " " ++ b ++ ")"
  | _ => f ++ "(" ++ String.concat ", " xs ++ ")"
  end.
Definition vshowg {G : Type} (gn : G -> string)
    (t : term string string string Empty_set Empty_set Empty_set G string) : string :=
  term_fold (fun x => "VAR:" ++ x) (fun o _ => o) symf
    (fun (k : Empty_set) _ => match k with end) (fun (a : Empty_set) _ => match a with end)
    (fun (g : Empty_set) => match g with end) gn t.

(* Readable J-terms and source terms. *)
Definition jshow (t : JTM) : string :=
  term_fold (fun x => "VAR:" ++ x) (fun o _ => o) symf
    (fun k x => x ++ "." ++ snd k) (fun a x => x ++ "." ++ snd a)
    (fun g => g) (fun s => "?" ++ s) t.
Definition kshow (t : KTM) : string :=
  term_fold (fun x => "VAR:" ++ x) (fun o _ => o) symf
    (fun k x => x ++ "." ++ snd k) (fun a x => x ++ "." ++ snd a)
    (fun r => row_s r) jnull t.

Definition fks_of (S : SCH) (e : string) : list (K * string) := fks_from string_dec pair_dec S e.
Definition atts_of2 (S : SCH) (e : string) : list (K * string) := atts_from string_dec pair_dec S e.

Definition dst_att (A : TA2) (x : nat) (a : K) : string :=
  match talg_att_value pair_dec string_dec A x a with
  | Some t => vshowg jnull t
  | None => "none"
  end.
Definition src_att (A : KTA) (x : nat) (a : K) : string :=
  match talg_att_value pair_dec tg2_dec A x a with
  | Some t => vshowg knull t
  | None => "none"
  end.

(* Entity / fk / att / row lines over the schema sc. *)
Definition side_lines {Gen Sk : Type} (sc : SCH)
    (T : sat_tables string string string string K K Gen Sk string)
    (cell : nat -> K -> string) : list string :=
  flat_map (fun e =>
    let fs := fks_of sc e in
    let as_ := atts_of2 sc e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ snd (fst p) ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ snd (fst p)) as_
    ++ map (fun x => "row " ++ nat_str x ++
             String.concat "" (map (fun p => " | " ++ opt_str (sat_fk pair_dec T (fst p) x)) fs) ++
             String.concat "" (map (fun p => " | " ++ cell x (fst p)) as_))
           (sat_en string_dec T e))
    (sch_ens sc).

Definition trans_of (o : SCO) := sdo_trans o.
Definition ktab (o : SCO) : KTB := sgt_out_tables (sdo_sigma o).
Definition kalg (o : SCO) : KTA := sgt_out_talg (sdo_sigma o).

(* The image in J of a source term (an entity term). *)
Definition img_term (o : SCO) (JT : TB2) (t : KTM) : option nat :=
  match tf_apply drow_dec tg2_dec (trans_of o) t with
  | inl u => talg_nf pair_dec string_dec JT u
  | inr _ => None
  end.
Definition img_row (o : SCO) (JT : TB2) (x : nat) : option nat :=
  match sat_repr (ktab o) x with Some t => img_term o JT t | None => None end.
Definition img_gen (o : SCO) (JT : TB2) (r : DROW) : option nat :=
  match tf_gen_img drow_dec (trans_of o) r with
  | Some u => talg_nf pair_dec string_dec JT u
  | None => None
  end.

Definition ostr (o : option nat) : string :=
  match o with Some r => nat_str r | None => "NOIMAGE" end.

Definition krow_ent (T : KTB) (x : nat) : string :=
  match find (fun p => Nat.eqb (fst p) x) (sat_rows T) with
  | Some (_, (e, _)) => e
  | None => "NOENTITY"
  end.

Fixpoint dedup (l : list string) : list string :=
  match l with
  | [] => []
  | a :: l' => let r := dedup l' in if existsb (String.eqb a) r then r else a :: r
  end.

Definition map_lines (o : SCO) (JT : TB2) : list string :=
  let T := ktab o in
  dedup (
    map (fun p => "map " ++ fst (snd p) ++ " " ++ nat_str (fst p) ++ " -> " ++ ostr (img_row o JT (fst p)))
        (sat_rows T)
    ++ map (fun ge =>
              match sat_gen pair_dec drow_dec T (fst ge) with
              | Some x => "map " ++ krow_ent T x ++ " " ++ nat_str x ++ " -> " ++ ostr (img_gen o JT (fst ge))
              | None => "map NOROW " ++ row_s (fst ge) ++ " -> " ++ ostr (img_gen o JT (fst ge))
              end)
           (first_keys drow_dec (inst_gens (tf_src (trans_of o))))).

(* The value in J of a source type-algebra generator. *)
Definition null_start (o : SCO) (y : KG) : option KTM :=
  match y with
  | inl y' => Some (t_sk _ _ _ _ _ _ _ _ y')
  | inr (x, a) =>
      match sat_repr (ktab o) x with
      | Some t => Some (t_att _ _ _ _ _ _ _ _ a t)
      | None => None
      end
  end.
Definition null_val (o : SCO) (JT : TB2) (y : KG) : string :=
  match null_start o y with
  | None => "NOREPR"
  | Some t =>
      match tf_apply drow_dec tg2_dec (trans_of o) t with
      | inr _ => "NOIMAGE"
      | inl u =>
          match trans_x pair_dec string_dec JT u with
          | ta_ok v => vshowg jnull v
          | ta_stop _ => "NOVALUE"
          end
      end
  end.
Definition null_lines (o : SCO) (JT : TB2) : list string :=
  map (fun p => "nullmap " ++ knull (fst p) ++ " -> " ++ null_val o JT (fst p)) (talg_sks (kalg o)).

(* Stop reasons. *)
Definition ksat_str (w : sat_stop string string string string K K DROW TG2 string) : string :=
  match w with
  | ss_out_of_steps => "saturation out of steps"
  | ss_refused r => "decider refused: " ++ reason_str r
  | ss_undecided _ _ why => "undecided: " ++ reason_str why
  | ss_variable _ => "variable in an equation"
  | ss_no_row en _ => "no row of " ++ en
  end.
Definition kstop_str (w : sigma_tables_stop string string string string K K string K K DROW TG2 string) : string :=
  match w with
  | sgt_pres _ => "presentation error"
  | sgt_diverge k => "may diverge at foreign key " ++ fst k ++ "." ++ snd k
  | sgt_sat w' => ksat_str w'
  | sgt_talg _ => "type algebra stopped"
  end.
Definition dstop_str (w : delta_stop string string string string K K string K K string string string) : string :=
  match w with
  | ds_no_en_img e => "no entity image " ++ e
  | ds_no_fk_img k => "no fk image " ++ snd k
  | ds_no_fk_src k => "no fk source " ++ snd k
  | ds_no_att_img a => "no att image " ++ snd a
  | ds_no_fk_row k x => "no fk row " ++ snd k ++ " at " ++ nat_str x
  | ds_no_repr x => "no representative of row " ++ nat_str x
  | ds_no_row_of t => "no row of " ++ jshow t
  | ds_no_att_value x a => "no value " ++ nat_str x ++ "." ++ snd a
  | ds_no_sk_value s => "no value of null " ++ s
  | ds_bad_att_term _ => "bad attribute term"
  | ds_bad_value _ => "bad value"
  | ds_bad_term t => "bad term " ++ jshow t
  end.
Definition sdstop_str (w : SCSTOP) : string :=
  match w with
  | sdc_delta w' => "delta: " ++ dstop_str w'
  | sdc_sigma w' => "sigma: " ++ kstop_str w'
  | sdc_gen_no_repr r => "no representative in J for source generator " ++ row_s r
  | sdc_sk y w' => "no value in J for source null " ++ jnull y ++ ": " ++ dstop_str w'
  | sdc_j_diverge k => "J may diverge at foreign key " ++ fst k ++ "." ++ snd k
  | sdc_j_sat w' => "J: " ++ sat_stop_str w'
  | sdc_j_talg w' => "J: " ++ talg_stop_str w'
  end.

Definition kind_sdc (r : SCR) : string :=
  match r with
  | sdr_ok _ => "ok"
  | sdr_stop (sdc_delta _) => "delta"
  | sdr_stop (sdc_sigma (sgt_pres _)) => "sigma:pres"
  | sdr_stop (sdc_sigma (sgt_diverge _)) => "sigma:diverge"
  | sdr_stop (sdc_sigma (sgt_sat _)) => "sigma:sat"
  | sdr_stop (sdc_sigma (sgt_talg _)) => "sigma:talg"
  | sdr_stop (sdc_gen_no_repr _) => "gen_no_repr"
  | sdr_stop (sdc_sk _ _) => "sk"
  | sdr_stop (sdc_j_diverge _) => "j_diverge"
  | sdr_stop (sdc_j_sat _) => "j_sat"
  | sdr_stop (sdc_j_talg _) => "j_talg"
  end.

(* The comparison lines of an answer, given J's tables and algebra. *)
Definition out_lines (name : string) (M : MAP) (JT : TB2) (JA : TA2) (r : SCR) : list string :=
  match r with
  | sdr_stop w => ["error " ++ sdstop_str w]
  | sdr_ok o =>
      ("transform " ++ name) :: "side src" :: side_lines (map_dst M) (ktab o) (src_att (kalg o))
      ++ "side dst" :: side_lines (map_dst M) JT (dst_att JA)
      ++ map_lines o JT ++ null_lines o JT
  end.

(* The comparison lines for `transform NAME = counit M J`: the spec's
   sd_counit_pres on J's presentation; J's tables recomputed only to
   print the target side. *)
Definition sdc_cmp (name : string) (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat)
    (dv : diverge_opts) (d : DEC3) (fuel : nat) (M : MAP) (JP : IP) : list string :=
  let r := sdcp dvJ dJ fuelJ dv d fuel M JP in
  match r with
  | sdr_stop w => ["error " ++ sdstop_str w]
  | sdr_ok _ =>
      match jboth dvJ dJ fuelJ JP with
      | Some (JT, JA) => out_lines name M JT JA r
      | None => ["PRINTING: J's tables do not finish although sd_counit_pres did"]
      end
  end.

(* Readable: the transform's generator and null images, as the spec
   gives them. *)
Definition sdc_show_out (r : SCR) : list string :=
  match r with
  | sdr_stop w => ["STOP " ++ sdstop_str w]
  | sdr_ok o =>
      map (fun p => "gen " ++ row_s (fst p) ++ " -> " ++ jshow (snd p)) (tf_gens (trans_of o))
      ++ map (fun p => "sk " ++ jnull (fst p) ++ " -> " ++ jshow (snd p)) (tf_sks (trans_of o))
      ++ ["delta rows: " ++ nat_str (List.length (dlo_rows (sdo_delta o)));
          "sigma rows: " ++ nat_str (List.length (sat_rows (ktab o)))]
  end.
Definition sdc_show (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat)
    (dv : diverge_opts) (d : DEC3) (fuel : nat) (M : MAP) (JP : IP) : list string :=
  sdc_show_out (sdcp dvJ dJ fuelJ dv d fuel M JP).

(* ------------------------------------------------------------------ *)
(* 5. Boolean checks on one run.                                       *)
(* ------------------------------------------------------------------ *)

Definition is_ok_sdc (r : SCR) : bool := match r with sdr_ok _ => true | _ => false end.

Definition jtm_eqb (t u : JTM) : bool :=
  term_eqb string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec t u.

Fixpoint sdc_list_eqb {A : Type} (eqb : A -> A -> bool) (l m : list A) : bool :=
  match l, m with
  | [], [] => true
  | a :: l', b :: m' => eqb a b && sdc_list_eqb eqb l' m'
  | _, _ => false
  end.
Definition decb {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (x y : A) : bool :=
  if dec x y then true else false.

(* The checkable part of sd_counit_ends: keys of the transform are the
   generators / nulls of the Sigma presentation, in order; tf_dst has
   JP's generators. (The two equalities on delta_inst / sigma_tables
   are checked with `vm_compute; reflexivity` in the example files.) *)
Definition chk_keys (JP : IP) (r : SCR) : bool :=
  match r with
  | sdr_stop _ => true
  | sdr_ok o =>
      let tf := trans_of o in
      let P := sgt_out_pres (sdo_sigma o) in
      sdc_list_eqb (decb drow_dec) (map fst (tf_gens tf)) (map fst (inst_gens P))
      && sdc_list_eqb (decb tg2_dec) (map fst (tf_sks tf)) (map fst (inst_sks P))
      && sdc_list_eqb (decb drow_dec) (map fst (inst_gens (tf_src tf))) (map fst (inst_gens P))
      && sdc_list_eqb (decb string_dec) (map fst (inst_gens (tf_dst tf))) (map fst (inst_gens JP))
  end.

(* sd_counit_gen_img on one run. *)
Definition chk_gen_img (JT : TB2) (r : SCR) : bool :=
  match r with
  | sdr_stop _ => true
  | sdr_ok o =>
      forallb (fun ge =>
        match sat_repr JT (snd (fst ge)), tf_gen_img drow_dec (trans_of o) (fst ge) with
        | Some t, Some u => jtm_eqb t u
        | _, _ => false
        end) (inst_gens (sgt_out_pres (sdo_sigma o)))
  end.

(* sd_counit_sk_img on one run. *)
Definition chk_sk_img (JT : TB2) (r : SCR) : bool :=
  match r with
  | sdr_stop _ => true
  | sdr_ok o =>
      forallb (fun sy =>
        match delta_reprT string string string string K K string K K string string string
                JT (t_sk _ _ _ _ _ _ _ _ (fst sy)),
              tf_sk_img tg2_dec (trans_of o) (fst sy) with
        | dl_ok t, Some u => jtm_eqb t u
        | _, _ => false
        end) (inst_sks (sgt_out_pres (sdo_sigma o)))
  end.

(* A probe outside the statement (sd-valid / sd-natural own it): the row
   map commutes with every foreign key of T. *)
Definition oeqn (a b : option nat) : bool :=
  match a, b with
  | Some x, Some y => Nat.eqb x y
  | None, None => true
  | _, _ => false
  end.
Definition chk_fk_commute (M : MAP) (JT : TB2) (r : SCR) : bool :=
  match r with
  | sdr_stop _ => true
  | sdr_ok o =>
      forallb (fun p =>
        let x := fst p in
        forallb (fun kk =>
          oeqn (match sat_fk pair_dec (ktab o) (fst kk) x with Some y => img_row o JT y | None => None end)
               (match img_row o JT x with Some s => sat_fk pair_dec JT (fst kk) s | None => None end))
          (fks_of (map_dst M) (fst (snd p))))
        (sat_rows (ktab o))
  end.

Definition chk_all (M : MAP) (JP : IP) (JT : TB2) (r : SCR) : bool :=
  chk_keys JP r && chk_gen_img JT r && chk_sk_img JT r && chk_fk_commute M JT r.

(* The checks on sdcp, with J's tables recomputed. *)
Definition chk_all_p (dvJ : diverge_opts) (dJ : DEC2) (fuelJ : nat)
    (dv : diverge_opts) (d : DEC3) (fuel : nat) (M : MAP) (JP : IP) : bool :=
  let r := sdcp dvJ dJ fuelJ dv d fuel M JP in
  match jboth dvJ dJ fuelJ JP with
  | Some (JT, _) => chk_all M JP JT r
  | None => negb (is_ok_sdc r)
  end.

(* ------------------------------------------------------------------ *)
(* 6. Input lines no block holds.                                      *)
(* ------------------------------------------------------------------ *)

(* transform NAME = counit MAPPING INSTANCE  [{ options... }]
   Show/cql_input.v has no transform block and the input reader does
   not read `transform` declarations ("not handled yet"); the line
   follows the style of sd_unit_kit's unit line so it can be read by
   hand. The mapping is a name, or (identity S) for `identity S`. *)
Definition counit_line (name mexp iname : string) (xs : list cql_extra) : list string :=
  ci_sx ["transform"; ci_q name; ci_sx ["counit"; mexp; ci_q iname]] :: map show_cql_extra xs.
Definition identity_exp (sname : string) : string := ci_sx ["identity"; ci_q sname].
