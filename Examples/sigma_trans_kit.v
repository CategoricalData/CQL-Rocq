(* Shared helpers for the examples of piece sigma-trans. Not an example by itself; the sigma_trans_*.v files
   import it. Nothing here is used by the spec.
   Encoding as in sigma_tables_kit (which this re-exports): strings
   everywhere; a foreign key or attribute is the pair (entity, name).

   Contents
   1. stt: the spec's sigma_trans in that encoding, and short names.
   2. Printing: the stop text; the readable listing; the comparison
      lines (transform, side src, side dst,
      map, nullmap).
        How the row map and null map are computed from the spec's
        answer (the spec defines neither, and a CQL match tests it too):
          map:     for every row x of Sigma_M(I1) (sat_rows of sto_src),
                   take its representative r (a term of Sigma_M(I1)'s
                   presentation), replace generators and nulls by their
                   images under sto_trans (tf_apply), and take the row
                   of the result in Sigma_M(I2)'s tables (talg_nf).
                   CQL: Transform.repr(en, x) = dst.nf(trans(src.repr(x))).
          nullmap: for every type-algebra generator y of Sigma_M(I1)
                   (talg_sks of sto_src: its labelled nulls, then each
                   row's attribute cells), the source term it stands for
                   (a null s: s itself; a cell x.a: a(repr x)), mapped
                   by tf_apply, then turned into a type-algebra term of
                   Sigma_M(I2) (trans_x: an attribute of an entity term
                   becomes the cell generator of its row).
                   CQL: dst.intoY(reprT(y)). Equal to CQL's only when
                   no type-algebra equation applies (no simplification
                   here; base-talg-simplify is not available).
        Cells of the sides are printed as their own generator (?x.a);
        again equal to CQL's only without attribute equations.
   3. Input lines of a literal transform and of `sigma F t`.
   4. Checks on one run (they compute; they are not proofs). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_diverge_guard Spec.base_talg Spec.base_transform
  Spec.sigma_pres Spec.sigma_tables Spec.sigma_trans.
From CqlCoq Require Export Examples.sigma_tables_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The spec's function.                                             *)
(* ------------------------------------------------------------------ *)

(* h: I1 -> I2 over M's source (Fk1 = Att1 = K). *)
Abbreviation TF := (transform string string string string K K string string string string string).
Abbreviation STO := (sigma_trans_out string string string string K K string string string string string).
Abbreviation STSTOP :=
  (sigma_trans_stop string string string string K K string K K string string string string string).
Abbreviation STR :=
  (sigma_trans_run string string string string K K string K K string string string string string STO).
Abbreviation TTM2 := (talg_term string string string string K string).
Abbreviation TGEN2 := (talg_gen string K).

Definition mk_tf (J1 J2 : IP) (gens sks : list (string * TM)) : TF :=
  Build_transform J1 J2 gens sks.

(* sigma_trans V_eq_dec En1 Fk1 Att1 Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj *)
Definition stt (o1 : diverge_opts) (d1 : DEC2) (f1 : nat)
               (o2 : diverge_opts) (d2 : DEC2) (f2 : nat) (M : MAP) (h : TF) : STR :=
  sigma_trans string_dec string_dec pair_dec pair_dec string_dec string_dec
    string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec
    string_dec o1 d1 f1 o2 d2 f2 M h.

(* The default run: CQL's defaults on both sides, CQL's prover auto, fuel f. *)
Definition stt_def (f : nat) (M : MAP) (h : TF) : STR :=
  stt dv_def dauto f dv_def dauto f M h.

Definition gimg (h : TF) (g : string) : option TM := tf_gen_img string_dec h g.
Definition simg (h : TF) (s : string) : option TM := tf_sk_img string_dec h s.

(* ------------------------------------------------------------------ *)
(* 2. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition te_str (e : trans_error K K) : string :=
  match e with
  | te_no_fk_image k => "no image for foreign key " ++ fst k ++ "." ++ snd k
  | te_no_att_image a => "no image for attribute " ++ fst a ++ "." ++ snd a
  end.

Definition tfm_str (m : tf_missing string string) : string :=
  match m with
  | tfm_gen g => "generator " ++ g ++ " has no image"
  | tfm_sk s => "labelled null " ++ s ++ " has no image"
  end.

Definition sts_str (w : STSTOP) : string :=
  match w with
  | sts_src w' => "source side: " ++ stop_str w'
  | sts_dst w' => "target side: " ++ stop_str w'
  | sts_missing m => "missing: " ++ tfm_str m
  | sts_gen_trans g te => "image of generator " ++ g ++ " does not translate: " ++ te_str te
  | sts_sk_trans s te => "image of labelled null " ++ s ++ " does not translate: " ++ te_str te
  end.

Definition st_kind (r : STR) : string :=
  match r with
  | str_ok _ => "ok"
  | str_stop (sts_src w) => "src " ++ kind (sgt_stop w)
  | str_stop (sts_dst w) => "dst " ++ kind (sgt_stop w)
  | str_stop (sts_missing _) => "missing"
  | str_stop (sts_gen_trans _ _) => "gen_trans"
  | str_stop (sts_sk_trans _ _) => "sk_trans"
  end.

Definition st_str (r : STR) : string :=
  match r with str_ok _ => "ok" | str_stop w => sts_str w end.

(* A type-algebra generator as a null word. *)
Definition null_str (y : TGEN2) : string :=
  match y with
  | inl s => "?" ++ s
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ snd a
  end.

(* A type-algebra value, as CQL writes a cell (constants bare). *)
Fixpoint tval (t : TTM2) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map tval xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => null_str y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition afrom (sc : SCH) (e : string) : list (K * string) :=
  atts_from string_dec pair_dec sc e.

(* One side: entity / fk / att / row lines over M's target. *)
Definition side_lines (sc : SCH) (o : SGO) : list string :=
  let T := sgt_out_tables o in
  let A := sgt_out_talg o in
  flat_map (fun e =>
    let fs := ffrom sc e in
    let as_ := afrom sc e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ snd (fst p) ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ snd (fst p)) as_
    ++ map (fun x => "row " ++ nat_str x ++
             String.concat "" (map (fun p => " | " ++ opt_str (sat_fk pair_dec T (fst p) x)) fs) ++
             String.concat "" (map (fun p => " | " ++
                 match talg_att_value pair_dec string_dec A x (fst p) with
                 | Some v => tval v | None => "none" end) as_))
           (sat_en string_dec T e))
    (sch_ens sc).

(* The row of Sigma_M(I2) that source row x goes to. *)
Definition row_img (o : STO) (x : nat) : option nat :=
  match sat_repr (sgt_out_tables (sto_src o)) x with
  | None => None
  | Some r =>
      match tf_apply string_dec string_dec (sto_trans o) r with
      | inl u => talg_nf pair_dec string_dec (sgt_out_tables (sto_dst o)) u
      | inr _ => None
      end
  end.

Definition map_lines (o : STO) : list string :=
  map (fun p => match p with (x, (e, _)) =>
         "map " ++ e ++ " " ++ nat_str x ++ " -> " ++
         match row_img o x with Some y => nat_str y | None => "NOROW" end end)
      (sat_rows (sgt_out_tables (sto_src o))).

(* The source term a type-algebra generator of Sigma_M(I1) stands for. *)
Definition null_term (o : STO) (y : TGEN2) : option TM :=
  match y with
  | inl s => Some (t_sk _ _ _ _ _ _ _ _ s)
  | inr (x, a) =>
      match sat_repr (sgt_out_tables (sto_src o)) x with
      | Some r => Some (t_att _ _ _ _ _ _ _ _ a r)
      | None => None
      end
  end.

Definition null_img (o : STO) (y : TGEN2) : option TTM2 :=
  match null_term o y with
  | None => None
  | Some t =>
      match tf_apply string_dec string_dec (sto_trans o) t with
      | inr _ => None
      | inl u =>
          match trans_x pair_dec string_dec (sgt_out_tables (sto_dst o)) u with
          | ta_ok v => Some v
          | ta_stop _ => None
          end
      end
  end.

Definition null_lines (o : STO) : list string :=
  map (fun p => "nullmap " ++ null_str (fst p) ++ " -> " ++
                match null_img o (fst p) with Some v => tval v | None => "NOVALUE" end)
      (talg_sks (sgt_out_talg (sto_src o))).

Definition trans_lines (name : string) (M : MAP) (o : STO) : list string :=
  ("transform " ++ name) :: "side src" :: side_lines (map_dst M) (sto_src o)
  ++ "side dst" :: side_lines (map_dst M) (sto_dst o)
  ++ map_lines o ++ null_lines o.

(* Comparison lines: the transform, or one error line. *)
Definition stt_cmp (name : string) (M : MAP) (r : STR) : list string :=
  match r with
  | str_ok o => trans_lines name M o
  | str_stop w => ["error " ++ sts_str w]
  end.

(* Readable listing: the image of each generator and null. *)
Definition stt_show (M : MAP) (r : STR) : list string :=
  match r with
  | str_stop w => ["STOP " ++ sts_str w]
  | str_ok o =>
      map (fun p => "gen " ++ fst p ++ " -> " ++ tm (snd p)) (tf_gens (sto_trans o))
      ++ map (fun p => "sk " ++ fst p ++ " -> " ++ tm (snd p)) (tf_sks (sto_trans o))
      ++ trans_lines "result" M o
  end.

(* ------------------------------------------------------------------ *)
(* 3. Input lines.                                                     *)
(* ------------------------------------------------------------------ *)

(* Show/cql_input.v has no transform_block; these lines follow
   the style of delta_trans_kit so they can be read by hand:
     (transform "t" "I1" "I2")  (gen "p" <term>)  (sk "n" <term>)
     (transform "u" (sigma "F" "t"))  then option lines (extra...). *)
Definition ktm_show : TM -> string :=
  show_term str_id str_id str_id (fun k : K => snd k) (fun a : K => snd a) str_id str_id str_id.

Definition transform_blk (name srcn dstn : string) (h : TF) : list string :=
  List.concat [
    [ci_sx ["transform"; ci_q name; ci_q srcn; ci_q dstn]];
    map (fun p => ci_sx ["gen"; ci_q (fst p); ktm_show (snd p)]) (tf_gens h);
    map (fun p => ci_sx ["sk"; ci_q (fst p); ktm_show (snd p)]) (tf_sks h) ].

(* transform NAME = sigma MAPPING TRANSFORM {opts1} {opts2}: the two
   option blocks as extras of sections "options1" and "options2". *)
Definition sigma_transform_blk (name mname hname : string)
    (opts1 opts2 : list (string * string)) : list string :=
  [ci_sx ["transform"; ci_q name; ci_sx ["sigma"; ci_q mname; ci_q hname]]]
  ++ map (fun kv => show_cql_extra ("options1", fst kv, snd kv)) opts1
  ++ map (fun kv => show_cql_extra ("options2", fst kv, snd kv)) opts2.

(* ------------------------------------------------------------------ *)
(* 4. Checks on one run.                                               *)
(* ------------------------------------------------------------------ *)

Definition tr_eqb (r : base_translate_kit.RES) (u : TM) : bool :=
  match r with tr_ok u' => tm_eqb u' u | tr_err _ => false end.

(* The two Forall2 parts of sigma_trans_ok_iff, read off an answer:
   same length, same names in order, each image = h's image translated. *)
Definition chk_forall2 (M : MAP) (h : TF) (o : STO) : bool :=
  let P1 := sgt_out_pres (sto_src o) in
  let G := tf_gens (sto_trans o) in
  let Ss := tf_sks (sto_trans o) in
  Nat.eqb (List.length G) (List.length (inst_gens P1)) &&
  Nat.eqb (List.length Ss) (List.length (inst_sks P1)) &&
  forallb (fun pq => match pq with ((g, _), (g', u)) =>
     String.eqb g g' && match gimg h g with Some v => tr_eqb (base_translate_kit.tr M v) u | None => false end end)
    (combine (inst_gens P1) G) &&
  forallb (fun pq => match pq with ((s, _), (s', u)) =>
     String.eqb s s' && match simg h s with Some v => tr_eqb (base_translate_kit.tr M v) u | None => false end end)
    (combine (inst_sks P1) Ss).

(* sigma_trans_gen_img and _sk_img at every generator / null of h's
   source. *)
Definition chk_imgs (M : MAP) (h : TF) (o : STO) : bool :=
  forallb (fun g => match gimg h g with
                    | Some v => match base_translate_kit.tr M v, gimg (sto_trans o) g with
                                | tr_ok u, Some u' => tm_eqb u u'
                                | _, _ => false end
                    | None => false end)
          (map fst (inst_gens (tf_src h))) &&
  forallb (fun s => match simg h s with
                    | Some v => match base_translate_kit.tr M v, simg (sto_trans o) s with
                                | tr_ok u, Some u' => tm_eqb u u'
                                | _, _ => false end
                    | None => false end)
          (map fst (inst_sks (tf_src h))).

Definition inb (x : string) (l : list string) : bool := existsb (String.eqb x) l.

Definition te_eqb (a b : trans_error K K) : bool :=
  match a, b with
  | te_no_fk_image k, te_no_fk_image l => if pair_dec k l then true else false
  | te_no_att_image k, te_no_att_image l => if pair_dec k l then true else false
  | _, _ => false
  end.

Definition tr_erreqb (r : base_translate_kit.RES) (e : trans_error K K) : bool :=
  match r with tr_err e' => te_eqb e' e | tr_ok _ => false end.

(* The body of sigma_trans_error_true at one stop. *)
Definition chk_error (M : MAP) (h : TF) (w : STSTOP) : bool :=
  let gs := map fst (inst_gens (tf_src h)) in
  let ss := map fst (inst_sks (tf_src h)) in
  match w with
  | sts_missing (tfm_gen g) => inb g gs && match gimg h g with None => true | _ => false end
  | sts_missing (tfm_sk s) => inb s ss && match simg h s with None => true | _ => false end
  | sts_gen_trans g te => inb g gs && match gimg h g with Some v => tr_erreqb (base_translate_kit.tr M v) te | None => false end
  | sts_sk_trans s te => inb s ss && match simg h s with Some v => tr_erreqb (base_translate_kit.tr M v) te | None => false end
  | sts_src _ | sts_dst _ => true
  end.

(* The side-stop Props read at one run: the run is sts_src w exactly
   when the source side stops; sts_dst w exactly when the source side
   finishes and the target side stops. Checked by kind. *)
Definition chk_sides (o1 : diverge_opts) (d1 : DEC2) (f1 : nat)
    (o2 : diverge_opts) (d2 : DEC2) (f2 : nat) (M : MAP) (h : TF) (r : STR) : bool :=
  let s1 := sgt o1 d1 f1 M (tf_src h) in
  let s2 := sgt o2 d2 f2 M (tf_dst h) in
  match r, s1, s2 with
  | str_stop (sts_src _), sgt_stop _, _ => true
  | str_stop (sts_src _), _, _ => false
  | _, sgt_stop _, _ => false
  | str_stop (sts_dst _), sgt_ok _, sgt_stop _ => true
  | str_stop (sts_dst _), _, _ => false
  | _, sgt_ok _, sgt_stop _ => false
  | _, sgt_ok _, sgt_ok _ => true
  end.

(* Everything that can be checked by computation on one run. *)
Definition chk_all (o1 : diverge_opts) (d1 : DEC2) (f1 : nat)
    (o2 : diverge_opts) (d2 : DEC2) (f2 : nat) (M : MAP) (h : TF) : bool :=
  let r := stt o1 d1 f1 o2 d2 f2 M h in
  chk_sides o1 d1 f1 o2 d2 f2 M h r &&
  match r with
  | str_ok o => chk_forall2 M h o && chk_imgs M h o
  | str_stop w => chk_error M h w
  end.

Definition chk_def (f : nat) (M : MAP) (h : TF) : bool :=
  chk_all dv_def dauto f dv_def dauto f M h.

(* The answer, when there is one. *)
Definition out_of (r : STR) : option STO :=
  match r with str_ok o => Some o | _ => None end.
