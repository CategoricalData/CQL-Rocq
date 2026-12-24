(* Shared helpers for the examples of piece base-translate. Not an example
   by itself; the other base_translate_*.v files import it.
   Nothing here is used by the spec; nothing here is trusted by it.

   Contents
   1. Terms with generators and labelled nulls (both strings), CQL's
      encoding otherwise (keys are (entity, name) pairs, as Fk.Fk(en, s)
      and Att.Att(en, s)); builders for them.
   2. The spec's function, instantiated: `tr` on such terms, `trs` on
      schema terms (generators and nulls Empty_set).
   3. Printing: a term in CQL's own notation (x.f.a for keys,
      f(a,b) for symbols, (a f b) for the infix symbols CQL prints infix),
      so that a result can be read next to CQL's error messages.
   4. A composition of two mappings written for these examples (a
      reading of CQL Mapping.compose: foreign keys to the concatenated translated
      paths, attributes to the second mapping's translation of the first
      one's image). Used only to try functoriality on examples. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate.
From CqlCoq Require Export Examples.base_mapping_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. Terms with generators and nulls.                                 *)
(* ------------------------------------------------------------------ *)

(* term V Ty Sym Fk Att Gen Sk Obj, all strings, keys pairs. *)
Abbreviation TM := (term string string string K K string string string).

Definition v (x : string) : TM := t_var _ _ _ _ _ _ _ _ x.
Definition ap (f : string) (args : list TM) : TM := t_sym _ _ _ _ _ _ _ _ f args.
Definition fk (k : K) (t : TM) : TM := t_fk _ _ _ _ _ _ _ _ k t.
Definition at_ (a : K) (t : TM) : TM := t_att _ _ _ _ _ _ _ _ a t.
Definition gn (g : string) : TM := t_gen _ _ _ _ _ _ _ _ g.
Definition sk (s : string) : TM := t_sk _ _ _ _ _ _ _ _ s.
Definition ob (o ty : string) : TM := t_obj _ _ _ _ _ _ _ _ o ty.

(* ------------------------------------------------------------------ *)
(* 2. The spec's function.                                             *)
(* ------------------------------------------------------------------ *)

Abbreviation RES := (trans_result string string string K K K K string string string).
Abbreviation SRES :=
  (trans_result string string string K K K K Empty_set Empty_set string).

Definition tr (M : MAP) (t : TM) : RES :=
  map_trans_term string_dec pair_dec pair_dec M t.

Definition trs (M : MAP) (t : STM) : SRES :=
  map_trans_term (Gen := Empty_set) (Sk := Empty_set)
    string_dec pair_dec pair_dec M t.

(* ------------------------------------------------------------------ *)
(* 3. Printing in CQL's notation.                                      *)
(* ------------------------------------------------------------------ *)

Section Show.
  Variables Gen Sk : Type.
  Variable showg : Gen -> string.
  Variable shows : Sk -> string.
  Variable infix : list string.

  Fixpoint show_t (t : term string string string K K Gen Sk string) : string :=
    match t with
    | t_var _ _ _ _ _ _ _ _ x => x
    | t_obj _ _ _ _ _ _ _ _ o ty => o ++ "@" ++ ty
    | t_att _ _ _ _ _ _ _ _ a u => show_t u ++ "." ++ snd a
    | t_fk _ _ _ _ _ _ _ _ k u => show_t u ++ "." ++ snd k
    | t_gen _ _ _ _ _ _ _ _ g => showg g
    | t_sk _ _ _ _ _ _ _ _ s => shows s
    | t_sym _ _ _ _ _ _ _ _ f args =>
        match args with
        | [a; b] =>
            if mem_dec string_dec f infix
            then "(" ++ show_t a ++ " " ++ f ++ " " ++ show_t b ++ ")"
            else f ++ "(" ++ show_t a ++ "," ++ show_t b ++ ")"
        | [] => f
        | _ => f ++ "(" ++
               (fix go (l : list (term string string string K K Gen Sk string)) : string :=
                  match l with
                  | [] => ""
                  | [a] => show_t a
                  | a :: l' => show_t a ++ "," ++ go l'
                  end) args ++ ")"
        end
    end.
End Show.

Definition show_tm (infix : list string) (t : TM) : string :=
  show_t string string (fun g => "gen:" ++ g) (fun s => "?" ++ s) infix t.

Definition show_stm' (infix : list string) (t : STM) : string :=
  show_t Empty_set Empty_set (fun g => match g with end) (fun s => match s with end)
    infix t.

Definition show_err (e : trans_error K K) : string :=
  match e with
  | te_no_fk_image k => "error: no image for foreign key " ++ fst k ++ "." ++ snd k
  | te_no_att_image a => "error: no image for attribute " ++ fst a ++ "." ++ snd a
  end.

Definition show_res (infix : list string) (r : RES) : string :=
  match r with
  | tr_ok t => show_tm infix t
  | tr_err e => show_err e
  end.

Definition show_sres (infix : list string) (r : SRES) : string :=
  match r with
  | tr_ok t => show_stm' infix t
  | tr_err e => show_err e
  end.

(* A source equation and its translation, in the shape of CQL's message
   "Source schema equation L = R translates to L' = R'". *)
Definition show_eq_trans (infix : list string) (M : MAP) (e : SEQ) : string :=
  "Source schema equation " ++ show_stm' infix (sch_eq_lhs e) ++ " = "
  ++ show_stm' infix (sch_eq_rhs e) ++ " translates to "
  ++ show_sres infix (trs M (sch_eq_lhs e)) ++ " = "
  ++ show_sres infix (trs M (sch_eq_rhs e)).

(* ------------------------------------------------------------------ *)
(* 4. The examples' composition of mappings (not a spec).             *)
(* ------------------------------------------------------------------ *)

Definition comp_map (F G : MAP) : MAP :=
  mk_map (map_src F) (map_dst G)
    (map (fun '(e, e2) => (e, match en_img G e2 with Some e3 => e3 | None => "?" end))
         (map_ens F))
    (map (fun '(k, (st, p)) =>
            (k, (match en_img G st with Some e3 => e3 | None => "?" end,
                 match trans_path G p with Some q => q | None => [] end)))
         (map_fks F))
    (map (fun '(a, ai) =>
            (a, Build_att_image (ai_var ai)
                  (match en_img G (ai_en ai) with Some e3 => e3 | None => "?" end)
                  (match trs G (ai_term ai) with
                   | tr_ok t => t
                   | tr_err _ => ai_term ai
                   end)))
         (map_atts F)).

(* A term result as an option, for comparing. *)
Definition ok_of (r : RES) : option TM :=
  match r with tr_ok t => Some t | tr_err _ => None end.

(* G (F t), failing if either step fails. *)
Definition tr_then (F G : MAP) (t : TM) : RES :=
  match tr F t with
  | tr_ok u => tr G u
  | tr_err e => tr_err e
  end.

(* Equality of results: both terms and equal (term_eqb of base_term.v),
   or both errors and equal. *)
Definition tm_eqb (t u : TM) : bool :=
  term_eqb string_dec string_dec string_dec pair_dec pair_dec
           string_dec string_dec string_dec t u.

Definition res_eqb (r s : RES) : bool :=
  match r, s with
  | tr_ok t, tr_ok u => tm_eqb t u
  | tr_err (te_no_fk_image k), tr_err (te_no_fk_image l) =>
      if pair_dec k l then true else false
  | tr_err (te_no_att_image a), tr_err (te_no_att_image b) =>
      if pair_dec a b then true else false
  | _, _ => false
  end.
