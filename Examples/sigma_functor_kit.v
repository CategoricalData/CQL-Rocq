(* Shared helpers for the examples of piece sigma-functor. Not an example by itself; the sigma_functor_*.v files
   import it. Nothing here is used by the spec.
   Encoding as in sigma_trans_kit (which this re-exports): strings
   everywhere; a foreign key or attribute is the pair (entity, name).

   Contents
   1. Deciders. tf_comp needs a decider on instance presentations
      (PresJS_eq_dec over S, PresJT_eq_dec over T). In this encoding both
      are the same Coq type, so one decider ip_dec serves both. Built from
      the spec's term_eqb and the proved term_eqb_correct
      (Proofs/base_term.v), then records and lists by list_eq_dec; closed
      with Defined so it computes.
   2. comp, tid: tf_comp / tf_id with the deciders filled in; same_b, a
      computable tf_same (same source and target by ip_dec, same lookup on
      every declared source generator and labelled null); names_in_b, a
      computable tf_names_in_dst.
   3. The two laws read off concrete runs, as verdict strings:
        id_verdict    sigma_functor_id + sigma_functor_id_defined
        comp_verdict  sigma_functor_comp + sigma_functor_comp_defined
      Each says "holds" (all hypotheses met, conclusion true),
      "vacuous:..." (some hypothesis not met, which one), or
      "BROKEN:..." (hypotheses met, conclusion false).
   4. Printing the right-hand sides in the transform lines of
      the comparison format:
        identity (sigma F I)      = tf_id of the presentation of
                                    sigma_tables F I, over its tables;
        [sigma F t; sigma F u]   = tf_comp of the two sto_trans, with
                                    sto_src of the first and sto_dst of
                                    the second as sides.
      Both go through trans_lines of sigma_trans_kit (row map by
      tf_apply + talg_nf, null map by tf_apply + trans_x). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_typeside
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_trans
  Proofs.base_term.
From CqlCoq Require Export Examples.sigma_trans_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. Deciders.                                                        *)
(* ------------------------------------------------------------------ *)

Definition fterm_dec {V Ty Sym Fk Att Gen Sk Obj : Type}
    (dV : forall x y : V, {x = y} + {x <> y})
    (dTy : forall x y : Ty, {x = y} + {x <> y})
    (dSym : forall x y : Sym, {x = y} + {x <> y})
    (dFk : forall x y : Fk, {x = y} + {x <> y})
    (dAtt : forall x y : Att, {x = y} + {x <> y})
    (dGen : forall x y : Gen, {x = y} + {x <> y})
    (dSk : forall x y : Sk, {x = y} + {x <> y})
    (dObj : forall x y : Obj, {x = y} + {x <> y})
    : forall t u : term V Ty Sym Fk Att Gen Sk Obj, {t = u} + {t <> u}.
Proof.
  intros t u.
  destruct (term_eqb dV dTy dSym dFk dAtt dGen dSk dObj t u) eqn:H.
  - left. exact (proj1 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                          dV dTy dSym dFk dAtt dGen dSk dObj t u) H).
  - right. intro E.
    pose proof (proj2 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
                         dV dTy dSym dFk dAtt dGen dSk dObj t u) E) as H'.
    congruence.
Defined.

Definition sd := string_dec.
Definition fempty_dec : forall x y : Empty_set, {x = y} + {x <> y} :=
  fun x => match x with end.

Definition fit_dec : forall t u : TM, {t = u} + {t <> u} :=
  fterm_dec sd sd sd pair_dec pair_dec sd sd sd.
Definition fst_dec :
  forall t u : term string string string K K Empty_set Empty_set string, {t = u} + {t <> u} :=
  fterm_dec sd sd sd pair_dec pair_dec fempty_dec fempty_dec sd.
Definition ftt_dec :
  forall t u : term string string string Empty_set Empty_set Empty_set Empty_set string,
    {t = u} + {t <> u} :=
  fterm_dec sd sd sd fempty_dec fempty_dec fempty_dec fempty_dec sd.

Definition fss_dec : forall x y : string * string, {x = y} + {x <> y} := pair_dec.
Definition fkss_dec : forall x y : K * (string * string), {x = y} + {x <> y}.
Proof. intros [a b] [c d]. destruct (pair_dec a c); [|right; congruence].
  destruct (fss_dec b d); [left; congruence | right; congruence]. Defined.
Definition fsym_dec : forall x y : string * (list string * string), {x = y} + {x <> y}.
Proof. intros [a [b c]] [d [e f]]. destruct (sd a d); [|right; congruence].
  destruct (list_eq_dec sd b e); [|right; congruence].
  destruct (sd c f); [left; congruence | right; congruence]. Defined.
Definition fsig_dec : forall x y : Spec.base_sig.base_sig string string, {x = y} + {x <> y}.
Proof. intros [a b] [c d]. destruct (list_eq_dec sd a c); [|right; congruence].
  destruct (list_eq_dec fsym_dec b d); [left; congruence | right; congruence]. Defined.
Definition ftse_dec : forall x y : ts_eq string string string string, {x = y} + {x <> y}.
Proof. intros [a b c] [d e f]. destruct (list_eq_dec fss_dec a d); [|right; congruence].
  destruct (ftt_dec b e); [|right; congruence].
  destruct (ftt_dec c f); [left; congruence | right; congruence]. Defined.
Definition fts_dec : forall x y : TS, {x = y} + {x <> y}.
Proof. intros [a b] [c d]. destruct (fsig_dec a c); [|right; congruence].
  destruct (list_eq_dec ftse_dec b d); [left; congruence | right; congruence]. Defined.
Definition fse_dec :
  forall x y : sch_eq string string string string K K string, {x = y} + {x <> y}.
Proof. intros [a b c d] [e f g h]. destruct (sd a e); [|right; congruence].
  destruct (sd b f); [|right; congruence].
  destruct (fst_dec c g); [|right; congruence].
  destruct (fst_dec d h); [left; congruence | right; congruence]. Defined.
Definition fsch_dec : forall x y : SCH, {x = y} + {x <> y}.
Proof. intros [a b c d e] [a' b' c' d' e'].
  destruct (fts_dec a a'); [|right; congruence].
  destruct (list_eq_dec sd b b'); [|right; congruence].
  destruct (list_eq_dec fkss_dec c c'); [|right; congruence].
  destruct (list_eq_dec fkss_dec d d'); [|right; congruence].
  destruct (list_eq_dec fse_dec e e'); [left; congruence | right; congruence]. Defined.
Definition fie_dec : forall x y : IEQ, {x = y} + {x <> y}.
Proof. intros [a b] [c d]. destruct (fit_dec a c); [|right; congruence].
  destruct (fit_dec b d); [left; congruence | right; congruence]. Defined.

(* The decider on instance presentations given to tf_comp, both as
   PresJS_eq_dec (J over S) and as PresJT_eq_dec (Sigma_M(J) over T). *)
Definition ip_dec : forall x y : IP, {x = y} + {x <> y}.
Proof. intros [a b c d] [a' b' c' d'].
  destruct (fsch_dec a a'); [|right; congruence].
  destruct (list_eq_dec fss_dec b b'); [|right; congruence].
  destruct (list_eq_dec fss_dec c c'); [|right; congruence].
  destruct (list_eq_dec fie_dec d d'); [left; congruence | right; congruence]. Defined.

Definition ip_eqb (a b : IP) : bool := if ip_dec a b then true else false.

(* ------------------------------------------------------------------ *)
(* 2. The base functions with the deciders filled in.                  *)
(* ------------------------------------------------------------------ *)

Abbreviation CE := (tc_error string string string string).

Definition comp (t u : TF) : TF + CE := tf_comp sd sd sd sd ip_dec t u.
Definition tid (I : IP) : TF := tf_id I.

Definition oeq (a b : option TM) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => tm_eqb x y
  | _, _ => false
  end.

(* tf_same, computed. *)
Definition same_b (T T' : TF) : bool :=
  ip_eqb (tf_src T) (tf_src T') &&
  ip_eqb (tf_dst T) (tf_dst T') &&
  forallb (fun p => oeq (gimg T (fst p)) (gimg T' (fst p))) (inst_gens (tf_src T)) &&
  forallb (fun p => oeq (simg T (fst p)) (simg T' (fst p))) (inst_sks (tf_src T)).

(* The generators and labelled nulls named in a term. *)
Definition tm_gens (t : TM) : list string :=
  term_fold (X := list string) (fun _ => []) (fun _ _ => [])
    (fun _ ls => List.concat ls) (fun _ l => l) (fun _ l => l) (fun g => [g]) (fun _ => []) t.
Definition tm_sks (t : TM) : list string :=
  term_fold (X := list string) (fun _ => []) (fun _ _ => [])
    (fun _ ls => List.concat ls) (fun _ l => l) (fun _ l => l) (fun _ => []) (fun s => [s]) t.

Definition keyb {X : Type} (l : list (string * X)) (k : string) : bool :=
  existsb (fun p => String.eqb (fst p) k) l.

Definition tm_in_b (J : IP) (v : TM) : bool :=
  forallb (keyb (inst_gens J)) (tm_gens v) && forallb (keyb (inst_sks J)) (tm_sks v).

(* tf_names_in_dst, computed: every declared source name's image (first
   entry) uses only names declared in the target. *)
Definition names_in_b (T : TF) : bool :=
  forallb (fun p => match gimg T (fst p) with
                    | Some v => tm_in_b (tf_dst T) v | None => true end) (inst_gens (tf_src T)) &&
  forallb (fun p => match simg T (fst p) with
                    | Some v => tm_in_b (tf_dst T) v | None => true end) (inst_sks (tf_src T)).

Definition show_ce (e : CE) : string :=
  match e with
  | tce_mismatch => "compose: target of the first is not the source of the second"
  | tce_no_image m => "compose: the first has no image [" ++ tfm_str m ++ "]"
  | tce_bad_image m m' => "compose: an image of the first [" ++ tfm_str m ++ "] uses a name the second has no image for [" ++ tfm_str m' ++ "]"
  end.

(* ------------------------------------------------------------------ *)
(* 3. The laws on concrete runs.                                       *)
(* ------------------------------------------------------------------ *)

(* A side: divergence options, decider, step limit. *)
Record side := mk_side { sd_o : diverge_opts; sd_d : DEC2; sd_f : nat }.
Definition dflt (f : nat) : side := mk_side dv_def dauto f.

Definition stt_s (a b : side) (M : MAP) (h : TF) : STR :=
  stt (sd_o a) (sd_d a) (sd_f a) (sd_o b) (sd_d b) (sd_f b) M h.
Definition sgt_s (a : side) (M : MAP) (I : IP) : SGR :=
  sgt (sd_o a) (sd_d a) (sd_f a) M I.

(* sigma_functor_id (law) on one run: "holds" / "vacuous" / "BROKEN". *)
Definition id_law (a b : side) (M : MAP) (I : IP) : string :=
  match stt_s a b M (tid I) with
  | str_stop w => "vacuous: sigma F (identity I) stops: " ++ sts_str w
  | str_ok o =>
      if same_b (sto_trans o) (tid (sgt_out_pres (sto_src o))) then "holds"
      else "BROKEN: sigma F (identity I) is not tf_same as identity (sigma F I)"
  end.

(* sigma_functor_id_defined on one run. The equalities sto_src o = s1 and
   sto_dst o = s2 are not decidable here (tables, collage, type algebra
   have no decider in the kits); they are checked through the
   presentation, the rows and the printed tables (side_lines), and the
   example files prove them by vm_compute where it matters. *)
Fixpoint lines_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => String.eqb x y && lines_eqb a' b'
  | _, _ => false
  end.
Definition sgo_lines (M : MAP) (s : SGO) : list string := side_lines (map_dst M) s.
Definition sgo_eqb (M : MAP) (s s' : SGO) : bool :=
  ip_eqb (sgt_out_pres s) (sgt_out_pres s') &&
  lines_eqb (sgo_lines M s) (sgo_lines M s').

Definition id_defined (a b : side) (M : MAP) (I : IP) : string :=
  match sgt_s a M I, sgt_s b M I with
  | sgt_stop _, _ => "vacuous: sigma F I stops with the source-side options"
  | _, sgt_stop _ => "vacuous: sigma F I stops with the target-side options"
  | sgt_ok s1, sgt_ok s2 =>
      match stt_s a b M (tid I) with
      | str_stop w => "BROKEN: sigma F (identity I) stops: " ++ sts_str w
      | str_ok o =>
          if sgo_eqb M (sto_src o) s1 && sgo_eqb M (sto_dst o) s2 then "holds"
          else "BROKEN: sides differ from sigma F I"
      end
  end.

(* sigma_functor_comp (law) on one run with six sides:
   sigma F t with (oI, oJ), sigma F u with (oJ', oK), sigma F c with
   (oI', oK'). *)
Definition comp_law (sI sJ sJ' sK sI' sK' : side) (M : MAP) (t u : TF) : string :=
  match comp t u with
  | inr e => "vacuous: [t ; u] refused: " ++ show_ce e
  | inl c =>
  match stt_s sI sJ M t with
  | str_stop w => "vacuous: sigma F t stops: " ++ sts_str w
  | str_ok ot =>
  match stt_s sJ' sK M u with
  | str_stop w => "vacuous: sigma F u stops: " ++ sts_str w
  | str_ok ou =>
  match stt_s sI' sK' M c with
  | str_stop w => "vacuous: sigma F [t ; u] stops: " ++ sts_str w
  | str_ok oc =>
  match comp (sto_trans ot) (sto_trans ou) with
  | inr e => "vacuous: [sigma F t ; sigma F u] refused: " ++ show_ce e
  | inl c' =>
      if same_b (sto_trans oc) c' then "holds"
      else "BROKEN: sigma F [t ; u] is not tf_same as [sigma F t ; sigma F u]"
  end end end end end.

(* sigma_functor_comp_defined on one run (sigma F c with sI and sK). *)
Definition comp_defined (sI sJ sJ' sK : side) (M : MAP) (t u : TF) : string :=
  match comp t u with
  | inr e => "vacuous: [t ; u] refused: " ++ show_ce e
  | inl c =>
  if negb (names_in_b t) then "vacuous: t's images use names not declared in its target" else
  match stt_s sI sJ M t with
  | str_stop w => "vacuous: sigma F t stops: " ++ sts_str w
  | str_ok ot =>
  match stt_s sJ' sK M u with
  | str_stop w => "vacuous: sigma F u stops: " ++ sts_str w
  | str_ok ou =>
  match stt_s sI sK M c with
  | str_stop w => "BROKEN: sigma F [t ; u] stops: " ++ sts_str w
  | str_ok oc =>
  match comp (sto_trans ot) (sto_trans ou) with
  | inr e => "BROKEN: [sigma F t ; sigma F u] refused: " ++ show_ce e
  | inl c' =>
      if same_b (sto_trans oc) c' then "holds"
      else "BROKEN: computed but not tf_same"
  end end end end end.

(* ------------------------------------------------------------------ *)
(* 4. Printing the right-hand sides.                                   *)
(* ------------------------------------------------------------------ *)

(* identity (sigma F I), computed from sigma_tables F I. *)
Definition id_rhs_cmp (name : string) (a : side) (M : MAP) (I : IP) : list string :=
  match sgt_s a M I with
  | sgt_stop w => ["error " ++ stop_str w]
  | sgt_ok s => trans_lines name M (mk_sigma_trans_out s s (tid (sgt_out_pres s)))
  end.

(* [sigma F t; sigma F u], computed. *)
Definition comp_rhs_cmp (name : string) (sI sJ sJ' sK : side) (M : MAP) (t u : TF) : list string :=
  match stt_s sI sJ M t with
  | str_stop w => ["error " ++ sts_str w]
  | str_ok ot =>
  match stt_s sJ' sK M u with
  | str_stop w => ["error " ++ sts_str w]
  | str_ok ou =>
  match comp (sto_trans ot) (sto_trans ou) with
  | inr e => ["error " ++ show_ce e]
  | inl c' => trans_lines name M (mk_sigma_trans_out (sto_src ot) (sto_dst ou) c')
  end end end.

(* sigma F [t; u], computed. *)
Definition comp_lhs_cmp (name : string) (sI sK : side) (M : MAP) (t u : TF) : list string :=
  match comp t u with
  | inr e => ["error " ++ show_ce e]
  | inl c => stt_cmp name M (stt_s sI sK M c)
  end.

(* The images of a transform's declared source names, readable. *)
Definition imgs_show (T : TF) : list string :=
  map (fun p => "gen " ++ fst p ++ " -> " ++ match gimg T (fst p) with Some v => tm v | None => "NONE" end)
      (inst_gens (tf_src T)) ++
  map (fun p => "sk " ++ fst p ++ " -> " ++ match simg T (fst p) with Some v => tm v | None => "NONE" end)
      (inst_sks (tf_src T)).

(* A literal composite line for the input listing:
   (transform "name" (compose "t" "u")). *)
Definition compose_blk (name tn un : string) : list string :=
  [ci_sx ["transform"; ci_q name; ci_sx ["compose"; ci_q tn; ci_q un]]].
Definition identity_blk (name iname : string) : list string :=
  [ci_sx ["transform"; ci_q name; ci_sx ["identity"; ci_q iname]]].
