(* Step fwd_sorts of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v). Proved, conditionally on the two
   image steps: step_fwd_sorts_from_img: step_fwd_img_names ->
   step_fwd_img_provable -> step_fwd_sorts.
   Route: a common sort of both sides in P1 (H_sorted, well-sortedness
   of provability); the image under F keeps it and has its names in P2
   (fs_image: rows go to themselves, a null's image has the null's sort
   by step_fwd_img_provable and its names by step_fwd_img_names); a sort
   in P1's table carries to P2's table with the values added
   (fs_transfer: the nulls of P2 are a key filter of those of P1,
   fs_simplify_filter, and values get their own tag from with_lits). *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_saturate.
Set Warnings "-register-all".

(* A first lookup through a filter on keys: if the key is kept, the first
   entry found is the same. *)
Lemma key_lookup_filter {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> bool) (l : list (K * X)) k v :
  f k = true ->
  Spec.base_saturate.key_lookup dec k l = Some v ->
  Spec.base_saturate.key_lookup dec k
    (filter (fun p : K * X => f (fst p)) l) = Some v.
Proof.
  intro Hf. induction l as [|[k' y] l IH]; cbn [Spec.base_saturate.key_lookup filter fst].
  - discriminate.
  - destruct (dec k k') as [->|Hne].
    + intro H. rewrite Hf. cbn [Spec.base_saturate.key_lookup].
      destruct (dec k' k'); [exact H | congruence].
    + intro H. destruct (f k'); [|exact (IH H)].
      cbn [Spec.base_saturate.key_lookup]. destruct (dec k k'); [congruence|exact (IH H)].
Qed.

From CqlCoq Require Proofs.base_talg_simplify Proofs.map_trans_respects_tables
  Proofs.base_decide_sound Proofs.base_term.

(* ------------------------------------------------------------------ *)
(* Part 1. The nulls the simplification keeps are a key filter of A's. *)
(* ------------------------------------------------------------------ *)

Lemma fs_filter_true {X : Type} (l : list X) : filter (fun _ => true) l = l.
Proof. induction l as [|x l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma fs_filter_comp {X : Type} (f g : X -> bool) (l : list X) :
  filter g (filter f l) = filter (fun x => f x && g x) l.
Proof.
  induction l as [|x l IH]; cbn; [reflexivity|].
  destruct (f x); cbn; [destruct (g x); rewrite IH; reflexivity | exact IH].
Qed.

(* The list l2 keeps exactly the entries of l1 whose key passes some test. *)
Definition fs_keyfilter {K X : Type} (l2 l1 : list (K * X)) : Prop :=
  exists f : K -> bool, l2 = filter (fun p : K * X => f (fst p)) l1.

Lemma fs_keyfilter_refl {K X : Type} (l : list (K * X)) : fs_keyfilter l l.
Proof. exists (fun _ => true). symmetry. apply fs_filter_true. Qed.

Lemma fs_keyfilter_trans {K X : Type} (l3 l2 l1 : list (K * X)) :
  fs_keyfilter l3 l2 -> fs_keyfilter l2 l1 -> fs_keyfilter l3 l1.
Proof.
  intros [g ->] [f ->]. exists (fun k => f k && g k).
  rewrite fs_filter_comp. reflexivity.
Qed.

Section TsFilter.
  Variables V Ty Sym Sk Att Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Lemma fs_define_filter st e b st' :
    Spec.base_talg_simplify.ts_define (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj)
      Att_eq_dec Sk_eq_dec st e = (b, st') ->
    fs_keyfilter (fst st') (fst st).
  Proof.
    intro H.
    destruct (Proofs.base_talg_simplify.tsp_define_char _ _ _ _ _ _ _ _ st e b st' H)
      as [[_ ->] | [_ [y [r [-> _]]]]].
    - apply fs_keyfilter_refl.
    - cbn [fst]. unfold Spec.base_talg_simplify.ts_remove.
      exists (fun z => negb (Spec.base_talg_simplify.ts_gen_eqb Att_eq_dec Sk_eq_dec y z)).
      reflexivity.
  Qed.

  Lemma fs_define_all_filter eqs :
    forall st b st',
    Spec.base_talg_simplify.ts_define_all (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj)
      Att_eq_dec Sk_eq_dec st eqs = (b, st') ->
    fs_keyfilter (fst st') (fst st).
  Proof.
    induction eqs as [|e es IH]; intros st b st' H;
      cbn [Spec.base_talg_simplify.ts_define_all] in H.
    - injection H as _ <-. apply fs_keyfilter_refl.
    - destruct (Spec.base_talg_simplify.ts_define Att_eq_dec Sk_eq_dec st e)
        as [b1 st1] eqn:E1.
      destruct (Spec.base_talg_simplify.ts_define_all Att_eq_dec Sk_eq_dec st1 es)
        as [b2 st2] eqn:E2.
      injection H as _ <-.
      exact (fs_keyfilter_trans _ _ _ (IH _ _ _ E2) (fs_define_filter _ _ _ _ E1)).
  Qed.

  Lemma fs_simplify_filter A reduction R :
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    fs_keyfilter (Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R))
      (Spec.base_talg.talg_sks A).
  Proof.
    unfold Spec.base_talg_simplify.talg_simplify. intro H.
    refine (Proofs.base_talg_simplify.tsp_rounds_inv _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      (fun A' _ => fs_keyfilter (Spec.base_talg.talg_sks A')
                     (Spec.base_talg.talg_sks A)) _ _ _ _ _ _
      (fs_keyfilter_refl _) H).
    intros A1 s1 A2 s2 HP Hr.
    destruct (Proofs.base_talg_simplify.tsp_round_changed _ _ _ _ _ _ _ _ _ _ _ _
                A1 s1 A2 s2 Hr) as [Hd _].
    exact (fs_keyfilter_trans _ _ _ (fs_define_all_filter _ _ _ _ Hd) HP).
  Qed.
End TsFilter.

(* ------------------------------------------------------------------ *)
(* Part 2. Lookups in a presentation's theory, with values added.      *)
(* ------------------------------------------------------------------ *)

Section Lookups.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Local Abbreviation hd := (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ent := (hd * (list srt * srt))%type.
  Local Abbreviation pres := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
       Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb :=
    (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
       Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation hsk := (Spec.base_term.h_sk Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hobj := (Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation syms P :=
    (Spec.base_decide_free.kb_syms
       (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P))).
  Local Abbreviation skent :=
    (fun p : Sk * Ty => (hsk (fst p), (@nil srt, @inl Ty En (snd p)))).

  Lemma fs_lk_app_some (h : hd) (l1 l2 : list ent) e :
    symlook h l1 = Some e -> symlook h (l1 ++ l2) = Some e.
  Proof.
    intro H. rewrite Proofs.map_trans_respects_tables.lk_app, H. reflexivity.
  Qed.

  Lemma fs_lk_sk_pres (P : pres) (y : Sk) :
    symlook (hsk y) (syms P) = symlook (hsk y) (map skent (Spec.base_instance.inst_sks P)).
  Proof.
    cbn [Spec.base_collage.col_to_kb Spec.base_decide_free.kb_syms].
    unfold Spec.base_collage.kb_syms_of.
    rewrite !Proofs.map_trans_respects_tables.lk_app.
    rewrite Proofs.map_trans_respects_tables.lk_obj_part_none by (intros; reflexivity).
    rewrite Proofs.map_trans_respects_tables.lk_sym_part_none by (intros; reflexivity).
    rewrite Proofs.map_trans_respects_tables.lk_fk_part_none by (intros; reflexivity).
    rewrite Proofs.map_trans_respects_tables.lk_att_part_none by (intros; reflexivity).
    rewrite (Proofs.map_trans_respects_tables.lk_none (hsk y)
               (Spec.base_collage.kb_gen_entries _)).
    2:{ intros e He. unfold Spec.base_collage.kb_gen_entries in He.
        apply in_map_iff in He. destruct He as [p [<- _]]. reflexivity. }
    reflexivity.
  Qed.

  Lemma fs_lk_sk_filter (f : Sk -> bool) (L : list (Sk * Ty)) (y : Sk) :
    f y = true ->
    symlook (hsk y) (map skent (filter (fun p : Sk * Ty => f (fst p)) L)) =
    symlook (hsk y) (map skent L).
  Proof.
    intro Hf. induction L as [|[y' ty] L IH]; [reflexivity|].
    cbn [filter fst snd]. destruct (f y') eqn:Ef.
    - cbn [map Spec.base_decide_cong.sym_lookup fst snd].
      destruct (heqb (hsk y) (hsk y')); [reflexivity | exact IH].
    - rewrite IH. cbn [map Spec.base_decide_cong.sym_lookup fst snd].
      destruct (heqb (hsk y) (hsk y')) eqn:E; [|reflexivity].
      apply Proofs.map_trans_respects_tables.heqb_eq in E. injection E as ->.
      congruence.
  Qed.

  (* A non-object, non-null head is looked up in the parts of the
     table made from the schema and the generators only. *)
  Lemma fs_lk_mid (P : pres) (h : hd) :
    (forall o ty, heqb h (hobj o ty) = false) ->
    (forall y, heqb h (hsk y) = false) ->
    symlook h (syms P) =
    symlook h (Spec.base_collage.kb_sym_entries (Spec.base_collage.inst_collage P)
      ++ Spec.base_collage.kb_fk_entries (Spec.base_collage.inst_collage P)
      ++ Spec.base_collage.kb_att_entries (Spec.base_collage.inst_collage P)
      ++ Spec.base_collage.kb_gen_entries (Spec.base_collage.inst_collage P)).
  Proof.
    intros Ho Hs.
    cbn [Spec.base_collage.col_to_kb Spec.base_decide_free.kb_syms].
    unfold Spec.base_collage.kb_syms_of.
    rewrite !Proofs.map_trans_respects_tables.lk_app.
    rewrite Proofs.map_trans_respects_tables.lk_obj_part_none by exact Ho.
    rewrite (Proofs.map_trans_respects_tables.lk_none h
               (Spec.base_collage.kb_sk_entries _)).
    2:{ intros e He. unfold Spec.base_collage.kb_sk_entries in He.
        apply in_map_iff in He. destruct He as [p [<- _]]. apply Hs. }
    destruct (symlook h (Spec.base_collage.kb_gen_entries _)); reflexivity.
  Qed.

  Lemma fs_lk_mid_same (P1 P2 : pres) (h : hd) e :
    Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2 ->
    Spec.base_instance.inst_gens P1 = Spec.base_instance.inst_gens P2 ->
    (forall o ty, heqb h (hobj o ty) = false) ->
    (forall y, heqb h (hsk y) = false) ->
    symlook h (syms P1) = Some e -> symlook h (syms P2) = Some e.
  Proof.
    intros Hs Hg Ho Hk. rewrite !fs_lk_mid by assumption.
    unfold Spec.base_collage.inst_collage,
      Spec.base_collage.kb_sym_entries, Spec.base_collage.kb_fk_entries,
      Spec.base_collage.kb_att_entries, Spec.base_collage.kb_gen_entries.
    cbn [Spec.base_collage.col_sig Spec.base_collage.col_fks
         Spec.base_collage.col_atts Spec.base_collage.col_gens].
    rewrite Hs, Hg. exact (fun H => H).
  Qed.

  Lemma fs_lk_lits (L : list (Obj * Ty)) o ty :
    In (o, ty) L ->
    symlook (hobj o ty)
      (map (fun p : Obj * Ty => (hobj (fst p) (snd p), (@nil srt, @inl Ty En (snd p)))) L)
    = Some ([], inl ty).
  Proof.
    induction L as [|[o' ty'] L IH]; intros Hin; [destruct Hin|].
    cbn [map Spec.base_decide_cong.sym_lookup fst snd].
    destruct (heqb (hobj o ty) (hobj o' ty')) eqn:E.
    - apply Proofs.map_trans_respects_tables.heqb_eq in E. injection E as -> ->.
      reflexivity.
    - destruct Hin as [Hin|Hin].
      + injection Hin as -> ->.
        rewrite Proofs.map_trans_respects_tables.heqb_refl in E. discriminate.
      + exact (IH Hin).
  Qed.

  (* An external value listed in L has its type in P's theory with L
     added. *)
  Lemma fs_lk_obj_with_lits (P : pres) (L : list (Obj * Ty)) o ty :
    In (o, ty) L ->
    symlook (hobj o ty)
      (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits
         (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P)) L))
    = Some ([], inl ty).
  Proof.
    intro Hin. unfold Spec.sigma_pointwise.with_lits.
    cbn [Spec.base_decide_free.kb_syms].
    rewrite Proofs.map_trans_respects_tables.lk_app.
    destruct (symlook (hobj o ty) (syms P)) as [e|] eqn:E.
    - apply Proofs.map_trans_respects_tables.lk_obj_out in E. destruct E as [-> _].
      reflexivity.
    - exact (fs_lk_lits L o ty Hin).
  Qed.
End Lookups.

(* ------------------------------------------------------------------ *)
(* Part 3. Sorts carry from P1's theory to P2's with values added, for  *)
(* terms whose names are declared in P2.                               *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Transfer.
  Variables V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation row :=
    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation rtm :=
    (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation pres :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation row_dec :=
    (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ygen_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Abbreviation ksort :=
    (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
       Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation symlook :=
    (Spec.base_decide_cong.sym_lookup Ty En2 Sym Fk2 Att2 row ygen Obj
       Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec).
  Local Abbreviation hsk := (Spec.base_term.h_sk Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation nok P t :=
    (esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P t).
  Local Abbreviation syms P :=
    (Spec.base_decide_free.kb_syms
       (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P))).
  Local Abbreviation lsyms P L :=
    (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits
       (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P)) L)).

  Lemma fs_names_sym (P : pres) f (args : list rtm) :
    nok P (Spec.base_term.t_sym f args) = forallb (fun u => nok P u) args.
  Proof.
    cbn [esr_names_ok]. induction args as [|a args IH]; [reflexivity|].
    cbn [forallb]. rewrite <- IH. reflexivity.
  Qed.

  Lemma fs_transfer (P1 P2 : pres) (L : list (Obj * Ty)) :
    Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2 ->
    Spec.base_instance.inst_gens P1 = Spec.base_instance.inst_gens P2 ->
    (forall y e, esr_has_sk Att1_eq_dec Sk_eq_dec P2 y = true ->
       symlook (hsk y) (syms P1) = Some e -> symlook (hsk y) (syms P2) = Some e) ->
    forall (t : rtm) s, nok P2 t = true ->
      incl (Spec.base_collage.term_objs t) L ->
      ksort (syms P1) [] t = Some s ->
      ksort (lsyms P2 L) [] t = Some s.
  Proof.
    intros Hs Hg Hk.
    assert (Hmid : forall h e,
      (forall o ty, Spec.base_decide_cong.head_eqb Ty Sym Fk2 Att2 row ygen Obj
         Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         h (Spec.base_term.h_obj Ty Sym Fk2 Att2 row ygen Obj o ty) = false) ->
      (forall y, Spec.base_decide_cong.head_eqb Ty Sym Fk2 Att2 row ygen Obj
         Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         h (hsk y) = false) ->
      symlook h (syms P1) = Some e -> symlook h (lsyms P2 L) = Some e).
    { intros h e Ho Hy H. unfold Spec.sigma_pointwise.with_lits.
      cbn [Spec.base_decide_free.kb_syms]. apply fs_lk_app_some.
      exact (fs_lk_mid_same P1 P2 h e Hs Hg Ho Hy H). }
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
      (fun t => forall s, nok P2 t = true ->
         incl (Spec.base_collage.term_objs t) L ->
         ksort (syms P1) [] t = Some s -> ksort (lsyms P2 L) [] t = Some s)
      _ _ _ _ _ _ _).
    - intros x s _ _ H. exact H.
    - intros f args IH s Hn Ho H.
      rewrite fs_names_sym in Hn.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [H1 H2]].
      apply (Proofs.map_trans_respects_tables.ksort_sym_intro _ _ _ _ ss);
        [apply Hmid; [intros; reflexivity | intros; reflexivity | exact H1]|].
      clear H1 H. cbn [Spec.base_collage.term_objs] in Ho. revert ss H2 Hn Ho.
      induction IH as [|a l Ha Hl IHl]; intros ss0 H2 Hn Ho; inversion H2; subst;
        constructor; cbn [forallb] in Hn; apply andb_prop in Hn as [Hn1 Hn2].
      + apply Ha; [exact Hn1 | | assumption].
        intros p Hp. apply Ho. cbn [flat_map]. apply in_or_app. left. exact Hp.
      + apply IHl; [assumption | exact Hn2 |].
        intros p Hp. apply Ho. cbn [flat_map]. apply in_or_app. right. exact Hp.
    - intros a u IH s Hn Ho H. cbn [esr_names_ok] in Hn.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s1 [H1 H2]].
      apply (Proofs.map_trans_respects_tables.ksort_att_intro _ _ _ _ s1);
        [apply Hmid; [intros; reflexivity | intros; reflexivity | exact H1]
        | exact (IH s1 Hn Ho H2)].
    - intros k u IH s Hn Ho H. cbn [esr_names_ok] in Hn.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s1 [H1 H2]].
      apply (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ s1);
        [apply Hmid; [intros; reflexivity | intros; reflexivity | exact H1]
        | exact (IH s1 Hn Ho H2)].
    - intros g s _ _ H. cbn [Spec.base_decide_cong.kb_sort] in H |- *.
      destruct (symlook (Spec.base_term.h_gen Ty Sym Fk2 Att2 row ygen Obj g) (syms P1))
        as [e|] eqn:E; [|discriminate].
      rewrite (Hmid (Spec.base_term.h_gen Ty Sym Fk2 Att2 row ygen Obj g) e
        (fun _ _ => eq_refl) (fun _ => eq_refl) E). exact H.
    - intros y s Hn _ H. cbn [esr_names_ok] in Hn.
      cbn [Spec.base_decide_cong.kb_sort] in H |- *.
      destruct (symlook (hsk y) (syms P1)) as [e|] eqn:E; [|discriminate].
      unfold Spec.sigma_pointwise.with_lits. cbn [Spec.base_decide_free.kb_syms].
      rewrite (fs_lk_app_some _ _ _ e (Hk y e Hn E)). exact H.
    - intros o ty s _ Ho H.
      apply Proofs.map_trans_respects_tables.ksort_obj_inv in H.
      apply Proofs.map_trans_respects_tables.lk_obj_out in H. destruct H as [Heq _].
      injection Heq as ->.
      apply Proofs.map_trans_respects_tables.ksort_obj_intro.
      apply fs_lk_obj_with_lits. apply Ho. left. reflexivity.
  Qed.
  Local Abbreviation tfF :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 row ygen row ygen Obj).
  Local Abbreviation tfap F t :=
    (Spec.base_transform.tf_apply row_dec ygen_dec F t).

  Lemma fs_assoc_map {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (f : K -> X) (l : list (K * Y)) k u :
    Spec.base_term_type.assoc_lookup dec k
      (map (fun p : K * Y => (fst p, f (fst p))) l) = Some u ->
    u = f k /\
    existsb (fun p : K * Y => if dec k (fst p) then true else false) l = true.
  Proof.
    induction l as [|[k' y] l IH];
      cbn [map fst existsb Spec.base_term_type.assoc_lookup]; [discriminate|].
    destruct (dec k k') as [->|Hne].
    - intro H. injection H as <-. split; reflexivity.
    - exact IH.
  Qed.

  Lemma fs_image (P1 P2 : pres) (F : tfF) :
    Spec.base_transform.tf_gens F =
      map (fun p : row * En2 => (fst p, Spec.base_term.t_gen (fst p)))
          (Spec.base_instance.inst_gens P1) ->
    Spec.base_instance.inst_gens P1 = Spec.base_instance.inst_gens P2 ->
    (forall y u s, ksort (syms P1) [] (Spec.base_term.t_sk y) = Some s ->
       Spec.base_transform.tf_sk_img ygen_dec F y = Some u ->
       ksort (syms P1) [] u = Some s /\ nok P2 u = true) ->
    forall (t t' : rtm) s, tfap F t = inl t' ->
      ksort (syms P1) [] t = Some s ->
      ksort (syms P1) [] t' = Some s /\ nok P2 t' = true.
  Proof.
    intros HF Hg Hski.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
      (fun t => forall t' s, tfap F t = inl t' ->
         ksort (syms P1) [] t = Some s ->
         ksort (syms P1) [] t' = Some s /\ nok P2 t' = true)
      _ _ _ _ _ _ _).
    - intros x t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      injection Ht as <-. split; [exact H | reflexivity].
    - intros f args IH t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [H1 H2]].
      match type of Ht with
      | (match ?G args with _ => _ end) = _ =>
          destruct (G args) as [ys|?] eqn:Hgo; [|discriminate]
      end.
      injection Ht as <-.
      enough (E : Forall2 (fun a x => ksort (syms P1) [] a = Some x) ys ss /\
                  forallb (fun u => nok P2 u) ys = true).
      { destruct E as [E1 E2]. rewrite fs_names_sym. split; [|exact E2].
        exact (Proofs.map_trans_respects_tables.ksort_sym_intro _ _ _ _ _ _ H1 E1). }
      clear H H1. revert ys ss Hgo H2.
      induction IH as [|a l Ha Hl IHl]; intros ys ss0 Hgo H2.
      + cbn in Hgo. injection Hgo as <-. inversion H2; subst.
        split; [constructor | reflexivity].
      + inversion H2 as [|? x ? ss' Hax Hl2]; subst.
        cbn beta iota fix in Hgo.
        destruct (tfap F a) as [b|?] eqn:Hb; [|discriminate].
        match type of Hgo with
        | (match ?G l with _ => _ end) = _ =>
            destruct (G l) as [bs|?] eqn:Hbs; [|discriminate]
        end.
        injection Hgo as <-.
        destruct (Ha b x eq_refl Hax) as [Hb1 Hb2].
        destruct (IHl bs ss' eq_refl Hl2) as [Hr1 Hr2].
        split; [constructor; assumption|].
        cbn [forallb]. rewrite Hb2, Hr2. reflexivity.
    - intros a u IH t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (tfap F u) as [b|?] eqn:Hb; [|discriminate]. injection Ht as <-.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s1 [H1 H2]].
      destruct (IH b s1 eq_refl H2) as [Hb1 Hb2].
      split; [|exact Hb2].
      exact (Proofs.map_trans_respects_tables.ksort_att_intro _ _ _ _ _ _ H1 Hb1).
    - intros k u IH t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (tfap F u) as [b|?] eqn:Hb; [|discriminate]. injection Ht as <-.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s1 [H1 H2]].
      destruct (IH b s1 eq_refl H2) as [Hb1 Hb2].
      split; [|exact Hb2].
      exact (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ _ _ H1 Hb1).
    - intros g t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      unfold Spec.base_transform.tf_gen_img in Ht. rewrite HF in Ht.
      destruct (Spec.base_term_type.assoc_lookup _ _ _) as [u|] eqn:Hu;
        [|discriminate].
      injection Ht as <-.
      apply fs_assoc_map in Hu. destruct Hu as [-> Hex].
      split; [exact H|]. cbn [esr_names_ok]. unfold esr_has_gen.
      rewrite <- Hg. exact Hex.
    - intros y t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (Spec.base_transform.tf_sk_img ygen_dec F y) as [u|] eqn:Hu;
        [|discriminate].
      injection Ht as <-. exact (Hski y u s H Hu).
    - intros o ty t' s Ht H. cbn [Spec.base_transform.tf_apply] in Ht.
      injection Ht as <-. split; [exact H | reflexivity].
  Qed.
End Transfer.

(* ------------------------------------------------------------------ *)
(* Part 4. The two runs; the step.                                     *)
(* ------------------------------------------------------------------ *)

(* Copied from Proofs/eval_simp_raw_iso.v (which cannot be imported
   here). *)
Lemma fs_ev_bind_ok_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  Spec.eval_inst.ev_bind r f = Spec.eval_inst.ev_ok b ->
  exists a, r = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
Proof.
  destruct r as [a | w]; cbn.
  - intro H. exists a. split; [reflexivity | exact H].
  - discriminate.
Qed.

Lemma fs_run_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q R o1 o2 :
  Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o1 ->
  Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
    = Spec.eval_inst.ev_ok o2 ->
  Spec.eval_inst.evo_talg o1 = A /\
  Spec.eval_inst.evo_talg o2 = Spec.base_talg_simplify.ts_talg R /\
  Spec.eval_inst.evo_ens o1 = Spec.eval_inst.evo_ens o2.
Proof.
  intros H1 H2.
  unfold Spec.eval_inst.eval_inst in H1.
  unfold Spec.eval_inst_simp.eval_inst_simp in H2.
  apply fs_ev_bind_ok_inv in H1 as (ens1 & E1 & H1).
  apply fs_ev_bind_ok_inv in H2 as (ens2 & E2 & H2).
  rewrite E2 in E1. injection E1 as <-.
  apply fs_ev_bind_ok_inv in H1 as (fks1 & _ & H1).
  apply fs_ev_bind_ok_inv in H1 as (atts1 & _ & H1).
  apply fs_ev_bind_ok_inv in H2 as (fks2 & _ & H2).
  apply fs_ev_bind_ok_inv in H2 as (atts2 & _ & H2).
  injection H1 as <-. injection H2 as <-.
  repeat split; reflexivity.
Qed.

Lemma step_fwd_sorts_from_img :
  step_fwd_img_names -> step_fwd_img_provable -> step_fwd_sorts.
Proof.
  intros Hn Hp. unfold step_fwd_sorts.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F.
  cbn zeta.
  intros H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_sorted H_fwd e l r He Hi.
  pose proof (Hn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F
    H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_fwd) as HN.
  pose proof (Hp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F
    H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_sorted H_fwd) as HP.
  cbn zeta in HN, HP.
  clear Hn Hp.
  destruct (fs_run_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ H_raw H_srun) as [HA [HR Hens]].
  set (P1 := Spec.eval_trans.eval_inst_pres Q o1 e1) in *.
  set (P2 := Spec.eval_trans.eval_inst_pres Q o2 e2) in *.
  assert (Hsch : Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2)
    by reflexivity.
  assert (Hg : Spec.base_instance.inst_gens P1 = Spec.base_instance.inst_gens P2).
  { subst P1 P2. unfold Spec.eval_trans.eval_inst_pres.
    cbn [Spec.base_instance.inst_gens].
    unfold Spec.eval_trans.eval_inst_gens. rewrite Hens. reflexivity. }
  assert (Hks1 : Spec.base_instance.inst_sks P1 = Spec.base_talg.talg_sks A).
  { subst P1. unfold Spec.eval_trans.eval_inst_pres.
    cbn [Spec.base_instance.inst_sks]. rewrite HA. reflexivity. }
  assert (Hks2 : Spec.base_instance.inst_sks P2 =
                 Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R)).
  { subst P2. unfold Spec.eval_trans.eval_inst_pres.
    cbn [Spec.base_instance.inst_sks]. rewrite HR. reflexivity. }
  destruct (fs_simplify_filter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H_simp) as [f Hf].
  assert (HF : Spec.base_transform.tf_gens F =
      map (fun p : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj * En2 =>
             (fst p, Spec.base_term.t_gen (fst p)))
          (Spec.base_instance.inst_gens P1)).
  { clear - H_fwd. unfold esr_fwd in H_fwd.
    match type of H_fwd with
    | (match ?X with _ => _ end) = _ => destruct X
    end; [|discriminate].
    injection H_fwd as <-. reflexivity. }
  (* nulls kept by the simplification keep their entries *)
  assert (Hk : forall y e0,
    esr_has_sk Att1_eq_dec Sk_eq_dec P2 y = true ->
    Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
      (Spec.base_term.h_sk _ _ _ _ _ _ _ y)
      (Spec.base_decide_free.kb_syms
         (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P1)))
      = Some e0 ->
    Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
      (Spec.base_term.h_sk _ _ _ _ _ _ _ y)
      (Spec.base_decide_free.kb_syms
         (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P2)))
      = Some e0).
  { intros y e0 Hhas Hl.
    rewrite fs_lk_sk_pres in Hl |- *. rewrite Hks1 in Hl. rewrite Hks2, Hf.
    rewrite fs_lk_sk_filter; [exact Hl|].
    unfold esr_has_sk in Hhas. rewrite Hks2, Hf in Hhas.
    apply existsb_exists in Hhas as [[y' ty] [Hin Hd]].
    apply filter_In in Hin as [_ Hfy]. cbn [fst] in Hd, Hfy.
    destruct (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec y y')
      as [->|]; [exact Hfy | discriminate]. }
  (* images of nulls: same sort, names declared in P2 *)
  assert (Hski : forall y u s,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
      En2_eq_dec
      (Spec.base_decide_free.kb_syms
         (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P1)))
      [] (Spec.base_term.t_sk y) = Some s ->
    Spec.base_transform.tf_sk_img
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) F y = Some u ->
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
      En2_eq_dec
      (Spec.base_decide_free.kb_syms
         (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P1)))
      [] u = Some s /\
    esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 u = true).
  { intros y u s Hs Hu. pose proof Hs as Hs0.
    cbn [Spec.base_decide_cong.kb_sort] in Hs.
    match type of Hs with
    | (match ?X with _ => _ end) = _ => destruct X as [e0|] eqn:El
    end; [|discriminate].
    rewrite fs_lk_sk_pres in El.
    apply Proofs.map_trans_respects_tables.lk_in in El.
    apply in_map_iff in El as [[y' ty] [Heq Hin]]. cbn [fst snd] in Heq.
    injection Heq as Hy' _. subst y'.
    pose proof (HP y ty u Hin Hu) as Hpv.
    apply Proofs.base_decide_sound.provable_well_sorted_proof in Hpv.
    destruct Hpv as [_ [s' [Hu1 Hy1]]].
    unfold Spec.base_decide_sound.sort_of,
      Spec.base_saturate_correct.col_theory in Hu1, Hy1.
    rewrite Hs0 in Hy1. injection Hy1 as <-.
    split; [exact Hu1 | exact (HN y u Hu)]. }
  pose proof (H_sorted e He) as Hpv.
  apply Proofs.base_decide_sound.provable_well_sorted_proof in Hpv.
  destruct Hpv as [_ [s [Hl Hr]]].
  unfold Spec.base_decide_sound.sort_of,
    Spec.base_saturate_correct.col_theory in Hl, Hr.
  unfold Spec.base_transform_check.tfc_images,
    Spec.base_transform_check.tfc_trans in Hi.
  destruct Hi as [Hil Hir].
  destruct (fs_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              P1 P2 F HF Hg Hski _ _ _ Hil Hl) as [Ml Nl].
  destruct (fs_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              P1 P2 F HF Hg Hski _ _ _ Hir Hr) as [Mr Nr].
  exists s.
  unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory.
  split.
  - apply (fs_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             P1 P2 _ Hsch Hg Hk); [exact Nl | | exact Ml].
    apply incl_appl, incl_refl.
  - apply (fs_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             P1 P2 _ Hsch Hg Hk); [exact Nr | | exact Mr].
    apply incl_appr, incl_refl.
Qed.
