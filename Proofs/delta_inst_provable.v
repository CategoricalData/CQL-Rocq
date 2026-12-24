(* Proofs for piece delta-inst-provable. Statements: Spec/delta_inst_provable.v.
   Both propositions proved: delta_inst_provable_incl_proof, delta_inst_provable_proof.
   Method: mutual induction on provable (pv_lift) lifting schema-theory
   derivations along col_sch_lift into the instance collage theory. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_instance Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct
  Spec.delta_inst_provable.
From CqlCoq Require Spec.base_mapping_eqs.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* Induction with `Forall P args` in the function-symbol case (copied from
   Proofs/base_term.v, term_induction_proof). *)
Definition term_induction_proof : term_induction :=
  fun V Ty Sym Fk Att Gen Sk Obj P Hvar Hsym Hatt Hfk Hgen Hsk Hobj =>
    fix F (t : term V Ty Sym Fk Att Gen Sk Obj) : P t :=
      match t as t0 return P t0 with
      | t_var _ _ _ _ _ _ _ _ x => Hvar x
      | t_sym _ _ _ _ _ _ _ _ f args =>
          Hsym f args
            ((fix G (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Forall P l :=
                match l as l0 return Forall P l0 with
                | [] => Forall_nil P
                | a :: l' => Forall_cons a (F a) (G l')
                end) args)
      | t_att _ _ _ _ _ _ _ _ a arg => Hatt a arg (F arg)
      | t_fk _ _ _ _ _ _ _ _ k arg => Hfk k arg (F arg)
      | t_gen _ _ _ _ _ _ _ _ g => Hgen g
      | t_sk _ _ _ _ _ _ _ _ s => Hsk s
      | t_obj _ _ _ _ _ _ _ _ o ty => Hobj o ty
      end.

(* A schema term is fixed by the lift to instance terms at Empty_set
   generators and labelled nulls (cf. Proofs/map_trans_respects_core.v,
   col_sch_lift_id). *)
Lemma col_sch_lift_id_proof :
  forall (V Ty Sym Fk Att Obj : Type) (t : sch_term V Ty Sym Fk Att Obj),
    col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t = t.
Proof.
  intros V Ty Sym Fk Att Obj.
  refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
    (fun t => col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t = t)
    _ _ _ _ _ _ _); intros; cbn; try reflexivity;
    try (rewrite H; reflexivity); try (destruct g); try (destruct s).
  f_equal. induction H as [|a l Ha _ IH]; [reflexivity|].
  cbn. rewrite Ha. f_equal. exact IH.
Qed.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Scheme pv_mut := Induction for provable Sort Prop
  with pa_mut := Induction for provable_args Sort Prop.

(* Same as tm_subst_sym of Proofs/base_decide_sound.v. *)
Lemma tm_subst_sym_gen : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
    (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) f
    (args : list (term V Ty Sym Fk Att Gen Sk Obj)),
  tm_subst sigma (t_sym f args) = t_sym f (map (tm_subst sigma) args).
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj sigma f args. cbn [tm_subst]. f_equal.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic lookups (aok, ksort_sym copied from Proofs/base_decide_sound.v). *)
(* ------------------------------------------------------------------ *)

Section Sg.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation srteqb := (srt_eqb Tyd End).

  Definition isobj (h : hd) : bool :=
    match h with h_obj _ _ => true | _ => false end.

  Lemma head_eqb_isobj : forall h h', heqb h h' = true -> isobj h = isobj h'.
  Proof.
    intros [f|k|a|g|s|o ty] [f'|k'|a'|g'|s'|o' ty'] H; cbn in H |- *;
      first [reflexivity | discriminate].
  Qed.

  Lemma lk_app_some : forall (l l' : list (hd * (list srt * srt))) h e,
    symlook h l = Some e -> symlook h (l ++ l') = Some e.
  Proof.
    induction l as [|[h0 e0] l IH]; intros l' h e H; [discriminate|].
    cbn in H |- *. destruct (heqb h h0); [exact H|exact (IH _ _ _ H)].
  Qed.

  Lemma lk_app_none : forall (l l' : list (hd * (list srt * srt))) h,
    symlook h l = None -> symlook h (l ++ l') = symlook h l'.
  Proof.
    induction l as [|[h0 e0] l IH]; intros l' h H; [reflexivity|].
    cbn in H |- *. destruct (heqb h h0); [discriminate|exact (IH _ _ H)].
  Qed.

  Lemma lk_some_in : forall (l : list (hd * (list srt * srt))) h e,
    symlook h l = Some e -> exists h', In (h', e) l /\ heqb h h' = true.
  Proof.
    induction l as [|[h0 e0] l IH]; intros h e H; [discriminate|].
    cbn in H. destruct (heqb h h0) eqn:E.
    - injection H as <-. exists h0. split; [left; reflexivity | exact E].
    - destruct (IH _ _ H) as [h' [Hi Hh]]. exists h'.
      split; [right; exact Hi | exact Hh].
  Qed.

  Lemma lk_none_obj : forall (l : list (hd * (list srt * srt))) h,
    (forall x, In x l -> isobj (fst x) = true) -> isobj h = false ->
    symlook h l = None.
  Proof.
    induction l as [|[h0 e0] l IH]; intros h H Hh; [reflexivity|].
    cbn. destruct (heqb h h0) eqn:E.
    - apply head_eqb_isobj in E. rewrite Hh in E.
      specialize (H (h0, e0) (or_introl eq_refl)). cbn in H.
      rewrite H in E. discriminate.
    - apply IH; [intros x Hx; apply H; right; exact Hx | exact Hh].
  Qed.

  Fixpoint aok (syms : list (hd * (list srt * srt))) (c : dp_ctx V Ty En)
      (ts : list tm) (ss : list srt) : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match ksort syms c u with
        | Some s' => srteqb s s' && aok syms c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma ksort_sym : forall syms c f (args : list tm),
    ksort syms c (t_sym f args) =
    match symlook (h_sym f) syms with
    | Some (ss, r) => if aok syms c args ss then Some r else None
    | None => None
    end.
  Proof.
    intros syms c f args. cbn [kb_sort].
    destruct (symlook (h_sym f) syms) as [[ss r]|]; [|reflexivity].
    match goal with |- (if ?a then _ else _) = (if ?b then _ else _) =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    revert ss. induction args as [|u args IH]; intros [|s0 ss]; cbn; try reflexivity.
    destruct (ksort syms c u); [|reflexivity]. rewrite IH. reflexivity.
  Qed.

End Sg.

(* ------------------------------------------------------------------ *)
(* Facts about the lifts, by induction on terms.                       *)
(* ------------------------------------------------------------------ *)

Lemma lift_objs : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
    (t : sch_term V Ty Sym Fk Att Obj),
  term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t) = term_objs t.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj.
  refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
    (fun t => term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t) = term_objs t)
    _ _ _ _ _ _ _); intros; cbn; try reflexivity;
    try (rewrite H; reflexivity); try (destruct g); try (destruct s).
  induction H as [|a l Ha _ IH]; [reflexivity|].
  cbn. rewrite Ha, IH. reflexivity.
Qed.

Lemma ts_lift_objs : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
    (t : ts_term V Ty Sym Obj),
  term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
  = term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Empty_set)
                           (Sk := Empty_set) t).
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun t => term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
      = term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Empty_set)
                           (Sk := Empty_set) t))
    _ _ _ _ _ _ _); intros; cbn; try reflexivity;
    try (destruct a); try (destruct k); try (destruct g); try (destruct s).
  induction H as [|a l Ha _ IH]; [reflexivity|].
  cbn. rewrite Ha, IH. reflexivity.
Qed.

Lemma lift_ts_lift : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
    (t : ts_term V Ty Sym Obj),
  col_sch_lift (Gen := Gen) (Sk := Sk)
    (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Empty_set) (Sk := Empty_set) t)
  = col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun t => col_sch_lift (Gen := Gen) (Sk := Sk)
        (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Empty_set) (Sk := Empty_set) t)
      = col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
    _ _ _ _ _ _ _); intros; cbn; try reflexivity;
    try (destruct a); try (destruct k); try (destruct g); try (destruct s).
  f_equal. rewrite map_map.
  apply map_ext_in. intros a Ha. rewrite Forall_forall in H. exact (H a Ha).
Qed.

Lemma lift_subst : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
    (sigma : V -> sch_term V Ty Sym Fk Att Obj) (t : sch_term V Ty Sym Fk Att Obj),
  col_sch_lift (Gen := Gen) (Sk := Sk) (tm_subst sigma t)
  = tm_subst (fun x => col_sch_lift (Gen := Gen) (Sk := Sk) (sigma x))
             (col_sch_lift (Gen := Gen) (Sk := Sk) t).
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj sigma.
  refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
    (fun t => col_sch_lift (Gen := Gen) (Sk := Sk) (tm_subst sigma t)
      = tm_subst (fun x => col_sch_lift (Gen := Gen) (Sk := Sk) (sigma x))
             (col_sch_lift (Gen := Gen) (Sk := Sk) t))
    _ _ _ _ _ _ _); intros; try reflexivity;
    try (destruct g); try (destruct s).
  - rewrite tm_subst_sym_gen. cbn [col_sch_lift]. rewrite tm_subst_sym_gen.
    f_equal. rewrite !map_map. apply map_ext_in.
    intros a Ha. rewrite Forall_forall in H. exact (H a Ha).
  - cbn [tm_subst col_sch_lift]. rewrite H. reflexivity.
  - cbn [tm_subst col_sch_lift]. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Moving provability along the lift.                                  *)
(* ------------------------------------------------------------------ *)

Section Main.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tmE := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation tmG := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hdE := (head Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation hdG := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation lft := (col_sch_lift (Gen := Gen) (Sk := Sk)).
  Local Abbreviation heqbE :=
    (head_eqb Ty Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd E0 E0 Objd).
  Local Abbreviation heqbG :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation lkE :=
    (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd E0 E0 Objd).
  Local Abbreviation lkG :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksE := (kb_sort Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Abbreviation ksG := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation aokE :=
    (aok V Ty En Sym Fk Att Empty_set Empty_set Obj Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Abbreviation aokG :=
    (aok V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation pvE := (provable Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Abbreviation pvG := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation paG := (provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Definition hl (h : hdE) : hdG :=
    match h with
    | h_sym f => h_sym f
    | h_fk k => h_fk k
    | h_att a => h_att a
    | h_gen g => match g with end
    | h_sk s => match s with end
    | h_obj o ty => h_obj o ty
    end.

  Definition mle (l : list (hdE * (list srt * srt))) : list (hdG * (list srt * srt)) :=
    map (fun e => (hl (fst e), snd e)) l.

  Lemma head_eqb_hl : forall h h', heqbG (hl h) (hl h') = heqbE h h'.
  Proof.
    intros h h'. destruct h, h';
      try (match goal with g : Empty_set |- _ => destruct g end); reflexivity.
  Qed.

  Lemma isobj_hl : forall h, isobj Ty Sym Fk Att Gen Sk Obj (hl h)
                           = isobj Ty Sym Fk Att Empty_set Empty_set Obj h.
  Proof.
    intros h. destruct h;
      try (match goal with g : Empty_set |- _ => destruct g end); reflexivity.
  Qed.

  Lemma lk_map : forall l h, lkG (hl h) (mle l) = lkE h l.
  Proof.
    induction l as [|[h0 e0] l IH]; intro h; [reflexivity|].
    unfold mle in *. cbn [map sym_lookup fst snd].
    rewrite head_eqb_hl. destruct (heqbE h h0); [reflexivity | exact (IH h)].
  Qed.

  Lemma aok_lift : forall (l1 : list (hdE * (list srt * srt)))
      (l2 : list (hdG * (list srt * srt))) c (args : list tmE),
    Forall (fun t => forall c s, ksE l1 c t = Some s ->
                                 ksG l2 c (lft t) = Some s) args ->
    forall ss, aokE l1 c args ss = true -> aokG l2 c (map lft args) ss = true.
  Proof.
    intros l1 l2 c args H. induction H as [|u args Hu _ IH]; intros ss Ha.
    - destruct ss; cbn in Ha |- *; [reflexivity | discriminate].
    - destruct ss as [|s0 ss]; [discriminate|]. cbn in Ha |- *.
      destruct (ksE l1 c u) as [s'|] eqn:E; [|discriminate].
      rewrite (Hu _ _ E). apply andb_prop in Ha as [H1 H2]. rewrite H1.
      cbn. exact (IH _ H2).
  Qed.

  Lemma sort_lift : forall (l1 : list (hdE * (list srt * srt)))
      (l2 : list (hdG * (list srt * srt))),
    (forall h e, lkE h l1 = Some e -> lkG (hl h) l2 = Some e) ->
    forall (t : tmE) c s, ksE l1 c t = Some s -> ksG l2 c (lft t) = Some s.
  Proof.
    intros l1 l2 HM.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall c s, ksE l1 c t = Some s -> ksG l2 c (lft t) = Some s)
      _ _ _ _ _ _ _); intros.
    - exact H.
    - rewrite ksort_sym in H0. cbn [col_sch_lift]. rewrite ksort_sym.
      destruct (lkE (h_sym f) l1) as [[ss r]|] eqn:E1; [|discriminate].
      pose proof (HM _ _ E1) as H1. cbn [hl] in H1. rewrite H1.
      destruct (aokE l1 c args ss) eqn:Ea; [|discriminate].
      rewrite (aok_lift l1 l2 c args (Forall_impl _ (fun t Ht => Ht) H) ss Ea).
      exact H0.
    - cbn in H0 |- *.
      destruct (lkE (h_att a) l1) as [[ss r]|] eqn:E1; [|discriminate].
      destruct ss as [|s0 [|s1 ss']]; try discriminate.
      pose proof (HM _ _ E1) as H1. cbn [hl] in H1. rewrite H1.
      destruct (ksE l1 c arg) as [s'|] eqn:E2; [|discriminate].
      rewrite (H _ _ E2). exact H0.
    - cbn in H0 |- *.
      destruct (lkE (h_fk k) l1) as [[ss r]|] eqn:E1; [|discriminate].
      destruct ss as [|s0 [|s1 ss']]; try discriminate.
      pose proof (HM _ _ E1) as H1. cbn [hl] in H1. rewrite H1.
      destruct (ksE l1 c arg) as [s'|] eqn:E2; [|discriminate].
      rewrite (H _ _ E2). exact H0.
    - destruct g.
    - destruct s.
    - cbn in H |- *.
      destruct (lkE (h_obj o ty) l1) as [[ss r]|] eqn:E1; [|discriminate].
      destruct ss as [|s0 ss']; try discriminate.
      pose proof (HM _ _ E1) as H1. cbn [hl] in H1. rewrite H1.
      exact H.
  Qed.

  Lemma pv_lift : forall (th1 : kb_theory V Ty En Sym Fk Att Empty_set Empty_set Obj)
      (th2 : kb_theory V Ty En Sym Fk Att Gen Sk Obj) c (t u : tmE),
    pvE th1 c t u ->
    (forall h e, lkE h (kb_syms th1) = Some e -> lkG (hl h) (kb_syms th2) = Some e) ->
    (forall s, In s (kb_tys th1) -> In s (kb_tys th2)) ->
    (forall c l r, In (c, l, r) (kb_eqs th1) -> In (c, lft l, lft r) (kb_eqs th2)) ->
    pvG th2 c (lft t) (lft u).
  Proof.
    intros th1 th2 c t u H HM HT HE.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2 | c l r s Hin Hd Hl Hr
                   | c f ts us s Hd _ IH Hl Hr | c a u u' s _ IH Hl Hr | c k u u' s _ IH Hl Hr
                   | gamma theta t t' sigma _ IH Hd Hm | c | c t u ts us _ IH _ IH0]
      using pv_mut with (P0 := fun c ts us _ => paG th2 c (map lft ts) (map lft us)).
    - eapply pv_refl; [intros x s0 Hin; apply HT; exact (Hd x s0 Hin)
                      | exact (sort_lift _ _ HM _ _ _ Hs)].
    - eapply pv_symm; exact IH.
    - eapply pv_trans; [exact IH1 | exact IH2].
    - eapply pv_ax; [apply HE; exact Hin
                    | intros x s0 Hin'; apply HT; exact (Hd x s0 Hin')
                    | exact (sort_lift _ _ HM _ _ _ Hl)
                    | exact (sort_lift _ _ HM _ _ _ Hr)].
    - cbn [col_sch_lift]. eapply pv_sym;
        [intros x s0 Hin'; apply HT; exact (Hd x s0 Hin') | exact IH
        | exact (sort_lift _ _ HM _ _ _ Hl) | exact (sort_lift _ _ HM _ _ _ Hr)].
    - cbn [col_sch_lift]. eapply pv_att;
        [exact IH | exact (sort_lift _ _ HM _ _ _ Hl) | exact (sort_lift _ _ HM _ _ _ Hr)].
    - cbn [col_sch_lift]. eapply pv_fk;
        [exact IH | exact (sort_lift _ _ HM _ _ _ Hl) | exact (sort_lift _ _ HM _ _ _ Hr)].
    - rewrite !lift_subst. eapply pv_subst;
        [exact IH | intros x s0 Hin'; apply HT; exact (Hd x s0 Hin') |].
      intros x s0 Hs0. exact (sort_lift _ _ HM _ _ _ (Hm x s0 Hs0)).
    - apply pa_nil.
    - cbn [map]. apply pa_cons; [exact IH | exact IH0].
  Qed.

End Main.


Arguments isobj {Ty Sym Fk Att Gen Sk Obj} h.
Arguments head_eqb_isobj {Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} h h' _.
Arguments lk_app_some {Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} l l' h e _.
Arguments lk_app_none {Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} l l' h _.
Arguments lk_some_in {Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} l h e _.
Arguments lk_none_obj {Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} l h _ _.
Arguments hl {Ty Sym Fk Att Gen Sk Obj} h.
Arguments mle {Ty En Sym Fk Att Gen Sk Obj} l.
Arguments lk_map {Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd} l h.
Arguments isobj_hl {Ty Sym Fk Att Gen Sk Obj} h.

(* ------------------------------------------------------------------ *)
(* The collages: the schema's theory sits inside the instance's.       *)
(* ------------------------------------------------------------------ *)

Section Glue.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation lft := (col_sch_lift (Gen := Gen) (Sk := Sk)).
  Local Abbreviation lkE :=
    (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd E0 E0 Objd).
  Local Abbreviation lkG :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation CE := (sch_collage (Gen := Empty_set) (Sk := Empty_set)
                              (V := V) (Ty := Ty) (En := En) (Sym := Sym)
                              (Fk := Fk) (Att := Att) (Obj := Obj)).
  Local Abbreviation CG := (sch_collage (Gen := Gen) (Sk := Sk)
                              (V := V) (Ty := Ty) (En := En) (Sym := Sym)
                              (Fk := Fk) (Att := Att) (Obj := Obj)).
  Local Abbreviation objf := (fun p : Obj * Ty => (h_obj (fst p) (snd p), ([] : list srt, inl (snd p) : srt))).
  Local Abbreviation eqf := (fun e : col_eq V Ty En Sym Fk Att _ _ Obj => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e)).

  Lemma eqo_sch : forall (l : list (sch_eq V Ty En Sym Fk Att Obj)),
    flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
      (map (sch_eq_to_col (Gen := Gen) (Sk := Sk)) l)
    = flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
      (map (sch_eq_to_col (Gen := Empty_set) (Sk := Empty_set)) l).
  Proof.
    induction l as [|e l IH]; [reflexivity|].
    cbn [map flat_map]. rewrite IH. f_equal.
    unfold sch_eq_to_col; cbn [ceq_lhs ceq_rhs].
    rewrite !lift_objs. reflexivity.
  Qed.

  Lemma eqo_ts : forall (l : list (ts_eq V Ty Sym Obj)),
    flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
      (map (ts_eq_to_col (En := En) (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk)) l)
    = flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
      (map (ts_eq_to_col (En := En) (Fk := Fk) (Att := Att) (Gen := Empty_set) (Sk := Empty_set)) l).
  Proof.
    induction l as [|e l IH]; [reflexivity|].
    cbn [map flat_map]. rewrite IH. f_equal.
    unfold ts_eq_to_col; cbn [ceq_lhs ceq_rhs].
    rewrite (ts_lift_objs _ _ _ _ _ Gen Sk _ (ts_eq_lhs e)),
      (ts_lift_objs _ _ _ _ _ Gen Sk _ (ts_eq_rhs e)). reflexivity.
  Qed.

  Lemma obj_sch : forall S : schema V Ty En Sym Fk Att Obj,
    kb_obj_entries (CG S) = mle (kb_obj_entries (CE S)).
  Proof.
    intros S. unfold kb_obj_entries, mle. cbn [sch_collage col_eqs].
    rewrite !flat_map_app, eqo_sch, eqo_ts. rewrite map_map. reflexivity.
  Qed.

  Lemma obj_inst : forall I : inst_pres V Ty En Sym Fk Att Gen Sk Obj,
    exists X : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt)),
      kb_obj_entries (inst_collage I) = kb_obj_entries (CG (inst_sch I)) ++ X
      /\ forall x, In x X -> isobj (fst x) = true.
  Proof.
    intros I.
    exists (map objf (flat_map (fun e : col_eq V Ty En Sym Fk Att Gen Sk Obj =>
                                  term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
                         (map inst_eq_to_col (inst_eqs I)))).
    split.
    - unfold kb_obj_entries. cbn [inst_collage col_eqs].
      rewrite flat_map_app, map_app. reflexivity.
    - intros x Hx. rewrite in_map_iff in Hx. destruct Hx as [y [<- _]]. reflexivity.
  Qed.


  Lemma lk_core : forall (A B : list (head Ty Sym Fk Att Empty_set Empty_set Obj * (list srt * srt)))
      (X Z : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))),
    (forall x, In x B -> isobj (fst x) = false) ->
    (forall x, In x X -> isobj (fst x) = true) ->
    forall h e, lkE h (A ++ B) = Some e ->
      lkG (hl h) ((mle A ++ X) ++ (mle B ++ Z)) = Some e.
  Proof.
    intros A B X Z HB HX h e H.
    destruct (lkE h A) as [e0|] eqn:E1.
    - rewrite (lk_app_some A B h e0 E1) in H.
      injection H as <-. rewrite <- app_assoc. apply lk_app_some.
      rewrite lk_map. exact E1.
    - rewrite (lk_app_none A B h E1) in H.
      destruct (lk_some_in B h e H) as [h' [Hi Hh]].
      assert (Hob : isobj h = false).
      { rewrite (head_eqb_isobj h h' Hh). exact (HB _ Hi). }
      rewrite <- app_assoc.
      rewrite (lk_app_none (mle A) _ _ (eq_trans (lk_map A h) E1)).
      rewrite (lk_app_none X _ _
                 (lk_none_obj X _ HX (eq_trans (isobj_hl h) Hob))).
      apply lk_app_some. rewrite lk_map. exact H.
  Qed.

  Local Abbreviation BE := (fun S : schema V Ty En Sym Fk Att Obj =>
    kb_sym_entries (CE S) ++ kb_fk_entries (CE S) ++ kb_att_entries (CE S)).

  Lemma syms_E : forall S : schema V Ty En Sym Fk Att Obj,
    kb_syms_of (CE S) = kb_obj_entries (CE S) ++ BE S.
  Proof.
    intros S. unfold kb_syms_of.
    cbn [kb_gen_entries kb_sk_entries sch_collage col_gens col_sks map].
    repeat rewrite app_nil_r. reflexivity.
  Qed.

  Lemma BE_nonobj : forall (S : schema V Ty En Sym Fk Att Obj) x,
    In x (BE S) -> isobj (fst x) = false.
  Proof.
    intros S x Hx. unfold kb_sym_entries, kb_fk_entries, kb_att_entries in Hx.
    rewrite !in_app_iff, !in_map_iff in Hx.
    destruct Hx as [[y [<- _]]|[[y [<- _]]|[y [<- _]]]]; reflexivity.
  Qed.

  Lemma BGM : forall S : schema V Ty En Sym Fk Att Obj,
    kb_sym_entries (CG S) ++ kb_fk_entries (CG S) ++ kb_att_entries (CG S)
    = mle (BE S).
  Proof.
    intros S. unfold mle, kb_sym_entries, kb_fk_entries, kb_att_entries.
    cbv beta. rewrite !map_app, !map_map. reflexivity.
  Qed.

  Lemma syms_I : forall I : inst_pres V Ty En Sym Fk Att Gen Sk Obj,
    exists (X Z : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))),
      kb_syms_of (inst_collage I)
      = (kb_obj_entries (CG (inst_sch I)) ++ X)
        ++ ((kb_sym_entries (CG (inst_sch I)) ++ kb_fk_entries (CG (inst_sch I))
             ++ kb_att_entries (CG (inst_sch I))) ++ Z)
      /\ forall x, In x X -> isobj (fst x) = true.
  Proof.
    intros I. destruct (obj_inst I) as [X [HX HXo]].
    exists X, (kb_gen_entries (inst_collage I) ++ kb_sk_entries (inst_collage I)).
    split; [|exact HXo].
    unfold kb_syms_of. rewrite HX.
    repeat rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma syms_mono : forall (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) h e,
    lkE h (kb_syms_of (CE (inst_sch I))) = Some e ->
    lkG (hl h) (kb_syms_of (inst_collage I)) = Some e.
  Proof.
    intros I h e H. destruct (syms_I I) as [X [Z [HI HX]]].
    rewrite HI, obj_sch, BGM. rewrite syms_E in H.
    exact (lk_core _ _ X Z (BE_nonobj _) HX h e H).
  Qed.

  Lemma eqs_lift : forall (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) c l r,
    In (c, l, r) (kb_eqs (col_to_kb (CE (inst_sch I)))) ->
    In (c, lft l, lft r) (kb_eqs (col_theory (inst_collage I))).
  Proof.
    intros I c l r H. unfold col_theory. cbn [col_to_kb kb_eqs] in H |- *.
    rewrite in_map_iff in H |- *. destruct H as [e [He Hin]].
    cbn [sch_collage col_eqs] in Hin. rewrite in_app_iff, !in_map_iff in Hin.
    destruct Hin as [[se [<- Hse]] | [te [<- Hte]]].
    - exists (sch_eq_to_col (Gen := Gen) (Sk := Sk) se). split.
      + unfold col_eq_to_kb, sch_eq_to_col in He |- *. cbn in He |- *.
        injection He as H1 H2 H3. subst.
        rewrite !col_sch_lift_id_proof. reflexivity.
      + cbn [inst_collage col_eqs sch_collage]. rewrite in_app_iff. left.
        rewrite in_app_iff. left. apply in_map. exact Hse.
    - exists (ts_eq_to_col (Gen := Gen) (Sk := Sk) te). split.
      + unfold col_eq_to_kb, ts_eq_to_col in He |- *. cbn in He |- *.
        injection He as H1 H2 H3. subst.
        rewrite !lift_ts_lift. reflexivity.
      + cbn [inst_collage col_eqs sch_collage]. rewrite in_app_iff. left.
        rewrite in_app_iff. right. apply in_map. exact Hte.
  Qed.

End Glue.

Lemma delta_inst_provable_incl_proof : delta_inst_provable_incl.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    T I c l r Hsch H.
  subst T.
  eapply pv_lift; [exact H | | | ].
  - intros h e He. eapply syms_mono. exact He.
  - intros s Hs. exact Hs.
  - intros c0 l0 r0 Hin. eapply eqs_lift. exact Hin.
Qed.

Lemma delta_inst_provable_proof : delta_inst_provable.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    T I c l r sigma Hsch H Hm.
  pose proof (delta_inst_provable_incl_proof V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd End T I c l r Hsch H) as H1.
  unfold pres_provable.
  eapply pv_subst; [exact H1 | | exact Hm].
  intros x s Hin. destruct Hin.
Qed.
