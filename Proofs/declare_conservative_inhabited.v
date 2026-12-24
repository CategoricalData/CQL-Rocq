(* Proofs for piece declare-conservative-inhabited
   (Spec/declare_conservative_inhabited.v).

   All three propositions are proved, with no axioms.
   dci_one_step_proof (below) proves the one-value step; dci_reduce
   lifts it to a list; the th_with and eq_with forms come from the
   level-1 result through dci_gen, dm_pu_th and dm_pd_provable.

   dci_one_step, the plan followed. For one extra value (o, ty) with a
   closed witness w of sort ty in the smaller theory Z, and u, v sorted
   in Z, a derivation of u = v in col_theory (pi_declare Z [(o,ty)]) gives
   one in col_theory Z. Plan: let h replace t_obj o ty by w when
   (h_obj o ty, ([], inl ty)) is not in the table of col_theory Z, and
   leave every other term alone. Then by induction on provable:
     key lemma: sort_of Big c t = Some s -> sort_of Small c (h t) = Some s
       (kb_sort: var by ctx_lookup; sym/att/fk by the same table entry,
        since pi_declare only adds h_obj entries; obj by the entry;
        closed w is context-independent);
     pv_refl, pv_symm, pv_trans: direct;
     pv_ax: equations of Z mention only objects already in Z's table
       (kb_obj_entries), so h is the identity on them; the pi_declare
       equations o = o become w = w, by pv_refl;
     pv_sym, pv_att, pv_fk: IH and the key lemma;
     pv_subst: h commutes with tm_subst (w has no variables), and the
       context morphism condition transfers by the key lemma.
   Lookups: Spec.base_decide_cong.kb_sort, Spec.base_collage.kb_syms_of,
   kb_obj_entries, Spec.pi_inst.pi_declare (pi_declare adds equations
   o = o with empty context, so kb_syms gains the h_obj entries). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_sound Spec.base_collage Spec.base_saturate_correct
  Spec.base_instance Spec.pi_inst Spec.pi_universal Spec.declare_monotone
  Spec.declare_conservative_inhabited.
From CqlCoq Require Import Spec.base_decide_cong Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.declare_monotone Proofs.base_term
  Proofs.base_decide_sound Proofs.map_trans_respects_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Reduce.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}
          {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}
          {Symd : forall x y : Sym, {x = y} + {x <> y}}
          {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}
          {Attd : forall x y : Att, {x = y} + {x <> y}}
          {Gend : forall x y : Gen, {x = y} + {x <> y}}
          {Skd  : forall x y : Sk,  {x = y} + {x <> y}}
          {Objd : forall x y : Obj, {x = y} + {x <> y}}
          {Endd : forall x y : En,  {x = y} + {x <> y}}.

  Local Notation SO := (Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Notation PV := (Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Notation DI := (Spec.declare_conservative_inhabited.dci_inhabited Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Notation DA := (Spec.declare_conservative_inhabited.dci_all_inhabited Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Notation CT := Spec.base_saturate_correct.col_theory.
  Local Notation PD := Spec.pi_inst.pi_declare.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ksort := (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Abbreviation symlook :=
    (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation hobj := (Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation heqb :=
    (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  (* ---- the replacement map ---- *)
  Section HMap.
    Variable rep : Obj -> Ty -> bool.
    Variable w : tm.

    Fixpoint hmap (t : tm) : tm :=
      match t with
      | t_var x => t_var x
      | t_sym f args =>
          t_sym f ((fix go (ts : list tm) : list tm :=
                      match ts with
                      | [] => []
                      | u :: ts' => hmap u :: go ts'
                      end) args)
      | t_att a u => t_att a (hmap u)
      | t_fk k u => t_fk k (hmap u)
      | t_gen g => t_gen g
      | t_sk s => t_sk s
      | t_obj o ty => if rep o ty then w else t_obj o ty
      end.

    Lemma hmap_sym : forall (f : Sym) (args : list tm), hmap (t_sym f args) = t_sym f (map hmap args).
    Proof.
      intros f args. reflexivity.
    Qed.

    Lemma tm_subst_sym : forall (sigma : V -> tm) (f : Sym) (args : list tm),
      Spec.base_decide_sound.tm_subst sigma (t_sym f args)
      = t_sym f (map (Spec.base_decide_sound.tm_subst sigma) args).
    Proof.
      intros sigma f args. reflexivity.
    Qed.

    Lemma hmap_id : forall t,
      (forall o ty, In (o, ty) (Spec.base_collage.term_objs t) -> rep o ty = false) ->
      hmap t = t.
    Proof.
      refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
        (fun t => (forall o ty, In (o, ty) (Spec.base_collage.term_objs t) -> rep o ty = false) ->
                  hmap t = t) _ _ _ _ _ _ _).
      - intros x _. reflexivity.
      - intros f args HF Ho. rewrite hmap_sym. f_equal.
        cbn [Spec.base_collage.term_objs] in Ho.
        induction HF as [|a l Ha Hl IH]; [reflexivity|].
        cbn. f_equal.
        + apply Ha. intros o ty Hin. apply Ho. apply in_or_app. left. exact Hin.
        + apply IH. intros o ty Hin. apply Ho. apply in_or_app. right. exact Hin.
      - intros a u IH Ho. cbn [hmap]. f_equal. apply IH. exact Ho.
      - intros k u IH Ho. cbn [hmap]. f_equal. apply IH. exact Ho.
      - intros g _. reflexivity.
      - intros s _. reflexivity.
      - intros o ty Ho. cbn [hmap]. rewrite (Ho o ty (or_introl eq_refl)). reflexivity.
    Qed.

    Lemma hmap_subst :
      (forall sigma : V -> tm, Spec.base_decide_sound.tm_subst sigma w = w) ->
      forall (sigma : V -> tm) (t : tm),
        hmap (Spec.base_decide_sound.tm_subst sigma t)
        = Spec.base_decide_sound.tm_subst (fun x => hmap (sigma x)) (hmap t).
    Proof.
      intros Hw sigma.
      refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
        (fun t => hmap (Spec.base_decide_sound.tm_subst sigma t)
          = Spec.base_decide_sound.tm_subst (fun x => hmap (sigma x)) (hmap t)) _ _ _ _ _ _ _).
      - intros x. reflexivity.
      - intros f args HF. rewrite tm_subst_sym, hmap_sym, hmap_sym, tm_subst_sym.
        f_equal. rewrite map_map.
        induction HF as [|a l Ha Hl IH]; [reflexivity|].
        cbn. f_equal; assumption.
      - intros a u IH. cbn [Spec.base_decide_sound.tm_subst hmap]. f_equal. exact IH.
      - intros k u IH. cbn [Spec.base_decide_sound.tm_subst hmap]. f_equal. exact IH.
      - intros g. reflexivity.
      - intros s. reflexivity.
      - intros o ty. cbn [Spec.base_decide_sound.tm_subst].
        destruct (rep o ty) eqn:E; cbn [hmap]; rewrite E; [symmetry; apply Hw | reflexivity].
    Qed.

    Lemma hmap_sort : forall (syms1 syms2 : list (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))),
      (forall h e, (forall o ty, heqb h (hobj o ty) = false) ->
         symlook h syms1 = Some e -> symlook h syms2 = Some e) ->
      (forall o ty s, symlook (hobj o ty) syms1 = Some ([], s) -> rep o ty = false ->
         symlook (hobj o ty) syms2 = Some ([], s)) ->
      (forall c o ty s, symlook (hobj o ty) syms1 = Some ([], s) -> rep o ty = true ->
         ksort syms2 c w = Some s) ->
      forall c t s, ksort syms1 c t = Some s -> ksort syms2 c (hmap t) = Some s.
    Proof.
      intros syms1 syms2 Hm Ho Hr c.
      refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
        (fun t => forall s, ksort syms1 c t = Some s -> ksort syms2 c (hmap t) = Some s)
        _ _ _ _ _ _ _).
      - intros x s H. exact H.
      - intros f args HF s H. rewrite hmap_sym.
        destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
        apply (ksort_sym_intro _ _ _ _ ss); [apply Hm; [intros; reflexivity | exact H1]|].
        clear H1 H. revert ss H2.
        induction HF as [|a l Ha Hl IHl]; intros ss0 H2; inversion H2; subst;
          cbn; constructor; [apply Ha; assumption | apply IHl; assumption].
      - intros a u IHt s H.
        destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
        cbn [hmap]. apply (ksort_att_intro _ _ _ _ s1);
          [apply Hm; [intros; reflexivity | exact H1] | apply IHt, H2].
      - intros k u IHt s H.
        destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
        cbn [hmap]. apply (ksort_fk_intro _ _ _ _ s1);
          [apply Hm; [intros; reflexivity | exact H1] | apply IHt, H2].
      - intros g s H. cbn in H.
        destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
        cbn [hmap kb_sort]. rewrite (Hm (h_gen Ty Sym Fk Att Gen Sk Obj g) _ (fun _ _ => eq_refl) E). exact H.
      - intros g s H. cbn in H.
        destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
        cbn [hmap kb_sort]. rewrite (Hm (h_sk Ty Sym Fk Att Gen Sk Obj g) _ (fun _ _ => eq_refl) E). exact H.
      - intros o ty s H. apply ksort_obj_inv in H. cbn [hmap].
        destruct (rep o ty) eqn:E.
        + exact (Hr c o ty s H E).
        + apply ksort_obj_intro. exact (Ho o ty s H E).
    Qed.
  End HMap.

  (* Closed terms: no variables, sort independent of the context. *)
  Lemma closed_subst : forall (syms : list (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))) (w : tm) (s : srt),
    ksort syms [] w = Some s ->
    forall sigma : V -> tm, Spec.base_decide_sound.tm_subst sigma w = w.
  Proof.
    intros syms.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms [] t = Some s ->
         forall sigma, Spec.base_decide_sound.tm_subst sigma t = t) _ _ _ _ _ _ _).
    - intros x s H. cbn in H. discriminate.
    - intros f args HF s H sigma.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [_ H2]].
      rewrite tm_subst_sym. f_equal. clear H. revert ss H2.
      induction HF as [|a l Ha Hl IHl]; intros ss0 H2;
        inversion H2 as [|x y l' ss' H3 H5]; subst; [reflexivity|].
      cbn. f_equal; [exact (Ha _ H3 sigma) | exact (IHl _ H5)].
    - intros a u IH s H sigma.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [_ H2]].
      cbn [Spec.base_decide_sound.tm_subst]. f_equal. eapply IH; eassumption.
    - intros k u IH s H sigma.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [_ H2]].
      cbn [Spec.base_decide_sound.tm_subst]. f_equal. eapply IH; eassumption.
    - intros g _ _ sigma. reflexivity.
    - intros g _ _ sigma. reflexivity.
    - intros o ty _ _ sigma. reflexivity.
  Qed.

  Lemma closed_ctx : forall (syms : list (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))) (w : tm) (s : srt),
    ksort syms [] w = Some s -> forall c, ksort syms c w = Some s.
  Proof.
    intros syms.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms [] t = Some s -> forall c, ksort syms c t = Some s)
      _ _ _ _ _ _ _).
    - intros x s H. cbn in H. discriminate.
    - intros f args HF s H c.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
      apply (ksort_sym_intro _ _ _ _ ss); [exact H1|]. clear H H1. revert ss H2.
      induction HF as [|a l Ha Hl IHl]; intros ss0 H2; inversion H2; subst;
        constructor; [apply Ha; assumption | apply IHl; assumption].
    - intros a u IH s H c.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_att_intro _ _ _ _ s1); [exact H1 | apply IH, H2].
    - intros k u IH s H c.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_fk_intro _ _ _ _ s1); [exact H1 | apply IH, H2].
    - intros g s H c. exact H.
    - intros g s H c. exact H.
    - intros o ty s H c. exact H.
  Qed.

  (* ---- the replacement test: o of type ty, when Z does not hold it ---- *)
  Definition pdec (a b : Obj * Ty) : {a = b} + {a <> b}.
  Proof.
    destruct a as [a1 a2], b as [b1 b2].
    destruct (Objd a1 b1); [|right; congruence].
    destruct (Tyd a2 b2); [left; congruence | right; congruence].
  Defined.

  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).

  Definition repf (Z : col) (o : Obj) (ty : Ty) (o' : Obj) (ty' : Ty) : bool :=
    if pdec (o', ty') (o, ty)
    then (if in_dec pdec (o, ty) (col_objs Z) then false else true)
    else false.

  Lemma repf_false : forall Z o ty o' ty',
    In (o', ty') (col_objs Z) -> repf Z o ty o' ty' = false.
  Proof.
    intros Z o ty o' ty' H. unfold repf. destruct (pdec (o', ty') (o, ty)) as [e|n];
      [|reflexivity].
    rewrite e in H. destruct (in_dec pdec (o, ty) (col_objs Z)) as [_|N];
      [reflexivity | contradiction].
  Qed.

  Lemma repf_false_inv : forall Z o ty o' ty',
    repf Z o ty o' ty' = false -> (o', ty') = (o, ty) -> In (o, ty) (col_objs Z).
  Proof.
    intros Z o ty o' ty' H E. unfold repf in H.
    destruct (pdec (o', ty') (o, ty)) as [e|n]; [|contradiction].
    destruct (in_dec pdec (o, ty) (col_objs Z)) as [Y|N]; [exact Y | discriminate].
  Qed.

  Lemma repf_true_inv : forall Z o ty o' ty',
    repf Z o ty o' ty' = true -> (o', ty') = (o, ty).
  Proof.
    intros Z o ty o' ty' H. unfold repf in H.
    destruct (pdec (o', ty') (o, ty)) as [e|n]; [exact e | discriminate].
  Qed.

  Lemma key_col : forall (Z : col) (o : Obj) (ty : Ty) (w : tm),
    ksort (Spec.base_decide_free.kb_syms (Spec.base_collage.col_to_kb Z)) [] w = Some (inl ty) ->
    forall c t s,
      ksort (Spec.base_decide_free.kb_syms
        (Spec.base_collage.col_to_kb (Spec.sigma_types_iff.with_vals Z [(o, ty)]))) c t = Some s ->
      ksort (Spec.base_decide_free.kb_syms (Spec.base_collage.col_to_kb Z)) c
        (hmap (repf Z o ty) w t) = Some s.
  Proof.
    intros Z o ty w Hw. apply hmap_sort.
    - intros h e Hh H. rewrite (lk_nonobj_wv Z [(o, ty)] h Hh) in H. exact H.
    - intros o' ty' s H E.
      pose proof (lk_obj_out _ _ _ _ H) as [Hs Hin]. injection Hs as Hs'; subst s.
      apply colobjs_wv in Hin. destruct Hin as [Hin|Hin].
      + apply lk_obj_in. exact Hin.
      + destruct Hin as [Hin|[]]. injection Hin as <- <-.
        apply lk_obj_in. exact (repf_false_inv _ _ _ _ _ E eq_refl).
    - intros c o' ty' s H E.
      pose proof (lk_obj_out _ _ _ _ H) as [Hs _]. injection Hs as Hs'; subst s.
      apply repf_true_inv in E. injection E as <- <-.
      exact (closed_ctx _ _ _ Hw c).
  Qed.

  Lemma kb_eqs_wv : forall (C : col) (l : list (Obj * Ty)) e,
    In e (Spec.base_decide_free.kb_eqs (Spec.base_collage.col_to_kb (Spec.sigma_types_iff.with_vals C l))) ->
    In e (Spec.base_decide_free.kb_eqs (Spec.base_collage.col_to_kb C))
    \/ exists p, In p l /\ e = ([], t_obj (fst p) (snd p), t_obj (fst p) (snd p)).
  Proof.
    intros C l e. cbn [Spec.base_collage.col_to_kb Spec.base_decide_free.kb_eqs].
    unfold Spec.sigma_types_iff.with_vals. cbn [Spec.base_collage.col_eqs].
    rewrite map_app, in_app_iff. intros [H|H]; [left; exact H | right].
    apply in_map_iff in H. destruct H as [x [<- Hx]].
    apply in_map_iff in Hx. destruct Hx as [p [<- Hp]].
    exists p. split; [exact Hp | reflexivity].
  Qed.

  Lemma kb_eqs_objs : forall (C : col) c (l r : tm),
    In (c, l, r) (Spec.base_decide_free.kb_eqs (Spec.base_collage.col_to_kb C)) ->
    forall o ty, In (o, ty) (Spec.base_collage.term_objs l)
                 \/ In (o, ty) (Spec.base_collage.term_objs r) -> In (o, ty) (col_objs C).
  Proof.
    intros C c l r H o ty Hin. cbn [Spec.base_collage.col_to_kb Spec.base_decide_free.kb_eqs] in H.
    apply in_map_iff in H. destruct H as [e [He Hine]].
    unfold Spec.base_collage.col_eq_to_kb in He. injection He as <- <- <-.
    unfold col_objs. apply in_flat_map. exists e. split; [exact Hine|].
    apply in_or_app. exact Hin.
  Qed.

  Definition dci_one_step : Prop :=
    forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
           (o : Obj) (ty : Ty) (c : Spec.base_decide.dp_ctx V Ty En)
           (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
      DI (CT Z) ty ->
      (exists s : Ty + En, SO (CT Z) c u = Some s) ->
      (exists s : Ty + En, SO (CT Z) c v = Some s) ->
      PV (CT (PD Z [(o, ty)])) c u v ->
      PV (CT Z) c u v.

  Local Notation PA := (Spec.base_decide_sound.provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).

  Lemma dci_hm_prov : forall (Z : col) (o : Obj) (ty : Ty) (w : tm),
    SO (CT Z) [] w = Some (inl ty) ->
    forall c u v, PV (CT (PD Z [(o, ty)])) c u v ->
      PV (CT Z) c (hmap (repf Z o ty) w u) (hmap (repf Z o ty) w v).
  Proof.
    intros Z o ty w Hw c u v H.
    assert (Hkey : forall c t s, SO (CT (PD Z [(o, ty)])) c t = Some s ->
                     SO (CT Z) c (hmap (repf Z o ty) w t) = Some s).
    { intros c0 t s Hs. exact (key_col Z o ty w Hw c0 t s Hs). }
    assert (Hclosed : forall sigma : V -> tm,
      Spec.base_decide_sound.tm_subst sigma w = w).
    { intros sigma. exact (closed_subst _ w _ Hw sigma). }
    assert (Hdecl : forall c0, Spec.base_decide_sound.ctx_declared (CT (PD Z [(o, ty)])) c0 ->
                     Spec.base_decide_sound.ctx_declared (CT Z) c0).
    { intros c0 Hd x s Hin. pose proof (Hd x s Hin) as H1.
      rewrite dm_pd_tys in H1. exact H1. }
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u' u'' s _ IH H1 H2 | c k u' u'' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u' ts us _ IH _ IH2]
      using Proofs.base_decide_sound.pv_mut with (P0 := fun c ts us _ =>
        PA (CT Z) c (map (hmap (repf Z o ty) w) ts) (map (hmap (repf Z o ty) w) us)).
    - apply Spec.base_decide_sound.pv_refl with (s := s);
        [exact (Hdecl _ Hd) | exact (Hkey _ _ _ Hs)].
    - apply Spec.base_decide_sound.pv_symm, IH.
    - eapply Spec.base_decide_sound.pv_trans; eassumption.
    - (* pv_ax *)
      destruct (kb_eqs_wv Z [(o, ty)] _ Hin) as [Hz | [p [Hp E]]].
      + assert (Hl : hmap (repf Z o ty) w l = l).
        { apply hmap_id. intros o' ty' Hin'. apply repf_false.
          exact (kb_eqs_objs Z c l r Hz o' ty' (or_introl Hin')). }
        assert (Hr : hmap (repf Z o ty) w r = r).
        { apply hmap_id. intros o' ty' Hin'. apply repf_false.
          exact (kb_eqs_objs Z c l r Hz o' ty' (or_intror Hin')). }
        rewrite Hl, Hr.
        apply Spec.base_decide_sound.pv_ax with (s := s);
          [exact Hz | exact (Hdecl _ Hd) | | ].
        * pose proof (Hkey _ _ _ H1) as K. rewrite Hl in K. exact K.
        * pose proof (Hkey _ _ _ H2) as K. rewrite Hr in K. exact K.
      + inversion E; subst.
        apply Spec.base_decide_sound.pv_refl with (s := s);
          [exact (Hdecl _ Hd) | exact (Hkey _ _ _ H1)].
    - (* pv_sym *)
      rewrite !hmap_sym.
      apply Spec.base_decide_sound.pv_sym with (s := s);
        [exact (Hdecl _ Hd) | exact IH | | ].
      + pose proof (Hkey _ _ _ H1) as K. rewrite hmap_sym in K. exact K.
      + pose proof (Hkey _ _ _ H2) as K. rewrite hmap_sym in K. exact K.
    - cbn [hmap]. apply Spec.base_decide_sound.pv_att with (s := s);
        [exact IH | exact (Hkey _ _ _ H1) | exact (Hkey _ _ _ H2)].
    - cbn [hmap]. apply Spec.base_decide_sound.pv_fk with (s := s);
        [exact IH | exact (Hkey _ _ _ H1) | exact (Hkey _ _ _ H2)].
    - (* pv_subst *)
      rewrite !(hmap_subst _ _ Hclosed).
      apply Spec.base_decide_sound.pv_subst with (theta := theta);
        [exact IH | exact (Hdecl _ Hd) |].
      unfold Spec.base_decide_sound.ctx_morphism. intros x s Hx.
      assert (Hx' : SO (CT (PD Z [(o, ty)])) theta (t_var x) = Some s).
      { exact Hx. }
      exact (Hkey _ _ _ (Hm x s Hx')).
    - apply Spec.base_decide_sound.pa_nil.
    - cbn [map]. apply Spec.base_decide_sound.pa_cons; assumption.
  Qed.

  Lemma dci_one_step_proof : dci_one_step.
  Proof.
    unfold dci_one_step.
    intros Z o ty c u v [w Hw] Hu Hv H.
    pose proof (dci_hm_prov Z o ty w Hw c u v H) as K.
    assert (Hid : forall t, (exists s : Ty + En, SO (CT Z) c t = Some s) ->
                    hmap (repf Z o ty) w t = t).
    { intros t [s Hs]. apply hmap_id. intros o' ty' Hin'. apply repf_false.
      destruct (ksort_objs_in _ _ _ _ Hs o' ty' Hin') as [e He].
      exact (proj2 (lk_obj_out Z o' ty' e He)). }
    rewrite (Hid u Hu), (Hid v Hv) in K. exact K.
  Qed.


  (* Sorts in Z are sorts in Z with more values declared. *)
  Lemma dci_mono_sort : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l : list (Obj * Ty)) (c : Spec.base_decide.dp_ctx V Ty En)
      (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En),
    SO (CT Z) c t = Some s ->
    SO (CT (PD Z l)) c t = Some s.
  Proof.
    intros Z l c t s H.
    pose proof (dm_pd_sort (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd)
      (Attd := Attd) (Gend := Gend) (Skd := Skd) (Objd := Objd) (Endd := Endd)
      Z [] l c t s (incl_nil_l _)) as K.
    rewrite dm_pd_nil in K.
    exact (K H).
  Qed.

  (* Closed terms in Z are closed terms in Z with more values declared. *)
  Lemma dci_mono_inh : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l : list (Obj * Ty)) (ty : Ty),
    DI (CT Z) ty -> DI (CT (PD Z l)) ty.
  Proof.
    intros Z l ty [w Hw]. exists w. apply dci_mono_sort. exact Hw.
  Qed.

  (* Reduction: declaring the list one value at a time. *)
  Lemma dci_reduce : dci_one_step ->
    forall (extra : list (Obj * Ty))
           (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
           (c : Spec.base_decide.dp_ctx V Ty En)
           (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
      DA (CT Z) extra ->
      (exists s : Ty + En, SO (CT Z) c u = Some s) ->
      (exists s : Ty + En, SO (CT Z) c v = Some s) ->
      PV (CT (PD Z extra)) c u v ->
      PV (CT Z) c u v.
  Proof.
    intros H extra. induction extra as [|a l IH]; intros Z c u v Hall Hu Hv Hp.
    - rewrite dm_pd_nil in Hp. exact Hp.
    - destruct a as [o ty].
      (* PD Z ((o,ty):: l) is PD (PD Z [(o,ty)]) l. *)
      change ((o, ty) :: l) with ([(o, ty)] ++ l) in Hp.
      rewrite <- dm_pd_app in Hp.
      set (Z1 := PD Z [(o, ty)]).
      assert (Hall1 : DA (CT Z1) l).
      { unfold Spec.declare_conservative_inhabited.dci_all_inhabited in Hall.
        intros p Hp'. apply dci_mono_inh. apply Hall. right. exact Hp'. }
      assert (Hu1 : exists s : Ty + En, SO (CT Z1) c u = Some s).
      { destruct Hu as [s Hs]. exists s. apply dci_mono_sort. exact Hs. }
      assert (Hv1 : exists s : Ty + En, SO (CT Z1) c v = Some s).
      { destruct Hv as [s Hs]. exists s. apply dci_mono_sort. exact Hs. }
      pose proof (IH Z1 c u v Hall1 Hu1 Hv1 Hp) as Hz1.
      apply (H Z o ty c u v).
      + unfold Spec.declare_conservative_inhabited.dci_all_inhabited in Hall.
        exact (Hall (o, ty) (or_introl eq_refl)).
      + exact Hu.
      + exact Hv.
      + exact Hz1.
  Qed.

End Reduce.

(* ------------------------------------------------------------------ *)
(* The three named propositions.                                       *)
(* ------------------------------------------------------------------ *)

Lemma declare_conservative_inhabited_proof : declare_conservative_inhabited.
Proof.
  unfold declare_conservative_inhabited.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    Z extra c u v Hall Hu Hv Hp.
  exact (@dci_reduce V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
    Objd Endd
    (@dci_one_step_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend
       Skd Objd Endd)
    extra Z c u v Hall Hu Hv Hp).
Qed.

(* Any list L' of declared values inside L1 ++ L2: provable in the larger
   theory comes down to provable in the theory of L1, when L2's types are
   inhabited there. *)
Lemma dci_gen : forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (Vd   : forall x y : V,   {x = y} + {x <> y})
    (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd  : forall x y : Sk,  {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (Endd : forall x y : En,  {x = y} + {x <> y})
    (Z0 : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (L1 L2 L' : list (Obj * Ty)) c u v,
  incl L' (L1 ++ L2) ->
  dci_all_inhabited Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z0 L1)) L2 ->
  (exists s : Ty + En, Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z0 L1)) c u = Some s) ->
  (exists s : Ty + En, Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z0 L1)) c v = Some s) ->
  Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z0 L')) c u v ->
  Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z0 L1)) c u v.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    Z0 L1 L2 L' c u v Hi Hall Hu Hv Hp.
  pose proof (dm_pd_provable (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd)
    (Attd := Attd) (Gend := Gend) (Skd := Skd) (Objd := Objd) (Endd := Endd)
    Z0 L' (L1 ++ L2) c u v Hi Hp) as P1.
  rewrite <- dm_pd_app in P1.
  exact (declare_conservative_inhabited_proof V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd _ L2 c u v Hall Hu Hv P1).
Qed.

Lemma declare_conservative_inhabited_th_with_proof :
  declare_conservative_inhabited_th_with.
Proof.
  unfold declare_conservative_inhabited_th_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 ts1 ts2 c u v Hall Hu Hv Hp.
  rewrite !dm_pu_th in Hall, Hu, Hv, Hp |- *.
  exact (dci_gen V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_collage.inst_collage P) _ _ _ c u v
    (fun a Ha => in_or_app _ _ _ (or_intror Ha)) Hall Hu Hv Hp).
Qed.

Lemma declare_conservative_inhabited_eq_with_proof :
  declare_conservative_inhabited_eq_with.
Proof.
  unfold declare_conservative_inhabited_eq_with, Spec.pi_universal.pu_eq_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js extra u v Hall Hu Hv Hp.
  rewrite !dm_pu_th in Hall, Hu, Hv, Hp |- *.
  refine (dci_gen V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.base_collage.inst_collage P) _ extra _ [] u v _ Hall Hu Hv Hp).
  unfold Spec.declare_monotone.dm_declared. intros a Ha.
  rewrite !in_app_iff in Ha |- *. tauto.
Qed.

Print Assumptions declare_conservative_inhabited_proof.
Print Assumptions declare_conservative_inhabited_th_with_proof.
Print Assumptions declare_conservative_inhabited_eq_with_proof.
