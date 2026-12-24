(* Piece sigma-talg-presents-repr, faith direction eqI => eqS (fbwd):
   soundness of the type algebra's derivations in the schema theory over
   the context (v: c), along a reading beta of talg terms as schema
   terms (labelled nulls via nm, variables via a substitution rho into
   the fixed context [(v, inr c)]).  No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.base_decide_sound
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back.
From CqlCoq Require Proofs.sigma_types_iff_base.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Fbwd.
  Context {V Ty En Sym Fk Att Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tgd := (talg_gen_eq_dec Attd Skd).
  Local Abbreviation tT := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tS := (term V Ty Sym Fk Att Empty_set Empty_set Obj).

  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable v : V.
  Variable c : En.
  Variable nm : talg_gen Sk Att -> tS.

  Local Notation thT l := (col_to_kb (with_vals (talg_collage (sch_ts S) A) l)).
  Local Notation thS L := (col_to_kb (with_vals (sch_col S) L)).
  Local Notation ksT l g t :=
    (kb_sort Vd Tyd Symd esd esd esd tgd Objd esd (kb_syms (thT l)) g t).
  Local Notation ksS L g t :=
    (kb_sort Vd Tyd Symd Fkd Attd esd esd Objd End (kb_syms (thS L)) g t).
  Local Notation provT l :=
    (provable Vd Tyd Symd esd esd esd tgd Objd esd (thT l)).
  Local Notation provS L :=
    (provable Vd Tyd Symd Fkd Attd esd esd Objd End (thS L)).
  Local Notation G0 := [(v, @inr Ty En c)].

  Definition fb_lift (s : Ty + Empty_set) : Ty + En :=
    match s with inl ty => inl ty | inr e => match e with end end.

  Fixpoint fb_beta (rho : V -> tS) (t : tT) {struct t} : tS :=
    match t with
    | t_var _ _ _ _ _ _ _ _ x => rho x
    | t_sym _ _ _ _ _ _ _ _ f args =>
        t_sym _ _ _ _ _ _ _ _ f
          ((fix go (ts : list tT) : list tS :=
              match ts with
              | [] => []
              | u :: ts' => fb_beta rho u :: go ts'
              end) args)
    | t_att _ _ _ _ _ _ _ _ a _ => match a with end
    | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
    | t_gen _ _ _ _ _ _ _ _ g => match g with end
    | t_sk _ _ _ _ _ _ _ _ kk => nm kk
    | t_obj _ _ _ _ _ _ _ _ o ty => t_obj _ _ _ _ _ _ _ _ o ty
    end.

  Lemma fb_beta_sym rho f args :
    fb_beta rho (t_sym _ _ _ _ _ _ _ _ f args)
    = t_sym _ _ _ _ _ _ _ _ f (map (fb_beta rho) args).
  Proof.
    cbn [fb_beta]. f_equal.
  Qed.

  (* beta after a substitution. *)
  Lemma fb_beta_subst rho (sg : V -> tT) t :
    fb_beta rho (tm_subst sg t) = fb_beta (fun x => fb_beta rho (sg x)) t.
  Proof.
    revert t.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH.
      rewrite Proofs.base_decide_sound.tm_subst_sym.
      rewrite !fb_beta_sym. f_equal. rewrite map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* Typeside terms: beta is the substitution rho. *)
  Lemma fb_beta_ts rho (e : ts_term V Ty Sym Obj) :
    fb_beta rho (col_ts_lift e) = tm_subst rho (col_ts_lift e).
  Proof.
    revert e.
    match goal with |- forall e, @?Q e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift].
      rewrite Proofs.base_decide_sound.tm_subst_sym, fb_beta_sym. f_equal.
      rewrite !map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma fb_ts_id (e : ts_term V Ty Sym Obj) :
    tm_subst (t_var V Ty Sym Fk Att Empty_set Empty_set Obj)
      (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Empty_set) (Sk := Empty_set) e)
    = col_ts_lift e.
  Proof.
    revert e.
    match goal with |- forall e, @?Q e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift].
      rewrite Proofs.base_decide_sound.tm_subst_sym. f_equal.
      rewrite !map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma fb_ctx_ts (cx : ts_ctx V Ty) x L l :
    ksS L (ts_ctx_to_col cx) (t_var _ _ _ _ _ _ _ _ x)
    = option_map fb_lift (ksT l (ts_ctx_to_col cx) (t_var _ _ _ _ _ _ _ _ x)).
  Proof.
    induction cx as [|[y ty] cx IH]; [reflexivity|].
    cbn [ts_ctx_to_col map kb_sort ctx_lookup fst snd] in *.
    destruct (Vd x y); [reflexivity|exact IH].
  Qed.

  Variable Hc : In c (sch_ens S).
  Variable Lfix : list (Obj * Ty).
  Variable HOBJ : forall p, In p (col_objs (talg_collage (sch_ts S) A)) ->
    In p (col_objs (sch_col S)) \/ In p Lfix.
  Variable HSK : forall kk ty L, In (kk, ty) (talg_sks A) ->
    ksS L G0 (nm kk) = Some (inl ty).
  Variable HEQ : forall rho lt rt, In (lt, rt) (talg_eqs A) ->
    provS Lfix G0 (fb_beta rho lt) (fb_beta rho rt).

  Lemma fb_ctx_decl L : ctx_declared (thS L) G0.
  Proof.
    intros x s [E|[]]. injection E as <- <-.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
    apply in_map. exact Hc.
  Qed.

  Lemma fb_sort l : forall th G rho,
    (forall kk ty, In (kk, ty) (talg_sks A) ->
       ksS (l ++ Lfix) G (nm kk) = Some (inl ty)) ->
    (forall x s', ksT l th (t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                  ksS (l ++ Lfix) G (rho x) = Some (fb_lift s')) ->
    forall t s, ksT l th t = Some s -> ksS (l ++ Lfix) G (fb_beta rho t) = Some (fb_lift s).
  Proof.
    intros th G rho HG Hr.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj Q) end.
    - intros x s H. exact (Hr x s H).
    - intros f args IH s H.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      rewrite fb_beta_sym. eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + clear Ef. revert Hargs. generalize d. clear d.
        induction IH as [|a l0 Ha _ IH']; intros d H2;
          destruct d as [|x d]; cbn [map] in H2; inversion H2; subst.
        * constructor.
        * cbn [map]. constructor.
          -- match goal with H3 : ksT l th a = Some (inl x) |- _ =>
               exact (Ha _ H3) end.
          -- apply IH'. assumption.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros kk s H. cbn [kb_sort] in H.
      rewrite lk_nonobj_wv in H by (intros; reflexivity).
      rewrite str_ks_sk in H.
      destruct (assoc_lookup _ kk _) as [ty|] eqn:Ek; [|discriminate].
      injection H as <-.
      apply Proofs.sigma_types_iff_base.assoc_lookup_in in Ek.
      cbn [fb_beta fb_lift]. apply HG. exact Ek.
    - intros o ty s H. apply ksort_obj_inv in H. apply lk_obj_out in H.
      destruct H as [E Hin]. injection E as E. subst s.
      cbn [fb_beta fb_lift]. apply ksort_obj_intro. apply lk_obj_in.
      apply colobjs_wv. apply colobjs_wv in Hin. destruct Hin as [Hin|Hin].
      + destruct (HOBJ _ Hin) as [H|H]; [left; exact H|right; apply in_or_app; right; exact H].
      + right. apply in_or_app. left. exact Hin.
  Qed.

  Lemma fb_sort_ts l (cx : ts_ctx V Ty) : forall (e : ts_term V Ty Sym Obj) s,
    ksT l (ts_ctx_to_col cx) (col_ts_lift e) = Some s ->
    ksS (l ++ Lfix) (ts_ctx_to_col cx) (col_ts_lift e) = Some (fb_lift s).
  Proof.
    match goal with |- forall e, @?Q e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj Q) end.
    - intros x s H. cbn [col_ts_lift] in *. rewrite fb_ctx_ts with (l := l), H.
      reflexivity.
    - intros f args IH s H. cbn [col_ts_lift] in *.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + clear Ef. revert Hargs. generalize d. clear d.
        induction IH as [|a l0 Ha _ IH']; intros d H2;
          destruct d as [|x d]; cbn [map] in H2; inversion H2; subst.
        * constructor.
        * cbn [map]. constructor.
          -- match goal with H3 : ksT l _ (col_ts_lift a) = Some (inl x) |- _ =>
               exact (Ha _ H3) end.
          -- apply IH'. assumption.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s H. cbn [col_ts_lift] in *.
      apply ksort_obj_inv in H. apply lk_obj_out in H.
      destruct H as [E Hin]. injection E as E. subst s.
      cbn [fb_lift]. apply ksort_obj_intro. apply lk_obj_in.
      apply colobjs_wv. apply colobjs_wv in Hin. destruct Hin as [Hin|Hin].
      + destruct (HOBJ _ Hin) as [H|H]; [left; exact H|right; apply in_or_app; right; exact H].
      + right. apply in_or_app. left. exact Hin.
  Qed.

  (* Soundness: a derivation in the type algebra (values l declared)
     gives one in the schema theory over (v: c), along beta rho. *)
  Lemma fb_main l : forall th (t t' : tT), provT l th t t' ->
    forall rho,
      (forall x s', ksT l th (t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                    ksS (l ++ Lfix) G0 (rho x) = Some (fb_lift s')) ->
      provS (l ++ Lfix) G0 (fb_beta rho t) (fb_beta rho t').
  Proof.
    assert (HG : forall kk ty, In (kk, ty) (talg_sks A) ->
       ksS (l ++ Lfix) G0 (nm kk) = Some (inl ty)) by (intros; apply HSK; assumption).
    intros th t t' H.
    induction H as [c0 t s Hd Hs | c0 t t' _ IH | c0 t t' t'' H1 IH1 H2 IH2
                   | c0 l0 r0 s Hin Hd H1 H2 | c0 f ts us s Hd _ IH H1 H2
                   | c0 a x x' s Hx IH H1 H2 | c0 k x x' s Hx IH H1 H2
                   | gamma theta x x' sg Hx IH Hd Hm | c0
                   | c0 x y xs ys _ IH _ IH2]
      using pv_mut with (P0 := fun th ts us _ => forall rho,
        (forall x s', ksT l th (t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                      ksS (l ++ Lfix) G0 (rho x) = Some (fb_lift s')) ->
        provable_args Vd Tyd Symd Fkd Attd esd esd Objd End (thS (l ++ Lfix)) G0
          (map (fb_beta rho) ts) (map (fb_beta rho) us));
      intros rho Hr.
    - (* refl *)
      apply pv_refl with (s := fb_lift s).
      + apply fb_ctx_decl.
      + unfold sort_of in *. exact (fb_sort l c0 G0 rho HG Hr t s Hs).
    - apply pv_symm. exact (IH rho Hr).
    - eapply pv_trans; [exact (IH1 rho Hr) | exact (IH2 rho Hr)].
    - (* ax *)
      cbn [col_to_kb kb_eqs] in Hin. unfold with_vals, talg_collage in Hin.
      cbn [col_eqs] in Hin. rewrite !map_app, !in_app_iff in Hin.
      destruct Hin as [[Hin|Hin]|Hin].
      + (* typeside equation *)
        apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [e [<- He]].
        unfold col_eq_to_kb, ts_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
        injection Eq as <- <- <-.
        rewrite !fb_beta_ts.
        apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx e)).
        * apply pv_ax with (s := fb_lift s).
          -- cbn [col_to_kb kb_eqs]. apply in_map_iff.
             exists (ts_eq_to_col e). split; [reflexivity|].
             unfold with_vals, sch_col, sch_collage. cbn [col_eqs].
             apply in_or_app. left. apply in_or_app. right. apply in_map. exact He.
          -- intros x s0 Hx. unfold ts_ctx_to_col in Hx. apply in_map_iff in Hx.
             destruct Hx as [[y ty] [Ex Hx]]. cbn in Ex. injection Ex as <- <-.
             assert (Hd' := Hd y (inl ty)). unfold ts_ctx_to_col in Hd'.
             specialize (Hd' (in_map _ _ _ Hx)).
             cbn [col_to_kb kb_tys] in Hd' |- *. unfold kb_tys_of in Hd' |- *.
             apply in_app_iff in Hd'. destruct Hd' as [Hd'|Hd'].
             ++ apply in_or_app. left. apply in_map_iff in Hd'.
                destruct Hd' as [z [Ez Hz]]. injection Ez as <-.
                apply in_map. exact Hz.
             ++ apply in_map_iff in Hd'. destruct Hd' as [[] _].
          -- unfold sort_of in *. exact (fb_sort_ts l _ _ s H1).
          -- unfold sort_of in *. exact (fb_sort_ts l _ _ s H2).
        * apply fb_ctx_decl.
        * intros x s0 Hx. unfold sort_of in *.
          rewrite fb_ctx_ts with (l := l) in Hx.
          destruct (ksT l (ts_ctx_to_col (ts_eq_ctx e)) (t_var _ _ _ _ _ _ _ _ x))
            as [s1|] eqn:E1; [|discriminate].
          cbn in Hx. injection Hx as <-. exact (Hr x s1 E1).
      + (* type-algebra equation *)
        apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[lt rt] [<- He]].
        unfold col_eq_to_kb, talg_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-.
        apply (pv_mono (sch_col S) Lfix).
        * intros q Hq. apply in_or_app. right. exact Hq.
        * exact (HEQ rho lt rt He).
      + (* declared value *)
        apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[o ty] [<- He]].
        unfold col_eq_to_kb, val_eq in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-. cbn [fb_beta].
        apply pv_refl with (s := inl ty).
        * apply fb_ctx_decl.
        * unfold sort_of. apply ksort_obj_intro. apply lk_obj_in.
          apply colobjs_wv. right. apply in_or_app. left. exact He.
    - (* sym *)
      rewrite !fb_beta_sym.
      apply pv_sym with (s := fb_lift s).
      + apply fb_ctx_decl.
      + exact (IH rho Hr).
      + rewrite <- fb_beta_sym. unfold sort_of in *. exact (fb_sort l c0 G0 rho HG Hr _ s H1).
      + rewrite <- fb_beta_sym. unfold sort_of in *. exact (fb_sort l c0 G0 rho HG Hr _ s H2).
    - destruct a.
    - destruct k.
    - (* subst *)
      rewrite !fb_beta_subst. apply IH.
      intros y s' Hy. apply (fb_sort l gamma G0 rho HG Hr).
      unfold ctx_morphism, sort_of in Hm. exact (Hm y s' Hy).
    - constructor.
    - cbn [map]. constructor; [exact (IH rho Hr) | exact (IH2 rho Hr)].
  Qed.

  (* Closed form: talg equality of s, s' gives schema equality over
     (v: c) of their beta readings, for any rho. *)
  Lemma fb_talg_equal_sound : forall (s s' : tT) rho,
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0
      (fb_beta rho s) (fb_beta rho s').
  Proof.
    intros s s' rho [l Hp]. exists (l ++ Lfix).
    apply (fb_main l [] s s' Hp rho).
    intros x s0 H. discriminate H.
  Qed.
End Fbwd.


