(* Proof of Proofs.sigma_types_if_g35.faith_bwd_gen (piece
   sigma-types-iff, the "if" half, backward faithfulness).
   Method: a reading gb of type-algebra terms as terms of P's collage
   (labelled null inl k as t_sk k, attribute generator inr (x, a) as a
   applied to the representative of row x); a derivation in the type
   algebra A = talg_of S C T reads to a derivation in P's collage over
   the empty context (gb_main, after fb4_main of
   sigma_talg_presents_repr_fbwd4.v), and every closed term t of P's
   collage is provably equal to the reading of trans_x t (gb_K).
   The equations of A are ground equations of C (in P's collage by
   ground_out; inst equations well sorted by inst_eqs_sorted) or schema
   equations read at row representatives (well sorted by sch_eq_wf).
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_tables
  Spec.sigma_types_iff Spec.base_schema_check Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.base_decide_sound
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back
  Proofs.sigma_types_if_g124.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_rows
  Proofs.map_trans_respects_core Proofs.base_term_type
  Proofs.sigma_talg_presents_repr_ffwd2 Proofs.sigma_pw_trans_sort
  Proofs.sigma_types_if_g35.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section FBG.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tgd := (talg_gen_eq_dec Attd Skd).
  Local Abbreviation tT := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation itm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).

  Variable P : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.

  Local Abbreviation S := (inst_sch P).
  Local Notation D := (Spec.base_schema_check.sch_decls java_tys S).

  Variable HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A.
  Variable HCs : col_sks C = col_sks (inst_collage P).
  Variable PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T.
  Variable Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S).
  Variable HSW : forall e, In e (sch_eqs S) ->
    Spec.base_schema_check.sch_eq_wf java_tys obj_test S e.
  Variable Hout : Proofs.sigma_types_if_g35.ground_out P C.
  Variable HIW : Proofs.sigma_types_if_g35.inst_eqs_sorted
                   Vd Tyd Symd Fkd Attd Gend Skd Objd End P.
  Variable dflt : itm.

  Local Notation thI l := (col_to_kb (with_vals (inst_collage P) l)).
  Local Notation ksI l g t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (thI l)) g t).
  Local Notation provI l :=
    (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI l)).
  Local Notation thT l := (col_to_kb (with_vals (talg_collage (sch_ts S) A) l)).
  Local Notation ksT l g t :=
    (kb_sort Vd Tyd Symd esd esd esd tgd Objd esd (kb_syms (thT l)) g t).
  Local Notation provT l :=
    (provable Vd Tyd Symd esd esd esd tgd Objd esd (thT l)).
  Local Notation Lfix := (col_objs (talg_collage (sch_ts S) A)).

  (* ---- provability over the collage carries over to added values ---- *)

  Lemma gb_pv_wv l : forall c (t u : itm),
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (inst_collage P)) c t u -> provI l c t u.
  Proof.
    intros c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l0 r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI l) c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | apply g_ks_wv; exact Hs].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s).
      + cbn [col_to_kb kb_eqs] in Hin |- *. unfold with_vals. cbn [col_eqs].
        rewrite map_app. apply in_or_app. left. exact Hin.
      + exact Hd.
      + apply g_ks_wv; exact H1.
      + apply g_ks_wv; exact H2.
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | apply g_ks_wv; exact H1 | apply g_ks_wv; exact H2].
    - apply pv_att with (s := s);
        [exact IH | apply g_ks_wv; exact H1 | apply g_ks_wv; exact H2].
    - apply pv_fk with (s := s);
        [exact IH | apply g_ks_wv; exact H1 | apply g_ks_wv; exact H2].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply g_ks_wv. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  (* ---- membership of collage equations ---- *)

  Lemma gb_kbeq L ce : In ce (col_eqs (inst_collage P)) ->
    In (col_eq_to_kb ce) (kb_eqs (thI L)).
  Proof.
    intros H. cbn [col_to_kb kb_eqs]. apply in_map. unfold with_vals.
    cbn [col_eqs]. apply in_or_app. left. exact H.
  Qed.

  Lemma gb_in_sch e : In e (sch_eqs S) ->
    In (sch_eq_to_col e) (col_eqs (inst_collage P)).
  Proof.
    intros He. unfold inst_collage. cbn zeta. cbn [col_eqs sch_collage].
    apply in_or_app. left. apply in_or_app. left. apply in_map. exact He.
  Qed.

  Lemma gb_in_ts u : In u (ts_eqs (sch_ts S)) ->
    In (ts_eq_to_col u) (col_eqs (inst_collage P)).
  Proof.
    intros Hu. unfold inst_collage. cbn zeta. cbn [col_eqs sch_collage].
    apply in_or_app. left. apply in_or_app. right. apply in_map. exact Hu.
  Qed.

  (* ---- the reading gb ---- *)

  Definition gb_nm (kk : talg_gen Sk Att) : itm :=
    match kk with
    | inl k => @t_sk V Ty Sym Fk Att Gen Sk Obj k
    | inr (x, a) =>
        match sat_repr T x with
        | Some r => @t_att V Ty Sym Fk Att Gen Sk Obj a r
        | None => dflt
        end
    end.

  Definition gb_lift (s : Ty + Empty_set) : Ty + En :=
    match s with inl ty => inl ty | inr e => match e with end end.

  Fixpoint gb (rho : V -> itm) (t : tT) {struct t} : itm :=
    match t with
    | @t_var _ _ _ _ _ _ _ _ x => rho x
    | @t_sym _ _ _ _ _ _ _ _ f args =>
        @t_sym _ _ _ _ _ _ _ _ f
          ((fix go (ts : list tT) : list itm :=
              match ts with
              | [] => []
              | u :: ts' => gb rho u :: go ts'
              end) args)
    | @t_att _ _ _ _ _ _ _ _ a _ => match a with end
    | @t_fk _ _ _ _ _ _ _ _ k _ => match k with end
    | @t_gen _ _ _ _ _ _ _ _ g => match g with end
    | @t_sk _ _ _ _ _ _ _ _ kk => gb_nm kk
    | @t_obj _ _ _ _ _ _ _ _ o ty => @t_obj _ _ _ _ _ _ _ _ o ty
    end.

  Lemma gb_sym rho f args :
    gb rho (@t_sym _ _ _ _ _ _ _ _ f args)
    = @t_sym _ _ _ _ _ _ _ _ f (map (gb rho) args).
  Proof.
    cbn [gb]. f_equal.
  Qed.

  Lemma gb_subst rho (sg : V -> tT) t :
    gb rho (tm_subst sg t) = gb (fun x => gb rho (sg x)) t.
  Proof.
    revert t.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH.
      rewrite Proofs.base_decide_sound.tm_subst_sym.
      rewrite !gb_sym. f_equal. rewrite map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma gb_ts rho (e : ts_term V Ty Sym Obj) :
    gb rho (col_ts_lift e) = tm_subst rho (col_ts_lift e).
  Proof.
    revert e.
    match goal with |- forall e, @?Q e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift].
      rewrite Proofs.base_decide_sound.tm_subst_sym, gb_sym. f_equal.
      rewrite !map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma gb_ctx_ts (cx : ts_ctx V Ty) x L l :
    ksI L (ts_ctx_to_col cx) (@t_var _ _ _ _ _ _ _ _ x)
    = option_map gb_lift (ksT l (ts_ctx_to_col cx) (@t_var _ _ _ _ _ _ _ _ x)).
  Proof.
    induction cx as [|[y ty] cx IH]; [reflexivity|].
    cbn [ts_ctx_to_col map kb_sort ctx_lookup fst snd] in *.
    destruct (Vd x y); [reflexivity|exact IH].
  Qed.

  Lemma gb_txts : forall a : ts_term V Ty Sym Obj,
    trans_x Fkd Gend T (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) a)
    = ta_ok (col_ts_lift a).
  Proof.
    match goal with |- forall a, @?Q a =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj Q) end.
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift].
      rewrite Proofs.sigma_types_iff_base.trans_x_sym.
      assert (Hl : Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
                     (map (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk)) args)
                   = ta_ok (map col_ts_lift args)).
      { induction IH as [|a l Ha _ IHl]; [reflexivity|].
        cbn [map Proofs.sigma_types_iff_base.trans_xs]. rewrite Ha, IHl. reflexivity. }
      rewrite Hl. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty. reflexivity.
  Qed.

  (* ---- generators of A read to closed terms of their type ---- *)

  Lemma gb_HSK : forall L kk ty, In (kk, ty) (talg_sks A) ->
    ksI L [] (gb_nm kk) = Some (inl ty).
  Proof.
    intros L kk ty Ek.
    destruct (g_sk_inv Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ _ _ HA Ek)
      as [(k & -> & Hin)|(x & a & e & -> & Hx & Hfk)].
    - rewrite HCs in Hin. cbn [gb_nm kb_sort].
      rewrite lk_nonobj_wv by (intros; reflexivity).
      rewrite str_ks_sk. rewrite (str_assoc_of_first _ _ _ _ Hin). reflexivity.
    - destruct (str_sat_en_row End T x e Hx) as [r Hr].
      pose proof PT as PT'. destruct PT' as (P1 & P2 & _).
      cbn [gb_nm].
      rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x _ r P1 Hr).
      eapply ksort_att_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity). rewrite g_lk_att.
        assert (Ea : assoc_lookup Attd a (col_atts (inst_collage P)) = Some (e, ty))
          by exact (str_assoc_of_first _ _ _ _ Hfk).
        rewrite Ea. reflexivity.
      + apply g_ks_wv. pose proof (P2 _ _ _ Hr) as Hre.
        unfold pres_en_term, sort_of, col_theory in Hre. exact Hre.
  Qed.

  (* ---- sorts of readings ---- *)

  Lemma gb_sort l : forall th rho,
    (forall x s', ksT l th (@t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                  ksI (l ++ Lfix) [] (rho x) = Some (gb_lift s')) ->
    forall t s, ksT l th t = Some s -> ksI (l ++ Lfix) [] (gb rho t) = Some (gb_lift s).
  Proof.
    intros th rho Hr.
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
      rewrite gb_sym. eapply ksort_sym_intro.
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
      cbn [gb gb_lift]. apply gb_HSK. exact Ek.
    - intros o ty s H. apply ksort_obj_inv in H. apply lk_obj_out in H.
      destruct H as [E Hin]. injection E as E. subst s.
      cbn [gb gb_lift]. apply ksort_obj_intro. apply lk_obj_in.
      apply colobjs_wv. apply colobjs_wv in Hin. right. apply in_or_app.
      destruct Hin as [Hin|Hin]; [right|left]; exact Hin.
  Qed.

  Lemma gb_sort_ts l (cx : ts_ctx V Ty) : forall (e : ts_term V Ty Sym Obj) s,
    ksT l (ts_ctx_to_col cx) (col_ts_lift e) = Some s ->
    ksI (l ++ Lfix) (ts_ctx_to_col cx) (col_ts_lift e) = Some (gb_lift s).
  Proof.
    match goal with |- forall e, @?Q e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj Q) end.
    - intros x s H. cbn [col_ts_lift] in *. rewrite gb_ctx_ts with (l := l), H.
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
      cbn [gb_lift]. apply ksort_obj_intro. apply lk_obj_in.
      apply colobjs_wv. apply colobjs_wv in Hin. right. apply in_or_app.
      destruct Hin as [Hin|Hin]; [right|left]; exact Hin.
  Qed.

  (* ---- a closed term of P's collage equals the reading of its
          translation ---- *)

  Lemma gb_K L rho : forall (t : itm) s0 s,
    ksI L [] t = Some s0 -> trans_x Fkd Gend T t = ta_ok s ->
    provI L [] t (gb rho s).
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y s0 s H _. cbn [kb_sort ctx_lookup] in H. discriminate H.
    - intros f args IH s0 s H Htr.
      pose proof H as H0.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend) in Htr.
      destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args) as [ws|w] eqn:Ews;
        [|discriminate Htr].
      injection Htr as <-. rewrite gb_sym.
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l, Forall Q l -> forall ss0 ws0,
        Forall2 (fun a x => ksI L [] a = Some x) l ss0 ->
        Proofs.sigma_types_iff_base.trans_xs Fkd Gend T l = ta_ok ws0 ->
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI L) []
          l (map (gb rho) ws0) /\
        Forall2 (fun a x => ksI L [] a = Some x) (map (gb rho) ws0) ss0)
      end.
      { clear Hargs Ews IH H0 Hlk. intros l Hl.
        induction Hl as [|a l Ha Hl IHl]; intros ss0 ws0 H2 H3.
        - inversion H2; subst. cbn in H3. injection H3 as <-. split; constructor.
        - inversion H2 as [|a0 x l0 ss1 Hax Hrest]; subst.
          cbn [Proofs.sigma_types_iff_base.trans_xs] in H3.
          destruct (trans_x Fkd Gend T a) as [u|w] eqn:Eu in H3; [|discriminate H3].
          destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T l) as [us|w] eqn:Eus in H3;
            [|discriminate H3].
          injection H3 as <-.
          pose proof (Ha _ _ Hax Eu) as Hpa.
          destruct (provable_well_sorted_proof V Ty En Sym Fk Att Gen Sk Obj
                      Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ Hpa)
            as [_ (s1 & S1 & S2)].
          unfold sort_of in S1, S2. rewrite Hax in S1. injection S1 as <-.
          destruct (IHl ss1 us Hrest Eus) as [IP IF].
          cbn [map]. split; constructor; assumption. }
      destruct (Haux args IH ss ws Hargs Ews) as [HPA HF].
      apply pv_sym with (s := s0).
      + intros ? ? [].
      + exact HPA.
      + exact H0.
      + unfold sort_of. eapply ksort_sym_intro; [exact Hlk|exact HF].
    - intros a arg IHu s0 s H Htr.
      pose proof H as H0.
      apply ksort_att_inv in H. destruct H as [s1 [Hlk Harg]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite g_lk_att in Hlk.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s1 s0.
      assert (Hvs : vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
                      (inst_collage P) [] arg = Some (inr e)).
      { unfold vals_sort, sort_of. eapply ks_wv_restrict; [exact Harg|].
        intros p Hp. right. exact Hp. }
      pose proof (g_tot Vd Tyd Symd Fkd Attd Gend Skd Objd End S P eq_refl C T A
                    HA HCs PT Hens arg (inr e) Hvs) as Het.
      cbn iota beta in Het.
      pose proof PT as PT'. destruct PT' as (P1 & P2 & P3 & _).
      destruct (P3 e arg Het) as (x & r & Hnf & Hrow & Hpv).
      cbn [trans_x] in Htr.
      match type of Htr with context [talg_nf ?a1 ?a2 ?a3 ?z] =>
        replace (talg_nf a1 a2 a3 z) with (Some x) in Htr by (symmetry; exact Hnf) end.
      injection Htr as <-. cbn [gb gb_nm].
      rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x _ r P1 Hrow).
      apply pv_att with (s := inl tau).
      + apply gb_pv_wv. unfold pres_provable, col_theory in Hpv. exact Hpv.
      + exact H0.
      + unfold sort_of. eapply ksort_att_intro.
        * rewrite lk_nonobj_wv by (intros; reflexivity). rewrite g_lk_att.
          rewrite Ea. reflexivity.
        * apply g_ks_wv. pose proof (P2 _ _ _ Hrow) as Hre.
          unfold pres_en_term, sort_of, col_theory in Hre. exact Hre.
    - intros k arg _ s0 s _ Htr. cbn [trans_x] in Htr. discriminate Htr.
    - intros g s0 s _ Htr. cbn [trans_x] in Htr. discriminate Htr.
    - intros k s0 s H Htr. cbn [trans_x] in Htr. injection Htr as <-.
      cbn [gb gb_nm]. apply pv_refl with (s := s0); [intros ? ? []|exact H].
    - intros o ty s0 s H Htr. cbn [trans_x] in Htr. injection Htr as <-.
      cbn [gb]. apply pv_refl with (s := s0); [intros ? ? []|exact H].
  Qed.

  (* ---- inverting the equations of talg_of (after fbwd4) ---- *)

  Lemma gb_teq_inv l r k p :
    trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T l r = ta_ok k -> In p k ->
    trans_x Fkd Gend T l = ta_ok (fst p) /\ trans_x Fkd Gend T r = ta_ok (snd p).
  Proof.
    unfold trans_eq. intros H Hp.
    destruct (trans_x Fkd Gend T l) as [l'|w] eqn:El; [|discriminate H].
    destruct (trans_x Fkd Gend T r) as [r'|w] eqn:Er; [|discriminate H].
    destruct (talg_term_eqb _ _ _ _ _ _ l' r'); injection H as <-; [destruct Hp|].
    destruct Hp as [<-|[]]. split; reflexivity.
  Qed.

  Lemma gb_col_inv : forall es k p,
    talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es = ta_ok k -> In p k ->
    exists ce, In ce es /\ ceq_ctx ce = [] /\
      trans_x Fkd Gend T (ceq_lhs ce) = ta_ok (fst p) /\
      trans_x Fkd Gend T (ceq_rhs ce) = ta_ok (snd p).
  Proof.
    induction es as [|e es IH]; intros k p Hk Hp; cbn [talg_col_eqs] in Hk.
    - injection Hk as <-. destruct Hp.
    - destruct (ceq_ctx e) as [|c0 cs] eqn:Ectx.
      + destruct (has_type_type _) as [[|]|]; [| |discriminate Hk].
        * destruct (trans_eq _ _ _ _ _ _ _ _ T _ _) as [k1|w] eqn:Et; [|discriminate Hk].
          destruct (talg_col_eqs _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:Er2;
            [|discriminate Hk].
          injection Hk as <-. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
          -- destruct (gb_teq_inv _ _ _ _ Et Hp) as [E1 E2].
             exists e. split; [left; reflexivity|]. split; [exact Ectx|].
             split; assumption.
          -- destruct (IH k2 p eq_refl Hp) as [ce [Hce R]].
             exists ce. split; [right; exact Hce|exact R].
        * destruct (IH k p Hk Hp) as [ce [Hce R]].
          exists ce. split; [right; exact Hce|exact R].
      + destruct (IH k p Hk Hp) as [ce [Hce R]].
        exists ce. split; [right; exact Hce|exact R].
  Qed.

  Lemma gb_sch_eq_inv e : forall k p,
    talg_sch_eq Vd Tyd End Symd Fkd Attd Gend Skd Objd T e = ta_ok k -> In p k ->
    exists x q, In x (sat_en End T (sch_eq_en e)) /\ sat_repr T x = Some q /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q
                           (col_sch_lift (sch_eq_lhs e))) = ta_ok (fst p) /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q
                           (col_sch_lift (sch_eq_rhs e))) = ta_ok (snd p).
  Proof.
    unfold talg_sch_eq.
    generalize (sat_en End T (sch_eq_en e)) as xs.
    induction xs as [|x xs IH]; intros k p Hk Hp; cbn in Hk.
    - injection Hk as <-. destruct Hp.
    - destruct (sat_repr T x) as [q|] eqn:Eq; [|discriminate Hk].
      destruct (trans_eq _ _ _ _ _ _ _ _ T _ _) as [k1|w] eqn:Et; [|discriminate Hk].
      match type of Hk with
      | match ?g0 with _ => _ end = _ => destruct g0 as [k2|w] eqn:Eg; [|discriminate Hk]
      end.
      injection Hk as <-. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
      + destruct (gb_teq_inv _ _ _ _ Et Hp) as [E1 E2].
        exists x, q. split; [left; reflexivity|]. split; [exact Eq|].
        split; assumption.
      + destruct (IH k2 p eq_refl Hp) as (x' & q' & Hx & R).
        exists x', q'. split; [right; exact Hx|exact R].
  Qed.

  Lemma gb_sch_inv : forall es k p,
    talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T es = ta_ok k -> In p k ->
    exists e x q, In e es /\
      In x (sat_en End T (sch_eq_en e)) /\ sat_repr T x = Some q /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q
                           (col_sch_lift (sch_eq_lhs e))) = ta_ok (fst p) /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q
                           (col_sch_lift (sch_eq_rhs e))) = ta_ok (snd p).
  Proof.
    induction es as [|e es IH]; intros k p Hk Hp; cbn [talg_sch_eqs] in Hk.
    - injection Hk as <-. destruct Hp.
    - destruct (sch_side_is_entity (sch_eq_lhs e)) eqn:Es.
      + destruct (IH k p Hk Hp) as (e' & x & q & He & R).
        exists e', x, q. split; [right; exact He|exact R].
      + destruct (talg_sch_eq _ _ _ _ _ _ _ _ _ T e) as [k1|w] eqn:E1; [|discriminate Hk].
        destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:E2;
          [|discriminate Hk].
        injection Hk as <-. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
        * destruct (gb_sch_eq_inv e k1 p E1 Hp) as (x & q & R).
          exists e, x, q. split; [left; reflexivity|exact R].
        * destruct (IH k2 p eq_refl Hp) as (e' & x & q & He & R).
          exists e', x, q. split; [right; exact He|exact R].
  Qed.

  (* ---- schema terms substituted at an entity term ---- *)

  Definition gs_sconv (s : sort Ty En) : Ty + En :=
    match s with s_ty ty => inl ty | s_en e => inr e end.

  Lemma gs_objs_lift : forall (t : stm) p, In p (term_objs t) ->
    In p (term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall p, In p (term_objs t) ->
         In p (term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t)))
      _ _ _ _ _ _ _).
    - intros y p [].
    - intros f args IH p Hp. cbn [col_sch_lift term_objs] in *.
      apply in_flat_map in Hp. destruct Hp as [a [Ha Hpa]].
      apply in_flat_map. exists (col_sch_lift a). split; [apply in_map; exact Ha|].
      rewrite Forall_forall in IH. exact (IH a Ha p Hpa).
    - intros a u IH p Hp. exact (IH p Hp).
    - intros a u IH p Hp. exact (IH p Hp).
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty p Hp. exact Hp.
  Qed.

  Lemma gs_s1id w : forall t : itm,
    subst1 Vd w (@t_var V Ty Sym Fk Att Gen Sk Obj w) t = t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => subst1 Vd w (@t_var V Ty Sym Fk Att Gen Sk Obj w) t = t)
      _ _ _ _ _ _ _).
    - intros y. cbn [subst1]. destruct (Vd y w) as [->|_]; reflexivity.
    - intros f args IH. cbn [subst1]. f_equal.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [subst1]. rewrite IH. reflexivity.
    - intros a u IH. cbn [subst1]. rewrite IH. reflexivity.
    - intros e0. reflexivity.
    - intros e0. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma gs_subst_sort L (G : dp_ctx V Ty En) w en (r : itm) : forall (t : stm) srt,
    has_sort obj_test D [] [(w, en)] t srt ->
    ksI L G r = Some (inr en) ->
    (forall p, In p (term_objs t) -> In p (col_objs (inst_collage P)) \/ In p L) ->
    ksI L G (subst1 Vd w r (col_sch_lift (Gen := Gen) (Sk := Sk) t))
      = Some (gs_sconv srt).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D [] [(w, en)] t srt ->
        ksI L G r = Some (inr en) ->
        (forall p, In p (term_objs t) -> In p (col_objs (inst_collage P)) \/ In p L) ->
        ksI L G (subst1 Vd w r (col_sch_lift (Gen := Gen) (Sk := Sk) t))
          = Some (gs_sconv srt))
      _ _ _ _ _ _ _).
    - intros y srt H Hr _. apply Proofs.map_trans_respects_core.hs_var1 in H.
      destruct H as [-> ->]. cbn [col_sch_lift subst1].
      destruct (Vd w w) as [_|C0]; [exact Hr | exfalso; apply C0; reflexivity].
    - intros f args HF srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [-> [H1 H2]]]].
      cbn [col_sch_lift subst1 gs_sconv].
      apply (ksort_sym_intro _ _ _ _ (map inl dom)).
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. cbn in H1.
        exact (Proofs.base_term_type.maps_to_lookup Symd _ _ _ H1).
      + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
        * inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had Hr).
          intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
        * apply IH; [inversion HF; assumption|].
          intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
    - intros a arg IH srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_att_inv _ _ _ _ _ _ _ H)
        as [en' [ty [-> [H1 H2]]]].
      cbn [col_sch_lift subst1].
      apply (ksort_att_intro _ _ _ _ (inr en')).
      + rewrite lk_nonobj_wv by (intros; reflexivity). rewrite g_lk_att. cbn in H1.
        assert (Ea : assoc_lookup Attd a (col_atts (inst_collage P)) = Some (en', ty))
          by exact (Proofs.base_term_type.maps_to_lookup Attd _ _ _ H1).
        rewrite Ea. reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros k arg IH srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_fk_inv _ _ _ _ _ _ _ H)
        as [e1 [e2 [-> [H1 H2]]]].
      cbn [col_sch_lift subst1].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite Proofs.sigma_pw_trans_sort.ks_fk. cbn in H1.
        assert (Ek : assoc_lookup Fkd k (col_fks (inst_collage P)) = Some (e1, e2))
          by exact (Proofs.base_term_type.maps_to_lookup Fkd _ _ _ H1).
        rewrite Ek. reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty srt H _ Ho. apply Proofs.map_trans_respects_core.hs_obj_inv in H.
      subst srt. cbn [col_sch_lift subst1 gs_sconv].
      apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv.
      apply Ho. left. reflexivity.
  Qed.

  Lemma gb_objs_in ce p : In ce (col_eqs (inst_collage P)) ->
    In p (term_objs (ceq_lhs ce)) \/ In p (term_objs (ceq_rhs ce)) ->
    In p (col_objs (inst_collage P)).
  Proof.
    intros Hce Hp. unfold col_objs. apply in_flat_map. exists ce.
    split; [exact Hce|]. apply in_or_app. exact Hp.
  Qed.

  (* ---- (e1): a ground equation of C ---- *)

  Lemma gb_e1 ce lt rt : In ce (col_eqs C) -> ceq_ctx ce = [] ->
    trans_x Fkd Gend T (ceq_lhs ce) = ta_ok lt ->
    trans_x Fkd Gend T (ceq_rhs ce) = ta_ok rt ->
    forall l rho s, ksT l [] lt = Some s -> ksT l [] rt = Some s ->
    provI (l ++ Lfix) [] (gb rho lt) (gb rho rt).
  Proof.
    intros Hce Hctx El Er l rho s H1 H2.
    pose proof (Hout ce Hce Hctx) as Hce0.
    pose proof Hce0 as Hc1.
    unfold inst_collage in Hc1. cbn zeta in Hc1. cbn [col_eqs sch_collage] in Hc1.
    rewrite !in_app_iff in Hc1.
    destruct Hc1 as [[Hc1|Hc1]|Hc1]; apply in_map_iff in Hc1;
      destruct Hc1 as [e [Ee He]]; subst ce.
    - unfold sch_eq_to_col in Hctx. cbn [ceq_ctx] in Hctx. discriminate Hctx.
    - rename e into u.
      unfold ts_eq_to_col in El, Er, Hctx. cbn [ceq_ctx ceq_lhs ceq_rhs] in El, Er, Hctx.
      assert (Hcx : ts_eq_ctx u = []).
      { destruct (ts_eq_ctx u) as [|q0 l0]; [reflexivity|cbn in Hctx; discriminate Hctx]. }
      rewrite gb_txts in El, Er. injection El as <-. injection Er as <-.
      rewrite !gb_ts.
      apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx u)).
      + apply pv_ax with (s := gb_lift s).
        * exact (gb_kbeq _ _ (gb_in_ts u He)).
        * rewrite Hcx. intros x s0 [].
        * unfold sort_of. rewrite Hcx. exact (gb_sort_ts l [] _ s H1).
        * unfold sort_of. rewrite Hcx. exact (gb_sort_ts l [] _ s H2).
      + intros ? ? [].
      + intros x s0 Hx. unfold sort_of in Hx. rewrite Hcx in Hx.
        cbn [ts_ctx_to_col map kb_sort ctx_lookup] in Hx. discriminate Hx.
    - destruct (HIW e He) as [s0 [S1 S2]].
      unfold sort_of in S1, S2.
      unfold inst_eq_to_col in El, Er, Hce0. cbn [ceq_lhs ceq_rhs] in El, Er.
      assert (S1' : ksI (l ++ Lfix) [] (ieq_lhs e) = Some s0).
      { eapply ks_wv_restrict; [exact S1|]. intros p Hp. left.
        exact (gb_objs_in _ p Hce0 (or_introl Hp)). }
      assert (S2' : ksI (l ++ Lfix) [] (ieq_rhs e) = Some s0).
      { eapply ks_wv_restrict; [exact S2|]. intros p Hp. left.
        exact (gb_objs_in _ p Hce0 (or_intror Hp)). }
      pose proof (gb_K (l ++ Lfix) rho _ _ _ S1' El) as K1.
      pose proof (gb_K (l ++ Lfix) rho _ _ _ S2' Er) as K2.
      assert (AX : provI (l ++ Lfix) [] (ieq_lhs e) (ieq_rhs e)).
      { apply pv_ax with (s := s0).
        - exact (gb_kbeq _ _ Hce0).
        - intros ? ? [].
        - exact S1'.
        - exact S2'. }
      eapply pv_trans; [apply pv_symm; exact K1|].
      eapply pv_trans; [exact AX|exact K2].
  Qed.

  (* ---- (e2): a schema equation read at a row representative ---- *)

  Lemma gb_e2 e x q lt rt : In e (sch_eqs S) ->
    In x (sat_en End T (sch_eq_en e)) -> sat_repr T x = Some q ->
    trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
      = ta_ok lt ->
    trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e)))
      = ta_ok rt ->
    forall L rho, provI L [] (gb rho lt) (gb rho rt).
  Proof.
    intros He Hx Hq El Er L rho.
    destruct (HSW e He) as [Hen [srt [Hl Hr]]].
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in Hl, Hr.
    destruct (str_sat_en_row End T x (sch_eq_en e) Hx) as [r Hrow].
    pose proof PT as PT'. destruct PT' as (P1 & P2 & _).
    rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x _ r P1 Hrow) in Hq.
    injection Hq as <-.
    assert (HrL : ksI L [] r = Some (inr (sch_eq_en e))).
    { apply g_ks_wv. pose proof (P2 _ _ _ Hrow) as Hre.
      unfold pres_en_term, sort_of, col_theory in Hre. exact Hre. }
    assert (Hce := gb_in_sch e He).
    assert (O1 : forall p, In p (term_objs (sch_eq_lhs e)) ->
              In p (col_objs (inst_collage P)) \/ In p L).
    { intros p Hp. left. apply (gb_objs_in _ p Hce). left.
      exact (gs_objs_lift _ p Hp). }
    assert (O2 : forall p, In p (term_objs (sch_eq_rhs e)) ->
              In p (col_objs (inst_collage P)) \/ In p L).
    { intros p Hp. left. apply (gb_objs_in _ p Hce). right.
      exact (gs_objs_lift _ p Hp). }
    pose proof (gs_subst_sort L [] _ _ r _ _ Hl HrL O1) as S1.
    pose proof (gs_subst_sort L [] _ _ r _ _ Hr HrL O2) as S2.
    pose proof (gb_K L rho _ _ _ S1 El) as K1.
    pose proof (gb_K L rho _ _ _ S2 Er) as K2.
    assert (MID : provI L []
              (subst1 Vd (sch_eq_var e) r (col_sch_lift (sch_eq_lhs e)))
              (subst1 Vd (sch_eq_var e) r (col_sch_lift (sch_eq_rhs e)))).
    { assert (HV : ksI L [(sch_eq_var e, @inr Ty En (sch_eq_en e))]
                     (@t_var V Ty Sym Fk Att Gen Sk Obj (sch_eq_var e))
                   = Some (inr (sch_eq_en e))).
      { cbn [kb_sort ctx_lookup].
        destruct (Vd (sch_eq_var e) (sch_eq_var e)) as [_|C0];
          [reflexivity|exfalso; apply C0; reflexivity]. }
      rewrite <- !(Proofs.sigma_talg_presents_repr_ffwd2.subst1_tm Vd (sch_eq_var e) r).
      apply pv_subst with (theta := [(sch_eq_var e, @inr Ty En (sch_eq_en e))]).
      - apply pv_ax with (s := gs_sconv srt).
        + exact (gb_kbeq _ _ Hce).
        + intros y s0 [Ey|[]]. injection Ey as <- <-.
          cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
          apply in_map. exact Hen.
        + unfold sort_of.
          pose proof (gs_subst_sort L _ _ _ _ _ _ Hl HV O1) as X.
          rewrite gs_s1id in X. exact X.
        + unfold sort_of.
          pose proof (gs_subst_sort L _ _ _ _ _ _ Hr HV O2) as X.
          rewrite gs_s1id in X. exact X.
      - intros ? ? [].
      - intros y s0 Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
        destruct (Vd y (sch_eq_var e)) as [->|ny]; [|discriminate Hy].
        injection Hy as <-. cbv beta.
        destruct (Vd (sch_eq_var e) (sch_eq_var e)) as [_|C0];
          [exact HrL|exfalso; apply C0; reflexivity]. }
    eapply pv_trans; [apply pv_symm; exact K1|].
    eapply pv_trans; [exact MID|exact K2].
  Qed.

  Lemma gb_HEQ l rho lt rt s : In (lt, rt) (talg_eqs A) ->
    ksT l [] lt = Some s -> ksT l [] rt = Some s ->
    provI (l ++ Lfix) [] (gb rho lt) (gb rho rt).
  Proof.
    intros Hp H1 H2. pose proof HA as HA'. unfold talg_of in HA'.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ T (col_eqs C)) as [e1|w] eqn:Ee1;
      [|discriminate HA'].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T (sch_eqs S)) as [e2|w] eqn:Ee2;
      [|discriminate HA'].
    injection HA' as EA. rewrite <- EA in Hp. cbn [talg_eqs] in Hp.
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    - destruct (gb_col_inv _ _ _ Ee1 Hp) as (ce & Hce & Hctx & El & Er).
      exact (gb_e1 ce _ _ Hce Hctx El Er l rho s H1 H2).
    - destruct (gb_sch_inv _ _ _ Ee2 Hp) as (e & x & q & He & Hx & Hq & El & Er).
      exact (gb_e2 e x q _ _ He Hx Hq El Er _ rho).
  Qed.

  (* ---- every proof over the type algebra reads to one over P ---- *)

  Lemma gb_main l : forall th (t t' : tT), provT l th t t' ->
    forall rho,
      (forall x s', ksT l th (@t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                    ksI (l ++ Lfix) [] (rho x) = Some (gb_lift s')) ->
      provI (l ++ Lfix) [] (gb rho t) (gb rho t').
  Proof.
    intros th t t' H.
    induction H as [c0 t s Hd Hs | c0 t t' _ IH | c0 t t' t'' H1 IH1 H2 IH2
                   | c0 l0 r0 s Hin Hd H1 H2 | c0 f ts us s Hd _ IH H1 H2
                   | c0 a x x' s Hx IH H1 H2 | c0 k x x' s Hx IH H1 H2
                   | gamma theta x x' sg Hx IH Hd Hm | c0
                   | c0 x y xs ys _ IH _ IH2]
      using pv_mut with (P0 := fun th ts us _ => forall rho,
        (forall x s', ksT l th (@t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                      ksI (l ++ Lfix) [] (rho x) = Some (gb_lift s')) ->
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI (l ++ Lfix)) []
          (map (gb rho) ts) (map (gb rho) us));
      intros rho Hr.
    - apply pv_refl with (s := gb_lift s).
      + intros ? ? [].
      + unfold sort_of in *. exact (gb_sort l c0 rho Hr t s Hs).
    - apply pv_symm. exact (IH rho Hr).
    - eapply pv_trans; [exact (IH1 rho Hr) | exact (IH2 rho Hr)].
    - cbn [col_to_kb kb_eqs] in Hin. unfold with_vals, talg_collage in Hin.
      cbn [col_eqs] in Hin. rewrite !map_app, !in_app_iff in Hin.
      destruct Hin as [[Hin|Hin]|Hin].
      + apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [e [<- He]].
        unfold col_eq_to_kb, ts_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
        injection Eq as <- <- <-.
        rewrite !gb_ts.
        apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx e)).
        * apply pv_ax with (s := gb_lift s).
          -- exact (gb_kbeq _ _ (gb_in_ts e He)).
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
          -- unfold sort_of in *. exact (gb_sort_ts l _ _ s H1).
          -- unfold sort_of in *. exact (gb_sort_ts l _ _ s H2).
        * intros ? ? [].
        * intros x s0 Hx. unfold sort_of in *.
          rewrite (gb_ctx_ts _ x _ l) in Hx.
          destruct (ksT l (ts_ctx_to_col (ts_eq_ctx e)) (@t_var _ _ _ _ _ _ _ _ x))
            as [s1|] eqn:E1; [|discriminate].
          cbn in Hx. injection Hx as <-. exact (Hr x s1 E1).
      + apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[lt rt] [<- He]].
        unfold col_eq_to_kb, talg_eq_to_col in Eq.
        cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-.
        unfold sort_of in H1, H2.
        exact (gb_HEQ l rho lt rt s He H1 H2).
      + apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[o ty] [<- He]].
        unfold col_eq_to_kb, val_eq in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-. cbn [gb].
        apply pv_refl with (s := inl ty).
        * intros ? ? [].
        * unfold sort_of. apply ksort_obj_intro. apply lk_obj_in.
          apply colobjs_wv. right. apply in_or_app. left. exact He.
    - rewrite !gb_sym.
      apply pv_sym with (s := gb_lift s).
      + intros ? ? [].
      + exact (IH rho Hr).
      + rewrite <- gb_sym. unfold sort_of in *. exact (gb_sort l c0 rho Hr _ s H1).
      + rewrite <- gb_sym. unfold sort_of in *. exact (gb_sort l c0 rho Hr _ s H2).
    - destruct a.
    - destruct k.
    - rewrite !gb_subst. apply IH.
      intros y s' Hy.
      apply (gb_sort l gamma rho Hr).
      unfold ctx_morphism, sort_of in Hm. exact (Hm y s' Hy).
    - constructor.
    - cbn [map]. constructor; [exact (IH rho Hr) | exact (IH2 rho Hr)].
  Qed.

  Lemma fbg_core (t t' : itm) tau s s' :
    vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t
      = Some (inl tau) ->
    vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t'
      = Some (inl tau) ->
    trans_x Fkd Gend T t = ta_ok s ->
    trans_x Fkd Gend T t' = ta_ok s' ->
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
    vals_eq Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t t'.
  Proof.
    intros H1 H2 E1 E2 [l Hp].
    set (LL := term_objs t ++ term_objs t' ++ l ++ Lfix).
    exists LL.
    set (rho := fun _ : V => dflt).
    unfold vals_sort, sort_of in H1, H2.
    assert (S1 : ksI LL [] t = Some (inl tau)).
    { eapply ks_wv_mono; [|exact H1]. intros p Hp'. unfold LL.
      apply in_or_app. left. exact Hp'. }
    assert (S2 : ksI LL [] t' = Some (inl tau)).
    { eapply ks_wv_mono; [|exact H2]. intros p Hp'. unfold LL.
      apply in_or_app. right. apply in_or_app. left. exact Hp'. }
    pose proof (gb_K LL rho _ _ _ S1 E1) as K1.
    pose proof (gb_K LL rho _ _ _ S2 E2) as K2.
    assert (M : provI LL [] (gb rho s) (gb rho s')).
    { eapply pv_mono; [|exact (gb_main l [] s s' Hp rho
                                  (fun x s0 H => ltac:(discriminate H)))].
      intros p Hp'. unfold LL. apply in_or_app. right. apply in_or_app. right.
      exact Hp'. }
    eapply pv_trans; [exact K1|].
    eapply pv_trans; [exact M|apply pv_symm; exact K2].
  Qed.
End FBG.

Lemma faith_bwd_gen_proof : Proofs.sigma_types_if_g35.faith_bwd_gen.
Proof.
  unfold Proofs.sigma_types_if_g35.faith_bwd_gen.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls Vd Tyd Symd Fkd Attd Gend Skd Objd End
    java_tys obj_test S P C T A HPS HA HCs PT Hens HSW Hout HIW
    t t' tau s s' H1 H2 H3 H4 H5.
  subst S.
  exact (fbg_core Vd Tyd Symd Fkd Attd Gend Skd Objd End java_tys obj_test P C T A
           HA HCs PT Hens HSW Hout HIW t t t' tau s s' H1 H2 H3 H4 H5).
Qed.

Print Assumptions faith_bwd_gen_proof.
