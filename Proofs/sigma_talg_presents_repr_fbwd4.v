(* Piece sigma-talg-presents-repr, faith direction eqI => eqS (fbwd4):
   discharges fb2_HEQ by routing around it.  fb4_main is fb_main
   (sigma_talg_presents_repr_fbwd.v) with the talg-equation hypothesis
   weakened to equations whose two sides are sorted in the empty
   context (the only way pv_ax uses them).  Such equations of the type
   algebra are (e1) ground typeside equations of the collage, read
   identically, and (e2) schema equations instantiated at a row
   representative, proved via pv_subst at the abstraction str_abs of the
   representative and fb2_K2.  Result: the backward halves of
   br_faith_S / br_faith_T with no named Prop left.  No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.base_decide_sound
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back
  Proofs.sigma_talg_presents_repr_fbwd Proofs.sigma_talg_presents_repr_fbwd2
  Proofs.sigma_talg_presents_repr_fbwd3.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_rows
  Proofs.sigma_types_commute_presents Proofs.sigma_tables Proofs.sigma_pres
  Spec.sigma_tables Spec.base_mapping_check Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_talg_presents_repr Spec.base_schema_check
  Proofs.map_trans_respects_core Proofs.base_term_type Proofs.sigma_talg_presents_repr_ffwd2.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Ltac case_ta4 H E :=
  first
    [ match type of H with
      | context [match ?X with ta_ok _ => _ | ta_stop _ => _ end] =>
          let R := fresh "R" in remember X as R eqn:E in H; destruct R
      end
    | match type of H with
      | context [match ?X with ta_stop _ => _ | ta_ok _ => _ end] =>
          let R := fresh "R" in remember X as R eqn:E in H; destruct R
      end ].

(* ------------------------------------------------------------------ *)
(* fb_main with a sort-guarded talg-equation hypothesis.               *)
(* ------------------------------------------------------------------ *)

Section Fb4Main.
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

  (* A term sorted in the empty context has no variables, so its
     reading does not depend on rho. *)
  Lemma fb4_rho_indep syms : forall (t : tT) s,
    kb_sort Vd Tyd Symd esd esd esd tgd Objd esd syms [] t = Some s ->
    forall rho rho', fb_beta nm rho t = fb_beta nm rho' t.
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj Q) end.
    - intros x s H. cbn [kb_sort ctx_lookup] in H. discriminate.
    - intros f args IH s H rho rho'.
      apply ksort_sym_inv in H. destruct H as [ss [_ Hargs]].
      rewrite !fb_beta_sym. f_equal. apply map_ext_in. intros a Ha.
      destruct (Forall2_in_l _ _ _ _ _ _ Hargs Ha) as [x Hx].
      rewrite Forall_forall in IH. exact (IH a Ha x Hx rho rho').
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros kk s _ rho rho'. reflexivity.
    - intros o ty s _ rho rho'. reflexivity.
  Qed.

  Variable Hc : In c (sch_ens S).
  Variable Lfix : list (Obj * Ty).
  Variable HOBJ : forall p, In p (col_objs (talg_collage (sch_ts S) A)) ->
    In p (col_objs (sch_col S)) \/ In p Lfix.
  Variable HSK : forall kk ty L, In (kk, ty) (talg_sks A) ->
    ksS L G0 (nm kk) = Some (inl ty).
  Variable HEQ4 : forall l rho lt rt s, In (lt, rt) (talg_eqs A) ->
    ksT l [] lt = Some s -> ksT l [] rt = Some s ->
    provS (l ++ Lfix) G0 (fb_beta nm rho lt) (fb_beta nm rho rt).

  Lemma fb4_ctx_decl L : ctx_declared (thS L) G0.
  Proof.
    intros x s [E|[]]. injection E as <- <-.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
    apply in_map. exact Hc.
  Qed.

  Lemma fb4_main l : forall th (t t' : tT), provT l th t t' ->
    forall rho,
      (forall x s', ksT l th (@t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                    ksS (l ++ Lfix) G0 (rho x) = Some (fb_lift s')) ->
      provS (l ++ Lfix) G0 (fb_beta nm rho t) (fb_beta nm rho t').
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
        (forall x s', ksT l th (@t_var _ _ _ _ _ _ _ _ x) = Some s' ->
                      ksS (l ++ Lfix) G0 (rho x) = Some (fb_lift s')) ->
        provable_args Vd Tyd Symd Fkd Attd esd esd Objd End (thS (l ++ Lfix)) G0
          (map (fb_beta nm rho) ts) (map (fb_beta nm rho) us));
      intros rho Hr.
    - (* refl *)
      apply pv_refl with (s := fb_lift s).
      + apply fb4_ctx_decl.
      + unfold sort_of in *.
        exact (fb_sort Vd Tyd Symd Fkd Attd Skd Objd End S A nm Lfix HOBJ
                 l c0 G0 rho HG Hr t s Hs).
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
          -- unfold sort_of in *.
             exact (fb_sort_ts Vd Tyd Symd Fkd Attd Skd Objd End S A Lfix HOBJ l _ _ s H1).
          -- unfold sort_of in *.
             exact (fb_sort_ts Vd Tyd Symd Fkd Attd Skd Objd End S A Lfix HOBJ l _ _ s H2).
        * apply fb4_ctx_decl.
        * intros x s0 Hx. unfold sort_of in *.
          rewrite (fb_ctx_ts Vd Tyd Symd Fkd Attd Skd Objd End S A _ x _ l) in Hx.
          destruct (ksT l (ts_ctx_to_col (ts_eq_ctx e)) (@t_var _ _ _ _ _ _ _ _ x))
            as [s1|] eqn:E1; [|discriminate].
          cbn in Hx. injection Hx as <-. exact (Hr x s1 E1).
      + (* type-algebra equation: guarded by its sorts in [] *)
        apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[lt rt] [<- He]].
        unfold col_eq_to_kb, talg_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-.
        unfold sort_of in H1, H2.
        exact (HEQ4 l rho lt rt s He H1 H2).
      + (* declared value *)
        apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[o ty] [<- He]].
        unfold col_eq_to_kb, val_eq in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-. cbn [fb_beta].
        apply pv_refl with (s := inl ty).
        * apply fb4_ctx_decl.
        * unfold sort_of. apply ksort_obj_intro. apply lk_obj_in.
          apply colobjs_wv. right. apply in_or_app. left. exact He.
    - (* sym *)
      rewrite !fb_beta_sym.
      apply pv_sym with (s := fb_lift s).
      + apply fb4_ctx_decl.
      + exact (IH rho Hr).
      + rewrite <- fb_beta_sym. unfold sort_of in *.
        exact (fb_sort Vd Tyd Symd Fkd Attd Skd Objd End S A nm Lfix HOBJ
                 l c0 G0 rho HG Hr _ s H1).
      + rewrite <- fb_beta_sym. unfold sort_of in *.
        exact (fb_sort Vd Tyd Symd Fkd Attd Skd Objd End S A nm Lfix HOBJ
                 l c0 G0 rho HG Hr _ s H2).
    - destruct a.
    - destruct k.
    - (* subst *)
      rewrite !fb_beta_subst. apply IH.
      intros y s' Hy.
      apply (fb_sort Vd Tyd Symd Fkd Attd Skd Objd End S A nm Lfix HOBJ l gamma G0 rho HG Hr).
      unfold ctx_morphism, sort_of in Hm. exact (Hm y s' Hy).
    - constructor.
    - cbn [map]. constructor; [exact (IH rho Hr) | exact (IH2 rho Hr)].
  Qed.

  Lemma fb4_talg_equal_sound : forall (s s' : tT) rho,
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0
      (fb_beta nm rho s) (fb_beta nm rho s').
  Proof.
    intros s s' rho [l Hp]. exists (l ++ Lfix).
    apply (fb4_main l [] s s' Hp rho).
    intros x s0 H. discriminate H.
  Qed.
End Fb4Main.

(* ------------------------------------------------------------------ *)
(* Discharging the guarded talg-equation hypothesis at a presented     *)
(* instance: every equation of the type algebra is (e1) a ground       *)
(* typeside equation of the collage or (e2) a schema equation read at  *)
(* a row representative.                                               *)
(* ------------------------------------------------------------------ *)

Section Fb4.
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
  Local Abbreviation tS := (term V Ty Sym Fk Att Empty_set Empty_set Obj).

  Variable P : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd (inst_sch P)
                  C T = ta_ok A.
  Variable Hsks : col_sks C = [].
  Variable PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T.
  Variable v : V.
  Variable c : En.
  Variable g : Gen.
  Variable Hgens : col_gens (inst_collage P) = [(g, c)].
  Variable Hc : In c (sch_ens (inst_sch P)).

  Local Abbreviation S := (inst_sch P).
  Local Notation D := (Spec.base_schema_check.sch_decls java_tys S).
  Local Notation thS L := (col_to_kb (with_vals (sch_col S) L)).
  Local Notation ksS L gm t :=
    (kb_sort Vd Tyd Symd Fkd Attd esd esd Objd End (kb_syms (thS L)) gm t).
  Local Notation provS L :=
    (provable Vd Tyd Symd Fkd Attd esd esd Objd End (thS L)).
  Local Notation thT l := (col_to_kb (with_vals (talg_collage (sch_ts S) A) l)).
  Local Notation ksT l gm t :=
    (kb_sort Vd Tyd Symd esd esd esd tgd Objd esd (kb_syms (thT l)) gm t).
  Local Abbreviation G0 := [(v, @inr Ty En c)].
  Local Notation rd t :=
    (trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
       (col_sch_lift (Gen := Gen) (Sk := Sk) t))).
  Local Notation nm := (fb2_nm T v).

  Variable HSW : forall e, In e (sch_eqs S) -> Spec.base_schema_check.sch_eq_wf java_tys obj_test S e.
  Variable HCE : forall ce, In ce (col_eqs C) -> ceq_ctx ce = [] ->
    exists u, In u (ts_eqs (sch_ts S)) /\ ce = ts_eq_to_col u.
  Variable HK1 : fb2_K1 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g.

  (* ---- generic term facts ---- *)

  Definition fb4_sconv (s : sort Ty En) : Ty + En :=
    match s with s_ty ty => inl ty | s_en e => inr e end.

  Lemma fb4_cd L : ctx_declared (thS L) G0.
  Proof.
    intros x s [E|[]]. injection E as <- <-.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
    apply in_map. exact Hc.
  Qed.

  Lemma fb4_subst_sort L (G : dp_ctx V Ty En) w en (r : tS) : forall (t : tS) srt,
    has_sort obj_test D [] [(w, en)] t srt ->
    ksS L G r = Some (inr en) ->
    (forall p, In p (term_objs t) -> In p L) ->
    ksS L G (subst1 Vd w r t) = Some (fb4_sconv srt).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D [] [(w, en)] t srt ->
        ksS L G r = Some (inr en) ->
        (forall p, In p (term_objs t) -> In p L) ->
        ksS L G (subst1 Vd w r t) = Some (fb4_sconv srt))
      _ _ _ _ _ _ _).
    - intros y srt H Hr _. apply Proofs.map_trans_respects_core.hs_var1 in H.
      destruct H as [-> ->]. cbn [subst1].
      destruct (Vd w w) as [_|C0]; [exact Hr | exfalso; apply C0; reflexivity].
    - intros f args HF srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [-> [H1 H2]]]].
      cbn [subst1 fb4_sconv].
      apply (ksort_sym_intro _ _ _ _ (map inl dom)).
      + rewrite Proofs.map_trans_respects_core.lk_sch_sym. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Symd _ _ _ H1). reflexivity.
      + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; constructor.
        * inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had Hr).
          intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
        * apply IH; [inversion HF; assumption|].
          intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
    - intros a arg IH srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_att_inv _ _ _ _ _ _ _ H)
        as [en' [ty [-> [H1 H2]]]].
      cbn [subst1].
      apply (ksort_att_intro _ _ _ _ (inr en')).
      + rewrite Proofs.map_trans_respects_core.lk_sch_att. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Attd _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros k arg IH srt H Hr Ho.
      destruct (Proofs.map_trans_respects_core.hs_fk_inv _ _ _ _ _ _ _ H)
        as [e1 [e2 [-> [H1 H2]]]].
      cbn [subst1].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite Proofs.map_trans_respects_core.lk_sch_fk. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Fkd _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty srt H _ Ho. apply Proofs.map_trans_respects_core.hs_obj_inv in H.
      subst srt. cbn [subst1 fb4_sconv].
      apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv. right.
      apply Ho. left. reflexivity.
  Qed.

  Lemma fb4_objs w (E : tS) : forall (t : tS) p,
    In p (term_objs t) -> In p (term_objs (subst1 Vd w E t)).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall p, In p (term_objs t) -> In p (term_objs (subst1 Vd w E t)))
      _ _ _ _ _ _ _).
    - intros y p [].
    - intros f args IH p Hp. cbn [subst1 term_objs] in *.
      apply in_flat_map in Hp. destruct Hp as [a [Ha Hpa]].
      apply in_flat_map. exists (subst1 Vd w E a). split; [apply in_map; exact Ha|].
      rewrite Forall_forall in IH. exact (IH a Ha p Hpa).
    - intros a u IH p Hp. exact (IH p Hp).
    - intros a u IH p Hp. exact (IH p Hp).
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty p Hp. exact Hp.
  Qed.

  Lemma fb4_s1id w : forall t : tS,
    subst1 Vd w (@t_var V Ty Sym Fk Att Empty_set Empty_set Obj w) t = t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => subst1 Vd w (@t_var V Ty Sym Fk Att Empty_set Empty_set Obj w) t = t)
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

  Lemma fb4_sort_is_ty w en (t : tS) srt :
    has_sort obj_test D [] [(w, en)] t srt ->
    sch_side_is_entity t = false -> exists tau, srt = s_ty tau.
  Proof.
    intros H Hn. destruct t as [y|f args|a u|k u|e0|e0|o ty]; cbn in Hn;
      try discriminate Hn.
    - destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [-> _]]]. eexists; reflexivity.
    - destruct (Proofs.map_trans_respects_core.hs_att_inv _ _ _ _ _ _ _ H)
        as [en' [ty [-> _]]]. eexists; reflexivity.
    - destruct e0.
    - destruct e0.
    - apply Proofs.map_trans_respects_core.hs_obj_inv in H. subst srt.
      eexists; reflexivity.
  Qed.

  Lemma fb4_rd w en (E : tS) q :
    subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
      (col_sch_lift (Gen := Gen) (Sk := Sk) E) = q ->
    forall (u : tS) srt, has_sort obj_test D [] [(w, en)] u srt ->
    subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
      (col_sch_lift (Gen := Gen) (Sk := Sk) (subst1 Vd w E u))
    = subst1 Vd w q (col_sch_lift (Gen := Gen) (Sk := Sk) u).
  Proof.
    intros HE.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun u => forall srt, has_sort obj_test D [] [(w, en)] u srt ->
        subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
          (col_sch_lift (Gen := Gen) (Sk := Sk) (subst1 Vd w E u))
        = subst1 Vd w q (col_sch_lift (Gen := Gen) (Sk := Sk) u))
      _ _ _ _ _ _ _).
    - intros y srt H. apply Proofs.map_trans_respects_core.hs_var1 in H.
      destruct H as [-> _]. cbn [subst1 col_sch_lift].
      destruct (Vd w w) as [_|C0]; [exact HE | exfalso; apply C0; reflexivity].
    - intros f args IH srt H.
      destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [_ [_ H2]]]].
      cbn [subst1 col_sch_lift]. f_equal. rewrite !map_map.
      apply map_ext_in. intros a Ha.
      destruct (Forall2_in_l _ _ _ _ _ _ H2 Ha) as [d Hd].
      rewrite Forall_forall in IH. exact (IH a Ha _ Hd).
    - intros a u IH srt H.
      destruct (Proofs.map_trans_respects_core.hs_att_inv _ _ _ _ _ _ _ H)
        as [en' [ty [_ [_ H2]]]].
      cbn [subst1 col_sch_lift]. rewrite (IH _ H2). reflexivity.
    - intros k u IH srt H.
      destruct (Proofs.map_trans_respects_core.hs_fk_inv _ _ _ _ _ _ _ H)
        as [e1 [e2 [_ [_ H2]]]].
      cbn [subst1 col_sch_lift]. rewrite (IH _ H2). reflexivity.
    - intros e0. destruct e0.
    - intros e0. destruct e0.
    - intros o ty _ _. reflexivity.
  Qed.

  Lemma fb4_txts : forall a : ts_term V Ty Sym Obj,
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

  (* ---- inverting the equations of talg_of ---- *)

  Lemma fb4_teq_inv l r k p :
    trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T l r = ta_ok k -> In p k ->
    trans_x Fkd Gend T l = ta_ok (fst p) /\ trans_x Fkd Gend T r = ta_ok (snd p).
  Proof.
    unfold trans_eq. intros H Hp.
    destruct (trans_x Fkd Gend T l) as [l'|w] eqn:El; [|discriminate H].
    destruct (trans_x Fkd Gend T r) as [r'|w] eqn:Er; [|discriminate H].
    destruct (talg_term_eqb _ _ _ _ _ _ l' r'); injection H as <-; [destruct Hp|].
    destruct Hp as [<-|[]]. split; reflexivity.
  Qed.

  Lemma fb4_col_inv : forall es k p,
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
          -- destruct (fb4_teq_inv _ _ _ _ Et Hp) as [E1 E2].
             exists e. split; [left; reflexivity|]. split; [exact Ectx|].
             split; assumption.
          -- destruct (IH k2 p eq_refl Hp) as [ce [Hce R]].
             exists ce. split; [right; exact Hce|exact R].
        * destruct (IH k p Hk Hp) as [ce [Hce R]].
          exists ce. split; [right; exact Hce|exact R].
      + destruct (IH k p Hk Hp) as [ce [Hce R]].
        exists ce. split; [right; exact Hce|exact R].
  Qed.

  Lemma fb4_sch_eq_inv e : forall k p,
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
      + destruct (fb4_teq_inv _ _ _ _ Et Hp) as [E1 E2].
        exists x, q. split; [left; reflexivity|]. split; [exact Eq|].
        split; assumption.
      + destruct (IH k2 p eq_refl Hp) as (x' & q' & Hx & R).
        exists x', q'. split; [right; exact Hx|exact R].
  Qed.

  Lemma fb4_sch_inv : forall es k p,
    talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T es = ta_ok k -> In p k ->
    exists e x q, In e es /\ sch_side_is_entity (sch_eq_lhs e) = false /\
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
        * destruct (fb4_sch_eq_inv e k1 p E1 Hp) as (x & q & R).
          exists e, x, q. split; [left; reflexivity|]. split; [exact Es|exact R].
        * destruct (IH k2 p eq_refl Hp) as (e' & x & q & He & R).
          exists e', x, q. split; [right; exact He|exact R].
  Qed.

  (* ---- (e1): a ground typeside equation of the collage ---- *)

  Lemma fb4_e1 ce lt rt : In ce (col_eqs C) -> ceq_ctx ce = [] ->
    trans_x Fkd Gend T (ceq_lhs ce) = ta_ok lt ->
    trans_x Fkd Gend T (ceq_rhs ce) = ta_ok rt ->
    forall Lb l' rho s, ksT l' [] lt = Some s -> ksT l' [] rt = Some s ->
    provS (l' ++ Lb ++ fb2_Lfix P A) G0 (fb_beta nm rho lt) (fb_beta nm rho rt).
  Proof.
    intros Hce Hctx El Er Lb l' rho s H1 H2.
    destruct (HCE ce Hce Hctx) as [u [Hu ->]].
    unfold ts_eq_to_col in El, Er, Hctx. cbn [ceq_ctx ceq_lhs ceq_rhs] in El, Er, Hctx.
    assert (Hcx : ts_eq_ctx u = []).
    { destruct (ts_eq_ctx u) as [|q0 l0]; [reflexivity|cbn in Hctx; discriminate Hctx]. }
    rewrite fb4_txts in El, Er. injection El as <-. injection Er as <-.
    assert (HOBJ' : forall p, In p (col_objs (talg_collage (sch_ts S) A)) ->
              In p (col_objs (sch_col S)) \/ In p (Lb ++ fb2_Lfix P A))
      by (intros p Hp; right; apply in_or_app; right; exact Hp).
    rewrite !fb_beta_ts.
    apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx u)).
    - apply pv_ax with (s := fb_lift s).
      + cbn [col_to_kb kb_eqs]. apply in_map_iff.
        exists (ts_eq_to_col u). split; [reflexivity|].
        unfold with_vals, sch_col, sch_collage. cbn [col_eqs].
        apply in_or_app. left. apply in_or_app. right. apply in_map. exact Hu.
      + rewrite Hcx. intros x s0 [].
      + unfold sort_of. rewrite Hcx.
        exact (fb_sort_ts Vd Tyd Symd Fkd Attd Skd Objd End S A (Lb ++ fb2_Lfix P A)
                 HOBJ' l' [] _ s H1).
      + unfold sort_of. rewrite Hcx.
        exact (fb_sort_ts Vd Tyd Symd Fkd Attd Skd Objd End S A (Lb ++ fb2_Lfix P A)
                 HOBJ' l' [] _ s H2).
    - apply fb4_cd.
    - intros x s0 Hx. unfold sort_of in Hx. rewrite Hcx in Hx.
      cbn [ts_ctx_to_col map kb_sort ctx_lookup] in Hx. discriminate Hx.
  Qed.

  (* ---- (e2): a schema equation read at a row representative ---- *)

  Lemma fb4_e2 e x q lt rt : In e (sch_eqs S) ->
    sch_side_is_entity (sch_eq_lhs e) = false ->
    In x (sat_en End T (sch_eq_en e)) -> sat_repr T x = Some q ->
    trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
      = ta_ok lt ->
    trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e)))
      = ta_ok rt ->
    exists lb, forall Lb, incl lb Lb -> forall l' rho s,
      ksT l' [] lt = Some s -> ksT l' [] rt = Some s ->
      provS (l' ++ Lb ++ fb2_Lfix P A) G0 (fb_beta nm rho lt) (fb_beta nm rho rt).
  Proof.
    intros He Hn Hx Hq El Er.
    destruct (HSW e He) as [Hen [srt [Hl Hr]]].
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in Hl, Hr.
    destruct (fb4_sort_is_ty _ _ _ _ Hl Hn) as [tau ->].
    destruct (str_sat_en_row End T x (sch_eq_en e) Hx) as [r Hrow].
    pose proof PT as PT'. destruct PT' as (P1 & P2 & _).
    pose proof (P2 _ _ _ Hrow) as Hre.
    rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x _ r P1 Hrow) in Hq.
    injection Hq as <-.
    destruct (str_abs_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P v c g Hgens r _ Hre)
      as (K1 & K2 & _).
    set (E := str_abs v r) in *.
    set (t1 := subst1 Vd (sch_eq_var e) E (sch_eq_lhs e)).
    set (t2 := subst1 Vd (sch_eq_var e) E (sch_eq_rhs e)).
    assert (S1 : forall L, incl (term_objs t1) L -> ksS L G0 t1 = Some (inl tau)).
    { intros L HL. exact (fb4_subst_sort L G0 _ _ E _ _ Hl (K1 L)
                            (fun p Hp => HL p (fb4_objs _ E _ p Hp))). }
    assert (S2 : forall L, incl (term_objs t2) L -> ksS L G0 t2 = Some (inl tau)).
    { intros L HL. exact (fb4_subst_sort L G0 _ _ E _ _ Hr (K1 L)
                            (fun p Hp => HL p (fb4_objs _ E _ p Hp))). }
    assert (R1 : rd t1 = ta_ok lt).
    { unfold t1. rewrite (fb4_rd _ _ E r K2 _ _ Hl). exact El. }
    assert (R2 : rd t2 = ta_ok rt).
    { unfold t2. rewrite (fb4_rd _ _ E r K2 _ _ Hr). exact Er. }
    set (rho0 := fun _ : V => @t_var V Ty Sym Fk Att Empty_set Empty_set Obj v).
    destruct (fb2_K2 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g Hc HK1 rho0 t1 tau lt
                (S1 _ (incl_refl _)) R1) as [l1 E1].
    destruct (fb2_K2 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g Hc HK1 rho0 t2 tau rt
                (S2 _ (incl_refl _)) R2) as [l2 E2].
    exists (l1 ++ l2 ++ term_objs t1 ++ term_objs t2).
    intros Lb HLb l' rho s H1 H2.
    rewrite (fb4_rho_indep Vd Tyd Symd Attd Skd Objd nm _ lt s H1 rho rho0).
    rewrite (fb4_rho_indep Vd Tyd Symd Attd Skd Objd nm _ rt s H2 rho rho0).
    set (LL := l' ++ Lb ++ fb2_Lfix P A).
    assert (IL : forall p, In p Lb -> In p LL)
      by (intros p Hp; unfold LL; apply in_or_app; right; apply in_or_app; left; exact Hp).
    assert (I1 : incl l1 LL)
      by (intros p Hp; apply IL, HLb, in_or_app; left; exact Hp).
    assert (I2 : incl l2 LL)
      by (intros p Hp; apply IL, HLb, in_or_app; right; apply in_or_app; left; exact Hp).
    assert (IO1 : incl (term_objs t1) LL)
      by (intros p Hp; apply IL, HLb, in_or_app; right; apply in_or_app; right;
          apply in_or_app; left; exact Hp).
    assert (IO2 : incl (term_objs t2) LL)
      by (intros p Hp; apply IL, HLb, in_or_app; right; apply in_or_app; right;
          apply in_or_app; right; exact Hp).
    assert (MID : provS LL G0 t1 t2).
    { assert (HV : ksS LL [(sch_eq_var e, @inr Ty En (sch_eq_en e))]
                     (@t_var V Ty Sym Fk Att Empty_set Empty_set Obj (sch_eq_var e))
                   = Some (inr (sch_eq_en e))).
      { cbn [kb_sort ctx_lookup].
        destruct (Vd (sch_eq_var e) (sch_eq_var e)) as [_|C0];
          [reflexivity|exfalso; apply C0; reflexivity]. }
      unfold t1, t2.
      rewrite <- !(Proofs.sigma_talg_presents_repr_ffwd2.subst1_tm Vd (sch_eq_var e) E).
      apply pv_subst with (theta := [(sch_eq_var e, @inr Ty En (sch_eq_en e))]).
      - apply pv_ax with (s := inl tau).
        + cbn [col_to_kb kb_eqs]. apply in_map_iff. exists (sch_eq_to_col e). split.
          * unfold col_eq_to_kb, sch_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
            rewrite !Proofs.map_trans_respects_core.col_sch_lift_id. reflexivity.
          * unfold with_vals, sch_col, sch_collage. cbn [col_eqs].
            apply in_or_app. left. apply in_or_app. left. apply in_map. exact He.
        + intros y s0 [Ey|[]]. injection Ey as <- <-.
          cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
          apply in_map. exact Hen.
        + unfold sort_of.
          pose proof (fb4_subst_sort LL [(sch_eq_var e, @inr Ty En (sch_eq_en e))]
                        _ _ _ _ _ Hl HV
                        (fun p Hp => IO1 p (fb4_objs _ E _ p Hp))) as X.
          rewrite fb4_s1id in X. exact X.
        + unfold sort_of.
          pose proof (fb4_subst_sort LL [(sch_eq_var e, @inr Ty En (sch_eq_en e))]
                        _ _ _ _ _ Hr HV
                        (fun p Hp => IO2 p (fb4_objs _ E _ p Hp))) as X.
          rewrite fb4_s1id in X. exact X.
      - apply fb4_cd.
      - intros y s0 Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
        destruct (Vd y (sch_eq_var e)) as [->|ny]; [|discriminate Hy].
        injection Hy as <-. cbv beta.
        destruct (Vd (sch_eq_var e) (sch_eq_var e)) as [_|C0];
          [exact (K1 LL)|exfalso; apply C0; reflexivity]. }
    eapply pv_trans; [apply pv_symm; exact (E1 LL I1)|].
    eapply pv_trans; [exact MID|exact (E2 LL I2)].
  Qed.

  (* ---- every equation of A ---- *)

  Definition fb4_Q (p : talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj)
      (lb : list (Obj * Ty)) : Prop :=
    forall Lb, incl lb Lb -> forall l' rho s,
      ksT l' [] (fst p) = Some s -> ksT l' [] (snd p) = Some s ->
      provS (l' ++ Lb ++ fb2_Lfix P A) G0
        (fb_beta nm rho (fst p)) (fb_beta nm rho (snd p)).

  Lemma fb4_Q_mono p lb lb' : incl lb lb' -> fb4_Q p lb -> fb4_Q p lb'.
  Proof. intros Hi HQ Lb HLb. apply HQ. intros a Ha. apply HLb, Hi, Ha. Qed.

  Lemma fb4_each : forall p, In p (talg_eqs A) -> exists lb, fb4_Q p lb.
  Proof.
    intros p Hp. pose proof HA as HA'. unfold talg_of in HA'.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ T (col_eqs C)) as [e1|w] eqn:Ee1;
      [|discriminate HA'].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T (sch_eqs S)) as [e2|w] eqn:Ee2;
      [|discriminate HA'].
    injection HA' as EA. rewrite <- EA in Hp. cbn [talg_eqs] in Hp.
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    - destruct (fb4_col_inv _ _ _ Ee1 Hp) as (ce & Hce & Hctx & El & Er).
      exists []. intros Lb _ l' rho s H1 H2.
      exact (fb4_e1 ce _ _ Hce Hctx El Er Lb l' rho s H1 H2).
    - destruct (fb4_sch_inv _ _ _ Ee2 Hp) as (e & x & q & He & Hn & Hx & Hq & El & Er).
      exact (fb4_e2 e x q _ _ He Hn Hx Hq El Er).
  Qed.

  Lemma fb4_collect : forall ps, (forall p, In p ps -> In p (talg_eqs A)) ->
    exists lb, forall p, In p ps -> fb4_Q p lb.
  Proof.
    induction ps as [|p ps IH]; intros Hps.
    - exists []. intros p [].
    - destruct (fb4_each p (Hps p (or_introl eq_refl))) as [lb1 Q1].
      destruct IH as [lb2 Q2]; [intros a Ha; apply Hps; right; exact Ha|].
      exists (lb1 ++ lb2). intros a [<-|Ha].
      + apply (fb4_Q_mono p lb1); [intros z Hz; apply in_or_app; left; exact Hz|exact Q1].
      + apply (fb4_Q_mono a lb2); [intros z Hz; apply in_or_app; right; exact Hz|].
        exact (Q2 a Ha).
  Qed.

  Lemma fb4_HEQ : exists lb, forall l rho lt rt s, In (lt, rt) (talg_eqs A) ->
      ksT l [] lt = Some s -> ksT l [] rt = Some s ->
      provS (l ++ (lb ++ fb2_Lfix P A)) G0 (fb_beta nm rho lt) (fb_beta nm rho rt).
  Proof.
    destruct (fb4_collect (talg_eqs A) (fun p H => H)) as [lb Hlb].
    exists lb. intros l rho lt rt s Hin H1 H2.
    exact (Hlb (lt, rt) Hin lb (incl_refl _) l rho s H1 H2).
  Qed.

  (* Backward faith, with no named Prop but fb2_K1 (discharged by fb3). *)
  Lemma fb4_faith_bwd : forall (t t' : tS) tau s s',
    ksS (term_objs t) G0 t = Some (inl tau) ->
    ksS (term_objs t') G0 t' = Some (inl tau) ->
    rd t = ta_ok s -> rd t' = ta_ok s' ->
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0 t t'.
  Proof.
    intros t t' tau s s' H1 H2 H3 H4 Heq.
    destruct fb4_HEQ as [lb HEQ].
    set (rho := fun _ : V => @t_var V Ty Sym Fk Att Empty_set Empty_set Obj v).
    destruct (fb2_K2 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g Hc HK1 rho t tau s
                H1 H3) as [l1 E1].
    destruct (fb2_K2 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g Hc HK1 rho t' tau s'
                H2 H4) as [l2 E2].
    assert (HOBJ4 : forall p, In p (col_objs (talg_collage (sch_ts S) A)) ->
              In p (col_objs (sch_col S)) \/ In p (lb ++ fb2_Lfix P A))
      by (intros p Hp; right; apply in_or_app; right; exact Hp).
    destruct (fb4_talg_equal_sound Vd Tyd Symd Fkd Attd Skd Objd End S A v c nm Hc
                (lb ++ fb2_Lfix P A) HOBJ4
                (fb2_HSK Vd Tyd Symd Fkd Attd Gend Skd Objd End P C T A HA Hsks PT
                   v c g Hgens)
                HEQ s s' rho Heq) as [l3 E3].
    exists (l1 ++ l2 ++ l3).
    eapply pv_trans.
    { apply E1. intros p Hp. apply in_or_app. left. exact Hp. }
    eapply pv_trans.
    { apply (pv_mono (sch_col S) l3); [|exact E3].
      intros p Hp. apply in_or_app. right. apply in_or_app. right. exact Hp. }
    apply pv_symm. apply E2.
    intros p Hp. apply in_or_app. right. apply in_or_app. left. exact Hp.
  Qed.
End Fb4.


(* ------------------------------------------------------------------ *)
(* The backward halves of br_faith_S / br_faith_T, with no named Prop. *)
(* ------------------------------------------------------------------ *)

Lemma fb4_faith_S_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelI : nat)
  (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (AI : talg V Ty Sym Sk Att1 Obj) :
  Spec.base_schema_check.sch_wf java_tys obj_test (map_src M) ->
  col_decider_right Vd Tyd Symd F1d A1d Gd Skd Od E1d dI ->
  In c (sch_ens (map_src M)) ->
  saturate_inst E1d F1d Gd dI fuelI (repr_inst (Sk := Sk) (map_src M) g c)
    = run_ok TI ->
  talg_of Vd Tyd E1d Symd F1d A1d Gd Skd Od
    (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))
    (inst_collage (repr_inst (Sk := Sk) (map_src M) g c)) TI = ta_ok AI ->
  forall v tau t t' s s',
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t'
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t = ta_ok s ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t' = ta_ok s' ->
    Spec.sigma_talg_presents_repr.eqI Vd Tyd Symd A1d Skd Od M c g AI s s' ->
    Spec.sigma_talg_presents_repr.eqS Vd Tyd Symd E1d F1d A1d Od M c v t t'.
Proof.
  intros Hwf Hd Hc Hsat HA v tau t t' s s' H1 H2 H3 H4 Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  pose proof (fb3_K1_S Vd Tyd Symd E1d F1d A1d Gd Skd Od dI M c g fuelI TI
                Hd Hc Hsat v) as HK1.
  assert (HSW : forall e, In e (sch_eqs (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))) ->
            Spec.base_schema_check.sch_eq_wf java_tys obj_test
              (inst_sch (repr_inst (Sk := Sk) (map_src M) g c)) e).
  { destruct Hwf as (_ & _ & _ & _ & _ & HSW). exact HSW. }
  assert (HCE : forall ce,
            In ce (col_eqs (inst_collage (repr_inst (Sk := Sk) (map_src M) g c))) ->
            ceq_ctx ce = [] ->
            exists u, In u (ts_eqs (sch_ts (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))))
                      /\ ce = ts_eq_to_col u).
  { intros ce Hce Hctx. cbn [inst_collage col_eqs sch_collage] in Hce.
    apply in_app_or in Hce. destruct Hce as [Hce|Hce];
      [apply in_app_or in Hce; destruct Hce as [Hce|Hce]|].
    - apply in_map_iff in Hce. destruct Hce as [e [<- _]]. cbn in Hctx. discriminate Hctx.
    - apply in_map_iff in Hce. destruct Hce as [u [<- Hu]]. exists u. split; [exact Hu|reflexivity].
    - cbn in Hce. destruct Hce. }
  exact (fb4_faith_bwd Vd Tyd Symd F1d A1d Gd Skd Od E1d java_tys obj_test
           (repr_inst (Sk := Sk) (map_src M) g c)
           (inst_collage (repr_inst (Sk := Sk) (map_src M) g c)) TI AI HA eq_refl PT
           v c g eq_refl Hc HSW HCE HK1 t t' tau s s' H1 H2 H3 H4 Heq).
Qed.

Lemma fb4_faith_T_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (E2d : forall x y : En2,  {x = y} + {x <> y})
  (F2d : forall x y : Fk2,  {x = y} + {x <> y})
  (A2d : forall x y : Att2, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
  (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
          (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelJ : nat)
  (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  Spec.base_schema_check.sch_wf java_tys obj_test (map_dst M) ->
  Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
  col_decider_right Vd Tyd Symd F2d A2d Gd Skd Od E2d dJ ->
  Spec.sigma_tables.sigma_tables Vd E1d F1d A1d Tyd Symd E2d F2d A2d Gd Skd Od
    dv dJ fuelJ M (repr_inst (map_src M) g c) = Spec.sigma_tables.sgt_ok o ->
  forall c2 v, map_en_img E1d M c = Some c2 ->
  forall tau u u' w w',
    Spec.sigma_talg_presents_repr.sortT Vd Tyd Symd E2d F2d A2d Od M v c2 u
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.sortT Vd Tyd Symd E2d F2d A2d Od M v c2 u'
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.rdT Vd F2d Gd g o v u = ta_ok w ->
    Spec.sigma_talg_presents_repr.rdT Vd F2d Gd g o v u' = ta_ok w' ->
    Spec.sigma_talg_presents_repr.eqJ Vd Tyd Symd A2d Skd Od M o w w' ->
    Spec.sigma_talg_presents_repr.eqT Vd Tyd Symd E2d F2d A2d Od M v c2 u u'.
Proof.
  intros Hwf Hmw Hd Hsgt c2 v Himg tau u u' w w' H1 H2 H3 H4 Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  pose proof (fb3_K1_T Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test
                fk_var dv dJ M c g fuelJ o Hmw Hd Hsgt c2 v Himg) as HK1.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & Hsk & Hgens & Heqs).
  assert (EG : inst_gens (Spec.sigma_tables.sgt_out_pres o) = [(g, c2)]).
  { cbn [inst_gens repr_inst] in Hgens.
    destruct (inst_gens (Spec.sigma_tables.sgt_out_pres o)) as [|[g' c2'] l'];
      [inversion Hgens|].
    inversion Hgens as [|a0 b0 l0 l1 Hab Hr]; subst.
    destruct Hab as [E1 E2]. cbn in E1, E2. subst g'.
    rewrite Himg in E2. injection E2 as <-.
    inversion Hr. reflexivity. }
  assert (EC : col_gens (inst_collage (Spec.sigma_tables.sgt_out_pres o)) = [(g, c2)]).
  { unfold inst_collage. cbn zeta. cbn [col_gens sch_collage].
    rewrite EG. reflexivity. }
  assert (ES : col_sks (Spec.sigma_tables.sgt_out_col o) = []).
  { rewrite Hcol. unfold Spec.sigma_tables.sigma_collage. cbn [col_sks].
    rewrite Hsk. reflexivity. }
  assert (Hc2 : In c2 (sch_ens (inst_sch (Spec.sigma_tables.sgt_out_pres o)))).
  { rewrite HJ. destruct Hmw as (_ & _ & _ & Hens & _).
    apply (Hens c c2). unfold map_en_img in Himg.
    eapply Proofs.sigma_types_iff_base.assoc_lookup_in. exact Himg. }
  assert (HSW : forall e, In e (sch_eqs (inst_sch (Spec.sigma_tables.sgt_out_pres o))) ->
            Spec.base_schema_check.sch_eq_wf java_tys obj_test
              (inst_sch (Spec.sigma_tables.sgt_out_pres o)) e).
  { rewrite HJ. destruct Hwf as (_ & _ & _ & _ & _ & HSW). exact HSW. }
  assert (HCE : forall ce, In ce (col_eqs (Spec.sigma_tables.sgt_out_col o)) ->
            ceq_ctx ce = [] ->
            exists u0, In u0 (ts_eqs (sch_ts (inst_sch (Spec.sigma_tables.sgt_out_pres o))))
                       /\ ce = ts_eq_to_col u0).
  { intros ce Hce _. rewrite Hcol in Hce.
    unfold Spec.sigma_tables.sigma_collage in Hce. cbn [col_eqs] in Hce.
    apply Forall2_length in Heqs. cbn in Heqs.
    destruct (inst_eqs (Spec.sigma_tables.sgt_out_pres o));
      [cbn in Hce; destruct Hce|cbn in Heqs; discriminate Heqs]. }
  rewrite <- HJ in HA.
  unfold Spec.sigma_talg_presents_repr.sortT, Spec.sigma_talg_presents_repr.eqT,
    Spec.sigma_talg_presents_repr.eqJ in *.
  rewrite <- HJ in H1, H2, Heq |- *.
  exact (fb4_faith_bwd Vd Tyd Symd F2d A2d Gd Skd Od E2d java_tys obj_test
           (Spec.sigma_tables.sgt_out_pres o) (Spec.sigma_tables.sgt_out_col o)
           (Spec.sigma_tables.sgt_out_tables o) (Spec.sigma_tables.sgt_out_talg o)
           HA ES PT v c2 g EC Hc2 HSW HCE HK1 u u' tau w w' H1 H2 H3 H4 Heq).
Qed.

Print Assumptions fb4_faith_S_bwd.
Print Assumptions fb4_faith_T_bwd.
