(* Piece sigma-talg-presents-repr, faith direction eqI => eqS (fbwd2):
   discharges the section variables of sigma_talg_presents_repr_fbwd.v
   for the concrete reading fb2_nm of labelled nulls
     inr (x, a) |-> att a (str_abs v (sat_repr T x)),
   and links talg equality of readings back to schema equality of
   observables.  Two facts are left as explicit named Props (fb2_K1,
   fb2_HEQ); everything else is proved from them.  No axioms. *)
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
  Proofs.sigma_talg_presents_repr_fbwd.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_rows
  Proofs.sigma_types_commute_presents Proofs.sigma_tables Proofs.sigma_pres
  Spec.sigma_tables Spec.base_mapping_check Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_talg_presents_repr.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Fb2.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.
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
  Local Notation thS L := (col_to_kb (with_vals (sch_col S) L)).
  Local Notation ksS L gm t :=
    (kb_sort Vd Tyd Symd Fkd Attd esd esd Objd End (kb_syms (thS L)) gm t).
  Local Notation provS L :=
    (provable Vd Tyd Symd Fkd Attd esd esd Objd End (thS L)).
  Local Abbreviation G0 := [(v, @inr Ty En c)].
  Local Notation rd t :=
    (trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
       (col_sch_lift (Gen := Gen) (Sk := Sk) t))).

  (* The reading of labelled nulls as observables on c. *)
  Definition fb2_nm (kk : talg_gen Sk Att) : tS :=
    match kk with
    | inl _ => @t_var _ _ _ _ _ _ _ _ v
    | inr (x, a) =>
        match sat_repr T x with
        | Some r => @t_att _ _ _ _ _ _ _ _ a (str_abs v r)
        | None => @t_var _ _ _ _ _ _ _ _ v
        end
    end.

  (* The fixed object list of fbwd: all objects of the talg collage. *)
  Definition fb2_Lfix : list (Obj * Ty) := col_objs (talg_collage (sch_ts S) A).

  Lemma fb2_HOBJ : forall p, In p (col_objs (talg_collage (sch_ts S) A)) ->
    In p (col_objs (sch_col S)) \/ In p fb2_Lfix.
  Proof. intros p H. right. exact H. Qed.

  Lemma fb2_HSK : forall kk ty L, In (kk, ty) (talg_sks A) ->
    ksS L G0 (fb2_nm kk) = Some (inl ty).
  Proof.
    intros kk ty L Ek.
    destruct (str_talg_sk_inv Vd Tyd Symd Fkd Attd Gend Skd Objd End
                _ _ _ _ _ _ HA Hsks Ek) as (x & a & e & -> & Hx & Hfk).
    destruct (str_sat_en_row End T x e Hx) as [r Hr].
    destruct PT as (P1 & P2 & _).
    pose proof (P2 _ _ _ Hr) as Hre.
    destruct (str_abs_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P v c g Hgens r e Hre)
      as (H1 & _ & _).
    unfold fb2_nm.
    rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x e r P1 Hr).
    eapply ksort_att_intro; [|apply H1].
    rewrite lk_nonobj_wv by (intros; reflexivity).
    rewrite lk_att by reflexivity.
    assert (Ea : assoc_lookup Attd a (col_atts (sch_col S)) = Some (e, ty))
      by exact (str_assoc_of_first _ _ _ _ Hfk).
    rewrite Ea. reflexivity.
  Qed.

  Lemma fb2_ctx_decl L : ctx_declared (thS L) G0.
  Proof.
    intros x s [E|[]]. injection E as <- <-.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
    apply in_map. exact Hc.
  Qed.

  Lemma fb2_pa_sorts L : forall gm ts us,
    provable_args Vd Tyd Symd Fkd Attd esd esd Objd End (thS L) gm ts us ->
    forall ss, Forall2 (fun a x => ksS L gm a = Some x) ts ss ->
    Forall2 (fun a x => ksS L gm a = Some x) us ss.
  Proof.
    intros gm ts us H. induction H as [|c0 t u ts us Ht Hts IH]; intros ss Hs;
      inversion Hs; subst; constructor.
    - destruct (pv_sorted _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd esd esd Objd End
                  _ _ _ _ Ht) as [s1 [E1 E2]].
      congruence.
    - apply IH. assumption.
  Qed.

  (* OPEN (named): an entity observable e on c, read in the tables at row
     x, is provably equal over the schema to the abstraction of the
     row's representative.  Needs the soundness of the instance theory
     in the schema theory (gen g |-> var v). *)
  Definition fb2_K1 : Prop :=
    forall (e : tS) en x,
      ksS (term_objs e) G0 e = Some (inr en) ->
      talg_nf Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
                            (col_sch_lift (Gen := Gen) (Sk := Sk) e)) = Some x ->
      match sat_repr T x with
      | Some r => vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0
                    e (str_abs v r)
      | None => False
      end.

  (* OPEN (named): the type algebra's equations hold, read by fb2_nm,
     over the schema in context (v: c). *)
  Definition fb2_HEQ : Prop :=
    forall rho lt rt, In (lt, rt) (talg_eqs A) ->
      provS fb2_Lfix G0 (fb_beta fb2_nm rho lt) (fb_beta fb2_nm rho rt).

  Section K2.
    Variable HK1 : fb2_K1.
    Variable rho : V -> tS.

    Lemma fb2_K2 : forall (t : tS) tau s,
      ksS (term_objs t) G0 t = Some (inl tau) ->
      rd t = ta_ok s ->
      exists l, forall L, incl l L -> provS L G0 t (fb_beta fb2_nm rho s).
    Proof.
      match goal with |- forall t, @?Q t =>
        apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
      - (* var *)
        intros x tau s Hs _. cbn [kb_sort ctx_lookup] in Hs.
        destruct (Vd x v); discriminate.
      - (* sym *)
        intros f args IH tau s Hs Hrd.
        set (Lt := term_objs (@t_sym V Ty Sym Fk Att Empty_set Empty_set Obj f args)) in Hs.
        clearbody Lt.
        apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
        cbn [col_sch_lift subst1] in Hrd.
        rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend) in Hrd.
        rewrite map_map in Hrd.
        destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T _) as [a0|w] eqn:Ex;
          [|discriminate].
        injection Hrd as <-.
        match type of IH with Forall ?Q _ =>
        assert (Haux : forall l0, Forall Q l0 -> forall ss0 a1,
          Forall2 (fun a x => ksS Lt G0 a = Some x) l0 ss0 ->
          (forall a, In a l0 -> forall x, ksS Lt G0 a = Some x -> exists ty, x = inl ty) ->
          Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
            (map (fun x => subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
                     (col_sch_lift (Gen := Gen) (Sk := Sk) x)) l0) = ta_ok a1 ->
          exists l, forall L, incl l L ->
            provable_args Vd Tyd Symd Fkd Attd esd esd Objd End (thS L) G0
              l0 (map (fb_beta fb2_nm rho) a1)) end.
        { intros l0 Hl. induction Hl as [|a l1 Ha Hl IHl];
            intros ss0 a1 H2 Hty Ht; inversion H2; subst.
          - cbn in Ht.
            apply (f_equal (fun r => match r with ta_ok z => z | ta_stop _ => a1 end)) in Ht.
            cbv beta iota in Ht. subst a1. exists []. intros L _. constructor.
          - cbn [map Proofs.sigma_types_iff_base.trans_xs] in Ht.
            match type of Ht with context [trans_x Fkd Gend T ?z] =>
              remember (trans_x Fkd Gend T z) as q eqn:Eu in Ht end.
            destruct q as [u'|w]; [|discriminate]. symmetry in Eu.
            match type of Ht with context [Proofs.sigma_types_iff_base.trans_xs Fkd Gend T ?z] =>
              remember (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T z) as q2 eqn:Eus in Ht end.
            destruct q2 as [us'|w]; [|discriminate]. symmetry in Eus.
            injection Ht as <-.
            match goal with H5 : ksS Lt G0 a = Some ?y |- _ =>
              destruct (Hty a (or_introl eq_refl) _ H5) as [ty ->];
              assert (Ha' : ksS (term_objs a) G0 a = Some (inl ty))
                by (eapply ks_wv_restrict; [exact H5|]; intros p Hp; right; exact Hp)
            end.
            destruct (Ha ty u' Ha' Eu) as [la Hla].
            match goal with H6 : Forall2 _ l1 _ |- _ =>
              destruct (IHl _ us' H6 (fun a' Ha'' => Hty a' (or_intror Ha'')) Eus)
                as [lr Hlr] end.
            exists (la ++ lr). intros L HL. cbn [map]. constructor.
            + apply Hla. intros p Hp. apply HL. apply in_or_app. left. exact Hp.
            + apply Hlr. intros p Hp. apply HL. apply in_or_app. right. exact Hp. }
        assert (Hlk0 := Hlk).
        rewrite lk_nonobj_wv in Hlk0 by (intros; reflexivity).
        rewrite str_lk_sym_full in Hlk0.
        destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
        injection Hlk0 as E1 E2. subst ss.
        destruct (Haux args IH _ a0 Hargs) as [la Hla].
        { intros a Ha x Hx.
          assert (Hall : forall y, In y (map (@inl Ty En) d) -> exists ty, y = inl ty).
          { intros y Hy. apply in_map_iff in Hy. destruct Hy as [ty [<- _]].
            exists ty. reflexivity. }
          clear -Hargs Ha Hx Hall. revert Hall.
          remember (map (@inl Ty En) d) as ml eqn:Eml. clear Eml.
          induction Hargs as [|a' x' l1 l2 Hax Hl IHl]; intros Hall; [destruct Ha|].
          destruct Ha as [<-|Ha].
          - rewrite Hax in Hx. injection Hx as <-. apply Hall. left. reflexivity.
          - apply IHl; [exact Ha|]. intros y Hy. apply Hall. right. exact Hy. }
        { exact Ex. }
        exists (Lt ++ la). intros L HL.
        assert (HLt : incl Lt L) by (intros p Hp; apply HL; apply in_or_app; left; exact Hp).
        rewrite fb_beta_sym.
        assert (Hpa := Hla L (fun p Hp => HL p (in_or_app _ _ _ (or_intror Hp)))).
        apply pv_sym with (s := inl tau).
        + apply fb2_ctx_decl.
        + exact Hpa.
        + unfold sort_of. eapply ksort_sym_intro; [|eapply str_F2_mono; [|exact Hargs]].
          * rewrite lk_nonobj_wv by (intros; reflexivity).
            rewrite lk_nonobj_wv in Hlk by (intros; reflexivity). exact Hlk.
          * intros a x _ Hx. eapply ks_wv_mono; [exact HLt|exact Hx].
        + unfold sort_of. eapply ksort_sym_intro.
          * rewrite lk_nonobj_wv by (intros; reflexivity).
            rewrite lk_nonobj_wv in Hlk by (intros; reflexivity). exact Hlk.
          * eapply fb2_pa_sorts; [exact Hpa|].
            eapply str_F2_mono; [|exact Hargs].
            intros a x _ Hx. eapply ks_wv_mono; [exact HLt|exact Hx].
      - (* att *)
        intros a u _ tau s Hs Hrd.
        set (Lt := term_objs (@t_att V Ty Sym Fk Att Empty_set Empty_set Obj a u)) in Hs.
        assert (Hs0 := Hs).
        apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
        cbn [col_sch_lift subst1 trans_x] in Hrd.
        destruct (talg_nf Fkd Gend T _) as [x|] eqn:Hnf; [|discriminate].
        injection Hrd as <-.
        assert (Hlk0 := Hlk).
        rewrite lk_nonobj_wv in Hlk0 by (intros; reflexivity).
        rewrite lk_att in Hlk0 by reflexivity.
        destruct (assoc_lookup Attd a _) as [[en ty0]|]; [|discriminate].
        injection Hlk0 as E1 E2. subst s0.
        assert (Hu' : ksS (term_objs u) G0 u = Some (inr en)).
        { eapply ks_wv_restrict; [exact Hu|]. intros p Hp. right. exact Hp. }
        pose proof (HK1 u en x Hu' Hnf) as Hk.
        cbn [fb_beta fb2_nm].
        destruct (sat_repr T x) as [r|]; [|contradiction].
        destruct Hk as [l1 Hl1].
        exists (Lt ++ l1). intros L HL.
        assert (HLt : incl Lt L) by (intros p Hp; apply HL; apply in_or_app; left; exact Hp).
        assert (Hp1 : provS L G0 u (str_abs v r)).
        { apply (pv_mono (sch_col S) l1); [|exact Hl1].
          intros p Hp. apply HL. apply in_or_app. right. exact Hp. }
        assert (HuL : ksS L G0 u = Some (inr en)) by (eapply ks_wv_mono; [exact HLt|exact Hu]).
        destruct (pv_sorted _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd esd esd Objd End
                    _ _ _ _ Hp1) as [s2 [E3 E4]].
        apply pv_att with (s := inl tau).
        + exact Hp1.
        + unfold sort_of. eapply ks_wv_mono; [exact HLt|exact Hs0].
        + unfold sort_of. eapply ksort_att_intro; [|exact E4].
          rewrite lk_nonobj_wv by (intros; reflexivity).
          rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
          unfold sort_of in E3. rewrite HuL in E3. injection E3 as <-. exact Hlk.
      - (* fk *)
        intros k u _ tau s _ Hrd. cbn [col_sch_lift subst1 trans_x] in Hrd.
        discriminate.
      - intros e. destruct e.
      - intros e. destruct e.
      - (* obj *)
        intros o ty tau s Hs Hrd. cbn [col_sch_lift subst1 trans_x] in Hrd.
        injection Hrd as <-. cbn [fb_beta].
        exists (term_objs (@t_obj V Ty Sym Fk Att Empty_set Empty_set Obj o ty)).
        intros L HL. apply pv_refl with (s := inl tau).
        + apply fb2_ctx_decl.
        + unfold sort_of. eapply ks_wv_mono; [exact HL|exact Hs].
    Qed.
  End K2.

  (* Backward faith, modulo fb2_K1 and fb2_HEQ. *)
  Lemma fb2_faith_bwd (HK1 : fb2_K1) (HEQ : fb2_HEQ) : forall (t t' : tS) tau s s',
    ksS (term_objs t) G0 t = Some (inl tau) ->
    ksS (term_objs t') G0 t' = Some (inl tau) ->
    rd t = ta_ok s -> rd t' = ta_ok s' ->
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0 t t'.
  Proof.
    intros t t' tau s s' H1 H2 H3 H4 Heq.
    set (rho := fun _ : V => @t_var V Ty Sym Fk Att Empty_set Empty_set Obj v).
    destruct (fb2_K2 HK1 rho t tau s H1 H3) as [l1 E1].
    destruct (fb2_K2 HK1 rho t' tau s' H2 H4) as [l2 E2].
    destruct (fb_talg_equal_sound Vd Tyd Symd Fkd Attd Skd Objd End S A v c fb2_nm Hc
                fb2_Lfix fb2_HOBJ fb2_HSK HEQ s s' rho Heq) as [l3 E3].
    exists (l1 ++ l2 ++ l3).
    eapply pv_trans.
    { apply E1. intros p Hp. apply in_or_app. left. exact Hp. }
    eapply pv_trans.
    { apply (pv_mono (sch_col S) l3); [|exact E3].
      intros p Hp. apply in_or_app. right. apply in_or_app. right. exact Hp. }
    apply pv_symm. apply E2.
    intros p Hp. apply in_or_app. right. apply in_or_app. left. exact Hp.
  Qed.
End Fb2.

(* ------------------------------------------------------------------ *)
(* The backward halves of br_faith_S / br_faith_T, modulo the named    *)
(* Props fb2_K1 and fb2_HEQ at the concrete instance.                  *)
(* ------------------------------------------------------------------ *)

Lemma fb2_faith_S_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelI : nat)
  (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (AI : talg V Ty Sym Sk Att1 Obj) :
  col_decider_right Vd Tyd Symd F1d A1d Gd Skd Od E1d dI ->
  In c (sch_ens (map_src M)) ->
  saturate_inst E1d F1d Gd dI fuelI (repr_inst (Sk := Sk) (map_src M) g c)
    = run_ok TI ->
  talg_of Vd Tyd E1d Symd F1d A1d Gd Skd Od
    (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))
    (inst_collage (repr_inst (Sk := Sk) (map_src M) g c)) TI = ta_ok AI ->
  forall v,
  fb2_K1 Vd Tyd Symd F1d A1d Gd Od E1d (repr_inst (Sk := Sk) (map_src M) g c)
    TI v c g ->
  fb2_HEQ Vd Tyd Symd F1d A1d Od E1d (repr_inst (Sk := Sk) (map_src M) g c)
    TI AI v c ->
  forall tau t t' s s',
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t'
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t = ta_ok s ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t' = ta_ok s' ->
    Spec.sigma_talg_presents_repr.eqI Vd Tyd Symd A1d Skd Od M c g AI s s' ->
    Spec.sigma_talg_presents_repr.eqS Vd Tyd Symd E1d F1d A1d Od M c v t t'.
Proof.
  intros Hd Hc Hsat HA v HK1 HEQ tau t t' s s' H1 H2 H3 H4 Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  exact (fb2_faith_bwd Vd Tyd Symd F1d A1d Gd Skd Od E1d
           (repr_inst (Sk := Sk) (map_src M) g c)
           (inst_collage (repr_inst (Sk := Sk) (map_src M) g c)) TI AI HA eq_refl PT
           v c g eq_refl Hc HK1 HEQ t t' tau s s' H1 H2 H3 H4 Heq).
Qed.

Lemma fb2_faith_T_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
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
  Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
  col_decider_right Vd Tyd Symd F2d A2d Gd Skd Od E2d dJ ->
  Spec.sigma_tables.sigma_tables Vd E1d F1d A1d Tyd Symd E2d F2d A2d Gd Skd Od
    dv dJ fuelJ M (repr_inst (map_src M) g c) = Spec.sigma_tables.sgt_ok o ->
  forall c2 v, map_en_img E1d M c = Some c2 ->
  fb2_K1 Vd Tyd Symd F2d A2d Gd Od E2d (Spec.sigma_tables.sgt_out_pres o)
    (Spec.sigma_tables.sgt_out_tables o) v c2 g ->
  fb2_HEQ Vd Tyd Symd F2d A2d Od E2d (Spec.sigma_tables.sgt_out_pres o)
    (Spec.sigma_tables.sgt_out_tables o) (Spec.sigma_tables.sgt_out_talg o) v c2 ->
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
  intros Hmw Hd Hsgt c2 v Himg HK1 HEQ tau u u' w w' H1 H2 H3 H4 Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & Hsk & Hgens & _).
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
  rewrite <- HJ in HA.
  unfold Spec.sigma_talg_presents_repr.sortT, Spec.sigma_talg_presents_repr.eqT,
    Spec.sigma_talg_presents_repr.eqJ in *.
  rewrite <- HJ in H1, H2, Heq |- *.
  exact (fb2_faith_bwd Vd Tyd Symd F2d A2d Gd Skd Od E2d
           (Spec.sigma_tables.sgt_out_pres o) (Spec.sigma_tables.sgt_out_col o)
           (Spec.sigma_tables.sgt_out_tables o) (Spec.sigma_tables.sgt_out_talg o)
           HA ES PT v c2 g EC Hc2 HK1 HEQ u u' tau w w' H1 H2 H3 H4 Heq).
Qed.
