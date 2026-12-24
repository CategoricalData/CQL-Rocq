(* Proof of Proofs.sigma_types_if_g35.faith_fwd_gen: forward
   faithfulness for any presentation P presented by tables T.
   A model argument, generalising sigma_talg_presents_repr_ffwd(2).v from
   schema terms to terms of P's collage: entity-sorted terms are read to
   row ids of T (generators via sat_gen), type-sorted terms to terms of
   the type algebra A (labelled nulls to themselves); every rule of
   provability in P's collage (with values) preserves the reading up to
   talg_equal. No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.base_talg.
From CqlCoq Require Import Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.sigma_talg_presents_repr_tot
  Proofs.sigma_types_commute_rows Proofs.sigma_talg_presents_repr_ffwd
  Proofs.sigma_talg_presents_repr_ffwd2 Proofs.sigma_talg_presents_repr_back.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_if_g35
  Proofs.sigma_types_if_g124.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section FFG.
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
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation itm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ttm :=
    (term V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj).

  Variable P : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation S := (inst_sch P).
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A.
  Variable HCs : col_sks C = col_sks (inst_collage P).
  Variable PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T.
  Variable Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S).
  Variable Hgin : Proofs.sigma_types_if_g35.ground_in S P C.

  Local Abbreviation sortS := (Proofs.sigma_talg_presents_repr_ffwd.sortS
                                 Vd Tyd Symd Fkd Attd Objd End S).
  Local Abbreviation good := (Proofs.sigma_talg_presents_repr_ffwd.good
                                Vd Tyd Symd Attd Skd Objd S T A).
  Local Abbreviation valid := (Proofs.sigma_talg_presents_repr_ffwd.valid
                                 Vd Tyd Symd Attd Skd Objd S T A).
  Local Abbreviation interp := (Proofs.sigma_talg_presents_repr_ffwd.interp Fkd T).
  Local Abbreviation interps := (Proofs.sigma_talg_presents_repr_ffwd.interps Fkd T).
  Local Abbreviation eqA := (Proofs.sigma_talg_presents_repr_ffwd.eqA
                               Vd Tyd Symd Attd Skd Objd S A).
  Local Abbreviation Rel := (Proofs.sigma_talg_presents_repr_ffwd.Rel
                               Vd Tyd Symd Attd Skd Objd S A).

  (* ---- the reading of a term of P's collage ---- *)
  Fixpoint interpI (E : V -> (nat + ttm)%type) (t : itm) {struct t}
      : option (nat + ttm) :=
    match t with
    | t_var x => Some (E x)
    | t_sym f args =>
        let fix go (ts : list itm) : option (list ttm) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match interpI E u, go us with
              | Some (inr a), Some r => Some (a :: r)
              | _, _ => None
              end
          end in
        match go args with
        | Some r => Some (inr (t_sym f r))
        | None => None
        end
    | t_att a u =>
        match interpI E u with
        | Some (inl x) => Some (inr (t_sk (inr (x, a))))
        | _ => None
        end
    | t_fk k u =>
        match interpI E u with
        | Some (inl x) =>
            match sat_fk Fkd T k x with Some y => Some (inl y) | None => None end
        | _ => None
        end
    | t_gen g =>
        match sat_gen Fkd Gend T g with Some x => Some (inl x) | None => None end
    | t_sk k => Some (inr (t_sk (inl k)))
    | t_obj o ty => Some (inr (t_obj o ty))
    end.

  Fixpoint interpsI (E : V -> (nat + ttm)%type) (ts : list itm) : option (list ttm) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match interpI E u, interpsI E us with
        | Some (inr a), Some r => Some (a :: r)
        | _, _ => None
        end
    end.

  Lemma interpI_sym E f l :
    interpI E (t_sym f l) =
    match interpsI E l with Some r => Some (inr (t_sym f r)) | None => None end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (interpI E a) as [[x|w]|]; [reflexivity| |reflexivity].
    destruct (interpsI E l) as [ws|];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Definition RelTI (E : V -> (nat + ttm)%type) (t t' : itm) : Prop :=
    exists w w', interpI E t = Some w /\ interpI E t' = Some w' /\ Rel w w'.

  Definition thI (l : list (Obj * Ty)) := col_to_kb (with_vals (inst_collage P) l).
  Definition sortI l c (t : itm) :=
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI l) c t.

  (* ---- totality ---- *)
  Lemma TOTI : forall l c t s E, good c E -> sortI l c t = Some s ->
    exists w, interpI E t = Some w /\ valid s w.
  Proof.
    intros l c t s E HE. revert t s.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y s Hs. unfold sortI, sort_of in Hs.
      cbn [kb_sort] in Hs. exists (E y). split; [reflexivity|exact (HE y s Hs)].
    - intros f args IH s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 (map inl d0) ->
        exists ws, interpsI E l0 = Some ws
        /\ Forall2 (fun w x => talg_sort Vd Tyd Symd Attd Skd Objd
                     (sch_ts S) A w = Some (inl x)) ws d0)
      end end.
      { clear Hargs Ef IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - exists []. split; [reflexivity|constructor].
        - match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
            destruct (Ha _ H3) as [w [Hw Hv]] end.
          destruct w as [n|u]; [destruct Hv|].
          match goal with H5 : Forall2 _ l0 (map inl d0) |- _ =>
            destruct (IHl d0 H5) as [ws [Hws Hwt]] end.
          exists (u :: ws). cbn [interpsI].
          rewrite Hw, Hws. split; [reflexivity|constructor; assumption]. }
      destruct (Haux args IH d Hargs) as [ws [Hws Hwt]].
      exists (inr (t_sym f ws)). rewrite interpI_sym, Hws. split; [reflexivity|].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
      unfold talg_sort, vals_sort, sort_of. eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + apply str_F2_map. eapply str_F2_mono; [|exact Hwt].
        intros w x Hin Hx. cbv beta. unfold talg_sort, vals_sort, sort_of in Hx.
        eapply ks_wv_mono; [|exact Hx].
        intros p Hp. cbn [term_objs]. apply in_flat_map. exists w. split; assumption.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite Proofs.sigma_types_if_g124.g_lk_att in Hlk.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      destruct (IHu (inr e) Hu) as [w [Hw Hv]].
      destruct w as [x|w]; [|destruct Hv]. destruct Hv as [r Hin].
      exists (inr (t_sk (inr (x, a)))). split.
      + cbn [interpI]. rewrite Hw. reflexivity.
      + cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
        unfold talg_sort, vals_sort, sort_of. cbn [term_objs kb_sort].
        rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite str_ks_sk.
        assert (Hfk : In (a, (e, tau)) (first_keys Attd (sch_atts S)))
          by exact (str_assoc_first _ _ _ _ Ea).
        assert (Hain : In (a, (e, tau)) (sch_atts S))
          by exact (Proofs.sigma_types_iff_base.assoc_lookup_in _ _ _ _ Ea).
        assert (Hk : assoc_lookup (talg_gen_eq_dec Attd Skd) (inr (x, a)) (talg_sks A)
                     = Some tau).
        { apply str_assoc_unique.
          - exact (talg_of_att_gens_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd End
                     Symd Fkd Attd Gend Skd Objd S C T A e x a tau HA
                     (Hens _ _ _ Hain) (str_sat_en End T x e r Hin) Hfk).
          - intros ty' H'.
            exact (str_talg_sk_ty Vd Tyd Symd Fkd Attd Gend Skd Objd End
                     _ _ _ _ _ _ _ _ _ HA Hfk H'). }
        match goal with |- context [assoc_lookup ?dd (inr (x, a)) ?L] =>
          replace (assoc_lookup dd (inr (x, a)) L) with (Some tau)
            by (symmetry; exact Hk) end.
        reflexivity.
    - intros k u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite ks_fk in Hlk.
      destruct (assoc_lookup Fkd k _) as [[a b]|] eqn:Ek; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      destruct (IHu (inr a) Hu) as [w [Hw Hv]].
      destruct w as [x|w]; [|destruct Hv]. destruct Hv as [r Hin].
      destruct PT as (_ & P2 & _ & _ & P5 & _).
      assert (Hr := P2 _ _ _ Hin).
      assert (Hfr : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P b (t_fk k r)).
      { unfold pres_en_term, sort_of, col_theory in *.
        eapply ksort_fk_intro; [|exact Hr].
        rewrite ks_fk.
        assert (Ek' : assoc_lookup Fkd k (col_fks (inst_collage P)) = Some (a, b))
          by exact Ek.
        rewrite Ek'. reflexivity. }
      destruct (P5 x a b r k Hin Hfr) as (y & r' & Hy & Hin' & _).
      exists (inl y). split.
      + cbn [interpI]. rewrite Hw, Hy. reflexivity.
      + exists r'. exact Hin'.
    - intros g s Hs. unfold sortI, sort_of, thI in Hs. cbn [kb_sort] in Hs.
      rewrite lk_nonobj_wv in Hs by (intros; reflexivity).
      rewrite ks_gen in Hs.
      destruct (assoc_lookup Gend g _) as [e|] eqn:Eg; [|discriminate].
      injection Hs as <-.
      assert (Hg : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P e (t_gen g)).
      { unfold pres_en_term, sort_of, col_theory. cbn [kb_sort].
        rewrite ks_gen.
        assert (Eg' : assoc_lookup Gend g (col_gens (inst_collage P)) = Some e)
          by exact Eg.
        rewrite Eg'. reflexivity. }
      destruct PT as (_ & _ & _ & _ & _ & P6).
      destruct (P6 g e Hg) as (x & r & Hx & Hrow & _).
      exists (inl x). split.
      + cbn [interpI]. rewrite Hx. reflexivity.
      + exists r. exact Hrow.
    - intros k s Hs. unfold sortI, sort_of, thI in Hs. cbn [kb_sort] in Hs.
      rewrite lk_nonobj_wv in Hs by (intros; reflexivity).
      rewrite str_ks_sk in Hs.
      destruct (assoc_lookup Skd k _) as [ty|] eqn:Ek; [|discriminate].
      injection Hs as <-.
      assert (Ek' : assoc_lookup Skd k (col_sks C) = Some ty)
        by (rewrite HCs; exact Ek).
      pose proof (Proofs.sigma_types_if_g124.g_lookup_inl Vd Tyd Symd Fkd Attd Gend
                    Skd Objd End _ _ _ _ _ _ HA Ek') as Hk.
      exists (inr (t_sk (inl k))). split; [reflexivity|].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
      unfold talg_sort, vals_sort, sort_of. cbn [term_objs kb_sort].
      rewrite lk_nonobj_wv by (intros; reflexivity).
      rewrite str_ks_sk.
      match goal with |- context [assoc_lookup ?dd (inl k) ?L] =>
        replace (assoc_lookup dd (inl k) L) with (Some ty)
          by (symmetry; exact Hk) end.
      reflexivity.
    - intros o0 ty s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E' _].
      injection E' as E'. subst s.
      exists (inr (t_obj o0 ty)). split; [reflexivity|].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
      unfold talg_sort, vals_sort, sort_of. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.

  (* ---- substitution and agreement ---- *)
  Lemma SUBSTI : forall l theta (t : itm) s (sg : V -> itm) E E',
    sortI l theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> interpI E (sg x) = Some (E' x)) ->
    interpI E (tm_subst sg t) = interpI E' t.
  Proof.
    intros l theta t s sg E E' Hs Hsg. revert t s Hs.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y s Hs. unfold sortI, sort_of in Hs.
      cbn [kb_sort] in Hs. cbn [tm_subst]. rewrite (Hsg y s Hs). reflexivity.
    - intros f args IH s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
      rewrite tm_subst_sym, !interpI_sym.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 d0 ->
        interpsI E (map (tm_subst sg) l0) = interpsI E' l0)
      end end.
      { clear Hargs IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; inversion H2; subst; [reflexivity|].
        cbn [map interpsI].
        match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
          rewrite (Ha _ H3) end.
        match goal with H5 : Forall2 _ l0 _ |- _ => rewrite (IHl _ H5) end.
        reflexivity. }
      rewrite (Haux args IH ss Hargs). reflexivity.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst interpI]. rewrite (IHu s0 Hu). reflexivity.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst interpI]. rewrite (IHu s0 Hu). reflexivity.
    - intros g s Hs. reflexivity.
    - intros k s Hs. reflexivity.
    - intros o0 ty s Hs. reflexivity.
  Qed.

  Lemma AGREEI : forall l theta (t : itm) s E E',
    sortI l theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> E x = E' x) ->
    interpI E t = interpI E' t.
  Proof.
    intros l theta t s E E' Hs Hsg. revert t s Hs.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y s Hs. unfold sortI, sort_of in Hs.
      cbn [kb_sort] in Hs. cbn [interpI]. rewrite (Hsg y s Hs). reflexivity.
    - intros f args IH s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
      rewrite !interpI_sym.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 d0 ->
        interpsI E l0 = interpsI E' l0)
      end end.
      { clear Hargs IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; inversion H2; subst; [reflexivity|].
        cbn [interpsI].
        match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
          rewrite (Ha _ H3) end.
        match goal with H5 : Forall2 _ l0 _ |- _ => rewrite (IHl _ H5) end.
        reflexivity. }
      rewrite (Haux args IH ss Hargs). reflexivity.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [interpI]. rewrite (IHu s0 Hu). reflexivity.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [interpI]. rewrite (IHu s0 Hu). reflexivity.
    - intros g s Hs. reflexivity.
    - intros k s Hs. reflexivity.
    - intros o0 ty s Hs. reflexivity.
  Qed.

  (* ---- congruence for symbols ---- *)
  Lemma SYMCI : forall l c f ts us s E as1 as2, good c E ->
    sortI l c (t_sym f ts) = Some s -> sortI l c (t_sym f us) = Some s ->
    interpsI E ts = Some as1 -> interpsI E us = Some as2 ->
    Forall2 eqA as1 as2 -> eqA (t_sym f as1) (t_sym f as2).
  Proof.
    intros l c f ts us s E as1 as2 HE H1 H2 Ea Eb HF.
    destruct (TOTI l c _ s E HE H1) as [w [Hw Hv]].
    destruct (TOTI l c _ s E HE H2) as [w' [Hw' Hv']].
    rewrite interpI_sym, Ea in Hw. rewrite interpI_sym, Eb in Hw'.
    injection Hw as <-. injection Hw' as <-.
    destruct s as [ty|en]; [|destruct Hv].
    cbn [Proofs.sigma_talg_presents_repr_ffwd.valid] in Hv, Hv'.
    unfold talg_sort, vals_sort, sort_of in Hv, Hv'.
    destruct (Proofs.sigma_talg_presents_repr_ffwd2.F2_pv Vd Tyd Symd Attd Skd Objd
                P A as1 as2 HF) as [L HL].
    exists (L ++ term_objs (t_sym f as1) ++ term_objs (t_sym f as2)).
    eapply pv_sym.
    - intros x s0 Hx. destruct Hx.
    - apply HL. intros p Hp. apply in_or_app. left. exact Hp.
    - unfold sort_of. eapply ks_wv_mono; [|exact Hv].
      intros p Hp. apply in_or_app. right. apply in_or_app. left. exact Hp.
    - unfold sort_of. eapply ks_wv_mono; [|exact Hv'].
      intros p Hp. apply in_or_app. right. apply in_or_app. right. exact Hp.
  Qed.

  Lemma interpsI_rel E ts us as1 as2 :
    Forall2 (RelTI E) ts us -> interpsI E ts = Some as1 -> interpsI E us = Some as2 ->
    Forall2 eqA as1 as2.
  Proof.
    intro H. revert as1 as2. induction H as [|t u ts us [w [w' [H1 [H2 HR]]]] _ IH];
      intros as1 as2 E1 E2.
    - simpl in *. injection E1 as <-. injection E2 as <-. constructor.
    - simpl in E1, E2. rewrite H1 in E1. rewrite H2 in E2.
      destruct w as [x|a]; [discriminate|]. destruct w' as [x'|b]; [discriminate|].
      destruct (interpsI E ts) as [r1|]; [|discriminate].
      destruct (interpsI E us) as [r2|]; [|discriminate].
      injection E1 as <-. injection E2 as <-. constructor; [exact HR|].
      apply IH; reflexivity.
  Qed.

  (* ---- schema terms inside P's collage ---- *)
  Lemma INTL E : forall u : stm,
    interpI E (col_sch_lift (Gen := Gen) (Sk := Sk) u) = interp E u.
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. cbn [col_sch_lift].
      rewrite interpI_sym, Proofs.sigma_talg_presents_repr_ffwd.interp_sym.
      assert (H : interpsI E (map col_sch_lift args) = interps E args).
      { induction IH as [|a l Ha _ IHl]; [reflexivity|].
        cbn [map interpsI Proofs.sigma_talg_presents_repr_ffwd.interps].
        rewrite Ha, IHl. reflexivity. }
      rewrite H. reflexivity.
    - intros a u IH. cbn [col_sch_lift interpI Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite IH. reflexivity.
    - intros a u IH. cbn [col_sch_lift interpI Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite IH. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty. reflexivity.
  Qed.

  Lemma TSL : forall t0 : ts_term V Ty Sym Obj,
    @col_ts_lift V Ty Sym Fk Att Gen Sk Obj t0 =
    col_sch_lift (Gen := Gen) (Sk := Sk)
      (@col_ts_lift V Ty Sym Fk Att Empty_set Empty_set Obj t0).
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. cbn [col_ts_lift col_sch_lift]. f_equal. rewrite map_map.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty. reflexivity.
  Qed.

  Lemma TRI l c : forall (u : stm) s,
    sortI l c (col_sch_lift (Gen := Gen) (Sk := Sk) u) = Some s ->
    sortS (col_objs (inst_collage P) ++ l) c u = Some s.
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y s Hs. unfold sortI, sort_of in Hs. cbn [col_sch_lift kb_sort] in Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of. cbn [kb_sort].
      exact Hs.
    - intros f args IH s Hs.
      unfold sortI, sort_of, thI in Hs. cbn [col_sch_lift] in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of,
        Proofs.sigma_talg_presents_repr_ffwd.th.
      eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + clear Ef. revert Hargs. generalize (map inl d : list (Ty + En)) as d0.
        induction IH as [|a l0 Ha Hl IHl]; intros d0 H2; inversion H2; subst;
          constructor.
        * apply Ha. assumption.
        * apply IHl. assumption.
    - intros a u IHu s Hs.
      unfold sortI, sort_of, thI in Hs. cbn [col_sch_lift] in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite Proofs.sigma_types_if_g124.g_lk_att in Hlk.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of,
        Proofs.sigma_talg_presents_repr_ffwd.th.
      eapply ksort_att_intro; [|exact (IHu _ Hu)].
      rewrite lk_nonobj_wv by (intros; reflexivity).
      rewrite Proofs.sigma_types_if_g124.g_lk_att. exact Hlk.
    - intros k u IHu s Hs.
      unfold sortI, sort_of, thI in Hs. cbn [col_sch_lift] in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite ks_fk in Hlk.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of,
        Proofs.sigma_talg_presents_repr_ffwd.th.
      eapply ksort_fk_intro; [|exact (IHu _ Hu)].
      rewrite lk_nonobj_wv by (intros; reflexivity).
      rewrite ks_fk. exact Hlk.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs.
      unfold sortI, sort_of, thI in Hs. cbn [col_sch_lift] in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E' Hin].
      injection E' as E'. subst s.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of,
        Proofs.sigma_talg_presents_repr_ffwd.th.
      apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv. right.
      apply in_app_iff. apply colobjs_wv in Hin. exact Hin.
  Qed.

  Lemma DECL l L c : ctx_declared (thI l) c ->
    ctx_declared (Proofs.sigma_talg_presents_repr_ffwd.th S L) c.
  Proof. intros Hd x s Hx. exact (Hd x s Hx). Qed.

  Lemma RelTI_refl l c (t : itm) s E : good c E -> sortI l c t = Some s -> RelTI E t t.
  Proof.
    intros HE Hs. destruct (TOTI l c t s E HE Hs) as [w [Hw Hv]].
    exists w, w. split; [exact Hw|]. split; [exact Hw|].
    exact (Proofs.sigma_talg_presents_repr_ffwd.Rel_refl Vd Tyd Symd Attd Skd Objd
             S T A s w Hv).
  Qed.

  (* ---- the reading agrees with trans_x and talg_nf on closed terms ---- *)
  Definition E0 (y : V) : (nat + ttm)%type := inr (t_var y).

  Definition LQI (t : itm) : Prop :=
    (forall s, trans_x Fkd Gend T t = ta_ok s -> interpI E0 t = Some (inr s)) /\
    (forall y, talg_nf Fkd Gend T t = Some y -> interpI E0 t = Some (inl y)).

  Lemma LINKI : forall t, LQI t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj LQI).
    - intros y. unfold LQI. split.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
    - intros f args IH. unfold LQI. split.
      + intros s Hs.
        rewrite Proofs.sigma_types_iff_base.trans_x_sym in Hs.
        destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args)
          as [ss|w] eqn:Es; [|discriminate].
        injection Hs as <-. rewrite interpI_sym.
        assert (Ha : forall l0, Forall LQI l0 -> forall ss0,
          Proofs.sigma_types_iff_base.trans_xs Fkd Gend T l0 = ta_ok ss0 ->
          interpsI E0 l0 = Some ss0).
        { intros l0 H. induction H as [|a l [Ha0 _] _ IHl]; intros ss0 Hs0.
          - simpl in Hs0. injection Hs0 as <-. reflexivity.
          - cbn [Proofs.sigma_types_iff_base.trans_xs] in Hs0.
            destruct (trans_x Fkd Gend T a) as [a'|w] eqn:Ea; [|discriminate].
            destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T l)
              as [r|w]; [|discriminate].
            injection Hs0 as <-. cbn [interpsI].
            rewrite (Ha0 a' eq_refl), (IHl r eq_refl).
            reflexivity. }
        rewrite (Ha args IH ss Es). reflexivity.
      + intros z Hz. discriminate.
    - intros a u [IH1 IH2]. unfold LQI. split.
      + intros s Hs. cbn [trans_x] in Hs.
        destruct (talg_nf Fkd Gend T u) as [y|] eqn:Ey; [|discriminate].
        injection Hs as <-. cbn [interpI]. rewrite (IH2 y eq_refl). reflexivity.
      + intros z Hz. discriminate.
    - intros k u [IH1 IH2]. unfold LQI. split.
      + intros s Hs. discriminate.
      + intros z Hz. cbn [talg_nf] in Hz.
        destruct (talg_nf Fkd Gend T u) as [y|] eqn:Ey; [|discriminate].
        cbn [interpI]. rewrite (IH2 y eq_refl). rewrite Hz. reflexivity.
    - intros g. unfold LQI. split.
      + intros s Hs. discriminate.
      + intros z Hz. cbn [interpI]. cbn [talg_nf] in Hz. rewrite Hz. reflexivity.
    - intros k. unfold LQI. split.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
    - intros o0 ty. unfold LQI. split.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
  Qed.

  Lemma good0 E : good [] E.
  Proof. intros x s Hx. discriminate Hx. Qed.

  (* ---- ground equations of P's collage ---- *)
  Lemma HTT l (t : itm) ty : sortI l [] t = Some (inl ty) -> has_type_type t = Some true.
  Proof.
    intro H. destruct t as [y|f args|a u|k u|g|k|o0 ty0]; try reflexivity; exfalso.
    - unfold sortI, sort_of in H. cbn in H. discriminate.
    - unfold sortI, sort_of, thI in H.
      apply ksort_fk_inv in H. destruct H as [s0 [Hlk _]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite ks_fk in Hlk.
      destruct (assoc_lookup Fkd k _) as [[? ?]|]; discriminate.
    - unfold sortI, sort_of, thI in H. cbn [kb_sort] in H.
      rewrite lk_nonobj_wv in H by (intros; reflexivity).
      rewrite ks_gen in H.
      destruct (assoc_lookup Gend g _); discriminate.
  Qed.

  Lemma COLIN : forall es ce e1, In ce es -> ceq_ctx ce = [] ->
    has_type_type (ceq_lhs ce) = Some true ->
    talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es = ta_ok e1 ->
    exists k, trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T (ceq_lhs ce) (ceq_rhs ce)
      = ta_ok k /\ incl k e1.
  Proof.
    intros es. induction es as [|e0 es IH]; intros ce e1 Hin Hc Ht Hk; [destruct Hin|].
    cbn [talg_col_eqs] in Hk.
    destruct Hin as [->|Hin].
    - rewrite Hc, Ht in Hk.
      destruct (trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T (ceq_lhs ce) (ceq_rhs ce))
        as [k|w]; [|discriminate].
      destruct (talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es) as [k2|w];
        [|discriminate].
      injection Hk as <-. exists k. split; [reflexivity|].
      intros p Hp. apply in_or_app. left. exact Hp.
    - destruct (ceq_ctx e0) as [|? ?].
      + destruct (has_type_type (ceq_lhs e0)) as [[|]|];
          [|exact (IH ce e1 Hin Hc Ht Hk)|discriminate].
        destruct (trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T (ceq_lhs e0) (ceq_rhs e0))
          as [k|w]; [|discriminate].
        destruct (talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es) as [k2|w] eqn:E2;
          [|discriminate].
        injection Hk as <-. destruct (IH ce k2 Hin Hc Ht eq_refl) as [k' [Hk' Hi]].
        exists k'. split; [exact Hk'|].
        intros p Hp. apply in_or_app. right. apply Hi, Hp.
      + exact (IH ce e1 Hin Hc Ht Hk).
  Qed.

  Lemma HA_split1 : exists e1,
    talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T (col_eqs C) = ta_ok e1 /\
    incl e1 (talg_eqs A).
  Proof.
    pose proof HA as H. unfold talg_of in H.
    repeat match type of H with context [match ?X with _ => _ end] =>
      let Ex := fresh "Ex" in destruct X eqn:Ex; try discriminate end.
    injection H as <-. eexists. split; [first [reflexivity|eassumption]|].
    intros p Hp. cbn [talg_eqs]. apply in_or_app. left. exact Hp.
  Qed.

  Lemma AXts_I l e E : In e (ts_eqs (sch_ts S)) ->
    ctx_declared (thI l) (ts_ctx_to_col (ts_eq_ctx e)) ->
    forall s,
    sortI l (ts_ctx_to_col (ts_eq_ctx e)) (col_ts_lift (ts_eq_lhs e)) = Some s ->
    sortI l (ts_ctx_to_col (ts_eq_ctx e)) (col_ts_lift (ts_eq_rhs e)) = Some s ->
    good (ts_ctx_to_col (ts_eq_ctx e)) E ->
    RelTI E (col_ts_lift (ts_eq_lhs e)) (col_ts_lift (ts_eq_rhs e)).
  Proof.
    intros Hin Hd s H1 H2 HE.
    rewrite (TSL (ts_eq_lhs e)) in H1 |- *. rewrite (TSL (ts_eq_rhs e)) in H2 |- *.
    apply TRI in H1. apply TRI in H2.
    destruct (Proofs.sigma_talg_presents_repr_ffwd2.AX_ts Vd Tyd Symd Fkd Attd Skd Objd
                End P T A _ e E Hin (DECL _ _ _ Hd) s H1 H2 HE)
      as [w [w' [A1 [A2 A3]]]].
    exists w, w'. rewrite !INTL. split; [exact A1|]. split; [exact A2|exact A3].
  Qed.

  Lemma AXg0 l ce : In ce (col_eqs (inst_collage P)) -> ceq_ctx ce = [] ->
    forall s, sortI l [] (ceq_lhs ce) = Some s -> sortI l [] (ceq_rhs ce) = Some s ->
    RelTI E0 (ceq_lhs ce) (ceq_rhs ce).
  Proof.
    intros Hin Hc s H1 H2. destruct s as [ty|b].
    - destruct (Hgin ce Hin Hc) as [HinC|[u [Hu ->]]].
      + pose proof (HTT l _ _ H1) as Ht.
        destruct HA_split1 as [e1 [He1 Hi1]].
        destruct (COLIN _ ce e1 HinC Hc Ht He1) as [k [Hk Hik]].
        unfold trans_eq in Hk.
        destruct (trans_x Fkd Gend T (ceq_lhs ce)) as [l'|w] eqn:El; [|discriminate].
        destruct (trans_x Fkd Gend T (ceq_rhs ce)) as [r'|w] eqn:Er; [|discriminate].
        assert (IL := proj1 (LINKI (ceq_lhs ce)) l' El).
        assert (IR := proj1 (LINKI (ceq_rhs ce)) r' Er).
        destruct (TOTI l _ _ _ E0 (good0 E0) H1) as [w1 [Iw1 Vw1]].
        rewrite IL in Iw1. injection Iw1 as <-.
        destruct (TOTI l _ _ _ E0 (good0 E0) H2) as [w2 [Iw2 Vw2]].
        rewrite IR in Iw2. injection Iw2 as <-.
        exists (inr l'), (inr r'). split; [exact IL|]. split; [exact IR|].
        destruct (talg_term_eqb Vd Tyd Symd Attd Skd Objd l' r') eqn:Eb.
        * unfold talg_term_eqb in Eb. apply term_eqb_correct_proof in Eb. subst r'.
          exact (Proofs.sigma_talg_presents_repr_ffwd.Rel_refl Vd Tyd Symd Attd Skd Objd
                   S T A _ _ Vw1).
        * injection Hk as <-.
          cbn [Proofs.sigma_talg_presents_repr_ffwd.Rel].
          unfold Proofs.sigma_talg_presents_repr_ffwd.eqA, talg_equal, vals_eq.
          exists (term_objs l' ++ term_objs r').
          apply pv_ax with (s := inl ty).
          -- apply in_map_iff. exists (talg_eq_to_col (l', r')). split; [reflexivity|].
             cbn [with_vals col_eqs talg_collage].
             apply in_or_app. left. apply in_or_app. right. apply in_map.
             apply Hi1, Hik. left. reflexivity.
          -- intros y s0 [].
          -- unfold Proofs.sigma_talg_presents_repr_ffwd.valid, talg_sort, vals_sort in Vw1.
             unfold sort_of in Vw1 |- *. eapply ks_wv_mono; [|exact Vw1].
             intros p Hp. apply in_or_app. left. exact Hp.
          -- unfold Proofs.sigma_talg_presents_repr_ffwd.valid, talg_sort, vals_sort in Vw2.
             unfold sort_of in Vw2 |- *. eapply ks_wv_mono; [|exact Vw2].
             intros p Hp. apply in_or_app. right. exact Hp.
      + cbn [ceq_ctx ts_eq_to_col] in Hc. cbn [ceq_lhs ceq_rhs ts_eq_to_col] in H1, H2 |- *.
        apply (AXts_I l u E0 Hu) with (s := inl ty).
        * intros x s0 Hx. rewrite Hc in Hx. destruct Hx.
        * rewrite Hc. exact H1.
        * rewrite Hc. exact H2.
        * rewrite Hc. apply good0.
    - assert (Hv1 : vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) []
                      (ceq_lhs ce) = Some (inr b)).
      { unfold vals_sort, sort_of. eapply ks_wv_restrict; [exact H1|].
        intros p Hp. right. exact Hp. }
      assert (Hv2 : vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) []
                      (ceq_rhs ce) = Some (inr b)).
      { unfold vals_sort, sort_of. eapply ks_wv_restrict; [exact H2|].
        intros p Hp. right. exact Hp. }
      assert (ET1 : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P b (ceq_lhs ce))
        by exact (Proofs.sigma_types_if_g124.g_tot Vd Tyd Symd Fkd Attd Gend Skd Objd End
                    S P eq_refl C T A HA HCs PT Hens _ _ Hv1).
      assert (ET2 : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P b (ceq_rhs ce))
        by exact (Proofs.sigma_types_if_g124.g_tot Vd Tyd Symd Fkd Attd Gend Skd Objd End
                    S P eq_refl C T A HA HCs PT Hens _ _ Hv2).
      assert (PV : pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End P
                     (ceq_lhs ce) (ceq_rhs ce)).
      { unfold pres_provable, col_theory.
        apply pv_ax with (s := inr b).
        - apply in_map_iff. exists ce. split; [|exact Hin].
          unfold col_eq_to_kb. rewrite Hc. reflexivity.
        - intros y s0 [].
        - exact ET1.
        - exact ET2. }
      destruct PT as (_ & _ & P3 & _).
      destruct (P3 b _ ET1) as (z1 & r1 & Hz1 & _).
      pose proof (nf_eq_of_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T b b
                    _ _ PT ET1 ET2 PV) as Hnf.
      assert (Hz1' : talg_nf Fkd Gend T (ceq_lhs ce) = Some z1) by exact Hz1.
      assert (IL := proj2 (LINKI (ceq_lhs ce)) z1 Hz1').
      rewrite Hnf in Hz1'.
      assert (IR := proj2 (LINKI (ceq_rhs ce)) z1 Hz1').
      exists (inl z1), (inl z1). split; [exact IL|]. split; [exact IR|]. reflexivity.
  Qed.

  Lemma AXg l ce : In ce (col_eqs (inst_collage P)) -> ceq_ctx ce = [] ->
    forall s, sortI l [] (ceq_lhs ce) = Some s -> sortI l [] (ceq_rhs ce) = Some s ->
    forall E, RelTI E (ceq_lhs ce) (ceq_rhs ce).
  Proof.
    intros Hin Hc s H1 H2 E.
    destruct (AXg0 l ce Hin Hc s H1 H2) as [w [w' [A1 [A2 A3]]]].
    exists w, w'.
    rewrite (AGREEI l [] _ s E E0 H1), (AGREEI l [] _ s E E0 H2)
      by (intros x s' Hx; discriminate Hx).
    auto.
  Qed.

  Lemma AXI : forall l c lhs rhs s,
    In (c, lhs, rhs) (kb_eqs (thI l)) -> ctx_declared (thI l) c ->
    sortI l c lhs = Some s -> sortI l c rhs = Some s ->
    forall E, good c E -> RelTI E lhs rhs.
  Proof.
    intros l c lhs rhs s Hin Hd H1 H2 E HE.
    unfold thI in Hin.
    cbn [col_to_kb kb_eqs] in Hin. apply in_map_iff in Hin. destruct Hin as [ce [Ece Hce]].
    cbn [with_vals col_eqs] in Hce.
    apply in_app_or in Hce. destruct Hce as [Hce|Hce].
    - pose proof Hce as Hce0.
      cbn [inst_collage col_eqs sch_collage] in Hce.
      apply in_app_or in Hce. destruct Hce as [Hce|Hce];
        [apply in_app_or in Hce; destruct Hce as [Hce|Hce]|].
      + apply in_map_iff in Hce. destruct Hce as [e [<- He]].
        cbn [col_eq_to_kb sch_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as <- <- <-.
        rewrite <- (lift2 (G := Gen) (K := Sk) (sch_eq_lhs e)) in H1 |- *.
        rewrite <- (lift2 (G := Gen) (K := Sk) (sch_eq_rhs e)) in H2 |- *.
        apply TRI in H1. apply TRI in H2.
        destruct (Proofs.sigma_talg_presents_repr_ffwd2.AX_sch Vd Tyd Symd Fkd Attd Gend
                    Skd Objd End P C T A HA PT Hens _ e E He (DECL _ _ _ Hd) s H1 H2 HE)
          as [w [w' [A1 [A2 A3]]]].
        exists w, w'. rewrite !INTL. split; [exact A1|]. split; [exact A2|exact A3].
      + apply in_map_iff in Hce. destruct Hce as [e [<- He]].
        cbn [col_eq_to_kb ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as <- <- <-. eapply AXts_I; eassumption.
      + apply in_map_iff in Hce. destruct Hce as [ie [Eie Hie]].
        subst ce. cbn [col_eq_to_kb inst_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as Ec El Er. subst c lhs rhs.
        exact (AXg l (inst_eq_to_col ie) Hce0 eq_refl s H1 H2 E).
    - apply in_map_iff in Hce. destruct Hce as [p [<- Hp]].
      cbn [col_eq_to_kb val_eq ceq_ctx ceq_lhs ceq_rhs] in Ece.
      injection Ece as <- <- <-. eapply RelTI_refl; eassumption.
  Qed.

  Lemma SOUNDI : forall l c t t',
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End (thI l) c t t' ->
    forall E, good c E -> RelTI E t t'.
  Proof.
    intros l c t t' H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c lhs rhs s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma Hp IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        forall E, good c E -> Forall2 (RelTI E) ts us);
      intros E HE.
    - exact (RelTI_refl l c t s E HE Hs).
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      exists w', w. split; [exact A2|]. split; [exact A1|].
      apply Proofs.sigma_talg_presents_repr_ffwd.Rel_symm, A3.
    - destruct (IH1 E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (IH2 E HE) as [v1 [v2 [B1 [B2 B3]]]].
      rewrite A2 in B1. injection B1 as <-.
      exists w, v2. split; [exact A1|]. split; [exact B2|].
      eapply Proofs.sigma_talg_presents_repr_ffwd.Rel_trans; eassumption.
    - exact (AXI l c lhs rhs s Hin Hd H1 H2 E HE).
    - destruct (TOTI l c _ s E HE H1) as [w [Hw _]].
      destruct (TOTI l c _ s E HE H2) as [w' [Hw' _]].
      rewrite interpI_sym in Hw, Hw'.
      destruct (interpsI E ts) as [as1|] eqn:Ea; [|discriminate].
      destruct (interpsI E us) as [as2|] eqn:Eb; [|discriminate].
      injection Hw as <-. injection Hw' as <-.
      exists (inr (t_sym f as1)), (inr (t_sym f as2)).
      split; [rewrite interpI_sym, Ea; reflexivity|].
      split; [rewrite interpI_sym, Eb; reflexivity|].
      simpl. apply (SYMCI l c f ts us s E as1 as2 HE H1 H2 Ea Eb).
      eapply interpsI_rel; [apply IH; exact HE | exact Ea | exact Eb].
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOTI l c _ s E HE H1) as [x [Hx _]].
      destruct (TOTI l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOTI l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      exact (Proofs.sigma_talg_presents_repr_ffwd.Rel_refl Vd Tyd Symd Attd Skd Objd
               S T A _ _ Hv).
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOTI l c _ s E HE H1) as [x [Hx _]].
      destruct (TOTI l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOTI l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      exact (Proofs.sigma_talg_presents_repr_ffwd.Rel_refl Vd Tyd Symd Attd Skd Objd
               S T A _ _ Hv).
    - set (E' := fun x => match interpI E (sigma x) with Some w => w | None => E x end).
      assert (HE' : forall x s', ctx_lookup V Ty En Vd x theta = Some s' ->
                interpI E (sigma x) = Some (E' x) /\ valid s' (E' x)).
      { intros x s' Hx.
        assert (Hs : sortI l gamma (sigma x) = Some s') by (apply Hm; exact Hx).
        destruct (TOTI l gamma _ _ E HE Hs) as [w [Hw Hv]].
        unfold E'. rewrite Hw. split; [reflexivity|exact Hv]. }
      destruct (IH E') as [w [w' [A1 [A2 A3]]]].
      { intros x s' Hx. apply (HE' x s' Hx). }
      destruct (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                  Gend Skd Objd End _ _ _ _ Hp) as [_ [s0 [S1 S2]]].
      exists w, w'.
      rewrite (SUBSTI l theta t s0 sigma E E');
        [| exact S1 | intros x s' Hx; apply (HE' x s' Hx)].
      rewrite (SUBSTI l theta t' s0 sigma E E');
        [| exact S2 | intros x s' Hx; apply (HE' x s' Hx)].
      auto.
    - constructor.
    - constructor; [apply IH; exact HE | apply IH2; exact HE].
  Qed.

  Lemma ffg_core : forall (t t' : itm) s s',
    trans_x Fkd Gend T t = ta_ok s -> trans_x Fkd Gend T t' = ta_ok s' ->
    vals_eq Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t t' ->
    eqA s s'.
  Proof.
    intros t t' s s' Hs Hs' [l Hp].
    destruct (SOUNDI l [] t t' Hp E0 (good0 E0)) as [w [w' [A1 [A2 A3]]]].
    rewrite (proj1 (LINKI t) s Hs) in A1. rewrite (proj1 (LINKI t') s' Hs') in A2.
    injection A1 as <-. injection A2 as <-. exact A3.
  Qed.
End FFG.

Lemma faith_fwd_gen_proof : Proofs.sigma_types_if_g35.faith_fwd_gen.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    S P C T A HPS HA HCs PT Hens Hgin t t' tau s s' _ _ Hs Hs' Heq.
  subst S.
  exact (ffg_core Vd Tyd Symd Fkd Attd Gend Skd Objd End P C T A HA HCs PT Hens Hgin
           t t' s s' Hs Hs' Heq).
Qed.

Print Assumptions faith_fwd_gen_proof.
