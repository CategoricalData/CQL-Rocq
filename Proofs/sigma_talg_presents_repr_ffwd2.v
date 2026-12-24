(* sigma-talg-presents-repr, faithfulness, forward direction (eqS => eqI).
   Discharges the premises of sigma_talg_presents_repr_ffwd.v (TOT, SUBST,
   SYMC, AX, the generator's row) from sat_presents and talg_of, re-proving
   the soundness lemma there as SOUND2 with an AX that carries the pv_ax
   side conditions (ctx_declared, both sorts). Results:
     ffwd_core2 / ffwd_faith: generic, for any presentation P and tables T
       with sat_presents P T and talg_of (inst_sch P) C T = ta_ok A;
     ffaith_S_proof: ffaith_S  -- forward half of br_faith_S under the
       hypotheses of sigma_talg_presents_repr_src;
     ffaith_T_proof: ffaith_T  -- forward half of br_faith_T under the
       hypotheses of sigma_talg_presents_repr_tgt. *)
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
  Proofs.sigma_types_commute_rows Proofs.sigma_talg_presents_repr_ffwd.
From CqlCoq Require Proofs.sigma_types_iff_base.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section FFwd2.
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
  Local Abbreviation ttm :=
    (term V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj).

  Variable P : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation S := (inst_sch P).
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A.
  Variable PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T.
  Variable Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S).

  Local Abbreviation sortS := (sortS Vd Tyd Symd Fkd Attd Objd End S).
  Local Abbreviation good := (good Vd Tyd Symd Attd Skd Objd S T A).
  Local Abbreviation valid := (valid Vd Tyd Symd Attd Skd Objd S T A).
  Local Abbreviation interp := (interp Fkd T).
  Local Abbreviation interps := (interps Fkd T).
  Local Abbreviation eqA := (eqA Vd Tyd Symd Attd Skd Objd S A).
  Local Abbreviation RelT := (RelT Vd Tyd Symd Fkd Attd Skd Objd S T A).
  Local Notation tth L :=
    (col_to_kb (with_vals (talg_collage (sch_ts S) A) L)).

  (* ---- totality ---- *)
  Lemma TOT_pf : forall l c t s E, good c E -> sortS l c t = Some s ->
    exists w, interp E t = Some w /\ valid s w.
  Proof.
    intros l c t s E HE. revert t s.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y s Hs. unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in Hs.
      cbn [kb_sort] in Hs. exists (E y). split; [reflexivity|exact (HE y s Hs)].
    - intros f args IH s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_sym in Hlk by reflexivity.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 (map inl d0) ->
        exists ws, interps E l0 = Some ws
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
          exists (u :: ws). cbn [Proofs.sigma_talg_presents_repr_ffwd.interps].
          rewrite Hw, Hws. split; [reflexivity|constructor; assumption]. }
      destruct (Haux args IH d Hargs) as [ws [Hws Hwt]].
      exists (inr (t_sym f ws)). rewrite interp_sym, Hws. split; [reflexivity|].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
      unfold talg_sort, vals_sort, sort_of. eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + apply str_F2_map. eapply str_F2_mono; [|exact Hwt].
        intros w x Hin Hx. cbv beta. unfold talg_sort, vals_sort, sort_of in Hx.
        eapply ks_wv_mono; [|exact Hx].
        intros p Hp. cbn [term_objs]. apply in_flat_map. exists w. split; assumption.
    - intros a u IHu s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_att in Hlk by reflexivity.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      destruct (IHu (inr e) Hu) as [w [Hw Hv]].
      destruct w as [x|w]; [|destruct Hv]. destruct Hv as [r Hin].
      exists (inr (t_sk (inr (x, a)))). split.
      + cbn [Proofs.sigma_talg_presents_repr_ffwd.interp]. rewrite Hw. reflexivity.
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
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_fk in Hlk by reflexivity.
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
      + cbn [Proofs.sigma_talg_presents_repr_ffwd.interp]. rewrite Hw, Hy. reflexivity.
      + exists r'. exact Hin'.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E' _].
      injection E' as E'. subst s.
      exists (inr (t_obj o0 ty)). split; [reflexivity|].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.valid].
      unfold talg_sort, vals_sort, sort_of. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.

  (* ---- substitution ---- *)
  Lemma SUBST_pf : forall l theta (t : stm) s (sg : V -> stm) E E',
    sortS l theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> interp E (sg x) = Some (E' x)) ->
    interp E (tm_subst sg t) = interp E' t.
  Proof.
    intros l theta t s sg E E' Hs Hsg. revert t s Hs.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y s Hs. unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in Hs.
      cbn [kb_sort] in Hs. cbn [tm_subst]. rewrite (Hsg y s Hs). reflexivity.
    - intros f args IH s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
      rewrite tm_subst_sym, !interp_sym.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 d0 ->
        interps E (map (tm_subst sg) l0) = interps E' l0)
      end end.
      { clear Hargs IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; inversion H2; subst; [reflexivity|].
        cbn [map Proofs.sigma_talg_presents_repr_ffwd.interps].
        match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
          rewrite (Ha _ H3) end.
        match goal with H5 : Forall2 _ l0 _ |- _ => rewrite (IHl _ H5) end.
        reflexivity. }
      rewrite (Haux args IH ss Hargs). reflexivity.
    - intros a u IHu s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite (IHu s0 Hu). reflexivity.
    - intros a u IHu s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite (IHu s0 Hu). reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs. reflexivity.
  Qed.

  Lemma AGREE : forall l theta (t : stm) s E E',
    sortS l theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> E x = E' x) ->
    interp E t = interp E' t.
  Proof.
    intros l theta t s E E' Hs Hsg. revert t s Hs.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y s Hs. unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in Hs.
      cbn [kb_sort] in Hs. cbn [Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite (Hsg y s Hs). reflexivity.
    - intros f args IH s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
      rewrite !interp_sym.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 d0 ->
        interps E l0 = interps E' l0)
      end end.
      { clear Hargs IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; inversion H2; subst; [reflexivity|].
        cbn [Proofs.sigma_talg_presents_repr_ffwd.interps].
        match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
          rewrite (Ha _ H3) end.
        match goal with H5 : Forall2 _ l0 _ |- _ => rewrite (IHl _ H5) end.
        reflexivity. }
      rewrite (Haux args IH ss Hargs). reflexivity.
    - intros a u IHu s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite (IHu s0 Hu). reflexivity.
    - intros a u IHu s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [Proofs.sigma_talg_presents_repr_ffwd.interp].
      rewrite (IHu s0 Hu). reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs. reflexivity.
  Qed.

  (* ---- congruence for symbols ---- *)
  Lemma F2_pv : forall as1 as2, Forall2 eqA as1 as2 ->
    exists L, forall L', incl L L' ->
      provable_args Vd Tyd Symd esd esd esd (talg_gen_eq_dec Attd Skd) Objd esd
        (tth L') [] as1 as2.
  Proof.
    intros as1 as2 H. induction H as [|a b l1 l2 Hab _ [L2 HL2]].
    - exists []. intros. constructor.
    - destruct Hab as [l1' H1]. exists (l1' ++ L2). intros L' Hi. constructor.
      + eapply pv_mono; [|exact H1]. intros p Hp. apply Hi, in_or_app. left. exact Hp.
      + apply HL2. intros p Hp. apply Hi, in_or_app. right. exact Hp.
  Qed.

  Lemma SYMC_pf : forall l c f ts us s E as1 as2, good c E ->
    sortS l c (t_sym f ts) = Some s -> sortS l c (t_sym f us) = Some s ->
    interps E ts = Some as1 -> interps E us = Some as2 ->
    Forall2 eqA as1 as2 -> eqA (t_sym f as1) (t_sym f as2).
  Proof.
    intros l c f ts us s E as1 as2 HE H1 H2 Ea Eb HF.
    destruct (TOT_pf l c _ s E HE H1) as [w [Hw Hv]].
    destruct (TOT_pf l c _ s E HE H2) as [w' [Hw' Hv']].
    rewrite interp_sym, Ea in Hw. rewrite interp_sym, Eb in Hw'.
    injection Hw as <-. injection Hw' as <-.
    destruct s as [ty|en]; [|destruct Hv].
    cbn [Proofs.sigma_talg_presents_repr_ffwd.valid] in Hv, Hv'.
    unfold talg_sort, vals_sort, sort_of in Hv, Hv'.
    destruct (F2_pv as1 as2 HF) as [L HL].
    exists (L ++ term_objs (t_sym f as1) ++ term_objs (t_sym f as2)).
    eapply pv_sym.
    - intros x s0 Hx. destruct Hx.
    - apply HL. intros p Hp. apply in_or_app. left. exact Hp.
    - unfold sort_of. eapply ks_wv_mono; [|exact Hv].
      intros p Hp. apply in_or_app. right. apply in_or_app. left. exact Hp.
    - unfold sort_of. eapply ks_wv_mono; [|exact Hv'].
      intros p Hp. apply in_or_app. right. apply in_or_app. right. exact Hp.
  Qed.

  (* ---- term helpers ---- *)
  Lemma objs_lift {G K : Type} (t : stm) :
    term_objs (col_sch_lift (Gen := G) (Sk := K) t) = term_objs t.
  Proof.
    revert t.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. cbn [col_sch_lift term_objs].
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map flat_map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [col_sch_lift term_objs]. exact IH.
    - intros a u IH. cbn [col_sch_lift term_objs]. exact IH.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty. reflexivity.
  Qed.

  Lemma lift2 {G K : Type} (t : stm) :
    col_sch_lift (Gen := G) (Sk := K)
      (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t)
    = col_sch_lift (Gen := G) (Sk := K) t.
  Proof.
    revert t.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. cbn [col_sch_lift]. f_equal. rewrite map_map.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [col_sch_lift]. rewrite IH. reflexivity.
    - intros a u IH. cbn [col_sch_lift]. rewrite IH. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty. reflexivity.
  Qed.

  Lemma subst1_tm {G K : Type} (v : V) (q : term V Ty Sym Fk Att G K Obj) :
    forall t : term V Ty Sym Fk Att G K Obj,
    tm_subst (fun y => if Vd y v then q else t_var y) t = subst1 Vd v q t.
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att G K Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. rewrite tm_subst_sym. cbn [subst1]. f_equal.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [tm_subst subst1]. rewrite IH. reflexivity.
    - intros a u IH. cbn [tm_subst subst1]. rewrite IH. reflexivity.
    - intros e. reflexivity.
    - intros e. reflexivity.
    - intros o0 ty. reflexivity.
  Qed.

  (* ---- reading at a row representative ---- *)
  Definition E1 (v' : V) (x : nat) (y : V) : (nat + ttm)%type :=
    if Vd y v' then inl x else inr (t_var y).

  Definition LQq (v' : V) (q : term V Ty Sym Fk Att Gen Sk Obj) (x : nat)
      (t : stm) : Prop :=
    (forall s, trans_x Fkd Gend T (subst1 Vd v' q (col_sch_lift (Gen := Gen) (Sk := Sk) t))
       = ta_ok s -> interp (E1 v' x) t = Some (inr s)) /\
    (forall y, talg_nf Fkd Gend T (subst1 Vd v' q (col_sch_lift (Gen := Gen) (Sk := Sk) t))
       = Some y -> interp (E1 v' x) t = Some (inl y)).

  Lemma LINKq (v' : V) (q : term V Ty Sym Fk Att Gen Sk Obj) (x : nat)
      (Hq : talg_nf Fkd Gend T q = Some x) : forall t, LQq v' q x t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj (LQq v' q x)).
    - intros y. unfold LQq. cbn [col_sch_lift subst1]. unfold E1. simpl.
      destruct (Vd y v') as [->|n]; split.
      + intros s Hs. exfalso. destruct q; simpl in Hs, Hq; discriminate.
      + intros z Hz. rewrite Hq in Hz. injection Hz as <-. reflexivity.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
    - intros f args IH. unfold LQq. split.
      + intros s Hs. cbn [col_sch_lift subst1] in Hs. rewrite map_map in Hs.
        rewrite Proofs.sigma_types_iff_base.trans_x_sym in Hs.
        destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T _)
          as [ss|w] eqn:Es; [|discriminate].
        injection Hs as <-. rewrite interp_sym.
        assert (Ha : forall l0, Forall (LQq v' q x) l0 -> forall ss0,
          Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
            (map (fun a => subst1 Vd v' q (col_sch_lift (Gen := Gen) (Sk := Sk) a)) l0)
            = ta_ok ss0 -> interps (E1 v' x) l0 = Some ss0).
        { intros l0 H. induction H as [|a l [Ha0 _] _ IHl]; intros ss0 Hs0.
          - simpl in Hs0. injection Hs0 as <-. reflexivity.
          - cbn [map Proofs.sigma_types_iff_base.trans_xs] in Hs0.
            destruct (trans_x Fkd Gend T (subst1 Vd v' q (col_sch_lift a)))
              as [a'|w] eqn:Ea; [|discriminate].
            destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
              (map (fun a => subst1 Vd v' q (col_sch_lift (Gen := Gen) (Sk := Sk) a)) l))
              as [r|w]; [|discriminate].
            injection Hs0 as <-. cbn [Proofs.sigma_talg_presents_repr_ffwd.interps].
            rewrite (Ha0 a' eq_refl), (IHl r eq_refl).
            reflexivity. }
        rewrite (Ha args IH ss Es). reflexivity.
      + intros z Hz. discriminate.
    - intros a u [IH1 IH2]. unfold LQq. split.
      + intros s Hs. cbn [col_sch_lift subst1 trans_x] in Hs.
        destruct (talg_nf Fkd Gend T (subst1 Vd v' q (col_sch_lift u)))
          as [y|] eqn:Ey; [|discriminate].
        injection Hs as <-. simpl. rewrite (IH2 y eq_refl). reflexivity.
      + intros z Hz. discriminate.
    - intros k u [IH1 IH2]. unfold LQq. split.
      + intros s Hs. discriminate.
      + intros z Hz. cbn [col_sch_lift subst1 talg_nf] in Hz.
        destruct (talg_nf Fkd Gend T (subst1 Vd v' q (col_sch_lift u)))
          as [y|] eqn:Ey; [|discriminate].
        simpl. rewrite (IH2 y eq_refl). rewrite Hz. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty. unfold LQq. split.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
  Qed.

  Lemma nf_rep x en r : In (x, (en, r)) (sat_rows T) -> talg_nf Fkd Gend T r = Some x.
  Proof.
    intro Hin. destruct PT as (_ & P2 & P3 & P4 & _).
    destruct (P3 en r (P2 _ _ _ Hin)) as (x' & r' & Hnf & Hin' & Hpv).
    rewrite (P4 x x' en en r r' Hin Hin' Hpv). exact Hnf.
  Qed.

  Lemma SCHIN : forall es e, In e es -> sch_side_is_entity (sch_eq_lhs e) = false ->
    forall out, talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T es = ta_ok out ->
    forall x q, In x (sat_en End T (sch_eq_en e)) -> sat_repr T x = Some q ->
    exists k, trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T
        (subst1 Vd (sch_eq_var e) q (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_lhs e)))
        (subst1 Vd (sch_eq_var e) q (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_rhs e)))
      = ta_ok k /\ incl k out.
  Proof.
    intros es. induction es as [|e0 es IH]; intros e Hin Hne out Hk x q Hx Hq;
      [destruct Hin|].
    simpl in Hk.
    remember (sch_side_is_entity (sch_eq_lhs e0)) as Rs eqn:Es in Hk; destruct Rs.
    - destruct Hin as [<-|Hin]; [congruence|].
      exact (IH e Hin Hne out Hk x q Hx Hq).
    - simpl in Hk.
      case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
      match type of HE1 with ta_ok ?k1 = _ => rename k1 into K1 end.
      simpl in Hk.
      case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
      match type of HE2 with ta_ok ?k1 = _ => rename k1 into K2 end.
      simpl in Hk. injection Hk as <-.
      destruct Hin as [<-|Hin].
      + clear IH Es HE2. symmetry in HE1. unfold talg_sch_eq in HE1.
        revert K1 HE1 Hx.
        generalize (sat_en End T (sch_eq_en e0)) as xs.
        intro xs. induction xs as [|x0 xs IHx]; intros k0 Hk0 Hx; [destruct Hx|].
        simpl in Hk0.
        remember (sat_repr T x0) as Rq eqn:Eq in Hk0; destruct Rq as [q0|];
          [|simpl in Hk0; inversion Hk0].
        simpl in Hk0.
        case_ta Hk0 HF1; try (simpl in Hk0; solve [inversion Hk0]).
        match type of HF1 with ta_ok ?k1 = _ => rename k1 into J1 end.
        simpl in Hk0.
        case_ta Hk0 HF2; try (simpl in Hk0; solve [inversion Hk0]).
        match type of HF2 with ta_ok ?k1 = _ => rename k1 into J2 end.
        simpl in Hk0. injection Hk0 as <-.
        destruct Hx as [<-|Hx].
        * rewrite Hq in Eq. injection Eq as <-. exists J1. split; [symmetry; exact HF1|].
          intros p Hp. apply in_or_app. left. apply in_or_app. left. exact Hp.
        * destruct (IHx J2 (eq_sym HF2) Hx) as [k [Hk Hi]]. exists k. split; [exact Hk|].
          intros p Hp. apply Hi in Hp. apply in_app_or in Hp. apply in_or_app.
          destruct Hp as [Hp|Hp]; [left; apply in_or_app; right; exact Hp|right; exact Hp].
      + destruct (IH e Hin Hne K2 (eq_sym HE2) x q Hx Hq) as [k [Hk Hi]].
        exists k. split; [exact Hk|]. intros p Hp. apply in_or_app. right. apply Hi, Hp.
  Qed.

  (* ---- sorts move from the schema theory to the instance theory ---- *)
  Lemma ks_att0 (C0 : collage V Ty En Sym Fk Att Gen Sk Obj) a :
    sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
      (h_att Ty Sym Fk Att Gen Sk Obj a) (kb_syms (col_to_kb C0)) =
    match assoc_lookup Attd a (col_atts C0) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    unfold kb_att_entries at 1.
    assert (Hm : forall L, sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd
        Gend Skd Objd (h_att Ty Sym Fk Att Gen Sk Obj a)
        (map (fun p : Att * (En * Ty) =>
           (h_att Ty Sym Fk Att Gen Sk Obj (fst p),
            ([inr (fst (snd p))], inl (snd (snd p))))) L) =
        match assoc_lookup Attd a L with
        | Some (e, t) => Some ([inr e], inl t)
        | None => None
        end).
    { induction L as [|[g [e t]] L IH]; [reflexivity|]. cbn.
      destruct (Attd a g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Attd a (col_atts C0)) as [[e t]|]; [reflexivity|].
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  Lemma XFER l c : forall (t : stm) s, sortS l c t = Some s ->
    incl (term_objs t) (col_objs (inst_collage P)) ->
    kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (kb_syms (col_to_kb (inst_collage P))) c (col_sch_lift (Gen := Gen) (Sk := Sk) t)
    = Some s.
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - intros y s Hs _. unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in Hs.
      cbn [col_sch_lift]. cbn [kb_sort] in Hs |- *. exact Hs.
    - intros f args IH s Hs Ho.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_sym in Hlk by reflexivity.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      cbn [col_sch_lift]. eapply ksort_sym_intro; [apply str_lk_sym_some; exact Ef|].
      cbn [term_objs] in Ho. clear Ef.
      revert Ho Hargs. generalize (map inl d : list (Ty + En)) as d0.
      induction IH as [|a l0 Ha Hl IHl]; intros d0 Ho H2; inversion H2; subst;
        cbn [map]; constructor.
      + apply Ha; [assumption|].
        intros p Hp. apply Ho. cbn [flat_map]. apply in_or_app. left. exact Hp.
      + apply IHl; [|assumption].
        intros p Hp. apply Ho. cbn [flat_map]. apply in_or_app. right. exact Hp.
    - intros a u IHu s Hs Ho.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_att in Hlk by reflexivity.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      cbn [col_sch_lift]. eapply ksort_att_intro; [|exact (IHu _ Hu Ho)].
      rewrite ks_att0.
      assert (Ea' : assoc_lookup Attd a (col_atts (inst_collage P)) = Some (e, tau))
        by exact Ea.
      rewrite Ea'. reflexivity.
    - intros k u IHu s Hs Ho.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_fk in Hlk by reflexivity.
      destruct (assoc_lookup Fkd k _) as [[a b]|] eqn:Ek; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      cbn [col_sch_lift]. eapply ksort_fk_intro; [|exact (IHu _ Hu Ho)].
      rewrite ks_fk.
      assert (Ek' : assoc_lookup Fkd k (col_fks (inst_collage P)) = Some (a, b))
        by exact Ek.
      rewrite Ek'. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs Ho.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E' _].
      injection E' as E'. subst s.
      cbn [col_sch_lift]. apply ksort_obj_intro. apply lk_obj_in. apply Ho.
      left. reflexivity.
  Qed.

  (* ---- typeside terms ---- *)
  Fixpoint tlook (x : V) (c0 : list (V * Ty)) : option Ty :=
    match c0 with
    | [] => None
    | (y, ty) :: c' => if Vd x y then Some ty else tlook x c'
    end.

  Lemma ctx_ts {E' : Type} x c0 :
    ctx_lookup V Ty E' Vd x (ts_ctx_to_col (En := E') c0) =
    match tlook x c0 with Some ty => Some (inl ty) | None => None end.
  Proof.
    induction c0 as [|[y ty] c0 IH]; cbn; [reflexivity|].
    destruct (Vd x y); [reflexivity|exact IH].
  Qed.

  Lemma tlook_in x c0 ty : tlook x c0 = Some ty -> In (x, ty) c0.
  Proof.
    induction c0 as [|[y ty'] c0 IH]; cbn; [discriminate|].
    destruct (Vd x y) as [->|n]; [intro H; injection H as <-; left; reflexivity|].
    intro H. right. exact (IH H).
  Qed.

  Definition sgE (E : V -> (nat + ttm)%type) (x : V) : ttm :=
    match E x with inr a => a | inl _ => t_var x end.

  Lemma TS l c0 E (HE : good (ts_ctx_to_col c0) E) :
    forall t0 : ts_term V Ty Sym Obj, forall s,
    sortS l (ts_ctx_to_col c0) (col_ts_lift t0) = Some s ->
    exists ty, s = inl ty /\
      kb_sort Vd Tyd Symd esd esd esd (talg_gen_eq_dec Attd Skd) Objd esd
        (kb_syms (tth (term_objs (@col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
                                     (talg_gen Sk Att) Obj t0))))
        (ts_ctx_to_col c0) (@col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
                                     (talg_gen Sk Att) Obj t0) = Some (inl ty) /\
      interp E (col_ts_lift t0) =
        Some (inr (tm_subst (sgE E) (@col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
                                     (talg_gen Sk Att) Obj t0))).
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj Q) end.
    - intros y s Hs. unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in Hs.
      cbn [col_ts_lift kb_sort] in Hs. rewrite ctx_ts in Hs.
      destruct (tlook y c0) as [ty|] eqn:Ey; [|discriminate].
      injection Hs as <-. exists ty. split; [reflexivity|].
      assert (Hl : ctx_lookup V Ty En Vd y (ts_ctx_to_col c0) = Some (inl ty))
        by (rewrite ctx_ts, Ey; reflexivity).
      pose proof (HE y (inl ty) Hl) as Hv.
      split.
      + cbn [col_ts_lift kb_sort]. rewrite ctx_ts, Ey. reflexivity.
      + cbn [col_ts_lift tm_subst Proofs.sigma_talg_presents_repr_ffwd.interp].
        unfold sgE. destruct (E y) as [n|a]; [destruct Hv|]. reflexivity.
    - intros f args IH s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      cbn [col_ts_lift] in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_sym in Hlk by reflexivity.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0,
        Forall2 R (map col_ts_lift l0) (map inl d0) ->
        Forall2 (fun a x =>
          kb_sort Vd Tyd Symd esd esd esd (talg_gen_eq_dec Attd Skd) Objd esd
            (kb_syms (tth (term_objs a))) (ts_ctx_to_col c0) a = Some (inl x))
          (map (@col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
                  (talg_gen Sk Att) Obj) l0) d0
        /\ interps E (map col_ts_lift l0) =
           Some (map (tm_subst (sgE E)) (map (@col_ts_lift V Ty Sym Empty_set Empty_set
                  Empty_set (talg_gen Sk Att) Obj) l0)))
      end end.
      { clear Hargs Ef IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - split; [constructor|reflexivity].
        - match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ (col_ts_lift a) = _ |- _ =>
            destruct (Ha _ H3) as [ty [Ety [Ka Ia]]] end.
          injection Ety as <-.
          match goal with H5 : Forall2 _ (map col_ts_lift l0) (map inl d0) |- _ =>
            destruct (IHl d0 H5) as [Kl Il] end.
          split.
          + cbn [map]. constructor; assumption.
          + cbn [map Proofs.sigma_talg_presents_repr_ffwd.interps].
            rewrite Ia, Il. reflexivity. }
      destruct (Haux args IH d Hargs) as [Hwt Hint].
      exists r. split; [reflexivity|]. split.
      + cbn [col_ts_lift]. eapply ksort_sym_intro.
        * rewrite lk_nonobj_wv by (intros; reflexivity).
          apply str_lk_sym_some. exact Ef.
        * apply str_F2_map. eapply str_F2_mono; [|exact Hwt].
          intros w x Hin Hx. cbv beta.
          eapply ks_wv_mono; [|exact Hx].
          intros p Hp. cbn [term_objs]. apply in_flat_map. exists w. split; assumption.
      + cbn [col_ts_lift]. rewrite interp_sym, Hint, tm_subst_sym. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s Hs.
      unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in Hs.
      cbn [col_ts_lift] in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E' _].
      injection E' as E'. subst s.
      exists ty. split; [reflexivity|]. split; [|reflexivity].
      cbn [col_ts_lift]. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.

  (* ---- the axioms of the schema theory hold in the model ---- *)
  Lemma HA_split : exists e2,
    talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T (sch_eqs S) = ta_ok e2 /\
    incl e2 (talg_eqs A).
  Proof.
    pose proof HA as H. unfold talg_of in H.
    repeat match type of H with context [match ?X with _ => _ end] =>
      let Ex := fresh "Ex" in destruct X eqn:Ex; try discriminate end.
    injection H as <-. eexists. split; [first [reflexivity|eassumption]|].
    intros p Hp. cbn [talg_eqs]. apply in_or_app. right. exact Hp.
  Qed.

  Lemma AX_ts l e E : In e (ts_eqs (sch_ts S)) ->
    ctx_declared
      (Proofs.sigma_talg_presents_repr_ffwd.th S l) (ts_ctx_to_col (ts_eq_ctx e)) ->
    forall s, sortS l (ts_ctx_to_col (ts_eq_ctx e)) (col_ts_lift (ts_eq_lhs e)) = Some s ->
    sortS l (ts_ctx_to_col (ts_eq_ctx e)) (col_ts_lift (ts_eq_rhs e)) = Some s ->
    good (ts_ctx_to_col (ts_eq_ctx e)) E ->
    RelT E (col_ts_lift (ts_eq_lhs e)) (col_ts_lift (ts_eq_rhs e)).
  Proof.
    intros Hin Hd s H1 H2 HE.
    destruct (TS l _ E HE _ s H1) as [ty1 [-> [K1 I1]]].
    destruct (TS l _ E HE _ _ H2) as [ty2 [Ety [K2 I2]]]. injection Ety as <-.
    eexists _, _. split; [exact I1|]. split; [exact I2|].
    cbn [Proofs.sigma_talg_presents_repr_ffwd.Rel].
    unfold Proofs.sigma_talg_presents_repr_ffwd.eqA, talg_equal, vals_eq.
    set (Lt := @col_ts_lift V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj
                 (ts_eq_lhs e)) in *.
    set (Rt := @col_ts_lift V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj
                 (ts_eq_rhs e)) in *.
    exists (term_objs Lt ++ term_objs Rt ++
            flat_map (fun p => term_objs (sgE E (fst p))) (ts_eq_ctx e)).
    apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx e)).
    - apply pv_ax with (s := inl ty1).
      + apply in_map_iff. exists (ts_eq_to_col e). split; [reflexivity|].
        cbn [with_vals col_eqs talg_collage].
        apply in_or_app. left. apply in_or_app. left. apply in_map. exact Hin.
      + intros x s0 Hx. unfold ts_ctx_to_col in Hx. apply in_map_iff in Hx.
        destruct Hx as [[y ty] [Ey Hy]]. cbn in Ey. injection Ey as <- <-.
        assert (Hx' : In (y, inl ty) (ts_ctx_to_col (En := En) (ts_eq_ctx e))).
        { unfold ts_ctx_to_col. apply in_map_iff. exists (y, ty). split; [reflexivity|exact Hy]. }
        pose proof (Hd y (inl ty) Hx') as Hk.
        unfold Proofs.sigma_talg_presents_repr_ffwd.th in Hk.
        cbn [col_to_kb kb_tys] in Hk |- *. unfold kb_tys_of in Hk |- *.
        cbn [with_vals col_sig col_ens talg_collage sch_col sch_collage] in Hk |- *.
        unfold sch_col, sch_collage in Hk. cbn [col_sig col_ens] in Hk.
        apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left; apply in_map_iff in Hk; destruct Hk as [t0 [Et0 Hk]]; injection Et0 as ->; apply in_map; exact Hk|].
        apply in_map_iff in Hk. destruct Hk as [? [Hk _]]. discriminate Hk.
      + unfold sort_of. eapply ks_wv_mono; [|exact K1].
        intros p Hp. apply in_or_app. left. exact Hp.
      + unfold sort_of. eapply ks_wv_mono; [|exact K2].
        intros p Hp. apply in_or_app. right. apply in_or_app. left. exact Hp.
    - intros x s0 Hx. destruct Hx.
    - intros x s0 Hx. unfold sort_of in Hx. cbn [kb_sort] in Hx. rewrite ctx_ts in Hx.
      destruct (tlook x (ts_eq_ctx e)) as [ty|] eqn:Ex; [|discriminate].
      injection Hx as <-.
      assert (Hl : ctx_lookup V Ty En Vd x (ts_ctx_to_col (ts_eq_ctx e)) = Some (inl ty))
        by (rewrite ctx_ts, Ex; reflexivity).
      pose proof (HE x (inl ty) Hl) as Hv.
      unfold sgE. destruct (E x) as [n|a] eqn:EEx; [destruct Hv|].
      unfold Proofs.sigma_talg_presents_repr_ffwd.valid, talg_sort, vals_sort in Hv.
      unfold sort_of in Hv |- *. eapply ks_wv_mono; [|exact Hv].
      intros p Hp. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists (x, ty). split; [exact (tlook_in _ _ _ Ex)|].
      cbn [fst]. unfold sgE. rewrite EEx. exact Hp.
  Qed.

  Lemma AX_sch l e E : In e (sch_eqs S) ->
    ctx_declared (Proofs.sigma_talg_presents_repr_ffwd.th S l)
      [(sch_eq_var e, inr (sch_eq_en e))] ->
    forall s,
    sortS l [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_lhs e)) = Some s ->
    sortS l [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_rhs e)) = Some s ->
    good [(sch_eq_var e, inr (sch_eq_en e))] E ->
    RelT E (col_sch_lift (sch_eq_lhs e)) (col_sch_lift (sch_eq_rhs e)).
  Proof.
    intros Hin Hd s H1 H2 HE.
    set (v := sch_eq_var e) in *. set (en := sch_eq_en e) in *.
    assert (Hlv : ctx_lookup V Ty En Vd v [(v, inr en)] = Some (inr en)).
    { cbn. destruct (Vd v v) as [_|n]; [reflexivity|contradiction n; reflexivity]. }
    pose proof (HE v (inr en) Hlv) as Hv.
    destruct (E v) as [x|a] eqn:Ev; [|destruct Hv].
    destruct Hv as [r Hrow].
    pose proof (nf_rep x en r Hrow) as Hx.
    assert (Hag : forall (t : stm) s0, sortS l [(v, inr en)] t = Some s0 ->
              interp E t = interp (E1 v x) t).
    { intros t s0 Hs. eapply AGREE; [exact Hs|].
      intros y s' Hy. cbn in Hy. unfold E1.
      destruct (Vd y v) as [->|n]; [exact Ev|discriminate]. }
    pose proof (LINKq v r x Hx) as LQ.
    destruct s as [ty|b].
    - (* a type-sorted equation: one of the type algebra's equations *)
      assert (Hent : sch_side_is_entity (sch_eq_lhs e) = false).
      { revert H1. generalize (sch_eq_lhs e) as t0. intros t0 H1.
        destruct t0; try reflexivity; exfalso.
        - unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of in H1.
          cbn in H1. destruct (Vd _ v); discriminate.
        - unfold Proofs.sigma_talg_presents_repr_ffwd.sortS, sort_of, th in H1.
          cbn [col_sch_lift] in H1.
          apply ksort_fk_inv in H1. destruct H1 as [s0 [Hlk _]].
          rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
          rewrite lk_fk in Hlk by reflexivity.
          destruct (assoc_lookup Fkd _ _) as [[? ?]|]; discriminate. }
      destruct HA_split as [e2 [He2 Hi2]].
      destruct PT as (ND & _).
      destruct (SCHIN (sch_eqs S) e Hin Hent e2 He2 x r
                  (str_sat_en End T x en r Hrow) (sat_repr_of_in T x en r ND Hrow))
        as [k [Hk Hik]].
      unfold trans_eq in Hk.
      match type of Hk with context [match ?X with ta_ok _ => _ | ta_stop _ => _ end] =>
        destruct X as [l'|w] eqn:El; [|discriminate] end.
      match type of Hk with context [match ?X with ta_ok _ => _ | ta_stop _ => _ end] =>
        destruct X as [r'|w] eqn:Er; [|discriminate] end.
      assert (IL : interp E (col_sch_lift (sch_eq_lhs e)) = Some (inr l')).
      { rewrite (Hag _ _ H1). apply (proj1 (LQ _)). rewrite lift2. exact El. }
      assert (IR : interp E (col_sch_lift (sch_eq_rhs e)) = Some (inr r')).
      { rewrite (Hag _ _ H2). apply (proj1 (LQ _)). rewrite lift2. exact Er. }
      destruct (TOT_pf l _ _ _ E HE H1) as [w1 [Iw1 Vw1]].
      rewrite IL in Iw1. injection Iw1 as <-.
      destruct (TOT_pf l _ _ _ E HE H2) as [w2 [Iw2 Vw2]].
      rewrite IR in Iw2. injection Iw2 as <-.
      exists (inr l'), (inr r'). split; [exact IL|]. split; [exact IR|].
      destruct (talg_term_eqb Vd Tyd Symd Attd Skd Objd l' r') eqn:Eb.
      + unfold talg_term_eqb in Eb. apply term_eqb_correct_proof in Eb. subst r'.
        exact (Rel_refl Vd Tyd Symd Attd Skd Objd S T A _ _ Vw1).
      + injection Hk as <-.
        cbn [Proofs.sigma_talg_presents_repr_ffwd.Rel].
        unfold Proofs.sigma_talg_presents_repr_ffwd.eqA, talg_equal, vals_eq.
        exists (term_objs l' ++ term_objs r').
        apply pv_ax with (s := inl ty).
        * apply in_map_iff. exists (talg_eq_to_col (l', r')). split; [reflexivity|].
          cbn [with_vals col_eqs talg_collage].
          apply in_or_app. left. apply in_or_app. right. apply in_map.
          apply Hi2, Hik. left. reflexivity.
        * intros y s0 [].
        * unfold Proofs.sigma_talg_presents_repr_ffwd.valid, talg_sort, vals_sort in Vw1.
          unfold sort_of in Vw1 |- *. eapply ks_wv_mono; [|exact Vw1].
          intros p Hp. apply in_or_app. left. exact Hp.
        * unfold Proofs.sigma_talg_presents_repr_ffwd.valid, talg_sort, vals_sort in Vw2.
          unfold sort_of in Vw2 |- *. eapply ks_wv_mono; [|exact Vw2].
          intros p Hp. apply in_or_app. right. exact Hp.
    - (* an entity-sorted equation: both sides land in one row *)
      set (sg := fun y : V => if Vd y v then r else
                   @t_var V Ty Sym Fk Att Gen Sk Obj y).
      assert (Hobj : forall t0 : stm,
          (In e (sch_eqs S) -> incl (term_objs t0) (term_objs (sch_eq_lhs e) ++
                                                     term_objs (sch_eq_rhs e))) ->
          incl (term_objs (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t0))
               (col_objs (inst_collage P))).
      { intros t0 Ht0 p Hp. rewrite objs_lift in Hp. unfold col_objs.
        apply in_flat_map. exists (sch_eq_to_col e). split.
        - cbn [inst_collage col_eqs sch_collage].
          apply in_or_app. left. apply in_or_app. left. apply in_map. exact Hin.
        - cbn [sch_eq_to_col ceq_lhs ceq_rhs]. rewrite !objs_lift. apply Ht0; assumption. }
      assert (X1 := XFER l _ _ _ H1 (Hobj _ (fun _ p Hp => in_or_app _ _ _ (or_introl Hp)))).
      assert (X2 := XFER l _ _ _ H2 (Hobj _ (fun _ p Hp => in_or_app _ _ _ (or_intror Hp)))).
      rewrite lift2 in X1, X2.
      assert (Hrep : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P en r).
      { destruct PT as (_ & P2 & _). exact (P2 _ _ _ Hrow). }
      assert (Hm : ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End
                     (col_to_kb (inst_collage P)) [] [(v, inr en)] sg).
      { intros y s0 Hy. unfold sort_of in Hy. cbn in Hy. unfold sg.
        destruct (Vd y v) as [->|n]; [|discriminate]. injection Hy as <-. exact Hrep. }
      assert (ET1 : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P b
                      (subst1 Vd v r (col_sch_lift (sch_eq_lhs e)))).
      { unfold pres_en_term. rewrite <- subst1_tm. fold sg.
        unfold col_theory. rewrite (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend
          Skd Objd End _ [] [(v, inr en)] sg Hm); unfold sort_of; rewrite X1;
          [reflexivity|discriminate]. }
      assert (ET2 : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P b
                      (subst1 Vd v r (col_sch_lift (sch_eq_rhs e)))).
      { unfold pres_en_term. rewrite <- subst1_tm. fold sg.
        unfold col_theory. rewrite (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend
          Skd Objd End _ [] [(v, inr en)] sg Hm); unfold sort_of; rewrite X2;
          [reflexivity|discriminate]. }
      assert (PV : pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End P
                     (subst1 Vd v r (col_sch_lift (sch_eq_lhs e)))
                     (subst1 Vd v r (col_sch_lift (sch_eq_rhs e)))).
      { unfold pres_provable, col_theory. rewrite <- !subst1_tm. fold sg.
        apply pv_subst with (theta := [(v, inr en)]).
        - apply pv_ax with (s := inr b).
          + apply in_map_iff. exists (sch_eq_to_col e). split; [reflexivity|].
            cbn [inst_collage col_eqs sch_collage].
            apply in_or_app. left. apply in_or_app. left. apply in_map. exact Hin.
          + exact Hd.
          + exact X1.
          + exact X2.
        - intros y s0 [].
        - exact Hm. }
      destruct PT as (_ & _ & P3 & _).
      destruct (P3 b _ ET1) as (z1 & r1 & Hz1 & _).
      pose proof (nf_eq_of_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T b b
                    _ _ PT ET1 ET2 PV) as Hnf.
      assert (IL : interp E (col_sch_lift (sch_eq_lhs e)) = Some (inl z1)).
      { rewrite (Hag _ _ H1). apply (proj2 (LQ _)). rewrite lift2. exact Hz1. }
      assert (IR : interp E (col_sch_lift (sch_eq_rhs e)) = Some (inl z1)).
      { rewrite (Hag _ _ H2). apply (proj2 (LQ _)). rewrite lift2, <- Hnf. exact Hz1. }
      exists (inl z1), (inl z1). split; [exact IL|]. split; [exact IR|]. reflexivity.
  Qed.

  Lemma RelT_refl l c (t : stm) s E : good c E -> sortS l c t = Some s -> RelT E t t.
  Proof.
    intros HE Hs. destruct (TOT_pf l c t s E HE Hs) as [w [Hw Hv]].
    exists w, w. split; [exact Hw|]. split; [exact Hw|]. eapply Rel_refl; exact Hv.
  Qed.

  Lemma AX_pf : forall l c lhs rhs s,
    In (c, lhs, rhs) (kb_eqs (Proofs.sigma_talg_presents_repr_ffwd.th S l)) ->
    ctx_declared (Proofs.sigma_talg_presents_repr_ffwd.th S l) c ->
    sortS l c lhs = Some s -> sortS l c rhs = Some s ->
    forall E, good c E -> RelT E lhs rhs.
  Proof.
    intros l c lhs rhs s Hin Hd H1 H2 E HE.
    unfold Proofs.sigma_talg_presents_repr_ffwd.th in Hin.
    cbn [col_to_kb kb_eqs] in Hin. apply in_map_iff in Hin. destruct Hin as [ce [Ece Hce]].
    cbn [with_vals col_eqs] in Hce. unfold sch_col, sch_collage in Hce.
    cbn [col_eqs] in Hce.
    apply in_app_or in Hce. destruct Hce as [Hce|Hce];
      [apply in_app_or in Hce; destruct Hce as [Hce|Hce]|].
    - apply in_map_iff in Hce. destruct Hce as [e [<- He]].
      cbn [col_eq_to_kb sch_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Ece.
      injection Ece as <- <- <-. eapply AX_sch; eassumption.
    - apply in_map_iff in Hce. destruct Hce as [e [<- He]].
      cbn [col_eq_to_kb ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Ece.
      injection Ece as <- <- <-. eapply AX_ts; eassumption.
    - apply in_map_iff in Hce. destruct Hce as [p [<- Hp]].
      cbn [col_eq_to_kb val_eq ceq_ctx ceq_lhs ceq_rhs] in Ece.
      injection Ece as <- <- <-. eapply RelT_refl; eassumption.
  Qed.

  Lemma SOUND2 : forall l c t t',
    Proofs.sigma_talg_presents_repr_ffwd.provS Vd Tyd Symd Fkd Attd Objd End S l c t t' ->
    forall E, good c E -> RelT E t t'.
  Proof.
    intros l c t t' H. unfold Proofs.sigma_talg_presents_repr_ffwd.provS in H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c lhs rhs s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma Hp IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        forall E, good c E -> Forall2 (RelT E) ts us);
      intros E HE.
    - destruct (TOT_pf l c t s E HE Hs) as [w [Hw Hv]].
      exists w, w. split; [exact Hw|]. split; [exact Hw|]. eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      exists w', w. split; [exact A2|]. split; [exact A1|]. apply Rel_symm, A3.
    - destruct (IH1 E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (IH2 E HE) as [v1 [v2 [B1 [B2 B3]]]].
      rewrite A2 in B1. injection B1 as <-.
      exists w, v2. split; [exact A1|]. split; [exact B2|]. eapply Rel_trans; eassumption.
    - exact (AX_pf l c lhs rhs s Hin Hd H1 H2 E HE).
    - destruct (TOT_pf l c _ s E HE H1) as [w [Hw _]].
      destruct (TOT_pf l c _ s E HE H2) as [w' [Hw' _]].
      rewrite interp_sym in Hw, Hw'.
      destruct (interps E ts) as [as1|] eqn:Ea; [|discriminate].
      destruct (interps E us) as [as2|] eqn:Eb; [|discriminate].
      injection Hw as <-. injection Hw' as <-.
      exists (inr (t_sym f as1)), (inr (t_sym f as2)).
      split; [rewrite interp_sym, Ea; reflexivity|].
      split; [rewrite interp_sym, Eb; reflexivity|].
      simpl. apply (SYMC_pf l c f ts us s E as1 as2 HE H1 H2 Ea Eb).
      eapply interps_rel; [apply IH; exact HE | exact Ea | exact Eb].
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT_pf l c _ s E HE H1) as [x [Hx _]].
      destruct (TOT_pf l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOT_pf l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT_pf l c _ s E HE H1) as [x [Hx _]].
      destruct (TOT_pf l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOT_pf l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      eapply Rel_refl; exact Hv.
    - set (E' := fun x => match interp E (sigma x) with Some w => w | None => E x end).
      assert (HE' : forall x s', ctx_lookup V Ty En Vd x theta = Some s' ->
                interp E (sigma x) = Some (E' x) /\ valid s' (E' x)).
      { intros x s' Hx.
        assert (Hs : sortS l gamma (sigma x) = Some s') by (apply Hm; exact Hx).
        destruct (TOT_pf l gamma _ _ E HE Hs) as [w [Hw Hv]].
        unfold E'. rewrite Hw. split; [reflexivity|exact Hv]. }
      destruct (IH E') as [w [w' [A1 [A2 A3]]]].
      { intros x s' Hx. apply (HE' x s' Hx). }
      destruct (well_sorted_gen V Ty En Sym Fk Att Empty_set Empty_set Obj Vd Tyd Symd Fkd Attd esd esd Objd End _ _ _ _ Hp) as [_ [s0 [S1 S2]]].
      exists w, w'.
      rewrite (SUBST_pf l theta t s0 sigma E E'); [| exact S1 | intros x s' Hx; apply (HE' x s' Hx)].
      rewrite (SUBST_pf l theta t' s0 sigma E E'); [| exact S2 | intros x s' Hx; apply (HE' x s' Hx)].
      auto.
    - constructor.
    - constructor; [apply IH; exact HE | apply IH2; exact HE].
  Qed.

  (* ---- the forward half of faithfulness at a generator ---- *)
  Lemma ffwd_core2 (v : V) (c0 : En) (g : Gen) :
    pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P c0 (t_gen g) ->
    forall (t t' : stm) s s',
    trans_x Fkd Gend T (rd Vd v g t) = ta_ok s ->
    trans_x Fkd Gend T (rd Vd v g t') = ta_ok s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) [(v, inr c0)] t t' ->
    eqA s s'.
  Proof.
    intros Hg t t' s s' Hs Hs' [l Hp].
    destruct PT as (_ & _ & _ & _ & _ & P6).
    destruct (P6 g c0 Hg) as (x0 & r0 & Hx0 & Hrow & _).
    assert (HG : good [(v, inr c0)] (E1 v x0)).
    { intros y s0 Hy. cbn in Hy. unfold E1.
      destruct (Vd y v) as [->|n]; [|discriminate]. injection Hy as <-.
      exists r0. exact Hrow. }
    assert (Hq : talg_nf Fkd Gend T (t_gen g) = Some x0) by exact Hx0.
    destruct (SOUND2 l _ t t' Hp _ HG) as [w [w' [A1 [A2 A3]]]].
    unfold rd in Hs, Hs'.
    rewrite (proj1 (LINKq v _ x0 Hq t) s Hs) in A1.
    rewrite (proj1 (LINKq v _ x0 Hq t') s' Hs') in A2.
    injection A1 as <-. injection A2 as <-. exact A3.
  Qed.
End FFwd2.

(* ------------------------------------------------------------------ *)
(* The forward half of (faith) on both sides.                          *)
(* ------------------------------------------------------------------ *)

Lemma ffwd_faith {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (HPS : inst_sch P = S)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A)
    (PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T)
    (Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S))
    (v : V) (c : En) (g : Gen)
    (Hg : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P c
            (@t_gen V Ty Sym Fk Att Gen Sk Obj g)) :
  forall (t t' : term V Ty Sym Fk Att Empty_set Empty_set Obj) s s',
    trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
      (col_sch_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok s ->
    trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
      (col_sch_lift (Gen := Gen) (Sk := Sk) t')) = ta_ok s' ->
    obs_equal Vd Tyd Symd Fkd Attd Objd End S v c t t' ->
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A s s'.
Proof.
  subst S. intros t t' s s' Hs Hs' Heq.
  exact (ffwd_core2 Vd Tyd Symd Fkd Attd Gend Skd Objd End P C T A HA PT Hens
           v c g Hg t t' s s' Hs Hs' Heq).
Qed.

From CqlCoq Require Import Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_saturate_correct Spec.sigma_tables.
From CqlCoq Require Spec.sigma_talg_presents_repr.
From CqlCoq Require Proofs.sigma_types_commute_presents Proofs.sigma_tables
  Proofs.sigma_pres.

(* Source side, under the hypotheses of sigma_talg_presents_repr_src:
   eqS => eqI, the forward half of br_faith_S. *)
Definition ffaith_S : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj),
    (* M's source is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M) ->
    (* the source decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
    (* c is an entity of M's source *)
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    (* y(c) saturated to TI *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.base_saturate.run_ok TI ->
    (* its type algebra is AI *)
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c))
      (Spec.base_collage.inst_collage
         (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c))
      TI
      = Spec.base_talg.ta_ok AI ->
    forall v tau t t' s s',
      Spec.sigma_talg_presents_repr.sortS V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec M c v t = Some (inl tau) ->
      Spec.sigma_talg_presents_repr.sortS V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec M c v t' = Some (inl tau) ->
      Spec.sigma_talg_presents_repr.rdS V_eq_dec Fk1_eq_dec Gen_eq_dec g TI v t
        = Spec.base_talg.ta_ok s ->
      Spec.sigma_talg_presents_repr.rdS V_eq_dec Fk1_eq_dec Gen_eq_dec g TI v t'
        = Spec.base_talg.ta_ok s' ->
      Spec.sigma_talg_presents_repr.eqS V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Obj_eq_dec M c v t t' ->
      Spec.sigma_talg_presents_repr.eqI V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
        Sk_eq_dec Obj_eq_dec M c g AI s s'.

Lemma ffaith_S_proof : ffaith_S.
Proof.
  unfold ffaith_S.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d Gd Skd Od java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc Hsat HA.
  intros v tau t t' s s' _ _ Hs Hs' Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (map_src M)) ->
                   In e (sch_ens (map_src M))).
  { intros a e ty H. destruct Hwf as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (Hg : pres_en_term Vd Tyd Symd F1d A1d Gd Skd Od E1d
                 (repr_inst (Sk := Sk) (map_src M) g c) c
                 (@t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)).
  { unfold pres_en_term, sort_of, col_theory. cbn [kb_sort]. rewrite ks_gen.
    simpl. destruct (Gd g g) as [_|n]; [reflexivity|contradiction n; reflexivity]. }
  exact (ffwd_faith Vd Tyd Symd F1d A1d Gd Skd Od E1d (map_src M)
           (repr_inst (map_src M) g c) eq_refl
           (inst_collage (repr_inst (map_src M) g c)) TI AI HA PT Hens
           v c g Hg t t' s s' Hs Hs' Heq).
Qed.

(* Target side, under the hypotheses of sigma_talg_presents_repr_tgt:
   eqT => eqJ, the forward half of br_faith_T. *)
Definition ffaith_T : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelJ : nat)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* M's target is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* the target decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    (* Sigma along M of y(c) finished with o *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv dJ fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.sigma_tables.sgt_ok o ->
    forall c2 v tau u u' w w',
      Spec.base_mapping.map_en_img En1_eq_dec M c = Some c2 ->
      Spec.sigma_talg_presents_repr.sortT V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M v c2 u = Some (inl tau) ->
      Spec.sigma_talg_presents_repr.sortT V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M v c2 u' = Some (inl tau) ->
      Spec.sigma_talg_presents_repr.rdT V_eq_dec Fk2_eq_dec Gen_eq_dec g o v u
        = Spec.base_talg.ta_ok w ->
      Spec.sigma_talg_presents_repr.rdT V_eq_dec Fk2_eq_dec Gen_eq_dec g o v u'
        = Spec.base_talg.ta_ok w' ->
      Spec.sigma_talg_presents_repr.eqT V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M v c2 u u' ->
      Spec.sigma_talg_presents_repr.eqJ V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
        Sk_eq_dec Obj_eq_dec M o w w'.

Lemma ffaith_T_proof : ffaith_T.
Proof.
  unfold ffaith_T.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dJ M c g fuelJ o
    Hwf Hmw Hd Hsgt.
  intros c2 v tau u u' w w' Himg _ _ Hs Hs' Heq.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & _ & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & _ & Hgens & _).
  assert (EG : inst_gens (sgt_out_pres o) = [(g, c2)]).
  { cbn [inst_gens repr_inst] in Hgens.
    destruct (inst_gens (sgt_out_pres o)) as [|[g' c2'] l'];
      [inversion Hgens|].
    inversion Hgens as [|a0 b0 l0 l1 Hab Hr]; subst.
    destruct Hab as [E1 E2]. cbn in E1, E2. subst g'.
    rewrite Himg in E2. injection E2 as <-.
    inversion Hr. reflexivity. }
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (map_dst M)) ->
                   In e (sch_ens (map_dst M))).
  { intros a e ty H. destruct Hwf as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (EC : col_gens (inst_collage (sgt_out_pres o)) = [(g, c2)]).
  { unfold inst_collage. cbn zeta. cbn [col_gens sch_collage].
    rewrite EG. reflexivity. }
  assert (Hg : pres_en_term Vd Tyd Symd F2d A2d Gd Skd Od E2d
                 (sgt_out_pres o) c2 (@t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g)).
  { unfold pres_en_term, sort_of, col_theory. cbn [kb_sort]. rewrite ks_gen.
    rewrite EC. simpl.
    destruct (Gd g g) as [_|n]; [reflexivity|contradiction n; reflexivity]. }
  exact (ffwd_faith Vd Tyd Symd F2d A2d Gd Skd Od E2d (map_dst M)
           (sgt_out_pres o) HJ (sgt_out_col o) (sgt_out_tables o)
           (sgt_out_talg o) HA PT Hens v c2 g Hg u u' w w' Hs Hs' Heq).
Qed.

Print Assumptions ffaith_S_proof.
Print Assumptions ffaith_T_proof.
