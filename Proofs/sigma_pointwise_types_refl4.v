(* Helper for piece sigma-pointwise:
   toward pw_ty_refl_model2 of Proofs/sigma_pointwise_types_refl2.v,
   continuing Proofs/sigma_pointwise_types_refl3.v.
   Part C (Section Cong): congruence of a one-value substitution.
   Part D (Section AttT): the attribute interpretation AiR of the intended
   model and its fields (sat, resp, fun, tot), plus Si/Ki tot. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise
  Spec.base_saturate Spec.base_saturate_correct Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_tables.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1
  Proofs.sigma_pw_reflect_j.
From CqlCoq Require Proofs.base_map_comp Proofs.sigma_pres.
From CqlCoq Require Proofs.sigma_pw_trans_prov Proofs.sigma_pw_onto
  Proofs.sigma_pw_reflect_k Proofs.sigma_pw_reflect_pl Proofs.sigma_pw_reflect_hs
  Proofs.sigma_pw_reflect_eq.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_refl
  Proofs.sigma_pointwise_types_refl2 Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_pointwise_types_pa Proofs.sigma_pointwise_types_or.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Module R2 := Proofs.sigma_pointwise_types_refl2.
Module LPA := Proofs.sigma_pointwise_types_lpa.
From CqlCoq Require Proofs.sigma_pointwise_types_refl3 Proofs.base_term.
Module R := Proofs.sigma_pointwise_types_refl.
Module R3 := Proofs.sigma_pointwise_types_refl3.
Module PA := Proofs.sigma_pointwise_types_pa.

(* ------------------------------------------------------------------ *)
(* Part C: provably equal closed values substituted for every variable  *)
(* of a sorted term give provably equal closed terms.                   *)
(* ------------------------------------------------------------------ *)
Section Cong.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Lemma mor_const : forall (c0 : dp_ctx V Ty En) (b : tm),
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof [] b = Some s') ->
    ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End th [] c0 (fun _ => b).
  Proof. intros c0 b H x s Hx. exact (H x s Hx). Qed.

  Lemma sort_const : forall (c0 : dp_ctx V Ty En) (b : tm),
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof [] b = Some s') ->
    forall t s, srtof c0 t = Some s -> srtof [] (tm_subst (fun _ => b) t) = Some s.
  Proof.
    intros c0 b H t s Ht.
    rewrite (sort_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th [] c0 (fun _ => b)
               (mor_const c0 b H) t ltac:(congruence)).
    exact Ht.
  Qed.

  Lemma cong_subst : forall (c0 : dp_ctx V Ty En) (b b' : tm),
    PV [] b b' ->
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof [] b = Some s') ->
    forall t s, srtof c0 t = Some s ->
      PV [] (tm_subst (fun _ => b) t) (tm_subst (fun _ => b') t).
  Proof.
    intros c0 b b' Hb Hs.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb)
      as [Hd [sb [Eb Eb']]].
    assert (Hs' : forall y s', srtof c0 (t_var y) = Some s' -> srtof [] b' = Some s').
    { intros y s' Hy. pose proof (Hs y s' Hy) as E. congruence. }
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x s _. exact Hb.
    - intros f args HF s Ht.
      pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      pose proof (sort_const c0 b' Hs' _ _ Ht) as S2.
      rewrite R.tsub_sym' in S1, S2 |- *. rewrite R.tsub_sym'.
      eapply pv_sym; [exact Hd | | exact S1 | exact S2].
      unfold sort_of in Ht. apply ksort_sym_inv in Ht.
      destruct Ht as [ss [_ H2]]. clear S1 S2.
      revert ss H2. induction HF as [|a args Ha _ IH]; intros ss H2; cbn [map].
      + constructor.
      + inversion H2 as [|? s0 ? ss' Ha' H2']; subst.
        constructor; [exact (Ha s0 Ha') | exact (IH ss' H2')].
    - intros a u IH s Ht.
      pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      pose proof (sort_const c0 b' Hs' _ _ Ht) as S2.
      unfold sort_of in Ht. apply ksort_att_inv in Ht. destruct Ht as [s0 [_ Hu]].
      cbn [tm_subst] in S1, S2 |- *.
      eapply pv_att; [exact (IH s0 Hu) | exact S1 | exact S2].
    - intros k u IH s Ht.
      pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      pose proof (sort_const c0 b' Hs' _ _ Ht) as S2.
      unfold sort_of in Ht. apply ksort_fk_inv in Ht. destruct Ht as [s0 [_ Hu]].
      cbn [tm_subst] in S1, S2 |- *.
      eapply pv_fk; [exact (IH s0 Hu) | exact S1 | exact S2].
    - intros g s Ht. pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
    - intros g s Ht. pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
    - intros o ty s Ht. pose proof (sort_const c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
  Qed.
End Cong.

(* ------------------------------------------------------------------ *)
(* Part D: the attribute interpretation of the intended model.          *)
(* AiR at0 b x: x is provably equal (with external values) to the lift  *)
(* g of the arrow at0 at b's source entity, with b put for its variable. *)
(* ------------------------------------------------------------------ *)
Section AttT.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).
  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation PL L a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d (with_lits F L) [] a b).
  Local Abbreviation eqM := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation elT := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Notation LIFT0 s0 c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       s0 c2 v f s2 s1 g).

  Definition AiR (at0 : Att2) (b x : tm1) : Prop :=
    exists s0 c2 ty g, ks1 S1 [] b = Some (inr s0) /\ img s0 = Some c2 /\
      symJ (h_att at0) S2 = Some ([inr c2], inl ty) /\
      LIFT0 s0 c2 (t_att at0 (t_var v)) (inl ty) (inl ty) g /\
      eqM x (tm_subst (fun _ => b) (lift g)).

  Lemma lok_src : forall L, Forall (lit_ok java_tys obj_test (map_src M)) L ->
    Forall lok1 L.
  Proof. intros L H. rewrite Hsch. exact H. Qed.

  Lemma eqM_refl : forall ty a, elT ty a -> eqM a a.
  Proof.
    intros ty a [L [HL Hs]]. exists L. split; [exact HL|].
    eapply pv_refl; [intros x s Hx; destruct Hx | exact Hs].
  Qed.

  Lemma ens_of' : forall (b : tm1) s, ks1 S1 [] b = Some (inr s) ->
    In s (sch_ens (map_src M)).
  Proof.
    intros b s H. eapply ens_of; eassumption.
  Qed.

  (* The target arrow at0 at v: c2 has the attribute's sort. *)
  Lemma att_ls : forall at0 c2 ty,
    symJ (h_att at0) S2 = Some ([inr c2], inl ty) ->
    lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
      (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
      [(v, inr c2)] (t_att at0 (t_var v)) (inl ty).
  Proof.
    intros at0 c2 ty Ha. rewrite LPA.lk_attI in Ha.
    destruct (assoc_lookup Att2d at0 (col_atts (inst_collage J))) as [[a0 b0]|] eqn:Ea;
      [|discriminate].
    injection Ha as -> ->.
    exists []. split; [constructor|]. unfold sort_of.
    eapply ksort_att_intro.
    - rewrite LPA.lkX by (intros o0 ty0; discriminate).
      unfold sch_theory. rewrite LPA.lk_attI.
      rewrite <- (PA.Latts (Gen := Gen) (Sk := Sk) (map_dst M) J HJ).
      rewrite Ea. reflexivity.
    - cbn [kb_sort ctx_lookup]. destruct (Vd v v) as [_|C]; [reflexivity|].
      exfalso. apply C. reflexivity.
  Qed.

  (* A lift at type sort, at b, has that type. *)
  Lemma lift_sortT : forall s0 c2 f s2 ty g (b : tm1),
    LIFT0 s0 c2 f s2 (inl ty) g -> ks1 S1 [] b = Some (inr s0) ->
    elT ty (tm_subst (fun _ => b) (lift g)).
  Proof.
    intros s0 c2 f s2 ty g b [[L1 [HL1 Hs1]] _] Hb.
    exists L1. split; [exact (lok_src L1 HL1)|].
    unfold sort_of in Hs1.
    pose proof (PA.SORTall (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L1 g _ _ Hs1)
      as Hs.
    eapply (sort_const (with_lits F L1) [(v, inr s0)] b).
    - intros y s' Hy. unfold sort_of in Hy. apply lookup1 in Hy.
      destruct Hy as [_ ->]. unfold sort_of. apply PA.ks_lits. exact Hb.
    - exact Hs.
  Qed.

  (* Two lifts of at0 at provably equal b, b' are provably equal. *)
  Lemma lift_eqv : forall at0 s0 c2 ty g g' (b b' : tm1),
    symJ (h_att at0) S2 = Some ([inr c2], inl ty) ->
    ks1 S1 [] b = Some (inr s0) -> img s0 = Some c2 ->
    LIFT0 s0 c2 (t_att at0 (t_var v)) (inl ty) (inl ty) g ->
    LIFT0 s0 c2 (t_att at0 (t_var v)) (inl ty) (inl ty) g' ->
    PI b b' ->
    eqM (tm_subst (fun _ => b) (lift g)) (tm_subst (fun _ => b') (lift g')).
  Proof.
    intros at0 s0 c2 ty g g' b b' Ha Hb Hi Hl Hl' Hbb.
    destruct (proj2 (Hdopf s0 c2 v _ _ (ens_of' _ _ Hb) Hi (att_ls _ _ _ Ha)) _ _ _ _ Hl Hl')
      as [_ [L3 [HL3 HP]]].
    exists L3. split; [exact (lok_src L3 HL3)|].
    pose proof (PA.LIFTall (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 _ _ _ HP)
      as HQ.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)
      as [_ [s [_ E2]]].
    unfold sort_of in E2.
    pose proof (PA.SORTall (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 g' _ _ E2)
      as Hs'.
    assert (Hm : forall y s', sort_of Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                   (with_lits F L3) [(v, inr s0)] (t_var y) = Some s' ->
                 sort_of Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                   (with_lits F L3) [] b = Some s').
    { intros y s' Hy. unfold sort_of in Hy. apply lookup1 in Hy.
      destruct Hy as [_ ->]. unfold sort_of. apply PA.ks_lits. exact Hb. }
    eapply pv_trans.
    - eapply pv_subst; [exact HQ | intros x s1 Hx; destruct Hx | ].
      exact (mor_const _ _ _ Hm).
    - eapply (cong_subst (with_lits F L3) [(v, inr s0)] b b').
      + apply PA.pv_lits. exact Hbb.
      + exact Hm.
      + exact Hs'.
  Qed.
  Lemma Ai_sat : forall at0 b x y, AiR at0 b x -> eqM x y -> AiR at0 b y.
  Proof.
    intros at0 b x y (s0 & c2 & ty & g & H1 & H2 & H3 & H4 & H5) Hxy.
    exists s0, c2, ty, g. do 4 (split; [assumption|]).
    eapply R3.eqL_trans; [eapply R3.eqL_sym; exact Hxy | exact H5].
  Qed.

  Lemma PI_same : forall (b b' : tm1) s0, PI b b' -> ks1 S1 [] b = Some (inr s0) ->
    ks1 S1 [] b' = Some (inr s0).
  Proof.
    intros b b' s0 Hbb Hb.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbb)
      as [_ [s [E1 E2]]]. unfold sort_of in E1, E2. congruence.
  Qed.

  Lemma Ai_resp : forall at0 b b' x, PI b b' -> AiR at0 b x -> AiR at0 b' x.
  Proof.
    intros at0 b b' x Hbb (s0 & c2 & ty & g & H1 & H2 & H3 & H4 & H5).
    exists s0, c2, ty, g. split; [exact (PI_same _ _ _ Hbb H1)|].
    do 3 (split; [assumption|]).
    eapply R3.eqL_trans; [exact H5|].
    exact (lift_eqv _ _ _ _ _ _ _ _ H3 H1 H2 H4 H4 Hbb).
  Qed.

  Lemma Ai_fun : forall at0 b b' x y, PI b b' -> AiR at0 b x -> AiR at0 b' y -> eqM x y.
  Proof.
    intros at0 b b' x y Hbb (s0 & c2 & ty & g & H1 & H2 & H3 & H4 & H5)
      (s0' & c2' & ty' & g' & H1' & H2' & H3' & H4' & H5').
    pose proof (PI_same _ _ _ Hbb H1) as E. rewrite E in H1'.
    injection H1' as <-. rewrite H2 in H2'. injection H2' as <-.
    rewrite H3 in H3'. injection H3' as <-.
    eapply R3.eqL_trans; [exact H5|].
    eapply R3.eqL_trans; [exact (lift_eqv _ _ _ _ _ _ _ _ H3 H1 H2 H4 H4' Hbb)|].
    eapply R3.eqL_sym. exact H5'.
  Qed.

  Lemma Ai_tot : forall at0 e ty b,
    symJ (h_att at0) S2 = Some ([inr e], inl ty) ->
    (exists s, ks1 S1 [] b = Some (inr s) /\ img s = Some e) ->
    (exists x, AiR at0 b x) /\ (forall x, AiR at0 b x -> elT ty x).
  Proof.
    intros at0 e ty b Ha [s0 [Hb Hi]]. split.
    - destruct (proj1 (Hdopf s0 e v _ _ (ens_of' _ _ Hb) Hi (att_ls _ _ _ Ha)))
        as (s1 & g & Hl).
      pose proof Hl as [_ [Hsi _]].
      destruct s1 as [ty1|x1]; cbn in Hsi.
      + injection Hsi as <-.
        exists (tm_subst (fun _ => b) (lift g)), s0, e, ty1, g.
        do 4 (split; [assumption|]).
        exact (eqM_refl _ _ (lift_sortT _ _ _ _ _ _ _ Hl Hb)).
      + destruct (img x1); discriminate.
    - intros x (s0' & c2 & ty' & g & H1 & H2 & H3 & H4 & H5).
      rewrite Hb in H1. injection H1 as <-. rewrite Hi in H2. injection H2 as <-.
      rewrite Ha in H3. injection H3 as <-.
      eapply R3.eqL_sort; [eapply R3.eqL_sym; exact H5|].
      exact (lift_sortT _ _ _ _ _ _ _ H4 Hb).
  Qed.
End AttT.

(* ------------------------------------------------------------------ *)
(* Part E: totality of Si, Ki, Oi (the syntactic SiL, KiL, OiL of       *)
(* refl3) against J's table with external values L2.                    *)
(* ------------------------------------------------------------------ *)
Section TotT.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable L2 : list (Obj * Ty).
  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable Hsk : inst_sks J = inst_sks I.
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Variable HL2 : Forall lok1 L2.
  Variable HoJ : forall p, In p (col_objs (inst_collage J)) -> lok1 p.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).
  Local Abbreviation symI :=
    (sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd).
  Local Abbreviation eqM := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation elT := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation SiM := (@R3.SiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation KiM := (@R3.KiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation OiM := (@R3.OiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation elS' := (@R2.elS Ty En2 tm1 elT).

  Lemma eqM_refl' : forall ty a, elT ty a -> eqM a a.
  Proof.
    intros ty a [L [HL Hs]]. exists L. split; [exact HL|].
    eapply pv_refl; [intros x s Hx; destruct Hx | exact Hs].
  Qed.

  Lemma tot_of : forall ty (a : tm1) (P : tm1 -> Prop),
    elT ty a -> P a -> (forall x, P x -> eqM x a) ->
    (exists x, P x) /\ (forall x, P x -> elT ty x).
  Proof.
    intros ty a P Ha Pa HP. split; [exists a; exact Pa|].
    intros x Px. eapply R3.eqL_sort; [eapply R3.eqL_sym; exact (HP x Px) | exact Ha].
  Qed.

  Lemma args_sort : forall (xs : list tm1) (d : list Ty),
    Forall2 elS' xs (map (@inl Ty En2) d) ->
    exists L, Forall lok1 L /\
      Forall2 (fun a x => ks1 (kb_syms (with_lits F L)) [] a = Some x) xs
        (map (@inl Ty En1) d).
  Proof.
    induction xs as [|x xs IH]; intros [|t0 d] H.
    - exists []. split; constructor.
    - inversion H.
    - inversion H.
    - cbn [map] in H |- *.
      assert (Hx : elS' x (inl t0)) by (inversion H; assumption).
      assert (HX : Forall2 elS' xs (map inl d)) by (inversion H; assumption).
      clear H.
      destruct (IH d HX) as [L [HL HA]].
      destruct Hx as [L0 [HL0 Hs0]]. exists (L0 ++ L). split.
      + apply Forall_app. split; assumption.
      + constructor.
        * unfold sort_of in Hs0. eapply R3.ks_up; [|exact Hs0].
          apply incl_appl, incl_refl.
        * clear IH HX. induction HA as [|y s1 ys ss1 Hy _ IH]; constructor; [|exact IH].
          eapply R3.ks_up; [|exact Hy]. apply incl_appr, incl_refl.
  Qed.

  Lemma Si_tot : forall f ss ty xs,
    symJ (h_sym f) (kb_syms th2) = Some (ss, inl ty) -> Forall2 elS' xs ss ->
    (exists a, SiM f xs a) /\ (forall a, SiM f xs a -> elT ty a).
  Proof.
    intros f ss ty xs Hf HX.
    rewrite LPA.lkX in Hf by (intros o0 ty0; discriminate).
    rewrite LPA.lk_symI in Hf.
    change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))) in Hf.
    rewrite Hts in Hf.
    change (ts_sig (sch_ts (inst_sch I))) with (col_sig (inst_collage I)) in Hf.
    destruct (assoc_lookup Symd f (sig_syms (col_sig (inst_collage I)))) as [[d c]|] eqn:Ef;
      [|discriminate].
    injection Hf as <- <-.
    destruct (args_sort _ _ HX) as [L [HL HA]].
    assert (Hs : elT c (t_sym f xs)).
    { exists L. split; [exact HL|]. unfold sort_of.
      eapply ksort_sym_intro; [|exact HA].
      rewrite LPA.lkX by (intros o0 ty0; discriminate).
      rewrite LPA.lk_symI. rewrite Ef. reflexivity. }
    apply (tot_of c (t_sym f xs)); [exact Hs | exact (eqM_refl' _ _ Hs) |].
    intros x Hx. exact Hx.
  Qed.

  Lemma Ki_tot : forall s ty,
    symJ (h_sk s) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, KiM s a) /\ (forall a, KiM s a -> elT ty a).
  Proof.
    intros s ty Hs.
    rewrite LPA.lkX in Hs by (intros o0 ty0; discriminate).
    rewrite LPA.ks_sk in Hs.
    change (col_sks (inst_collage J)) with (inst_sks J) in Hs.
    rewrite Hsk in Hs.
    change (inst_sks I) with (col_sks (inst_collage I)) in Hs.
    assert (Ht : elT ty (t_sk s)).
    { exists []. split; [constructor|]. unfold sort_of.
      assert (E : symI (h_sk s) (kb_syms (with_lits F [])) = Some ([], inl ty)).
      { rewrite LPA.lkX by (intros o0 ty0; discriminate).
        rewrite LPA.ks_sk.
        destruct (assoc_lookup Skd s (col_sks (inst_collage I))); [|discriminate].
        injection Hs as ->. reflexivity. }
      cbn [kb_sort]. rewrite E. reflexivity. }
    apply (tot_of ty (t_sk s)); [exact Ht | exact (eqM_refl' _ _ Ht) |].
    intros x Hx. exact Hx.
  Qed.

  Lemma Oi_tot : forall o ty0 ty,
    symJ (h_obj o ty0) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, OiM o ty0 a) /\ (forall a, OiM o ty0 a -> elT ty a).
  Proof.
    intros o ty0 ty Ho.
    destruct (LPA.lkO_out _ _ _ _ _ Ho) as [E Hin]. injection E as E. subst ty0.
    assert (Hok : lok1 (o, ty)).
    { destruct Hin as [Hin|Hin]; [exact (HoJ _ Hin)|].
      rewrite Forall_forall in HL2. exact (HL2 _ Hin). }
    assert (Ht : elT ty (t_obj o ty)).
    { exists [(o, ty)]. split; [constructor; [exact Hok | constructor]|].
      unfold sort_of. apply ksort_obj_intro. apply LPA.lkO_in. left. reflexivity. }
    apply (tot_of ty (t_obj o ty)); [exact Ht | exact (eqM_refl' _ _ Ht) |].
    intros x Hx. exact Hx.
  Qed.
End TotT.

(* ------------------------------------------------------------------ *)
(* Part F: the intended model is a ty_model2 of th2, given the type     *)
(* equations (eqsT_ok, a named open condition).                         *)
(* ------------------------------------------------------------------ *)
Section Asm.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable L2 : list (Obj * Ty).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation eqM := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation elT := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation SiM := (@R3.SiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation KiM := (@R3.KiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation OiM := (@R3.OiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1).
  Local Abbreviation AiM := (AiR (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J).
  Local Abbreviation dM := (R.denA tm1 GiM FiM SiM AiM KiM OiM).

  (* OPEN (named): the type-sorted equations of th2 hold in the model. *)
  Definition eqsT_ok : Prop :=
    forall c l r ty rho a,
      In (c, l, r) (kb_eqs th2) -> ctx_declared th2 c ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c l = Some (inl ty) ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c r = Some (inl ty) ->
      @valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
        th2 tm1 elM (fun a b => PI a b) rho c ->
      @R2.validT2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd Objd
        En2d th2 tm1 eqM elT rho c ->
      (dM rho l a <-> dM rho r a).

  (* OPEN (named): a translated closed term denotes its source term. *)
  Definition den_ok (u : tm1) (u' : term V Ty Sym Fk2 Att2 Gen Sk Obj) : Prop :=
    dM (fun _ _ => False) u' u.

  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd Fk1d Att1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd Fk1d Att1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).
  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable Hsk : inst_sks J = inst_sks I.
  Variable HL2 : Forall lok1 L2.
  Variable HoJ : forall p, In p (col_objs (inst_collage J)) -> lok1 p.
  Variable HeqsT : eqsT_ok.

  Lemma model_ok :
    @R2.ty_model2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd
      Objd En2d th2 tm1 elM (fun a b => PI a b) GiM FiM eqM SiM AiM KiM OiM elT.
  Proof.
    constructor.
    - intros a b H. apply pv_symm. exact H.
    - intros a b c H1 H2. eapply pv_trans; eassumption.
    - intros f ss e H. eapply R3.e_no_sym; eassumption.
    - intros f ss e H. eapply R3.e_no_att; eassumption.
    - intros f ss e H. eapply R3.e_no_sk; eassumption.
    - intros o ty ss e H. eapply R3.e_no_obj; eassumption.
    - intros g e H. eapply R3.e_gen_ok; eassumption.
    - intros k s0 e H. eapply R3.e_fk_shape; eassumption.
    - intros k e1 e2 b H Hb. eapply R3.e_fk_tot; eassumption.
    - intros k e1 e2 b a H Hb Ha. eapply R3.e_fk_el; eassumption.
    - intros k e1 e2 b b' a a' H Hb Hb' Hbb Ha Ha'. eapply R3.e_fk_fun with (b := b) (b' := b') (a := a) (a' := a'); eassumption.
    - intros c l r e rho a a' H1 H2 H3 H4 H5 H6 H7. eapply R3.e_eqs_ok; eassumption.
    - intros a b H. eapply R3.eqL_sym; exact H.
    - intros a b c H1 H2. eapply R3.eqL_trans; eassumption.
    - intros k ss ty H. eapply R3.e_fk_ty; eassumption.
    - intros g ss ty H. eapply R3.e_gen_ty; eassumption.
    - intros f ss s H. eapply R3.e_sym_args; eassumption.
    - intros a s0 s H. eapply R3.e_att_shape; eassumption.
    - intros f xs a b H1 H2. eapply R3.SiL_sat; eassumption.
    - intros at0 b x y H1 H2. eapply Ai_sat; eassumption.
    - intros s a b H1 H2. eapply R3.KiL_sat; eassumption.
    - intros o ty a b H1 H2. eapply R3.OiL_sat; eassumption.
    - intros f xs ys a b H1 H2 H3. eapply R3.SiL_fun; eassumption.
    - intros s a b H1 H2. eapply R3.KiL_fun; eassumption.
    - intros o ty a b H1 H2. eapply R3.OiL_fun; eassumption.
    - intros at0 e ty b b' x y H Hb Hb' Hbb Hx Hy. eapply Ai_fun; eassumption.
    - intros at0 e ty b b' x H Hb Hb' Hbb Hx. eapply Ai_resp; eassumption.
    - intros f ss ty xs H HX. eapply Si_tot; eassumption.
    - intros at0 e ty b H Hb.
      rewrite LPA.lkX in H by (intros o0 ty0; discriminate).
      eapply Ai_tot; eassumption.
    - intros s ty H. eapply Ki_tot; eassumption.
    - intros o ty0 ty H. eapply Oi_tot; eassumption.
    - exact HeqsT.
  Qed.
End Asm.

(* ------------------------------------------------------------------ *)
(* Part G: pw_ty_refl_model2 (hence pw_ty_gap_reflect) from the three   *)
(* named open conditions of the intended model, refl4_gaps:             *)
(*   (objJ) J's collage external values are accepted for I,             *)
(*   (den)  a translated closed type-tau term denotes its source,       *)
(*   (eqsT) the type-sorted equations of th2 hold in the model.         *)
(* ------------------------------------------------------------------ *)
Definition refl4_gaps : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall p, In p (col_objs (inst_collage J)) -> lok1 p) /\
    (forall u u',
       lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (col_theory (inst_collage I)) lok1 [] u (inl tau) ->
       tr u = tr_ok u' ->
       den_ok (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
         (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
         (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
         (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
         java_tys obj_test fk_var M I J u u') /\
    (forall L2, Forall lok2 L2 ->
       eqsT_ok (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
         (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
         (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
         (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
         java_tys obj_test fk_var M I J L2).

Definition refl4_objJ : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    (forall p, In p (col_objs (inst_collage J)) -> lok1 p).

Definition refl4_den : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall u u',
       lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (col_theory (inst_collage I)) lok1 [] u (inl tau) ->
       tr u = tr_ok u' ->
       den_ok (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
         (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
         (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
         (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
         java_tys obj_test fk_var M I J u u').

Definition refl4_eqsT : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    (forall L2, Forall lok2 L2 ->
       eqsT_ok (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
         (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
         (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
         (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
         java_tys obj_test fk_var M I J L2).

Lemma refl4_gaps_of : refl4_objJ -> refl4_den -> refl4_eqsT -> refl4_gaps.
Proof.
  intros H1 H2 H3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  split; [|split].
  - exact (H1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
      java_tys obj_test fk_var dv d fuel M I TI o tau HS).
  - exact (H2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
      java_tys obj_test fk_var dv d fuel M I TI o tau HS).
  - exact (H3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
      java_tys obj_test fk_var dv d fuel M I TI o tau HS).
Qed.

Theorem pw_ty_refl_model2_of_refl4 : refl4_gaps -> R2.pw_ty_refl_model2.
Proof.
  intros HG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  pose proof (HG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as HGo.
  pose proof (LPA.pw_ty_gap_land_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as HLand.
  cbv zeta in HGo, HLand |- *.
  destruct HGo as (HoJ & Hden & HeqsT).
  pose proof HS as (Hws & HwsT & Hts & Hwf & Hresp & Hdopf & Hiwf & Hsch & Hsat & Hdec & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  set (J := sgt_out_pres o) in *.
  assert (ETs : sch_ts (inst_sch J) = sch_ts (inst_sch I))
    by (rewrite HJ, Hsch; symmetry; exact Hts).
  intros u1 u2 u1' u2' L2 T1 T2 R1 R2 HL2.
  assert (HL2' : Forall (lit_ok java_tys obj_test (inst_sch I)) L2).
  { rewrite Forall_forall in HL2 |- *. intros p Hp.
    exact (LPA.lok_ts java_tys obj_test (inst_sch J) (inst_sch I) p ETs (HL2 p Hp)). }
  (* the sort of u1' in th2 is inl tau *)
  assert (Hsort : forall s,
    sort_of Vd Tyd Syd F2d A2d Gd Skd Od E2d
      (with_lits (col_theory (inst_collage J)) L2) [] u1' = Some s -> s = inl tau).
  { intros s Hs. destruct (HLand u1 T1) as [w [Hw [L [_ HsL]]]].
    rewrite R1 in Hw. injection Hw as <-.
    unfold sort_of in Hs, HsL.
    pose proof (R3.ks_up (col_theory (inst_collage J)) L2 (L ++ L2) [] u1' s
                  (incl_appr _ (incl_refl _)) Hs) as A1.
    pose proof (R3.ks_up (col_theory (inst_collage J)) L (L ++ L2) [] u1' (inl tau)
                  (incl_appl _ (incl_refl _)) HsL) as A2.
    congruence. }
  exists (term V Ty Sym Fk1 Att1 Gen Sk Obj), u1, u2.
  eexists. eexists. eexists. eexists. eexists. eexists. eexists. eexists. eexists. eexists.
  split; [|split; [|split]].
  - eapply (model_ok (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
      (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
      (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I J L2
      Hws Hwf Hdopf Hiwf Hsch HJ Hg Heqs ETs Hsk HL2' HoJ (HeqsT L2 HL2)).
  - intros s Hs. split; [exists tau; exact (Hsort s Hs)|].
    exact (Hden u1 u1' T1 R1).
  - intros s Hs. exact (Hden u2 u2' T2 R2).
  - intro H. exact H.
Qed.

Theorem pw_ty_gap_reflect_of_refl4 :
  refl4_gaps -> Proofs.sigma_pointwise_types.pw_ty_gap_reflect.
Proof.
  intro HG. exact (R2.pw_ty_gap_reflect_of_model2 (pw_ty_refl_model2_of_refl4 HG)).
Qed.

Theorem pw_ty_gap_reflect_of_refl4_parts :
  refl4_objJ -> refl4_den -> refl4_eqsT ->
  Proofs.sigma_pointwise_types.pw_ty_gap_reflect.
Proof.
  intros H1 H2 H3. exact (pw_ty_gap_reflect_of_refl4 (refl4_gaps_of H1 H2 H3)).
Qed.

Print Assumptions pw_ty_gap_reflect_of_refl4_parts.
