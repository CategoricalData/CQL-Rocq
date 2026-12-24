(* Helper for piece sigma-pointwise:
   toward pw_ty_gap_reflect of Proofs/sigma_pointwise_types.v.
   Repairs the route of Proofs/sigma_pointwise_types_refl.v, which
   Proofs/sigma_pointwise_types_reflm.v showed cannot work: there the
   validity of a valuation at type sorts (validT) did not ask the value
   of a type-sorted variable to be inhabited, so an equation such as
   forall x:Int. x = zero was read at the empty valuation.
   Here (Section TyDen2) validT2 asks every type-sorted variable of the
   context to denote something, of the right type (elT). Soundness of
   the substitution rule then needs totality (totA2): every type-sorted
   term under a valid valuation denotes some element of its type. The
   model gains elT and the totality/typing conditions Si_tot, Ai_tot,
   Ki_tot, Oi_tot.
   Reused unchanged from sigma_pointwise_types_refl: denA, denA_sym,
   denA_ent, denA_subst, satA, funA, goodA.
   Proved here:
     Part 1  soundT2, reflectT2 (Section TyDen2);
     Part 2  record ty_model2, reflectT_model2;
     Part 3  pw_ty_gap_reflect_of_model2: pw_ty_refl_model2 ->
             pw_ty_gap_reflect (the model may be chosen after u1, u2 and
             the literal list L2 of the J-proof);
     Part 4  the syntactic type part (Section SynT): eqT = provable
             equality in a theory th1 for I (intended: with_lits of I's
             theory at L = L2 ++ the lists of ty1 u1, ty1 u2 ++ the
             external values of J's table), elT ty = sort inl ty there,
             Si/Ki/Oi read as themselves; their sat/fun fields, and their
             totality fields relative to the table transfers sym_tr,
             sk_tr, obj_tr.
   NOT proved: pw_ty_refl_model2 (Part 3) itself. Intended witness: the
   entity part elJ/GiJ/FiJ of sigma_pw_reflect_j (eqv = provable in I,
   no external values needed at entity sorts), the type part of Part 4,
   and Ai at0 b x:= x provably equal (in th1) to g[b] for a lift g at
   the entity of b of t_att at0 (t_var v) (is_dopf). Still to supply:
   the entity fields moved to with_lits (lk_lits of _tab.v), Ai
   tot/fun/resp (dopf uniqueness, plus moving source-schema provability
   at type sorts into th1 under substitution: the type-sort analogue of
   m1_cor), n_eqsT for the typeside, the target-schema and the translated
   instance equations, and that a translated term denotes its source.
   Checked against degenerate typesides (by hand): forall x:Int. x = zero
   (any valid rho sends x to the class of some Int-term t, and I proves
   t = zero), an empty I, an empty schema, and a type with no closed
   terms (validT2 is then unsatisfiable in any context mentioning it,
   and pv_subst cannot reach the empty context from such a context).
   The obstruction of reflm (ty_model_eq_closed at the empty rho) does not
   apply: the empty rho is not validT2 in a context with a type variable.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_translate
  Spec.base_saturate Spec.base_saturate_correct Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.sigma_pw_reflect_sem.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_refl.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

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

Module R := Proofs.sigma_pointwise_types_refl.

Section TyDen2.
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
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Variable A : Type.
  Variable el : En -> A -> Prop.
  Variable eqv : A -> A -> Prop.
  Variable Gi : Gen -> A -> Prop.
  Variable Fi : Fk -> A -> A -> Prop.
  Variable eqv_sym : forall a b, eqv a b -> eqv b a.
  Variable eqv_trans : forall a b c, eqv a b -> eqv b c -> eqv a c.
  Variable no_sym : forall f ss e, symlook (h_sym f) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_att : forall a ss e, symlook (h_att a) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_sk  : forall g ss e, symlook (h_sk g) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_obj : forall o ty ss e,
    symlook (h_obj o ty) (kb_syms th) = Some (ss, inr e) -> False.
  Variable gen_ok : forall g e,
    symlook (h_gen g) (kb_syms th) = Some ([], inr e) -> good A el eqv e (Gi g).
  Variable fk_shape : forall k s0 e,
    symlook (h_fk k) (kb_syms th) = Some ([s0], inr e) -> exists e1, s0 = inr e1.
  Variable fk_tot : forall k e1 e2 b,
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
    exists a, Fi k b a /\ el e2 a.
  Variable fk_el : forall k e1 e2 b a,
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
    Fi k b a -> el e2 a.
  Variable fk_fun : forall k e1 e2 b b' a a',
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b -> el e1 b' ->
    eqv b b' -> Fi k b a -> Fi k b' a' -> eqv a a'.

  Local Abbreviation denE := (den A Gi Fi).
  Local Abbreviation validE :=
    (@valid V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
       th A el eqv).

  Variable eqs_ok : forall c l r e rho a a',
    In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
    srtof c l = Some (inr e) -> srtof c r = Some (inr e) ->
    validE rho c -> denE rho l a -> denE rho r a' -> eqv a a'.

  Variable eqT : A -> A -> Prop.
  Variable eqT_sym : forall a b, eqT a b -> eqT b a.
  Variable eqT_trans : forall a b c, eqT a b -> eqT b c -> eqT a c.
  Variable Si : Sym -> list A -> A -> Prop.
  Variable Ai : Att -> A -> A -> Prop.
  Variable Ki : Sk -> A -> Prop.
  Variable Oi : Obj -> Ty -> A -> Prop.
  Variable elT : Ty -> A -> Prop.

  Variable fk_ty : forall k ss ty, symlook (h_fk k) (kb_syms th) = Some (ss, inl ty) -> False.
  Variable gen_ty : forall g ss ty, symlook (h_gen g) (kb_syms th) = Some (ss, inl ty) -> False.
  Variable sym_args : forall f ss s, symlook (h_sym f) (kb_syms th) = Some (ss, s) ->
    Forall (fun s0 => exists ty, s0 = inl ty) ss.
  Variable att_shape : forall a s0 s, symlook (h_att a) (kb_syms th) = Some ([s0], s) ->
    exists e, s0 = inr e.

  Variable Si_sat : forall f xs a b, Si f xs a -> eqT a b -> Si f xs b.
  Variable Ai_sat : forall at0 b x y, Ai at0 b x -> eqT x y -> Ai at0 b y.
  Variable Ki_sat : forall s a b, Ki s a -> eqT a b -> Ki s b.
  Variable Oi_sat : forall o ty a b, Oi o ty a -> eqT a b -> Oi o ty b.
  Variable Si_fun : forall f xs ys a b, Forall2 eqT xs ys -> Si f xs a -> Si f ys b -> eqT a b.
  Variable Ki_fun : forall s a b, Ki s a -> Ki s b -> eqT a b.
  Variable Oi_fun : forall o ty a b, Oi o ty a -> Oi o ty b -> eqT a b.
  Variable Ai_fun : forall at0 e ty b b' x y,
    symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
    el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' y -> eqT x y.
  Variable Ai_resp : forall at0 e ty b b' x,
    symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
    el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' x.

  (* new: totality and typing at type sorts *)
  Definition elS (x : A) (s0 : Ty + En) : Prop :=
    match s0 with inl ty0 => elT ty0 x | inr _ => False end.
  Variable Si_tot : forall f ss ty xs,
    symlook (h_sym f) (kb_syms th) = Some (ss, inl ty) -> Forall2 elS xs ss ->
    (exists a, Si f xs a) /\ (forall a, Si f xs a -> elT ty a).
  Variable Ai_tot : forall at0 e ty b,
    symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) -> el e b ->
    (exists x, Ai at0 b x) /\ (forall x, Ai at0 b x -> elT ty x).
  Variable Ki_tot : forall s ty,
    symlook (h_sk s) (kb_syms th) = Some ([], inl ty) ->
    (exists a, Ki s a) /\ (forall a, Ki s a -> elT ty a).
  Variable Oi_tot : forall o ty0 ty,
    symlook (h_obj o ty0) (kb_syms th) = Some ([], inl ty) ->
    (exists a, Oi o ty0 a) /\ (forall a, Oi o ty0 a -> elT ty a).

  Local Abbreviation dA := (R.denA A Gi Fi Si Ai Ki Oi).

  Definition validT2 (rho : V -> A -> Prop) (c : dp_ctx V Ty En) : Prop :=
    forall x ty, srtof c (t_var x) = Some (inl ty) ->
      (forall a b, rho x a -> eqT a b -> rho x b) /\
      (forall a b, rho x a -> rho x b -> eqT a b) /\
      (exists a, rho x a) /\ (forall a, rho x a -> elT ty a).

  Lemma validT_of2 : forall rho c, validT2 rho c ->
    @R.validT V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
      th A eqT rho c.
  Proof.
    intros rho c H x ty Hx. destruct (H x ty Hx) as [H1 [H2 _]]. split; assumption.
  Qed.

  Lemma goodA2 : forall rho c, validE rho c -> forall t e, srtof c t = Some (inr e) ->
    good A el eqv e (dA rho t).
  Proof.
    exact (R.goodA th A el eqv Gi Fi no_sym no_att no_sk no_obj gen_ok fk_shape fk_tot
             fk_el fk_fun Si Ai Ki Oi).
  Qed.

  Lemma totA2 : forall c rho, validE rho c -> validT2 rho c ->
    forall t ty, srtof c t = Some (inl ty) ->
    (exists a, dA rho t a) /\ (forall a, dA rho t a -> elT ty a).
  Proof.
    intros c rho Hv HvT.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x ty H. destruct (HvT x ty H) as [_ [_ [H3 H4]]]. split; assumption.
    - intros f args HF ty H.
      unfold sort_of in H. apply ksort_sym_inv in H. destruct H as [ss [L Hss]].
      pose proof (sym_args _ _ _ L) as Hall.
      assert (K : (exists xs, Forall2 (dA rho) args xs) /\
                  (forall xs, Forall2 (dA rho) args xs -> Forall2 elS xs ss)).
      { clear L. revert ss Hss Hall.
        induction HF as [|u args Hu HF IH]; intros ss Hss Hall.
        - inversion Hss; subst. split; [exists []; constructor|].
          intros xs Hx. inversion Hx; subst. constructor.
        - inversion Hss as [|? s0 ? ss' Hs Hss']; subst.
          inversion Hall as [|? ? [ty0 Ety] Hall']; subst.
          destruct (Hu ty0 Hs) as [[x Hx] Hxe].
          destruct (IH ss' Hss' Hall') as [[xs Hxs] Hxse].
          split; [exists (x :: xs); constructor; assumption|].
          intros ys Hy. inversion Hy as [|? y ? ys' Hy1 Hy2]; subst.
          constructor; [exact (Hxe _ Hy1)|exact (Hxse _ Hy2)]. }
      destruct K as [[xs Hxs] Hxse].
      destruct (Si_tot f ss ty xs L (Hxse _ Hxs)) as [[a Ha] _].
      split.
      + exists a. apply R.denA_sym. exists xs. split; assumption.
      + intros a0 Ha0. apply R.denA_sym in Ha0. destruct Ha0 as [ys [Hys Hs]].
        exact (proj2 (Si_tot f ss ty ys L (Hxse _ Hys)) a0 Hs).
    - intros a0 u IH ty H.
      unfold sort_of in H. apply ksort_att_inv in H. destruct H as [s0 [L Hu]].
      destruct (att_shape _ _ _ L) as [e ->].
      destruct (goodA2 rho c Hv u e Hu) as [[b [Hb Hbe]] [Hel _]].
      destruct (Ai_tot a0 e ty b L Hbe) as [[x Hx] _].
      split.
      + exists x. cbn [R.denA]. exists b. split; assumption.
      + intros x0 [b0 [Hb0 Hx0]]. exact (proj2 (Ai_tot a0 e ty b0 L (Hel _ Hb0)) x0 Hx0).
    - intros k u _ ty H. unfold sort_of in H. apply ksort_fk_inv in H.
      destruct H as [s0 [H _]]. destruct (fk_ty _ _ _ H).
    - intros g ty H. unfold sort_of in H. cbn in H.
      destruct (symlook (h_gen g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. destruct (gen_ty _ _ _ E).
    - intros s ty H. unfold sort_of in H. cbn in H.
      destruct (symlook (h_sk s) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. exact (Ki_tot s ty E).
    - intros o ty0 ty H. unfold sort_of in H. apply ksort_obj_inv in H.
      exact (Oi_tot o ty0 ty H).
  Qed.

  Local Ltac ws H :=
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ _ H)
      as [_ [?s0 [?E1 ?E2]]].

  Variable eqsT2 : forall c l r ty rho a,
    In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
    srtof c l = Some (inl ty) -> srtof c r = Some (inl ty) ->
    validE rho c -> validT2 rho c -> (dA rho l a <-> dA rho r a).

  Theorem soundT2 : forall c t t', PV c t t' ->
    forall ty rho, srtof c t = Some (inl ty) -> validE rho c -> validT2 rho c ->
    forall a, dA rho t a <-> dA rho t' a.
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                   | c l r s Hin Hd Hl Hr | c f ts us s Hd Hpa IHpa Hs1 Hs2
                   | c a0 u u' s Hu IHu Hs1 Hs2 | c k u u' s Hu IHu Hs1 Hs2
                   | gamma theta t t' sigma H IH Hd Hm
                   | c | c t u ts us Ht IHt Hts IHts]
      using pv_mut with (P0 := fun c ts us _ => forall ss rho,
        Forall2 (fun a x => srtof c a = Some x) ts ss ->
        Forall (fun s0 => exists ty, s0 = inl ty) ss ->
        validE rho c -> validT2 rho c ->
        forall xs, Forall2 (dA rho) ts xs <-> Forall2 (dA rho) us xs).
    - intros ty rho _ _ _ a. tauto.
    - intros ty rho Ht Hv HvT a. ws H.
      assert (s0 = inl ty) by congruence. subst s0.
      symmetry. exact (IH ty rho E1 Hv HvT a).
    - intros ty rho Ht Hv HvT a. ws H1.
      assert (s0 = inl ty) by congruence. subst s0.
      rewrite (IH1 ty rho Ht Hv HvT a). exact (IH2 ty rho E2 Hv HvT a).
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      exact (eqsT2 c l r ty rho a Hin Hd Hl Hr Hv HvT).
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      unfold sort_of in Ht. apply ksort_sym_inv in Ht. destruct Ht as [ss [L Hss]].
      rewrite !R.denA_sym.
      assert (HL := IHpa ss rho Hss (sym_args _ _ _ L) Hv HvT).
      split; intros [xs [Hx Hsi]]; exists xs; split; try exact Hsi; apply HL; exact Hx.
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      unfold sort_of in Ht, Hs2. apply ksort_att_inv in Ht. destruct Ht as [s0 [L Hu0]].
      apply ksort_att_inv in Hs2. destruct Hs2 as [s1 [L' Hu1]].
      rewrite L in L'. injection L' as <-.
      destruct (att_shape _ _ _ L) as [e ->].
      destruct (goodA2 rho c Hv u e Hu0) as [[b0 [Hb0 Hbe0]] [Hel Hpair]].
      destruct (goodA2 rho c Hv u' e Hu1) as [[b1 [Hb1 Hbe1]] [Hel' Hpair']].
      assert (EQ : forall b b', dA rho u b -> dA rho u' b' -> eqv b b').
      { intros b b' Hb Hb'.
        apply (sound (Vd:=Vd) (Tyd:=Tyd) (Symd:=Symd) (Fkd:=Fkd) (Attd:=Attd)
                 (Gend:=Gend) (Skd:=Skd) (Objd:=Objd) (End:=End) th A el eqv Gi Fi
                 eqv_sym eqv_trans no_sym no_att no_sk no_obj gen_ok fk_shape fk_tot
                 fk_el fk_fun eqs_ok c u u' Hu e rho b b' Hu0 Hv).
        - apply (R.denA_ent th A Gi Fi no_sym no_att no_sk no_obj fk_shape Si Ai Ki Oi
                   c u e rho b Hu0). exact Hb.
        - apply (R.denA_ent th A Gi Fi no_sym no_att no_sk no_obj fk_shape Si Ai Ki Oi
                   c u' e rho b' Hu1). exact Hb'. }
      cbn [R.denA]. split.
      + intros [b [Hb Ha]]. exists b1. split; [exact Hb1|].
        exact (Ai_resp a0 e ty b b1 a L (Hel _ Hb) (Hel' _ Hb1) (EQ b b1 Hb Hb1) Ha).
      + intros [b [Hb Ha]]. exists b0. split; [exact Hb0|].
        exact (Ai_resp a0 e ty b b0 a L (Hel' _ Hb) (Hel _ Hb0)
                 (eqv_sym _ _ (EQ b0 b Hb0 Hb)) Ha).
    - intros ty rho Ht. assert (s = inl ty) by congruence. subst s.
      unfold sort_of in Ht. apply ksort_fk_inv in Ht. destruct Ht as [s0 [L _]].
      destruct (fk_ty _ _ _ L).
    - intros ty rho Ht Hv HvT a. ws H.
      pose proof (sort_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th gamma theta sigma Hm t)
        as S1.
      unfold sort_of in S1, E1, Ht. rewrite E1 in S1.
      specialize (S1 ltac:(discriminate)). rewrite S1 in Ht. injection Ht as ->.
      rewrite !R.denA_subst.
      apply (IH ty (fun x => dA rho (sigma x)) E1).
      + intros x e Hx. exact (goodA2 rho gamma Hv (sigma x) e (Hm x (inr e) Hx)).
      + intros x ty' Hx. pose proof (Hm x (inl ty') Hx) as Hs.
        destruct (totA2 gamma rho Hv HvT (sigma x) ty' Hs) as [Ht1 Ht2].
        split; [|split; [|split]].
        * exact (R.satA th A Gi Fi eqT Si Ai Ki Oi fk_ty gen_ty Si_sat Ai_sat Ki_sat
                   Oi_sat gamma (sigma x) ty' rho Hs (validT_of2 rho gamma HvT)).
        * exact (R.funA th A el eqv Gi Fi no_sym no_att no_sk no_obj gen_ok fk_shape
                   fk_tot fk_el fk_fun eqT Si Ai Ki Oi fk_ty gen_ty sym_args att_shape
                   Si_fun Ki_fun Oi_fun Ai_fun gamma rho Hv (validT_of2 rho gamma HvT)
                   (sigma x) ty' Hs).
        * exact Ht1.
        * exact Ht2.
    - intros ss rho Hss _ _ _ xs. split; intro F; inversion F; constructor.
    - intros ss rho Hss Hall Hv HvT xs.
      inversion Hss as [|? s0 ? ss' Hs Hss']; subst.
      inversion Hall as [|? ? [ty0 Ety] Hall']; subst.
      split; intro F; inversion F as [|? x ? xs' Hx Hxs]; subst; constructor.
      + apply (IHt ty0 rho Hs Hv HvT). exact Hx.
      + apply (IHts ss' rho Hss' Hall' Hv HvT). exact Hxs.
      + apply (IHt ty0 rho Hs Hv HvT). exact Hx.
      + apply (IHts ss' rho Hss' Hall' Hv HvT). exact Hxs.
  Qed.

  Corollary reflectT2 : forall t t' ty a b,
    PV [] t t' -> srtof [] t = Some (inl ty) ->
    dA (fun _ _ => False) t a -> dA (fun _ _ => False) t' b -> eqT a b.
  Proof.
    intros t t' ty a b H Ht Ha Hb.
    assert (Hv : validE (fun _ _ => False) []).
    { intros x e Hx. unfold sort_of in Hx. cbn in Hx. discriminate. }
    assert (HvT : validT2 (fun _ _ => False) []).
    { intros x ty' Hx. unfold sort_of in Hx. cbn in Hx. discriminate. }
    apply (proj2 (soundT2 [] t t' H ty _ Ht Hv HvT b)) in Hb.
    exact (R.funA th A el eqv Gi Fi no_sym no_att no_sk no_obj gen_ok fk_shape
             fk_tot fk_el fk_fun eqT Si Ai Ki Oi fk_ty gen_ty sym_args att_shape
             Si_fun Ki_fun Oi_fun Ai_fun [] _ Hv (validT_of2 _ [] HvT) t ty Ht a b Ha Hb).
  Qed.
End TyDen2.

(* ------------------------------------------------------------------ *)
(* Part 2: the hypotheses of Section TyDen2 as one record.              *)
(* ------------------------------------------------------------------ *)

Section TyModelRec2.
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

  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Variable A : Type.
  Variable el : En -> A -> Prop.
  Variable eqv : A -> A -> Prop.
  Variable Gi : Gen -> A -> Prop.
  Variable Fi : Fk -> A -> A -> Prop.
  Variable eqT : A -> A -> Prop.
  Variable Si : Sym -> list A -> A -> Prop.
  Variable Ai : Att -> A -> A -> Prop.
  Variable Ki : Sk -> A -> Prop.
  Variable Oi : Obj -> Ty -> A -> Prop.
  Variable elT : Ty -> A -> Prop.

  Local Abbreviation validE :=
    (@valid V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
       th A el eqv).
  Local Abbreviation validT2' :=
    (@validT2 V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
       th A eqT elT).
  Local Abbreviation elS' := (@elS Ty En A elT).
  Local Abbreviation dA := (R.denA A Gi Fi Si Ai Ki Oi).

  Record ty_model2 : Prop := {
    n_eqv_sym : forall a b, eqv a b -> eqv b a;
    n_eqv_trans : forall a b c, eqv a b -> eqv b c -> eqv a c;
    n_no_sym : forall f ss e, symlook (h_sym f) (kb_syms th) = Some (ss, inr e) -> False;
    n_no_att : forall a ss e, symlook (h_att a) (kb_syms th) = Some (ss, inr e) -> False;
    n_no_sk  : forall g ss e, symlook (h_sk g) (kb_syms th) = Some (ss, inr e) -> False;
    n_no_obj : forall o ty ss e,
      symlook (h_obj o ty) (kb_syms th) = Some (ss, inr e) -> False;
    n_gen_ok : forall g e,
      symlook (h_gen g) (kb_syms th) = Some ([], inr e) -> good A el eqv e (Gi g);
    n_fk_shape : forall k s0 e,
      symlook (h_fk k) (kb_syms th) = Some ([s0], inr e) -> exists e1, s0 = inr e1;
    n_fk_tot : forall k e1 e2 b,
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
      exists a, Fi k b a /\ el e2 a;
    n_fk_el : forall k e1 e2 b a,
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
      Fi k b a -> el e2 a;
    n_fk_fun : forall k e1 e2 b b' a a',
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b -> el e1 b' ->
      eqv b b' -> Fi k b a -> Fi k b' a' -> eqv a a';
    n_eqs_ok : forall c l r e rho a a',
      In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c l = Some (inr e) -> srtof c r = Some (inr e) ->
      validE rho c -> den A Gi Fi rho l a -> den A Gi Fi rho r a' -> eqv a a';
    n_eqT_sym : forall a b, eqT a b -> eqT b a;
    n_eqT_trans : forall a b c, eqT a b -> eqT b c -> eqT a c;
    n_fk_ty : forall k ss ty, symlook (h_fk k) (kb_syms th) = Some (ss, inl ty) -> False;
    n_gen_ty : forall g ss ty, symlook (h_gen g) (kb_syms th) = Some (ss, inl ty) -> False;
    n_sym_args : forall f ss s, symlook (h_sym f) (kb_syms th) = Some (ss, s) ->
      Forall (fun s0 => exists ty, s0 = inl ty) ss;
    n_att_shape : forall a s0 s, symlook (h_att a) (kb_syms th) = Some ([s0], s) ->
      exists e, s0 = inr e;
    n_Si_sat : forall f xs a b, Si f xs a -> eqT a b -> Si f xs b;
    n_Ai_sat : forall at0 b x y, Ai at0 b x -> eqT x y -> Ai at0 b y;
    n_Ki_sat : forall s a b, Ki s a -> eqT a b -> Ki s b;
    n_Oi_sat : forall o ty a b, Oi o ty a -> eqT a b -> Oi o ty b;
    n_Si_fun : forall f xs ys a b, Forall2 eqT xs ys -> Si f xs a -> Si f ys b -> eqT a b;
    n_Ki_fun : forall s a b, Ki s a -> Ki s b -> eqT a b;
    n_Oi_fun : forall o ty a b, Oi o ty a -> Oi o ty b -> eqT a b;
    n_Ai_fun : forall at0 e ty b b' x y,
      symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
      el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' y -> eqT x y;
    n_Ai_resp : forall at0 e ty b b' x,
      symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
      el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' x;
    n_Si_tot : forall f ss ty xs,
      symlook (h_sym f) (kb_syms th) = Some (ss, inl ty) -> Forall2 elS' xs ss ->
      (exists a, Si f xs a) /\ (forall a, Si f xs a -> elT ty a);
    n_Ai_tot : forall at0 e ty b,
      symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) -> el e b ->
      (exists x, Ai at0 b x) /\ (forall x, Ai at0 b x -> elT ty x);
    n_Ki_tot : forall s ty,
      symlook (h_sk s) (kb_syms th) = Some ([], inl ty) ->
      (exists a, Ki s a) /\ (forall a, Ki s a -> elT ty a);
    n_Oi_tot : forall o ty0 ty,
      symlook (h_obj o ty0) (kb_syms th) = Some ([], inl ty) ->
      (exists a, Oi o ty0 a) /\ (forall a, Oi o ty0 a -> elT ty a);
    n_eqsT : forall c l r ty rho a,
      In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c l = Some (inl ty) -> srtof c r = Some (inl ty) ->
      validE rho c -> validT2' rho c -> (dA rho l a <-> dA rho r a)
  }.

  Lemma reflectT_model2 : ty_model2 -> forall t t' ty a b,
    PV [] t t' -> srtof [] t = Some (inl ty) ->
    dA (fun _ _ => False) t a -> dA (fun _ _ => False) t' b -> eqT a b.
  Proof.
    intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
            H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32].
    exact (reflectT2 th A el eqv Gi Fi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
             eqT Si Ai Ki Oi elT H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
             H27 H28 H29 H30 H31 H32).
  Qed.
End TyModelRec2.

(* ------------------------------------------------------------------ *)
(* Part 3: pw_ty_gap_reflect from one named Prop, pw_ty_refl_model2.   *)
(* Weaker than R.pw_ty_refl_model in two ways: the model is a           *)
(* ty_model2 (valid valuations inhabit every type-sorted variable), and *)
(* it may be chosen after the two source terms u1, u2 and the literal   *)
(* list L2 of the J-proof are known.                                    *)
(* ------------------------------------------------------------------ *)

Definition pw_ty_refl_model2 : Prop :=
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
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    forall u1 u2 u1' u2' L2,
    ty1 u1 -> ty1 u2 -> tr u1 = tr_ok u1' -> tr u2 = tr_ok u2' ->
    Forall lok2 L2 ->
    let th2 := with_lits (col_theory (inst_collage J)) L2 in
    let srt2 := sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec En2_eq_dec th2 [] in
    exists (A : Type) (e1 e2 : A)
           (el : En2 -> A -> Prop) (eqv : A -> A -> Prop)
           (Gi : Gen -> A -> Prop) (Fi : Fk2 -> A -> A -> Prop)
           (eqT : A -> A -> Prop) (Si : Sym -> list A -> A -> Prop)
           (Ai : Att2 -> A -> A -> Prop) (Ki : Sk -> A -> Prop)
           (Oi : Obj -> Ty -> A -> Prop) (elT : Ty -> A -> Prop),
      @ty_model2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        th2 A el eqv Gi Fi eqT Si Ai Ki Oi elT /\
      (forall s, srt2 u1' = Some s ->
         (exists ty, s = inl ty) /\ R.denA A Gi Fi Si Ai Ki Oi (fun _ _ => False) u1' e1) /\
      (forall s, srt2 u2' = Some s ->
         R.denA A Gi Fi Si Ai Ki Oi (fun _ _ => False) u2' e2) /\
      (eqT e1 e2 -> eq1 u1 u2).

Theorem pw_ty_gap_reflect_of_model2 :
  pw_ty_refl_model2 -> Proofs.sigma_pointwise_types.pw_ty_gap_reflect.
Proof.
  intros HM V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  pose proof (HM V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H.
  cbv zeta in H |- *.
  intros u1 u2 u1' u2' T1 T2 R1 R2 [L2 [HL2 HP]].
  destruct (H u1 u2 u1' u2' L2 T1 T2 R1 R2 HL2)
    as (A & e1 & e2 & el & eqv & Gi & Fi & eqT & Si & Ai & Ki & Oi & elT
        & Hmod & HK1 & HK2 & HE).
  apply HE.
  destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)
    as [_ [s [E1 E2]]].
  destruct (HK1 s E1) as [[ty ->] D1].
  pose proof (HK2 (inl ty) E2) as D2.
  exact (reflectT_model2 _ A el eqv Gi Fi eqT Si Ai Ki Oi elT Hmod u1' u2' ty
           e1 e2 HP E1 D1 D2).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4: the syntactic type part of the intended model (carrier: the  *)
(* I-terms; eqT: provable equality in the empty context of a theory th1 *)
(* for I, with external values L already added; elT ty: sort inl ty in  *)
(* th1). Symbols, labelled nulls and external values are read as        *)
(* themselves. The fields of ty_model2 that need only th1, and the      *)
(* totality fields relative to the symbol-table transfer hypotheses     *)
(* sym_tr, sk_tr, obj_tr (J's table at type sorts is found in th1's).   *)
(* ------------------------------------------------------------------ *)

Section SynT.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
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

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation sym1 :=
    (sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd).
  Local Abbreviation sym2 :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).

  Variable th1 : kb_theory V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable th2 : kb_theory V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Local Abbreviation srt1 := (sort_of Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d th1 []).
  Local Abbreviation P1 := (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d th1 []).

  Definition eqTs (a b : tm1) : Prop := P1 a b.
  Definition elTs (ty : Ty) (a : tm1) : Prop := srt1 a = Some (inl ty).
  Definition Sis (f : Sym) (xs : list tm1) (a : tm1) : Prop := P1 a (t_sym f xs).
  Definition Kis (s : Sk) (a : tm1) : Prop := P1 a (t_sk s).
  Definition Ois (o : Obj) (ty : Ty) (a : tm1) : Prop := P1 a (t_obj o ty).

  Lemma ctx_nil1 : ctx_declared th1 [].
  Proof. intros x y Hx. destruct Hx. Qed.

  Lemma P1s : forall a b, P1 a b -> exists s, srt1 a = Some s /\ srt1 b = Some s.
  Proof.
    intros a b H.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th1 [] a b H)
      as [_ [s [E1 E2]]].
    exists s. split; assumption.
  Qed.

  Lemma P1r : forall a s, srt1 a = Some s -> P1 a a.
  Proof. intros a s H. apply pv_refl with (s := s); [exact ctx_nil1 | exact H]. Qed.

  Lemma eqTs_sym : forall a b, eqTs a b -> eqTs b a.
  Proof. intros a b H. apply pv_symm. exact H. Qed.
  Lemma eqTs_trans : forall a b c, eqTs a b -> eqTs b c -> eqTs a c.
  Proof. intros a b c H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma Sis_sat : forall f xs a b, Sis f xs a -> eqTs a b -> Sis f xs b.
  Proof. intros f xs a b H1 H2. exact (eqTs_trans _ _ _ (eqTs_sym _ _ H2) H1). Qed.
  Lemma Kis_sat : forall s a b, Kis s a -> eqTs a b -> Kis s b.
  Proof. intros s a b H1 H2. exact (eqTs_trans _ _ _ (eqTs_sym _ _ H2) H1). Qed.
  Lemma Ois_sat : forall o ty a b, Ois o ty a -> eqTs a b -> Ois o ty b.
  Proof. intros o ty a b H1 H2. exact (eqTs_trans _ _ _ (eqTs_sym _ _ H2) H1). Qed.
  Lemma Kis_fun : forall s a b, Kis s a -> Kis s b -> eqTs a b.
  Proof. intros s a b H1 H2. exact (eqTs_trans _ _ _ H1 (eqTs_sym _ _ H2)). Qed.
  Lemma Ois_fun : forall o ty a b, Ois o ty a -> Ois o ty b -> eqTs a b.
  Proof. intros o ty a b H1 H2. exact (eqTs_trans _ _ _ H1 (eqTs_sym _ _ H2)). Qed.

  Lemma Sis_fun : forall f xs ys a b, Forall2 eqTs xs ys -> Sis f xs a -> Sis f ys b ->
    eqTs a b.
  Proof.
    intros f xs ys a b Hxy Ha Hb.
    destruct (P1s _ _ Ha) as [s [_ Es]].
    unfold sort_of in Es. pose proof Es as Es'.
    apply ksort_sym_inv in Es'. destruct Es' as [ss [L Hss]].
    assert (Hys : Forall2 (fun a x => kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                            (kb_syms th1) [] a = Some x) ys ss).
    { clear L Es Ha Hb. revert ss Hss. induction Hxy as [|x y xs ys Hxy0 Hxy IH];
        intros ss Hss; inversion Hss as [|? s0 ? ss' Hs Hss']; subst; constructor.
      - destruct (P1s _ _ Hxy0) as [s1 [E1 E2]]. unfold sort_of in E1, E2.
        rewrite Hs in E1. injection E1 as <-. exact E2.
      - exact (IH ss' Hss'). }
    assert (Ey : srt1 (t_sym f ys) = Some s).
    { unfold sort_of. eapply ksort_sym_intro; eassumption. }
    assert (HP : P1 (t_sym f xs) (t_sym f ys)).
    { apply pv_sym with (s := s); [exact ctx_nil1| | |].
      - clear Ha Hb Es Hss Hys L Ey. induction Hxy as [|x y xs ys Hxy0 Hxy IH].
        + apply pa_nil.
        + apply pa_cons; [exact Hxy0 | exact IH].
      - exact Es.
      - exact Ey. }
    exact (eqTs_trans _ _ _ Ha (eqTs_trans _ _ _ HP (eqTs_sym _ _ Hb))).
  Qed.

  (* Totality relative to the transfer of J's table into th1's. *)
  Variable sym_tr : forall f ss ty, sym2 (h_sym f) (kb_syms th2) = Some (ss, inl ty) ->
    exists ss1, sym1 (h_sym f) (kb_syms th1) = Some (ss1, inl ty) /\
      Forall2 (fun s1 s2 => exists t0, s1 = inl t0 /\ s2 = inl t0) ss1 ss.
  Variable sk_tr : forall s ty, sym2 (h_sk s) (kb_syms th2) = Some ([], inl ty) ->
    srt1 (t_sk s) = Some (inl ty).
  Variable obj_tr : forall o ty0 ty, sym2 (h_obj o ty0) (kb_syms th2) = Some ([], inl ty) ->
    srt1 (t_obj o ty0) = Some (inl ty).

  Lemma tot_of_sort : forall (P : tm1 -> Prop) t ty,
    (forall a, P a <-> P1 a t) -> srt1 t = Some (inl ty) ->
    (exists a, P a) /\ (forall a, P a -> elTs ty a).
  Proof.
    intros P t ty HP Ht. split.
    - exists t. apply HP. exact (P1r t _ Ht).
    - intros a Ha. apply HP in Ha. destruct (P1s _ _ Ha) as [s [E1 E2]].
      unfold elTs. rewrite E1, <- Ht, E2. reflexivity.
  Qed.

  Lemma Kis_tot : forall s ty, sym2 (h_sk s) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, Kis s a) /\ (forall a, Kis s a -> elTs ty a).
  Proof.
    intros s ty H. apply (tot_of_sort (Kis s) (t_sk s)); [intro a; tauto|].
    exact (sk_tr s ty H).
  Qed.

  Lemma Ois_tot : forall o ty0 ty, sym2 (h_obj o ty0) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, Ois o ty0 a) /\ (forall a, Ois o ty0 a -> elTs ty a).
  Proof.
    intros o ty0 ty H. apply (tot_of_sort (Ois o ty0) (t_obj o ty0)); [intro a; tauto|].
    exact (obj_tr o ty0 ty H).
  Qed.

  Lemma Sis_tot : forall f ss ty xs,
    sym2 (h_sym f) (kb_syms th2) = Some (ss, inl ty) ->
    Forall2 (@elS Ty En2 tm1 elTs) xs ss ->
    (exists a, Sis f xs a) /\ (forall a, Sis f xs a -> elTs ty a).
  Proof.
    intros f ss ty xs H Hxs.
    destruct (sym_tr f ss ty H) as [ss1 [L1 Hss]].
    apply (tot_of_sort (Sis f xs) (t_sym f xs)); [intro a; tauto|].
    unfold sort_of. eapply ksort_sym_intro; [exact L1|].
    clear L1 H. revert ss1 ss Hss Hxs. induction xs as [|x xs IH]; intros ss1 ss Hss Hxs.
    - inversion Hxs; subst. inversion Hss; subst. constructor.
    - inversion Hxs as [|? s2 ? ss2 Hx Hxs']; subst.
      inversion Hss as [|s1 ? ss1' ? [t0 [-> ->]] Hss']; subst.
      constructor; [exact Hx | exact (IH _ _ Hss' Hxs')].
  Qed.
End SynT.
