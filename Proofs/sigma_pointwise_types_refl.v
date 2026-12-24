(* Helper for piece sigma-pointwise:
   toward pw_ty_gap_reflect of Proofs/sigma_pointwise_types.v.
   Part 1 (Section TyDen, generic): the relational model of
   Proofs/sigma_pw_reflect_sem.v (den, entity sorts) extended to type
   sorts. A type-sorted term denotes a set of carrier elements; typeside
   symbols, attributes, labelled nulls and external values are read by
   relations Si, Ai, Ki, Oi. Soundness at type sorts (soundT): provably
   equal type-sorted terms denote the same set; with funA (a type-sorted
   term denotes at most one element up to eqT) this gives reflectT.
   The entity part is the unchanged `sound`/`den_good` of
   sigma_pw_reflect_sem. No axioms. *)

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
  Proofs.map_trans_respects_tables Proofs.sigma_pw_reflect_sem
  Proofs.sigma_pointwise_types.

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

Section TyDen.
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
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  (* The entity model, exactly the variables of Section Den. *)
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

  (* ---- the type part of the model ---- *)
  Variable eqT : A -> A -> Prop.
  Variable eqT_sym : forall a b, eqT a b -> eqT b a.
  Variable eqT_trans : forall a b c, eqT a b -> eqT b c -> eqT a c.
  Variable Si : Sym -> list A -> A -> Prop.
  Variable Ai : Att -> A -> A -> Prop.
  Variable Ki : Sk -> A -> Prop.
  Variable Oi : Obj -> Ty -> A -> Prop.

  (* shape of the symbol table at type sorts *)
  Variable fk_ty : forall k ss ty, symlook (h_fk k) (kb_syms th) = Some (ss, inl ty) -> False.
  Variable gen_ty : forall g ss ty, symlook (h_gen g) (kb_syms th) = Some (ss, inl ty) -> False.
  Variable sym_args : forall f ss s, symlook (h_sym f) (kb_syms th) = Some (ss, s) ->
    Forall (fun s0 => exists ty, s0 = inl ty) ss.
  Variable att_shape : forall a s0 s, symlook (h_att a) (kb_syms th) = Some ([s0], s) ->
    exists e, s0 = inr e.

  (* the relations are closed under eqT and functional *)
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

  Fixpoint denA (rho : V -> A -> Prop) (t : tm) {struct t} : A -> Prop :=
    match t with
    | t_var x => rho x
    | t_sym f args => fun a => exists xs,
        (fix go (ts : list tm) (xs : list A) {struct ts} : Prop :=
           match ts, xs with
           | [], [] => True
           | u :: ts', x :: xs' => denA rho u x /\ go ts' xs'
           | _, _ => False
           end) args xs /\ Si f xs a
    | t_att at0 u => fun a => exists b, denA rho u b /\ Ai at0 b a
    | t_fk k u => fun a => exists b, denA rho u b /\ Fi k b a
    | t_gen g => Gi g
    | t_sk s => Ki s
    | t_obj o ty => Oi o ty
    end.

  Lemma denA_sym : forall rho f args a,
    denA rho (t_sym f args) a <-> exists xs, Forall2 (denA rho) args xs /\ Si f xs a.
  Proof.
    intros rho f args a. cbn [denA].
    assert (G : forall xs, (fix go (ts : list tm) (xs : list A) {struct ts} : Prop :=
           match ts, xs with
           | [], [] => True
           | u :: ts', x :: xs' => denA rho u x /\ go ts' xs'
           | _, _ => False
           end) args xs <-> Forall2 (denA rho) args xs).
    { induction args as [|u args IH]; intros [|x xs]; split; intro Hx;
        try (inversion Hx; fail); try (destruct Hx; fail).
      - constructor.
      - exact I.
      - destruct Hx as [H1 H2]. constructor; [exact H1 | exact (proj1 (IH xs) H2)].
      - inversion Hx; subst. split; [assumption | apply IH; assumption]. }
    split; intros [xs [Hx Hs]]; exists xs; (split; [apply G; exact Hx | exact Hs]).
  Qed.

  Definition validT (rho : V -> A -> Prop) (c : dp_ctx V Ty En) : Prop :=
    forall x ty, srtof c (t_var x) = Some (inl ty) ->
      (forall a b, rho x a -> eqT a b -> rho x b) /\
      (forall a b, rho x a -> rho x b -> eqT a b).

  Variable eqsT : forall c l r ty rho a,
    In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
    srtof c l = Some (inl ty) -> srtof c r = Some (inl ty) ->
    validE rho c -> validT rho c -> (denA rho l a <-> denA rho r a).

  Lemma denA_ent : forall c t e rho a, srtof c t = Some (inr e) ->
    (denA rho t a <-> denE rho t a).
  Proof.
    intros c t. induction t as [x|f args|a0 u IH|k u IH|g|g|o ty]; intros e rho a H.
    - cbn. tauto.
    - unfold sort_of in H. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      destruct (no_sym _ _ _ H).
    - unfold sort_of in H. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      destruct (no_att _ _ _ H).
    - unfold sort_of in H. apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (fk_shape _ _ _ H1) as [e1 ->].
      cbn [denA den]. split; intros [b [Hb Hf]]; exists b; split; try exact Hf;
        apply (IH e1 rho b H2); exact Hb.
    - cbn. tauto.
    - unfold sort_of in H. cbn in H.
      destruct (symlook (h_sk g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. destruct (no_sk _ _ _ E).
    - unfold sort_of in H. apply ksort_obj_inv in H. destruct (no_obj _ _ _ _ H).
  Qed.

  Lemma tsub_sym' : forall (sigma : V -> tm) f args,
    tm_subst sigma (t_sym f args)
    = t_sym f (map (tm_subst sigma) args).
  Proof.
    intros sigma f args. induction args as [|u args IH]; [reflexivity|].
    cbn in *. congruence.
  Qed.

  Lemma denA_subst : forall rho (sigma : V -> tm) t a,
    denA rho (tm_subst sigma t) a <->
    denA (fun x => denA rho (sigma x)) t a.
  Proof.
    intros rho sigma.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x a. cbn. tauto.
    - intros f args HF a. rewrite tsub_sym'. rewrite !denA_sym.
      assert (HL : forall xs, Forall2 (denA rho) (map (tm_subst sigma) args) xs <->
                              Forall2 (denA (fun x => denA rho (sigma x))) args xs).
      { induction HF as [|u args Hu HF IH]; intros xs; cbn.
        - split; intro H; inversion H; constructor.
        - split; intro H; inversion H; subst; constructor;
            try (apply Hu; assumption); apply IH; assumption. }
      split; intros [xs [H1 H2]]; exists xs; split; try exact H2; apply HL; exact H1.
    - intros a0 u IH a. cbn [tm_subst denA].
      split; intros [b [Hb H]]; exists b; split; try exact H; apply IH; exact Hb.
    - intros k u IH a. cbn [tm_subst denA].
      split; intros [b [Hb H]]; exists b; split; try exact H; apply IH; exact Hb.
    - intros g a. cbn. tauto.
    - intros s a. cbn. tauto.
    - intros o ty a. cbn. tauto.
  Qed.

  Lemma satA : forall c t ty rho, srtof c t = Some (inl ty) -> validT rho c ->
    forall a b, denA rho t a -> eqT a b -> denA rho t b.
  Proof.
    intros c t ty rho H HvT a b Ha Hab.
    destruct t as [x|f args|a0 u|k u|g|g|o ty0].
    - exact (proj1 (HvT x ty H) a b Ha Hab).
    - apply denA_sym in Ha. apply denA_sym. destruct Ha as [xs [H1 H2]].
      exists xs. split; [exact H1 | exact (Si_sat _ _ _ _ H2 Hab)].
    - destruct Ha as [b0 [H1 H2]]. exists b0. split; [exact H1 | exact (Ai_sat _ _ _ _ H2 Hab)].
    - unfold sort_of in H. apply ksort_fk_inv in H. destruct H as [s0 [H _]].
      destruct (fk_ty _ _ _ H).
    - unfold sort_of in H. cbn in H.
      destruct (symlook (h_gen g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. destruct (gen_ty _ _ _ E).
    - exact (Ki_sat _ _ _ Ha Hab).
    - exact (Oi_sat _ _ _ _ Ha Hab).
  Qed.

  Lemma good_ext : forall e (P Q : A -> Prop), (forall a, P a <-> Q a) ->
    good A el eqv e P -> good A el eqv e Q.
  Proof.
    intros e P Q HPQ [[a [Ha Hae]] [H1 H2]]. split; [|split].
    - exists a. split; [apply HPQ; exact Ha | exact Hae].
    - intros b Hb. apply H1, HPQ, Hb.
    - intros b b' Hb Hb'. apply H2; apply HPQ; assumption.
  Qed.

  Lemma goodA : forall rho c, validE rho c -> forall t e, srtof c t = Some (inr e) ->
    good A el eqv e (denA rho t).
  Proof.
    intros rho c Hv t e H.
    apply (good_ext e (denE rho t)); [intro a; symmetry; exact (denA_ent c t e rho a H)|].
    exact (den_good (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd) (Attd := Attd)
             (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := End) th A el eqv Gi Fi
             no_sym no_att no_sk no_obj gen_ok fk_shape fk_tot fk_el fk_fun
             rho c Hv t e H).
  Qed.

  Lemma funA : forall c rho, validE rho c -> validT rho c ->
    forall t ty, srtof c t = Some (inl ty) ->
    forall a b, denA rho t a -> denA rho t b -> eqT a b.
  Proof.
    intros c rho Hv HvT.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x ty H a b Ha Hb. exact (proj2 (HvT x ty H) a b Ha Hb).
    - intros f args HF ty H a b Ha Hb.
      apply denA_sym in Ha, Hb. destruct Ha as [xs [Hx Ha]]. destruct Hb as [ys [Hy Hb]].
      unfold sort_of in H. apply ksort_sym_inv in H. destruct H as [ss [L Hss]].
      pose proof (sym_args _ _ _ L) as Hall.
      apply (Si_fun f xs ys a b); [|exact Ha|exact Hb].
      clear L Ha Hb. revert ss xs ys Hss Hall Hx Hy.
      induction HF as [|u args Hu HF IH]; intros ss xs ys Hss Hall Hx Hy.
      + inversion Hx; inversion Hy; constructor.
      + inversion Hx; subst. inversion Hy; subst. inversion Hss; subst.
        inversion Hall as [|? ? [ty0 Ety] Hall']; subst.
        constructor.
        * eapply Hu; [eassumption | eassumption | eassumption].
        * eapply IH; eassumption.
    - intros a0 u IH ty H a b Ha Hb.
      destruct Ha as [b0 [H0 Ha]]. destruct Hb as [b1 [H1 Hb]].
      unfold sort_of in H. apply ksort_att_inv in H. destruct H as [s0 [L Hu]].
      destruct (att_shape _ _ _ L) as [e ->].
      destruct (goodA rho c Hv u e Hu) as [_ [Hel Hpair]].
      exact (Ai_fun a0 e ty b0 b1 a b L (Hel _ H0) (Hel _ H1) (Hpair _ _ H0 H1) Ha Hb).
    - intros k u _ ty H. unfold sort_of in H. apply ksort_fk_inv in H.
      destruct H as [s0 [H _]]. destruct (fk_ty _ _ _ H).
    - intros g ty H. unfold sort_of in H. cbn in H.
      destruct (symlook (h_gen g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. destruct (gen_ty _ _ _ E).
    - intros s ty H a b Ha Hb. exact (Ki_fun _ _ _ Ha Hb).
    - intros o ty0 ty H a b Ha Hb. exact (Oi_fun _ _ _ _ Ha Hb).
  Qed.

  Local Ltac ws H :=
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ _ H)
      as [_ [?s0 [?E1 ?E2]]].

  Lemma Forall2_iff : forall (P Q : tm -> A -> Prop) ts xs,
    (forall t x, In t ts -> (P t x <-> Q t x)) ->
    (Forall2 P ts xs <-> Forall2 Q ts xs).
  Proof.
    intros P Q ts. induction ts as [|t ts IH]; intros xs H; split; intro F;
      inversion F; subst; constructor.
    - apply H; [left; reflexivity | assumption].
    - apply IH; [intros; apply H; right; assumption | assumption].
    - apply H; [left; reflexivity | assumption].
    - apply IH; [intros; apply H; right; assumption | assumption].
  Qed.

  Theorem soundT : forall c t t', PV c t t' ->
    forall ty rho, srtof c t = Some (inl ty) -> validE rho c -> validT rho c ->
    forall a, denA rho t a <-> denA rho t' a.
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
        validE rho c -> validT rho c ->
        forall xs, Forall2 (denA rho) ts xs <-> Forall2 (denA rho) us xs).
    - intros ty rho _ _ _ a. tauto.
    - intros ty rho Ht Hv HvT a. ws H.
      assert (s0 = inl ty) by congruence. subst s0.
      symmetry. exact (IH ty rho E1 Hv HvT a).
    - intros ty rho Ht Hv HvT a. ws H1.
      assert (s0 = inl ty) by congruence. subst s0.
      rewrite (IH1 ty rho Ht Hv HvT a). exact (IH2 ty rho E2 Hv HvT a).
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      exact (eqsT c l r ty rho a Hin Hd Hl Hr Hv HvT).
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      unfold sort_of in Ht. apply ksort_sym_inv in Ht. destruct Ht as [ss [L Hss]].
      rewrite !denA_sym.
      assert (HL := IHpa ss rho Hss (sym_args _ _ _ L) Hv HvT).
      split; intros [xs [Hx Hsi]]; exists xs; split; try exact Hsi; apply HL; exact Hx.
    - intros ty rho Ht Hv HvT a.
      assert (s = inl ty) by congruence. subst s.
      unfold sort_of in Ht, Hs2. apply ksort_att_inv in Ht. destruct Ht as [s0 [L Hu0]].
      apply ksort_att_inv in Hs2. destruct Hs2 as [s1 [L' Hu1]].
      rewrite L in L'. injection L' as <-.
      destruct (att_shape _ _ _ L) as [e ->].
      destruct (goodA rho c Hv u e Hu0) as [[b0 [Hb0 Hbe0]] [Hel Hpair]].
      destruct (goodA rho c Hv u' e Hu1) as [[b1 [Hb1 Hbe1]] [Hel' Hpair']].
      assert (EQ : forall b b', denA rho u b -> denA rho u' b' -> eqv b b').
      { intros b b' Hb Hb'.
        apply (sound (Vd:=Vd) (Tyd:=Tyd) (Symd:=Symd) (Fkd:=Fkd) (Attd:=Attd)
                 (Gend:=Gend) (Skd:=Skd) (Objd:=Objd) (End:=End) th A el eqv Gi Fi
                 eqv_sym eqv_trans no_sym no_att no_sk no_obj gen_ok fk_shape fk_tot
                 fk_el fk_fun eqs_ok c u u' Hu e rho b b' Hu0 Hv).
        - apply (denA_ent c u e rho b Hu0). exact Hb.
        - apply (denA_ent c u' e rho b' Hu1). exact Hb'. }
      cbn [denA]. split.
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
      rewrite !denA_subst.
      apply (IH ty (fun x => denA rho (sigma x)) E1).
      + intros x e Hx. exact (goodA rho gamma Hv (sigma x) e (Hm x (inr e) Hx)).
      + intros x ty' Hx. pose proof (Hm x (inl ty') Hx) as Hs. split.
        * exact (satA gamma (sigma x) ty' rho Hs HvT).
        * exact (funA gamma rho Hv HvT (sigma x) ty' Hs).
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

  (* Closed corollary: in the empty context, provably equal type-sorted
     terms denote eqT-related elements. *)
  Corollary reflectT : forall t t' ty a b,
    PV [] t t' -> srtof [] t = Some (inl ty) ->
    denA (fun _ _ => False) t a -> denA (fun _ _ => False) t' b -> eqT a b.
  Proof.
    intros t t' ty a b H Ht Ha Hb.
    assert (Hv : validE (fun _ _ => False) []).
    { intros x e Hx. unfold sort_of in Hx. cbn in Hx. discriminate. }
    assert (HvT : validT (fun _ _ => False) []).
    { intros x ty' Hx. unfold sort_of in Hx. cbn in Hx. discriminate. }
    apply (proj2 (soundT [] t t' H ty _ Ht Hv HvT b)) in Hb.
    exact (funA [] _ Hv HvT t ty Ht a b Ha Hb).
  Qed.

End TyDen.

(* ------------------------------------------------------------------ *)
(* Part 2: the model hypotheses of Section TyDen packed as one record,  *)
(* and reflectT from it.                                                *)
(* ------------------------------------------------------------------ *)

Section TyModelRec.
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

  Local Abbreviation validE :=
    (@valid V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
       th A el eqv).
  Local Abbreviation validTT :=
    (@validT V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
       th A eqT).
  Local Abbreviation dA := (denA A Gi Fi Si Ai Ki Oi).

  (* A model of th: entity part as in sigma_pw_reflect_sem (Section Den),
     type part read by Si, Ai, Ki, Oi. *)
  Record ty_model : Prop := {
    m_eqv_sym : forall a b, eqv a b -> eqv b a;
    m_eqv_trans : forall a b c, eqv a b -> eqv b c -> eqv a c;
    m_no_sym : forall f ss e, symlook (h_sym f) (kb_syms th) = Some (ss, inr e) -> False;
    m_no_att : forall a ss e, symlook (h_att a) (kb_syms th) = Some (ss, inr e) -> False;
    m_no_sk  : forall g ss e, symlook (h_sk g) (kb_syms th) = Some (ss, inr e) -> False;
    m_no_obj : forall o ty ss e,
      symlook (h_obj o ty) (kb_syms th) = Some (ss, inr e) -> False;
    m_gen_ok : forall g e,
      symlook (h_gen g) (kb_syms th) = Some ([], inr e) -> good A el eqv e (Gi g);
    m_fk_shape : forall k s0 e,
      symlook (h_fk k) (kb_syms th) = Some ([s0], inr e) -> exists e1, s0 = inr e1;
    m_fk_tot : forall k e1 e2 b,
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
      exists a, Fi k b a /\ el e2 a;
    m_fk_el : forall k e1 e2 b a,
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
      Fi k b a -> el e2 a;
    m_fk_fun : forall k e1 e2 b b' a a',
      symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b -> el e1 b' ->
      eqv b b' -> Fi k b a -> Fi k b' a' -> eqv a a';
    m_eqs_ok : forall c l r e rho a a',
      In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c l = Some (inr e) -> srtof c r = Some (inr e) ->
      validE rho c -> den A Gi Fi rho l a -> den A Gi Fi rho r a' -> eqv a a';
    m_fk_ty : forall k ss ty, symlook (h_fk k) (kb_syms th) = Some (ss, inl ty) -> False;
    m_gen_ty : forall g ss ty, symlook (h_gen g) (kb_syms th) = Some (ss, inl ty) -> False;
    m_sym_args : forall f ss s, symlook (h_sym f) (kb_syms th) = Some (ss, s) ->
      Forall (fun s0 => exists ty, s0 = inl ty) ss;
    m_att_shape : forall a s0 s, symlook (h_att a) (kb_syms th) = Some ([s0], s) ->
      exists e, s0 = inr e;
    m_Si_sat : forall f xs a b, Si f xs a -> eqT a b -> Si f xs b;
    m_Ai_sat : forall at0 b x y, Ai at0 b x -> eqT x y -> Ai at0 b y;
    m_Ki_sat : forall s a b, Ki s a -> eqT a b -> Ki s b;
    m_Oi_sat : forall o ty a b, Oi o ty a -> eqT a b -> Oi o ty b;
    m_Si_fun : forall f xs ys a b, Forall2 eqT xs ys -> Si f xs a -> Si f ys b -> eqT a b;
    m_Ki_fun : forall s a b, Ki s a -> Ki s b -> eqT a b;
    m_Oi_fun : forall o ty a b, Oi o ty a -> Oi o ty b -> eqT a b;
    m_Ai_fun : forall at0 e ty b b' x y,
      symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
      el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' y -> eqT x y;
    m_Ai_resp : forall at0 e ty b b' x,
      symlook (h_att at0) (kb_syms th) = Some ([inr e], inl ty) ->
      el e b -> el e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' x;
    m_eqsT : forall c l r ty rho a,
      In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c l = Some (inl ty) -> srtof c r = Some (inl ty) ->
      validE rho c -> validTT rho c -> (dA rho l a <-> dA rho r a)
  }.

  Lemma reflectT_model : ty_model -> forall t t' ty a b,
    PV [] t t' -> srtof [] t = Some (inl ty) ->
    dA (fun _ _ => False) t a -> dA (fun _ _ => False) t' b -> eqT a b.
  Proof.
    intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
            H21 H22 H23 H24 H25 H26].
    exact (reflectT th A el eqv Gi Fi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
             eqT Si Ai Ki Oi H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26).
  Qed.

End TyModelRec.

(* ------------------------------------------------------------------ *)
(* Part 3: pw_ty_gap_reflect from one named Prop, pw_ty_refl_model:     *)
(* for each accepted literal list L2, a model of J-with-L2 into which   *)
(* each type-tau I-term u embeds as an element of the denotation of    *)
(* its translation, with eqT on embedded terms implying eq1.           *)
(* ------------------------------------------------------------------ *)

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.

Definition pw_ty_refl_model : Prop :=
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
    forall L2, Forall lok2 L2 ->
    let th2 := with_lits (col_theory (inst_collage J)) L2 in
    exists (A : Type) (emb : term V Ty Sym Fk1 Att1 Gen Sk Obj -> A)
           (el : En2 -> A -> Prop) (eqv : A -> A -> Prop)
           (Gi : Gen -> A -> Prop) (Fi : Fk2 -> A -> A -> Prop)
           (eqT : A -> A -> Prop) (Si : Sym -> list A -> A -> Prop)
           (Ai : Att2 -> A -> A -> Prop) (Ki : Sk -> A -> Prop)
           (Oi : Obj -> Ty -> A -> Prop),
      @ty_model V Ty En2 Sym Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        th2 A el eqv Gi Fi eqT Si Ai Ki Oi /\
      (forall u u' s, ty1 u -> tr u = tr_ok u' ->
         sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En2_eq_dec th2 [] u' = Some s ->
         (exists ty, s = inl ty) /\
         denA A Gi Fi Si Ai Ki Oi (fun _ _ => False) u' (emb u)) /\
      (forall u1 u2, ty1 u1 -> ty1 u2 -> eqT (emb u1) (emb u2) -> eq1 u1 u2).

Theorem pw_ty_gap_reflect_of_model : pw_ty_refl_model -> pw_ty_gap_reflect.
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
  destruct (H L2 HL2) as (A & emb & el & eqv & Gi & Fi & eqT & Si & Ai & Ki & Oi
                          & Hmod & HK & HE).
  apply HE; [exact T1 | exact T2 |].
  destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)
    as [_ [s [E1 E2]]].
  destruct (HK u1 u1' s T1 R1 E1) as [[ty ->] D1].
  destruct (HK u2 u2' (inl ty) T2 R2 E2) as [_ D2].
  exact (reflectT_model _ A el eqv Gi Fi eqT Si Ai Ki Oi Hmod u1' u2' ty
           (emb u1) (emb u2) HP E1 D1 D2).
Qed.
