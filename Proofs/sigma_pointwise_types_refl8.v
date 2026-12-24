(* Helper for piece sigma-pointwise:
   the type-sorted equations of th2 hold in the intended model (refl4_eqsT).
   th2's equations split into typeside, instance and schema parts.
     ts_on              typeside part (proved);
     inst_on            instance part (proved, from the denotation fact
                        that refl4_den gives);
     eqsT_of_parts      the three parts give R4.eqsT_ok;
     refl8_eqsT_sch     OPEN (named): the schema part;
     refl4_eqsT_of_sch  R4.refl4_den -> refl8_eqsT_sch -> R4.refl4_eqsT.
   No axioms. *)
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
From CqlCoq Require Proofs.sigma_pointwise_types_refl4 Proofs.sigma_pointwise_types_refl5
  Proofs.sigma_pointwise_types_onto Proofs.delta_inst_provable.
Module R4 := Proofs.sigma_pointwise_types_refl4.
Module ON := Proofs.sigma_pointwise_types_onto.
Module PL := Proofs.sigma_pw_reflect_pl.
Module HS := Proofs.sigma_pw_reflect_hs.
Module EQ := Proofs.sigma_pw_reflect_eq.
Module K := Proofs.sigma_pw_reflect_k.

Module DIP := Proofs.delta_inst_provable.
From CqlCoq Require Proofs.sigma_types_if_eqs.


(* ------------------------------------------------------------------ *)
(* Generic list helpers.                                                *)
(* ------------------------------------------------------------------ *)
Lemma choose_fin : forall {X A : Type} (Xd : forall x y : X, {x = y} + {x <> y})
  (d : X -> A) (P : X -> A -> Prop) (xs : list X),
  (forall x, In x xs -> exists a, P x a) ->
  exists sg : X -> A, forall x, In x xs -> P x (sg x).
Proof.
  intros X A Xd d P xs. induction xs as [|x0 xs IH]; intros H.
  - exists d. intros x [].
  - destruct IH as [sg Hsg]; [intros x Hx; apply H; right; exact Hx|].
    destruct (H x0 (or_introl eq_refl)) as [a0 Ha0].
    exists (fun x => if Xd x x0 then a0 else sg x).
    intros x [Hx|Hx].
    + subst x. destruct (Xd x0 x0) as [_|n]; [exact Ha0|exfalso; apply n; reflexivity].
    + destruct (Xd x x0) as [->|_]; [exact Ha0|exact (Hsg x Hx)].
Qed.

Lemma lits_fin : forall {X B : Type} (lok : B -> Prop) (Q : list B -> X -> Prop),
  (forall L L' x, incl L L' -> Q L x -> Q L' x) ->
  forall xs : list X, (forall x, In x xs -> exists L, Forall lok L /\ Q L x) ->
  exists L, Forall lok L /\ forall x, In x xs -> Q L x.
Proof.
  intros X B lok Q Hm xs. induction xs as [|x0 xs IH]; intros H.
  - exists []. split; [constructor|intros x []].
  - destruct IH as [L [HL HQ]]; [intros x Hx; apply H; right; exact Hx|].
    destruct (H x0 (or_introl eq_refl)) as [L0 [HL0 HQ0]].
    exists (L0 ++ L). split; [apply Forall_app; split; assumption|].
    intros x [Hx|Hx].
    + subst x. eapply Hm; [|exact HQ0]. apply incl_appl, incl_refl.
    + eapply Hm; [|exact (HQ x Hx)]. apply incl_appr, incl_refl.
Qed.

(* ------------------------------------------------------------------ *)
(* A collage with its values declared looks up no more than the theory  *)
(* with those values as literals.                                       *)
(* ------------------------------------------------------------------ *)
Section LkV.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma lk_vals : forall (C : col) L h e,
    symlook h (kb_syms (col_to_kb (Spec.sigma_types_iff.with_vals C L))) = Some e ->
    symlook h (kb_syms (with_lits (col_to_kb C) L)) = Some e.
  Proof.
    intros C L h e H.
    destruct h as [f|k|a|g|sk|o ty] eqn:Eh;
      try (rewrite LPA.lkX by (intros; discriminate);
           cbn [col_to_kb kb_syms] in H |- *; unfold kb_syms_of in H |- *;
           rewrite Proofs.map_trans_respects_tables.lk_app in H |- *;
           rewrite Proofs.map_trans_respects_tables.lk_obj_part_none in H
             by (intros; reflexivity);
           rewrite Proofs.map_trans_respects_tables.lk_obj_part_none
             by (intros; reflexivity);
           exact H).
    apply Proofs.map_trans_respects_tables.lk_obj_out in H. destruct H as [-> Hin].
    unfold Proofs.map_trans_respects_tables.col_objs in Hin.
    cbn [Spec.sigma_types_iff.with_vals col_eqs] in Hin.
    rewrite flat_map_app, in_app_iff in Hin. destruct Hin as [Hin|Hin].
    - cbn [with_lits kb_syms]. rewrite Proofs.map_trans_respects_tables.lk_app.
      rewrite (Proofs.map_trans_respects_tables.lk_obj_in C o ty Hin). reflexivity.
    - apply LPA.lkO_in. apply in_flat_map in Hin. destruct Hin as [qe [Hqe Hin]].
      apply in_map_iff in Hqe. destruct Hqe as [[o' ty'] [<- Hp]].
      cbn in Hin.
      repeat (destruct Hin as [E|Hin]; [injection E as <- <-; exact Hp|]).
      destruct Hin.
  Qed.
End LkV.

(* ------------------------------------------------------------------ *)
(* Section EQT: the setting of refl4's Section Asm, without HeqsT.       *)
(* ------------------------------------------------------------------ *)
Section EQT.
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
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ttm := (term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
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
  Local Abbreviation AiM := (R4.AiR (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J).
  Local Abbreviation dM := (R.denA tm1 GiM FiM SiM AiM KiM OiM).
  Local Notation VAL rho c :=
    (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
        th2 tm1 elM (fun a b => PI a b) rho c).
  Local Notation VALT rho c :=
    (@R2.validT2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd Objd
        En2d th2 tm1 eqM elT rho c).
  Local Notation lift1 t := (col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) t).
  Local Notation lift2 t := (col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := Gen) (Sk := Sk) t).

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

  (* ---- the model's functionality and saturation at type sorts ---- *)
  Lemma funM : forall c rho, VAL rho c -> VALT rho c ->
    forall t ty, sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c t = Some (inl ty) ->
    forall a b, dM rho t a -> dM rho t b -> eqM a b.
  Proof.
    intros c rho Hv HvT t ty Ht a b Ha Hb.
    eapply (R.funA th2 tm1 elM (fun a b => PI a b) GiM FiM); try eassumption.
    - intros f ss e H. eapply R3.e_no_sym; eassumption.
    - intros f ss e H. eapply R3.e_no_att; eassumption.
    - intros f ss e H. eapply R3.e_no_sk; eassumption.
    - intros o ty0 ss e H. eapply R3.e_no_obj; eassumption.
    - intros g e H. eapply R3.e_gen_ok; eassumption.
    - intros k s0 e H. eapply R3.e_fk_shape; eassumption.
    - intros k e1 e2 b0 H Hb0. eapply R3.e_fk_tot; eassumption.
    - intros k e1 e2 b0 a0 H Hb0 Ha0. eapply R3.e_fk_el; eassumption.
    - intros k e1 e2 b0 b' a0 a' H Hb0 Hb' Hbb Ha0 Ha'.
      eapply R3.e_fk_fun with (b := b0) (b' := b') (a := a0) (a' := a'); eassumption.
    - intros k ss ty0 H. eapply R3.e_fk_ty; eassumption.
    - intros g ss ty0 H. eapply R3.e_gen_ty; eassumption.
    - intros f ss s H. eapply R3.e_sym_args; eassumption.
    - intros a0 s0 s H. eapply R3.e_att_shape; eassumption.
    - intros f xs ys a0 b0 H1 H2 H3. eapply R3.SiL_fun; eassumption.
    - intros s a0 b0 H1 H2. eapply R3.KiL_fun; eassumption.
    - intros o ty0 a0 b0 H1 H2. eapply R3.OiL_fun; eassumption.
    - intros at0 e ty0 b0 b' x y H Hb0 Hb' Hbb Hx Hy. eapply R4.Ai_fun; eassumption.
    - intros x ty0 Hx. destruct (HvT x ty0 Hx) as [H1 [H2 _]]. split; assumption.
  Qed.

  Lemma satM : forall c rho, VALT rho c ->
    forall t ty, sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c t = Some (inl ty) ->
    forall a b, dM rho t a -> eqM a b -> dM rho t b.
  Proof.
    intros c rho HvT t ty Ht a b Ha Hab.
    eapply (R.satA th2 tm1 GiM FiM eqM SiM AiM KiM OiM); try eassumption.
    - intros k ss ty0 H. eapply R3.e_fk_ty; eassumption.
    - intros g ss ty0 H. eapply R3.e_gen_ty; eassumption.
    - intros f xs a0 b0 H1 H2. eapply R3.SiL_sat; eassumption.
    - intros at0 b0 x y H1 H2. eapply R4.Ai_sat; eassumption.
    - intros s a0 b0 H1 H2. eapply R3.KiL_sat; eassumption.
    - intros o ty0 a0 b0 H1 H2. eapply R3.OiL_sat; eassumption.
    - intros x ty0 Hx. destruct (HvT x ty0 Hx) as [H1 [H2 _]]. split; assumption.
  Qed.

  Lemma eqMr : forall L u s, Forall lok1 L ->
    ks1 (kb_syms (with_lits F L)) [] u = Some s -> eqM u u.
  Proof.
    intros L u s HL Hu. exists L. split; [exact HL|].
    eapply pv_refl; [intros x s0 Hx; destruct Hx|exact Hu].
  Qed.

  (* ---- typeside contexts ---- *)
  Lemma var12 : forall (tc : list (V * Ty)) syms1 syms2 x s,
    ks1 syms1 (ts_ctx_to_col tc) (t_var x) = Some s ->
    exists ty, s = inl ty /\ ks2 syms2 (ts_ctx_to_col tc) (t_var x) = Some (inl ty).
  Proof.
    induction tc as [|[y t0] tc IH]; intros syms1 syms2 x s H; cbn in H |- *;
      [discriminate|].
    destruct (Vd x y) as [_|_].
    - injection H as <-. exists t0. split; reflexivity.
    - exact (IH syms1 syms2 x s H).
  Qed.

  Lemma var21 : forall (tc : list (V * Ty)) syms1 syms2 x s,
    ks2 syms2 (ts_ctx_to_col tc) (t_var x) = Some s ->
    exists ty, s = inl ty /\ ks1 syms1 (ts_ctx_to_col tc) (t_var x) = Some (inl ty).
  Proof.
    induction tc as [|[y t0] tc IH]; intros syms1 syms2 x s H; cbn in H |- *;
      [discriminate|].
    destruct (Vd x y) as [_|_].
    - injection H as <-. exists t0. split; reflexivity.
    - exact (IH syms1 syms2 x s H).
  Qed.

  Lemma lookup_in2 : forall syms c x s,
    ks2 syms c (t_var x) = Some s -> In x (map fst c).
  Proof.
    intros syms c x s. induction c as [|[y s0] c IH]; intro H; cbn in H |- *;
      [discriminate|].
    destruct (Vd x y) as [->|_]; [left; reflexivity|right; exact (IH H)].
  Qed.

  Local Abbreviation Lo := (col_objs (inst_collage J) ++ L2).

  Lemma HLo : Forall lok1 Lo.
  Proof.
    apply Forall_app. split; [|exact HL2].
    apply Forall_forall. exact HoJ.
  Qed.

  (* A typeside term sorted in th2 is sorted in F with the values Lo. *)
  Lemma TR : forall tc (t : ttm) ty,
    ks2 (kb_syms th2) (ts_ctx_to_col tc) (lift2 t) = Some (inl ty) ->
    ks1 (kb_syms (with_lits F Lo)) (ts_ctx_to_col tc) (lift1 t) = Some (inl ty).
  Proof.
    intros tc t. revert t.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
               Empty_set Empty_set Obj Q) end.
    - intros x ty H. cbn [col_ts_lift] in *.
      destruct (var21 tc (kb_syms (with_lits F Lo)) _ x _ H) as [ty' [E H']].
      injection E as <-. exact H'.
    - intros f args IH ty H. cbn [col_ts_lift] in H |- *.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk HF]].
      rewrite LPA.lkX in Hlk by (intros o0 ty0; discriminate).
      rewrite LPA.lk_symI in Hlk.
      change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))) in Hlk.
      rewrite Hts in Hlk.
      destruct (assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (inst_sch I)))))
        as [[d c0]|] eqn:E; [|discriminate].
      injection Hlk as Hss Hc. subst ss c0.
      apply ksort_sym_intro with (ss := map inl d).
      + rewrite LPA.lkX by (intros o0 ty0; discriminate).
        rewrite LPA.lk_symI.
        change (col_sig (inst_collage I)) with (ts_sig (sch_ts (inst_sch I))).
        rewrite E. reflexivity.
      + clear - IH HF. revert d HF.
        induction IH as [|u args Hu IH' IHl]; intros [|s1 d] HF.
        * constructor.
        * inversion HF.
        * inversion HF.
        * cbn [map] in HF |- *. inversion HF; subst.
          constructor; [apply Hu; assumption|apply IHl; assumption].
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros o ty0 ty H. cbn [col_ts_lift] in *.
      apply ksort_obj_inv in H.
      destruct (LPA.lkO_out (inst_collage J) L2 o ty0 _ H) as [E Hin].
      injection E as ->.
      apply ksort_obj_intro. apply LPA.lkO_in. apply in_app_iff. exact Hin.
  Qed.

  (* A typeside term put into a valuation sg that picks a member of rho
     at each variable denotes its own instance. *)
  Lemma SD : forall L tc (sg : V -> tm1) rho,
    (forall x s, ks1 (kb_syms (with_lits F L)) (ts_ctx_to_col tc) (t_var x) = Some s ->
       rho x (sg x)) ->
    ctx_morphism Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d (with_lits F L) []
      (ts_ctx_to_col tc) sg ->
    Forall lok1 L ->
    forall (t : ttm) s,
      ks1 (kb_syms (with_lits F L)) (ts_ctx_to_col tc) (lift1 t) = Some s ->
      dM rho (lift2 t) (tm_subst sg (lift1 t)).
  Proof.
    intros L tc sg rho Hr Hm HL t. revert t.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
               Empty_set Empty_set Obj Q) end.
    - intros x s H. cbn [col_ts_lift tm_subst R.denA]. exact (Hr x s H).
    - intros f args IH s H.
      assert (Hs : ks1 (kb_syms (with_lits F L)) [] (tm_subst sg (lift1 (t_sym f args)))
                   = Some s).
      { pose proof (sort_subst V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d (with_lits F L) []
          (ts_ctx_to_col tc) sg Hm (lift1 (t_sym f args))) as E.
        unfold sort_of in E. rewrite E; [exact H|rewrite H; discriminate]. }
      cbn [col_ts_lift] in H, Hs |- *. rewrite R.tsub_sym' in Hs |- *.
      apply R.denA_sym. exists (map (tm_subst sg) (map col_ts_lift args)). split.
      + apply ksort_sym_inv in H. destruct H as [ss [_ HF]]. clear - IH HF.
        revert ss HF.
        induction IH as [|u args Hu IH' IHl]; intros ss HF; cbn [map] in HF |- *.
        * constructor.
        * inversion HF; subst.
          constructor; [eapply Hu; eassumption|eapply IHl; eassumption].
      + unfold R3.SiL. exact (eqMr L _ s HL Hs).
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros o ty0 s H. cbn [col_ts_lift tm_subst R.denA]. unfold R3.OiL.
      apply ksort_obj_inv in H.
      apply (eqMr L _ s HL). apply ksort_obj_intro. exact H.
  Qed.

  (* ---- Part 1: the typeside equations ---- *)
  Lemma ts_part : forall q, In q (ts_eqs (sch_ts (inst_sch J))) ->
    forall ty rho a,
      ctx_declared th2 (ts_ctx_to_col (ts_eq_ctx q)) ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2
        (ts_ctx_to_col (ts_eq_ctx q)) (lift2 (ts_eq_lhs q)) = Some (inl ty) ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2
        (ts_ctx_to_col (ts_eq_ctx q)) (lift2 (ts_eq_rhs q)) = Some (inl ty) ->
      VAL rho (ts_ctx_to_col (ts_eq_ctx q)) ->
      VALT rho (ts_ctx_to_col (ts_eq_ctx q)) ->
      (dM rho (lift2 (ts_eq_lhs q)) a <-> dM rho (lift2 (ts_eq_rhs q)) a).
  Proof.
    intros q Hq ty rho a Hd Hl Hr Hv HvT.
    set (tc := ts_eq_ctx q) in *.
    assert (HC : exists sg : V -> tm1, forall x,
      In x (map fst (ts_ctx_to_col (En := En2) tc)) ->
      forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
        rho x (sg x) /\ elT ty0 (sg x)).
    { apply (choose_fin Vd (fun x => (t_var x : tm1)) (fun x b =>
        forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
          rho x b /\ elT ty0 b)).
      intros x _.
      destruct (ks2 (kb_syms th2) (ts_ctx_to_col (En := En2) tc) (t_var x))
        as [[ty0|e]|] eqn:E.
      - destruct (HvT x ty0 E) as [_ [_ [[b Hb] Hel]]]. exists b.
        intros ty1 E1. injection E1 as <-.
        split; [exact Hb|exact (Hel b Hb)].
      - exists (t_var x). intros ty1 E1. discriminate.
      - exists (t_var x). intros ty1 E1. discriminate. }
    destruct HC as [sg Hsg].
    assert (HLs : exists Ls, Forall lok1 Ls /\ forall x,
      In x (map fst (ts_ctx_to_col (En := En2) tc)) ->
      forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
        ks1 (kb_syms (with_lits F Ls)) [] (sg x) = Some (inl ty0)).
    { apply (lits_fin lok1 (fun L x =>
        forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
          ks1 (kb_syms (with_lits F L)) [] (sg x) = Some (inl ty0))).
      - intros L L' x Hi HQ ty0 E. exact (R3.ks_up F L L' [] (sg x) _ Hi (HQ ty0 E)).
      - intros x Hx.
        destruct (ks2 (kb_syms th2) (ts_ctx_to_col (En := En2) tc) (t_var x))
          as [[ty0|e]|] eqn:E.
        + destruct (proj2 (Hsg x Hx ty0 E)) as [L [HL HsL]].
          exists L. split; [exact HL|]. intros ty1 E1.
          injection E1 as <-. exact HsL.
        + exists []. split; [constructor|]. intros ty1 E1. discriminate.
        + exists []. split; [constructor|]. intros ty1 E1. discriminate. }
    destruct HLs as [Ls [HLs HQ]].
    pose (Lall := Lo ++ Ls).
    assert (HLall : Forall lok1 Lall) by (apply Forall_app; split; [exact HLo|exact HLs]).
    assert (Hm : ctx_morphism Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                   (with_lits F Lall) [] (ts_ctx_to_col tc) sg).
    { intros x s Hx. unfold sort_of in Hx |- *.
      destruct (var12 tc _ (kb_syms th2) x s Hx) as [ty0 [-> E]].
      apply (R3.ks_up F Ls Lall); [apply incl_appr, incl_refl|].
      exact (HQ x (lookup_in2 _ _ _ _ E) ty0 E). }
    assert (Hrr : forall x s,
      ks1 (kb_syms (with_lits F Lall)) (ts_ctx_to_col tc) (t_var x) = Some s ->
      rho x (sg x)).
    { intros x s Hx. destruct (var12 tc _ (kb_syms th2) x s Hx) as [ty0 [-> E]].
      exact (proj1 (Hsg x (lookup_in2 _ _ _ _ E) ty0 E)). }
    pose proof (R3.ks_up F Lo Lall _ _ _ (incl_appl _ (incl_refl _))
                  (TR tc (ts_eq_lhs q) ty Hl)) as Tl.
    pose proof (R3.ks_up F Lo Lall _ _ _ (incl_appl _ (incl_refl _))
                  (TR tc (ts_eq_rhs q) ty Hr)) as Tr.
    pose proof (SD Lall tc sg rho Hrr Hm HLall (ts_eq_lhs q) _ Tl) as SDl.
    pose proof (SD Lall tc sg rho Hrr Hm HLall (ts_eq_rhs q) _ Tr) as SDr.
    assert (Hdecl1 : ctx_declared (with_lits F Lall) (ts_ctx_to_col (En := En1) tc)).
    { intros x s Hx. unfold ts_ctx_to_col in Hx. apply in_map_iff in Hx.
      destruct Hx as [[y t0] [E Hin]]. cbn in E. injection E as <- <-.
      assert (Hin2 : In (y, inl t0) (ts_ctx_to_col (En := En2) tc)).
      { apply in_map_iff. exists (y, t0). split; [reflexivity|exact Hin]. }
      pose proof (Hd y (inl t0) Hin2) as Hd'.
      change (kb_tys th2) with (map inl (sig_sorts (ts_sig (sch_ts (inst_sch J))))
                                ++ map (@inr Ty En2) (col_ens (inst_collage J))) in Hd'.
      change (kb_tys (with_lits F Lall)) with
        (map inl (sig_sorts (ts_sig (sch_ts (inst_sch I))))
         ++ map (@inr Ty En1) (col_ens (inst_collage I))).
      rewrite <- Hts. apply in_app_iff in Hd'. apply in_app_iff.
      destruct Hd' as [H1|H1].
      { left. apply in_map_iff in H1. destruct H1 as [y0 [E0 Hy]].
        injection E0 as ->. apply in_map. exact Hy. }
      apply in_map_iff in H1. destruct H1 as [? [E _]]. discriminate. }
    assert (Hin : In (ts_ctx_to_col tc, lift1 (ts_eq_lhs q), lift1 (ts_eq_rhs q))
                     (kb_eqs (with_lits F Lall))).
    { change (kb_eqs (with_lits F Lall)) with
        (map col_eq_to_kb (col_eqs (inst_collage I))).
      unfold inst_collage, sch_collage. cbn [col_eqs].
      rewrite !map_app, !in_app_iff. left; right.
      rewrite map_map. apply in_map_iff. exists q. split; [reflexivity|].
      rewrite <- Hts. exact Hq. }
    assert (EQ : eqM (tm_subst sg (lift1 (ts_eq_lhs q))) (tm_subst sg (lift1 (ts_eq_rhs q)))).
    { exists Lall. split; [exact HLall|].
      eapply pv_subst; [|intros x s0 Hx; destruct Hx|exact Hm].
      eapply pv_ax; [exact Hin|exact Hdecl1|exact Tl|exact Tr]. }
    split; intro Ha.
    - pose proof (funM _ rho Hv HvT _ ty Hl a _ Ha SDl) as E1.
      apply (satM _ rho HvT _ ty Hr (tm_subst sg (lift1 (ts_eq_rhs q))) a SDr).
      eapply R3.eqL_trans; [apply R3.eqL_sym; exact EQ|apply R3.eqL_sym; exact E1].
    - pose proof (funM _ rho Hv HvT _ ty Hr a _ Ha SDr) as E1.
      apply (satM _ rho HvT _ ty Hl (tm_subst sg (lift1 (ts_eq_lhs q))) a SDl).
      eapply R3.eqL_trans; [exact EQ|apply R3.eqL_sym; exact E1].
  Qed.

  (* ---- eqsT_ok restricted to a sub-list of th2's equations ---- *)
  Definition eqsT_on (P : list (list (V * (Ty + En2)) * tm2 * tm2)) : Prop :=
    forall c l r ty rho a,
      In (c, l, r) P -> ctx_declared th2 c ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c l = Some (inl ty) ->
      sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c r = Some (inl ty) ->
      VAL rho c -> VALT rho c ->
      (dM rho l a <-> dM rho r a).

  Lemma ts_on : eqsT_on (map col_eq_to_kb (map ts_eq_to_col (ts_eqs (sch_ts (inst_sch J))))).
  Proof.
    intros c l r ty rho a Hin Hd Hl Hr Hv HvT.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [E Hq]].
    cbn in E. injection E as <- <- <-.
    exact (ts_part q Hq ty rho a Hd Hl Hr Hv HvT).
  Qed.

  (* ---- Part 3: the instance equations ---- *)
  Lemma hs_ty : forall (t : tm1) ty1,
    has_sort obj_test (ic_decls java_tys I) [] [] t (s_ty ty1) ->
    exists L, Forall lok1 L /\ ks1 (kb_syms (with_lits F L)) [] t = Some (inl ty1).
  Proof.
    intros t ty1 H. exists (term_objs t). split.
    - rewrite Forall_forall. intros p Hp.
      refine (LPA.lok_of_objP java_tys obj_test _ _ p _ _
                (LPA.hs_objs obj_test _ _ _ _ _ H p Hp)); reflexivity.
    - pose proof (Proofs.sigma_types_if_eqs.hs_ks (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
        (Fkd := Fk1d) (Attd := Att1d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
        (End := En1d) java_tys obj_test I (term_objs t) t (s_ty ty1) H
        (fun p Hp => Hp)) as K.
      exact (Proofs.map_trans_respects_tables.ksort_mono _ _
               (lk_vals (inst_collage I) (term_objs t)) [] t _ K).
  Qed.

  Lemma dM_closed : forall syms (t : tm2) s, ks2 syms [] t = Some s ->
    forall rho rho' a, dM rho t a -> dM rho' t a.
  Proof.
    intros syms t. revert t.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj Q) end.
    - intros x s H. cbn in H. discriminate.
    - intros f args IH s H rho rho' a Ha.
      apply R.denA_sym in Ha. apply R.denA_sym.
      destruct Ha as [xs [Hxs Hs]]. exists xs. split; [|exact Hs].
      apply ksort_sym_inv in H. destruct H as [ss [_ HF]]. clear - IH HF Hxs.
      revert ss xs HF Hxs.
      induction IH as [|u args Hu IH' IHl]; intros ss xs HF Hxs;
        inversion Hxs; subst; [constructor|].
      inversion HF; subst.
      constructor; [eapply Hu; eassumption|eapply IHl; eassumption].
    - intros a0 u IH s H rho rho' a Ha. cbn [R.denA] in Ha |- *.
      destruct Ha as [b [Hb Hab]]. exists b. split; [|exact Hab].
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [_ H2]].
      exact (IH _ H2 rho rho' b Hb).
    - intros k u IH s H rho rho' a Ha. cbn [R.denA] in Ha |- *.
      destruct Ha as [b [Hb Hab]]. exists b. split; [|exact Hab].
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [_ H2]].
      exact (IH _ H2 rho rho' b Hb).
    - intros g s H rho rho' a Ha. exact Ha.
    - intros g s H rho rho' a Ha. exact Ha.
    - intros o ty s H rho rho' a Ha. exact Ha.
  Qed.

  Lemma inst_on :
    (forall tau' (u : tm1) (u' : tm2),
       lit_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1 [] u (inl tau') ->
       map_trans_term Vd Fk1d Att1d M u = tr_ok u' ->
       dM (fun _ _ => False) u' u) ->
    eqsT_on (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))).
  Proof.
    intros HD c l r ty rho a Hin Hd Hl Hr Hv HvT.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q' [E Hq']].
    cbn in E. injection E as <- <- <-.
    destruct (HS.F2_in_r _ _ _ Heqs q' Hq') as [q [Hq [Tl Tr]]].
    pose proof Hiwf as W. destruct W as (_ & _ & _ & _ & W).
    destruct (W q Hq) as [s0 [Hsl Hsr]]. unfold ic_has_sort in Hsl, Hsr.
    destruct s0 as [ty1|e1].
    - destruct (hs_ty _ _ Hsl) as [La [HLa Ka]].
      destruct (hs_ty _ _ Hsr) as [Lb [HLb Kb]].
      assert (Dl : dM rho (ieq_lhs q') (ieq_lhs q)).
      { apply (dM_closed _ _ _ Hl (fun _ _ => False)).
        apply (HD ty1); [exists La; split; [exact HLa|exact Ka]|exact Tl]. }
      assert (Dr : dM rho (ieq_rhs q') (ieq_rhs q)).
      { apply (dM_closed _ _ _ Hr (fun _ _ => False)).
        apply (HD ty1); [exists Lb; split; [exact HLb|exact Kb]|exact Tr]. }
      assert (EQ : eqM (ieq_lhs q) (ieq_rhs q)).
      { exists (La ++ Lb). split; [apply Forall_app; split; assumption|].
        eapply pv_ax.
        - change (kb_eqs (with_lits F (La ++ Lb))) with
            (map col_eq_to_kb (col_eqs (inst_collage I))).
          apply in_map_iff. exists (inst_eq_to_col q). split; [reflexivity|].
          unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
          apply in_map. exact Hq.
        - intros x s1 Hx. destruct Hx.
        - unfold sort_of.
          exact (R3.ks_up F La (La ++ Lb) [] _ _ (incl_appl _ (incl_refl _)) Ka).
        - unfold sort_of.
          exact (R3.ks_up F Lb (La ++ Lb) [] _ _ (incl_appr _ (incl_refl _)) Kb). }
      split; intro Ha.
      + pose proof (funM _ rho Hv HvT _ ty Hl a _ Ha Dl) as E1.
        apply (satM _ rho HvT _ ty Hr (ieq_rhs q) a Dr).
        eapply R3.eqL_trans; [apply R3.eqL_sym; exact EQ|apply R3.eqL_sym; exact E1].
      + pose proof (funM _ rho Hv HvT _ ty Hr a _ Ha Dr) as E1.
        apply (satM _ rho HvT _ ty Hl (ieq_lhs q) a Dl).
        eapply R3.eqL_trans; [exact EQ|apply R3.eqL_sym; exact E1].
    - exfalso.
      pose proof (HS.hs_en (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fk1d := Fk1d)
        (Att1d := Att1d) (Gend := Gend) (Skd := Skd) (Objd := Objd) (En1d := En1d)
        java_tys obj_test I _ _ Hsl) as Ks.
      destruct (Proofs.sigma_pw_trans_prov.img_ex java_tys obj_test v M I J
                  Hwf Hsch Hg [] _ e1 (fun x s1 Hx => match Hx with end) Ks)
        as [e2 He2].
      destruct (Proofs.sigma_pw_trans_sort.trans_sort_main (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d) java_tys obj_test v M Hwf
                  I J Hsch HJ Hg _ _ _ Ks He2) as [u' [Tu' Ku']].
      rewrite Tl in Tu'. injection Tu' as <-.
      assert (Ku2 : ks2 (kb_syms th2) [] (ieq_lhs q') = Some (inr e2)).
      { refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ [] _ _ Ku').
        intros h e0 H0. cbn [with_lits kb_syms].
        rewrite Proofs.map_trans_respects_tables.lk_app, H0. reflexivity. }
      unfold sort_of in Hl. congruence.
  Qed.

  Lemma eqsT_of_parts :
    eqsT_on (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) ->
    eqsT_on (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))) ->
    R4.eqsT_ok (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
      (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d) (Gend := Gend)
      (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J L2.
  Proof.
    intros HS HI c l r ty rho a Hin Hd Hl Hr Hv HvT.
    change (kb_eqs th2) with (map col_eq_to_kb (col_eqs (inst_collage J))) in Hin.
    unfold inst_collage, sch_collage in Hin. cbn [col_eqs] in Hin.
    rewrite !map_app, !in_app_iff in Hin.
    destruct Hin as [[Hin|Hin]|Hin].
    - exact (HS c l r ty rho a Hin Hd Hl Hr Hv HvT).
    - exact (ts_on c l r ty rho a Hin Hd Hl Hr Hv HvT).
    - exact (HI c l r ty rho a Hin Hd Hl Hr Hv HvT).
  Qed.

End EQT.

(* ------------------------------------------------------------------ *)
(* Open part (named): the schema equations of th2, at type sorts.        *)
(* The typeside part is ts_on, the instance part inst_on (above).       *)
(* ------------------------------------------------------------------ *)
Definition refl8_eqsT_sch : Prop :=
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
       eqsT_on (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
         (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
         (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
         (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
         java_tys obj_test fk_var M I J L2
         (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J))))).

Theorem refl4_eqsT_of_sch :
  R4.refl4_den -> refl8_eqsT_sch -> R4.refl4_eqsT.
Proof.
  intros HD HSc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  pose proof (HSc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as HSc'.
  pose proof (Proofs.sigma_pointwise_types_refl5.refl4_objJ_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as HoJ.
  cbv zeta in HSc', HoJ |- *.
  assert (HDen : forall tau' u u',
       lit_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d
         (col_theory (inst_collage I)) (lit_ok java_tys obj_test (inst_sch I)) [] u (inl tau') ->
       map_trans_term Vd F1d A1d M u = tr_ok u' ->
       R4.den_ok (Vd := Vd) (Tyd := Tyd) (Symd := Syd)
         (En1d := E1d) (Fk1d := F1d) (Att1d := A1d)
         (En2d := E2d) (Fk2d := F2d) (Att2d := A2d)
         (Gend := Gd) (Skd := Skd) (Objd := Od)
         java_tys obj_test fk_var M I (sgt_out_pres o) u u').
  { intros tau' u u' H1 H2.
    exact (HD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
      java_tys obj_test fk_var dv d fuel M I TI o tau' HS u u' H1 H2). }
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
  intros L2 HL2.
  assert (HL2' : Forall (lit_ok java_tys obj_test (inst_sch I)) L2).
  { rewrite Forall_forall in HL2 |- *. intros p Hp.
    exact (LPA.lok_ts java_tys obj_test (inst_sch J) (inst_sch I) p ETs (HL2 p Hp)). }
  exact (eqsT_of_parts (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
      (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
      (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I J L2
      Hws Hdopf Hiwf Hsch HJ Hg ETs HL2' HoJ (HSc' L2 HL2)
      (inst_on (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
        (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
        (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I J L2
        Hws Hwf Hdopf Hiwf Hsch HJ Hg Heqs HDen)).
Qed.

Print Assumptions refl4_eqsT_of_sch.
