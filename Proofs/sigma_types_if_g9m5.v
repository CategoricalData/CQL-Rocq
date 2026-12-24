(* Piece sigma-types-iff, gap G9 (gap_conserv), part 5. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.base_decide_sound Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_types_if_g7 Proofs.sigma_pw_reflect_sem.
From CqlCoq Require Proofs.sigma_pointwise_types_onto Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pw_onto Proofs.sigma_pw_reflect_pl Proofs.sigma_types_if
  Proofs.sigma_types_if_g8 Proofs.sigma_pointwise_types_refl
  Proofs.sigma_pointwise_types_refl2 Proofs.sigma_pointwise_types_refl3
  Proofs.sigma_types_if_g9 Proofs.sigma_types_if_g9m1 Proofs.sigma_types_if_g9m2
  Proofs.sigma_types_if_g9m3 Proofs.sigma_pw_reflect_hs
  Proofs.sigma_types_if_g9m4 Proofs.sigma_pointwise_types_refl8.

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

Module R3 := Proofs.sigma_pointwise_types_refl3.
Module PA := Proofs.sigma_pointwise_types_pa.
Module G9 := Proofs.sigma_types_if_g9.
Module M1 := Proofs.sigma_types_if_g9m1.
Module M2 := Proofs.sigma_types_if_g9m2.
Module R2 := Proofs.sigma_pointwise_types_refl2.
Module LPA := Proofs.sigma_pointwise_types_lpa.

Module M3 := Proofs.sigma_types_if_g9m3.
Module HS := Proofs.sigma_pw_reflect_hs.
Module M4 := Proofs.sigma_types_if_g9m4.
Module R := Proofs.sigma_pointwise_types_refl.


Module R8 := Proofs.sigma_pointwise_types_refl8.

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section F2G.
  Context {A B : Type}.
  Lemma F2imp : forall (R R' : A -> B -> Prop) xs ys,
    (forall a b, R a b -> R' a b) -> Forall2 R xs ys -> Forall2 R' xs ys.
  Proof. intros R R' xs ys H K. induction K; constructor; auto. Qed.
  Lemma F2flip : forall (R : A -> B -> Prop) (R' : B -> A -> Prop) xs ys,
    (forall a b, R a b -> R' b a) -> Forall2 R xs ys -> Forall2 R' ys xs.
  Proof. intros R R' xs ys H K. induction K; constructor; auto. Qed.
  Lemma F2mapr : forall {C : Type} (R : A -> C -> Prop) (h : B -> C) xs ys,
    Forall2 (fun a b => R a (h b)) xs ys -> Forall2 R xs (map h ys).
  Proof. intros C R h xs ys K. induction K; constructor; auto. Qed.
End F2G.

Section Gen5.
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
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma objs_in : forall f (ss : list tm) s, In s ss ->
    incl (term_objs s) (term_objs (t_sym f ss)).
  Proof.
    intros f ss s Hs p Hp. cbn [term_objs]. apply in_flat_map. exists s. split; assumption.
  Qed.

  Lemma F2PA : forall th c ts us, Forall2 (PV th c) ts us ->
    provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End th c ts us.
  Proof. intros th c ts us H. induction H; constructor; assumption. Qed.

  Lemma pv_symc : forall th c f ts us s, Forall2 (PV th c) ts us -> ctx_declared th c ->
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th c (t_sym f ts) = Some s ->
    PV th c (t_sym f ts) (t_sym f us).
  Proof.
    intros th c f ts us s HF Hd Hs.
    apply pv_sym with (s := s); [exact Hd|exact (F2PA _ _ _ _ HF)|exact Hs|].
    unfold sort_of in *. apply ksort_sym_inv in Hs. destruct Hs as [ss [Hl HS]].
    apply (ksort_sym_intro _ _ _ _ ss); [exact Hl|]. clear Hl Hd.
    revert ss HS. induction HF as [|t u ts us Htu _ IH]; intros ss HS;
      inversion HS; subst; constructor.
    - destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htu)
        as [_ [s1 [E1 E2]]].
      unfold sort_of in E1, E2. congruence.
    - apply IH. assumption.
  Qed.

  Lemma pvl_merge : forall (C : collage V Ty En Sym Fk Att Gen Sk Obj) c ts us,
    Forall2 (fun t u => exists l, PV (col_to_kb (with_vals C l)) c t u) ts us ->
    exists l, Forall2 (PV (col_to_kb (with_vals C l)) c) ts us.
  Proof.
    intros C c ts us H. induction H as [|t u ts us [l1 H1] _ [l IH]].
    - exists []. constructor.
    - exists (l1 ++ l). constructor.
      + exact (pv_mono C l1 (l1 ++ l) ltac:(incl_tac) _ _ _ H1).
      + clear H1. induction IH as [|a b xs ys Hab _ IH2]; constructor;
          [exact (pv_mono C l (l1 ++ l) ltac:(incl_tac) _ _ _ Hab)|exact IH2].
  Qed.
End Gen5.

Section SchL.
  Context {V Ty En Sym Fk Att Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.
  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Notation thx Sc l := (col_to_kb (with_vals (sch_col (V := V) Sc) l)).

  Lemma SYMS : forall (Sc : schema V Ty En Sym Fk Att Obj) l c f d ty (ss : list stm),
    assoc_lookup Symd f (sig_syms (ts_sig (sch_ts Sc))) = Some (d, ty) ->
    Forall2 (fun s t => ksort (kb_syms (thx Sc (term_objs s))) c s = Some (inl t)) ss d ->
    incl (term_objs (t_sym f ss)) l ->
    ksort (kb_syms (thx Sc l)) c (t_sym f ss) = Some (inl ty).
  Proof.
    intros Sc l c f d ty ss Hf HF Hi.
    apply (ksort_sym_intro _ _ _ _ (map inl d)).
    - rewrite lk_sch_sym, Hf. reflexivity.
    - assert (Hs : forall s, In s ss -> incl (term_objs s) l)
        by (intros s Hs p Hp; apply Hi; exact (objs_in f ss s Hs p Hp)).
      clear Hi Hf. induction HF as [|s t ss d Hst _ IH]; cbn [map]; constructor.
      + eapply ks_wv_mono; [|exact Hst]. apply Hs. left; reflexivity.
      + apply IH. intros s' Hs'. apply Hs. right; exact Hs'.
  Qed.
End SchL.

Section Ty5.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {E1d  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {F1d  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {A1d  : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {E2d  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {F2d  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {A2d  : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gd   : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ttm := (term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj).
  Local Abbreviation AA := (tm1 + (Gen * stm2))%type.

  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.
  Variable HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M)).
  Variable HC : map_cartesian Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od M.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img E1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable L2 : list (Obj * Ty).
  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable Hsk : inst_sks J = inst_sks I.

  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation srt2 := (sort_of Vd Tyd Syd F2d A2d Gd Skd Od E2d th2).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elL := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elE := (@M2.elE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d Tyd Syd E2d F2d A2d Gd Od v M I).
  Local Abbreviation eqv := (@M2.eqv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Gi := (@M2.Gi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Fi := (@M2.Fi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation eqT := (@M3.eqT V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation elT := (@M3.elT V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Si := (@M3.Si V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Ki := (@M3.Ki V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Oi := (@M3.Oi V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Ai := (@M3.Ai V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation dA := (R.denA AA Gi Fi Si Ai Ki Oi).
  Local Abbreviation validE := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 AA elE eqv).
  Local Abbreviation VT := (@R2.validT2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 AA eqT elT).

  Ltac mfield := first
    [ assumption
    | solve [intros; eapply R3.e_no_sym; eassumption]
    | solve [intros; eapply R3.e_no_att; eassumption]
    | solve [intros; eapply R3.e_no_sk; eassumption]
    | solve [intros; eapply R3.e_no_obj; eassumption]
    | solve [intros; eapply M2.m_gen_ok; eassumption]
    | solve [intros; eapply M2.m_fk_shape; eassumption]
    | solve [intros; eapply M2.m_fk_tot; eassumption]
    | solve [intros; eapply M2.m_fk_el; eassumption]
    | solve [intros k0 e1 e2 b0 b1 a0 a1 ? ? ? ? ? ?;
             eapply M2.m_fk_fun with (b := b0) (b' := b1) (a := a0) (a' := a1); eassumption]
    | solve [intros; eapply R3.e_fk_ty; eassumption]
    | solve [intros; eapply R3.e_gen_ty; eassumption]
    | solve [intros; eapply R3.e_sym_args; eassumption]
    | solve [intros; eapply R3.e_att_shape; eassumption]
    | solve [intros; eapply M3.Si_fun; eassumption]
    | solve [intros; eapply M3.Ki_fun; eassumption]
    | solve [intros; eapply M3.Oi_fun; eassumption]
    | solve [intros at1 e0 ty1 b0 b1 x0 y0 ? ? ? ? ? ?;
             eapply M3.Ai_fun with (b := b0) (b' := b1) (x := x0) (y := y0); eassumption]
    | solve [intros; eapply M3.Si_sat; eassumption]
    | solve [intros; eapply M3.Ki_sat; eassumption]
    | solve [intros; eapply M3.Oi_sat; eassumption]
    | solve [intros; eapply M3.Ai_sat; eassumption]
    | solve [intros; eapply M3.Si_tot; eassumption]
    | solve [intros; eapply M3.Ki_tot; eassumption]
    | solve [intros; eapply M3.Oi_tot; eassumption]
    | solve [intros; eapply M3.Ai_tot; eassumption] ].

  Lemma FUN : forall c rho, validE rho c -> VT rho c ->
    forall t ty, srt2 c t = Some (inl ty) -> forall a b, dA rho t a -> dA rho t b -> eqT a b.
  Proof.
    intros c rho Hv HvT t ty Ht a b Ha Hb.
    eapply (R.funA th2 AA elE eqv Gi Fi); try exact Hv; try exact Ht; try exact Ha;
      try exact Hb; try mfield.
    intros x ty0 Hx. destruct (HvT x ty0 Hx) as [H1 [H2 _]]. split; assumption.
  Qed.

  Lemma SAT : forall c rho, VT rho c ->
    forall t ty, srt2 c t = Some (inl ty) -> forall a b, dA rho t a -> eqT a b -> dA rho t b.
  Proof.
    intros c rho HvT t ty Ht a b Ha Hab.
    eapply (R.satA th2 AA Gi Fi eqT Si Ai Ki Oi); try exact Ht; try exact Ha;
      try exact Hab; try mfield.
    intros x ty0 Hx. destruct (HvT x ty0 Hx) as [H1 [H2 _]]. split; assumption.
  Qed.

  Lemma TOT : forall c rho, validE rho c -> VT rho c ->
    forall t ty, srt2 c t = Some (inl ty) ->
    (exists a, dA rho t a) /\ (forall a, dA rho t a -> elT ty a).
  Proof.
    intros c rho Hv HvT t ty Ht.
    eapply (R2.totA2 th2 AA elE eqv Gi Fi); try exact Hv; try exact HvT; try exact Ht;
      try mfield.
  Qed.
  Local Notation lift1t t := (col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) t).
  Local Notation lift2t t := (col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := Gen) (Sk := Sk) t).

  Lemma eqLr : forall L u s, ks1 (kb_syms (with_lits F L)) [] u = Some s -> eqL u u.
  Proof.
    intros L u s Hu. exists L. split; [apply M1.all_true|].
    eapply pv_refl; [intros x s0 Hx; destruct Hx|exact Hu].
  Qed.

  (* A typeside term under a valuation sg picking members of rho denotes
     its own instance. *)
  Lemma SDT : forall L tc (sg : V -> tm1) rho,
    (forall x s, ks1 (kb_syms (with_lits F L)) (ts_ctx_to_col tc) (t_var x) = Some s ->
       rho x (inl (sg x))) ->
    ctx_morphism Vd Tyd Syd F1d A1d Gd Skd Od E1d (with_lits F L) []
      (ts_ctx_to_col tc) sg ->
    forall (t : ttm) s,
      ks1 (kb_syms (with_lits F L)) (ts_ctx_to_col tc) (lift1t t) = Some s ->
      dA rho (lift2t t) (inl (tm_subst sg (lift1t t))).
  Proof.
    intros L tc sg rho Hr Hm t. revert t.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
               Empty_set Empty_set Obj Q) end.
    - intros x s H. cbn [col_ts_lift tm_subst R.denA]. exact (Hr x s H).
    - intros f args IH s H.
      assert (Hs : ks1 (kb_syms (with_lits F L)) [] (tm_subst sg (lift1t (t_sym f args)))
                   = Some s).
      { pose proof (sort_subst V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          Vd Tyd Syd F1d A1d Gd Skd Od E1d (with_lits F L) []
          (ts_ctx_to_col tc) sg Hm (lift1t (t_sym f args))) as E.
        unfold sort_of in E. rewrite E; [exact H|rewrite H; discriminate]. }
      cbn [col_ts_lift] in H, Hs |- *. rewrite R.tsub_sym' in Hs |- *.
      apply R.denA_sym. exists (map inl (map (tm_subst sg) (map col_ts_lift args))). split.
      + apply ksort_sym_inv in H. destruct H as [ss [_ HF]]. clear - IH HF.
        revert ss HF.
        induction IH as [|u args Hu IH' IHl]; intros ss HF; cbn [map] in HF |- *.
        * constructor.
        * inversion HF; subst.
          constructor; [eapply Hu; eassumption|eapply IHl; eassumption].
      + exists (map (tm_subst sg) (map col_ts_lift args)),
          (t_sym f (map (tm_subst sg) (map col_ts_lift args))).
        split; [reflexivity|]. split; [reflexivity|].
        unfold R3.SiL. exact (eqLr L _ s Hs).
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros o ty0 s H. cbn [col_ts_lift tm_subst R.denA].
      exists (t_obj o ty0). split; [reflexivity|]. unfold R3.OiL.
      apply ksort_obj_inv in H.
      apply (eqLr L _ s). apply ksort_obj_intro. exact H.
  Qed.

  Local Abbreviation Lo := (col_objs (inst_collage J) ++ L2).

  (* The typeside equations hold in the model. *)
  Lemma TSP : forall q, In q (ts_eqs (sch_ts (inst_sch J))) ->
    forall ty rho a,
      ctx_declared th2 (ts_ctx_to_col (ts_eq_ctx q)) ->
      srt2 (ts_ctx_to_col (ts_eq_ctx q)) (lift2t (ts_eq_lhs q)) = Some (inl ty) ->
      srt2 (ts_ctx_to_col (ts_eq_ctx q)) (lift2t (ts_eq_rhs q)) = Some (inl ty) ->
      validE rho (ts_ctx_to_col (ts_eq_ctx q)) ->
      VT rho (ts_ctx_to_col (ts_eq_ctx q)) ->
      (dA rho (lift2t (ts_eq_lhs q)) a <-> dA rho (lift2t (ts_eq_rhs q)) a).
  Proof.
    intros q Hq ty rho a Hd Hl Hr Hv HvT.
    set (tc := ts_eq_ctx q) in *.
    assert (Hch : exists sg : V -> tm1, forall x,
      In x (map fst (ts_ctx_to_col (En := En2) tc)) ->
      forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
        rho x (inl (sg x)) /\ elL ty0 (sg x)).
    { apply (R8.choose_fin Vd (fun x => (t_var x : tm1)) (fun x b =>
        forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
          rho x (inl b) /\ elL ty0 b)).
      intros x _.
      destruct (ks2 (kb_syms th2) (ts_ctx_to_col (En := En2) tc) (t_var x))
        as [[ty0|e]|] eqn:E.
      - destruct (HvT x ty0 E) as [_ [_ [[b Hb] Hel]]].
        destruct b as [b|p]; [|exfalso; exact (Hel _ Hb)].
        exists b. intros ty1 E1. injection E1 as <-.
        split; [exact Hb|exact (Hel _ Hb)].
      - exists (t_var x). intros ty1 E1. discriminate.
      - exists (t_var x). intros ty1 E1. discriminate. }
    destruct Hch as [sg Hsg].
    assert (HLs : exists Ls, Forall (fun _ => True) Ls /\ forall x,
      In x (map fst (ts_ctx_to_col (En := En2) tc)) ->
      forall ty0, ks2 (kb_syms th2) (ts_ctx_to_col tc) (t_var x) = Some (inl ty0) ->
        ks1 (kb_syms (with_lits F Ls)) [] (sg x) = Some (inl ty0)).
    { apply (R8.lits_fin (fun _ => True) (fun L x =>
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
    destruct HLs as [Ls [_ HQ]].
    pose (Lall := Lo ++ Ls).
    assert (Hm : ctx_morphism Vd Tyd Syd F1d A1d Gd Skd Od E1d
                   (with_lits F Lall) [] (ts_ctx_to_col tc) sg).
    { intros x s Hx. unfold sort_of in Hx |- *.
      destruct (R8.var12 (Fk2d := F2d) (Att2d := A2d) (En2d := E2d) tc _ (kb_syms th2) x s Hx) as [ty0 [-> E]].
      apply (R3.ks_up F Ls Lall); [apply incl_appr, incl_refl|].
      exact (HQ x (R8.lookup_in2 _ _ _ _ E) ty0 E). }
    assert (Hrr : forall x s,
      ks1 (kb_syms (with_lits F Lall)) (ts_ctx_to_col tc) (t_var x) = Some s ->
      rho x (inl (sg x))).
    { intros x s Hx. destruct (R8.var12 (Fk2d := F2d) (Att2d := A2d) (En2d := E2d) tc _ (kb_syms th2) x s Hx) as [ty0 [-> E]].
      exact (proj1 (Hsg x (R8.lookup_in2 _ _ _ _ E) ty0 E)). }
    assert (Tl : ks1 (kb_syms (with_lits F Lall)) (ts_ctx_to_col tc)
                   (lift1t (ts_eq_lhs q)) = Some (inl ty)).
    { eapply R3.ks_up; [apply incl_appl, incl_refl|].
      exact (R8.TR I J L2 Hts tc (ts_eq_lhs q) ty Hl). }
    assert (Tr : ks1 (kb_syms (with_lits F Lall)) (ts_ctx_to_col tc)
                   (lift1t (ts_eq_rhs q)) = Some (inl ty)).
    { eapply R3.ks_up; [apply incl_appl, incl_refl|].
      exact (R8.TR I J L2 Hts tc (ts_eq_rhs q) ty Hr). }
    pose proof (SDT Lall tc sg rho Hrr Hm (ts_eq_lhs q) _ Tl) as SDl.
    pose proof (SDT Lall tc sg rho Hrr Hm (ts_eq_rhs q) _ Tr) as SDr.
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
    assert (Hin : In (ts_ctx_to_col tc, lift1t (ts_eq_lhs q), lift1t (ts_eq_rhs q))
                     (kb_eqs (with_lits F Lall))).
    { change (kb_eqs (with_lits F Lall)) with
        (map col_eq_to_kb (col_eqs (inst_collage I))).
      unfold inst_collage, sch_collage. cbn [col_eqs].
      rewrite !map_app, !in_app_iff. left; right.
      rewrite map_map. apply in_map_iff. exists q. split; [reflexivity|].
      rewrite <- Hts. exact Hq. }
    assert (EQ : eqT (inl (tm_subst sg (lift1t (ts_eq_lhs q))))
                     (inl (tm_subst sg (lift1t (ts_eq_rhs q))))).
    { exists Lall. split; [apply M1.all_true|].
      eapply pv_subst; [|intros x s0 Hx; destruct Hx|exact Hm].
      eapply pv_ax; [exact Hin|exact Hdecl1|exact Tl|exact Tr]. }
    split; intro Ha.
    - pose proof (FUN _ rho Hv HvT _ ty Hl a _ Ha SDl) as E1.
      apply (SAT _ rho HvT _ ty Hr (inl (tm_subst sg (lift1t (ts_eq_rhs q)))) a SDr).
      eapply M3.eqT_trans; [apply M3.eqT_sym; exact EQ|apply M3.eqT_sym; exact E1].
    - pose proof (FUN _ rho Hv HvT _ ty Hr a _ Ha SDr) as E1.
      apply (SAT _ rho HvT _ ty Hl (inl (tm_subst sg (lift1t (ts_eq_lhs q)))) a SDl).
      eapply M3.eqT_trans; [exact EQ|apply M3.eqT_sym; exact E1].
  Qed.
End Ty5.
