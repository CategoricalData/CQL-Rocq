(* Helper for piece sigma-pointwise: the type-sorted
   lift lemma TLl. A type-sorted target schema term f at (v: M(c)) is read
   in the intended model at rho (rho v the class of b0: c) as the class of
   b0 put into any lift g of f. Used for refl6_DA (refl7.v). *)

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
From CqlCoq Require Proofs.sigma_pointwise_types_refl6.
Module R6 := Proofs.sigma_pointwise_types_refl6.
Module M1 := Proofs.sigma_pw_reflect_m1.

Section TLS.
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

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation img := (map_en_img En1d M).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation LSD c f s :=
    (lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
       (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c f s).
  Local Notation LIFT c c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       c c2 v f s2 s1 g).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation eqM := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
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

  (* The type-sorted lift lemma (section form). *)
  Definition TLs : Prop :=
    forall (f : stm2) ty s0 c2 (b0 : tm1) (rho : V -> tm1 -> Prop) s1 (g : stm1)
           (a : tm1),
      LSD [(v, inr c2)] f (inl ty) ->
      ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
      LIFT s0 c2 f (inl ty) s1 g ->
      rho v b0 -> (forall b, rho v b -> PI b b0) ->
      (dM rho (lift f) a <-> eqM a (tm_subst (fun _ => b0) (lift g))).
End TLS.

(* The type-sorted lift lemma, global form, under pw_setting with the
   model's variable fk_var and J the Sigma presentation. *)
Definition TLl : Prop :=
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
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    TLs (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
       (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
       (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
       (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
       java_tys obj_test fk_var M I (sgt_out_pres o).

(* ------------------------------------------------------------------ *)
(* Proof of TLl.                                                        *)
(* ------------------------------------------------------------------ *)
From CqlCoq Require Proofs.base_term_type.

Section TSC.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.

  Lemma tsub_comp' : forall (s1 s2 : V -> term V Ty Sym Fk Att Gen Sk Obj) t,
    tm_subst s1 (tm_subst s2 t) = tm_subst (fun x => tm_subst s1 (s2 x)) t.
  Proof.
    intros s1 s2.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => tm_subst s1 (tm_subst s2 t) = tm_subst (fun x => tm_subst s1 (s2 x)) t)
      _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. rewrite !PA.tm_subst_symG, map_map. f_equal.
      apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros g. reflexivity.
    - intros g. reflexivity.
    - intros o ty. reflexivity.
  Qed.
End TSC.

Section TLP.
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
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable HoJ : forall p, In p (col_objs (inst_collage J)) ->
    lit_ok java_tys obj_test (inst_sch I) p.

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation img := (map_en_img En1d M).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation TD L := (with_lits (sch_theory (map_dst M)) L).
  Local Notation ksD L c t :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (kb_syms (TD L)) c t).
  Local Notation ksS L c t :=
    (kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d
       (kb_syms (with_lits (sch_theory (map_src M)) L)) c t).
  Local Notation PD L c a b :=
    (provable Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD L) c a b).
  Local Notation LSD c f s :=
    (lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
       (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c f s).
  Local Notation LIFT c c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       c c2 v f s2 s1 g).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Notation Sb b t := (tm_subst (fun _ : V => b) (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation eqM := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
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
  Local Abbreviation denM := (den tm1 GiM FiM).

  Lemma comp_lift : forall (b : tm1) (h : stm1) (t : stm1),
    Sb b (tm_subst (fun _ => h) t) = tm_subst (fun _ => Sb b h) (lift t).
  Proof.
    intros b h t. rewrite Proofs.delta_inst_provable.lift_subst, tsub_comp'.
    reflexivity.
  Qed.

  Lemma ens1 : forall (b : tm1) s, ks1 S1 [] b = Some (inr s) ->
    In s (sch_ens (map_src M)).
  Proof. intros b s H. eapply ens_of; eassumption. Qed.

  Lemma PIr : forall (a : tm1) s, ks1 S1 [] a = Some s -> PI a a.
  Proof.
    intros a s H. apply pv_refl with (s := s); [intros x s' Hx; destruct Hx | exact H].
  Qed.

  Lemma Hcd0 : forall (b : tm1) s0 c2 L, ks1 S1 [] b = Some (inr s0) -> img s0 = Some c2 ->
    ctx_declared (TD L) [(v, inr c2)].
  Proof.
    intros b s0 c2 L Hb Hi.
    assert (Hv : LSD [(v, inr c2)] (t_var v) (inr c2)).
    { exists []. split; [constructor|]. unfold sort_of. apply PL.ks_var1. }
    destruct (proj1 (Hdopf s0 c2 v _ _ (ens1 _ _ Hb) Hi Hv))
      as (s1 & g & [_ [_ [h [_ [Lp [_ Hp]]]]]]).
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) as [Hcd _].
    exact Hcd.
  Qed.

  Lemma HAg {G' S' : Type} : forall a img0, map_att_img Att1d M a = Some img0 ->
    forall (R : term V Ty Sym Fk2 Att2 G' S' Obj) sg,
    tm_subst sg (term_subst1 Vd (ai_var img0) R (sch_term_lift (ai_term img0)))
    = term_subst1 Vd (ai_var img0) (tm_subst sg R) (sch_term_lift (ai_term img0)).
  Proof.
    intros a img0 Ea R sg.
    assert (Hin : In (a, img0) (map_atts M))
      by (apply Proofs.base_term_type.maps_to_in;
          apply (Proofs.base_term_type.lk_some Att1d); exact Ea).
    destruct Hwf as [_ [_ [_ [_ [_ [W6 _]]]]]].
    destruct (W6 a img0 Hin) as [en' [ty' [_ [_ H3]]]].
    exact (PA.subst_comm_lift Vd obj_test _ sg _ _ R _ _ H3).
  Qed.

  (* Two lifts of a sorted target term at provably equal b, b'. *)
  Lemma LU : forall (f : stm2) s2 s0 c2 ty (g g' : stm1) (b b' : tm1),
    LSD [(v, inr c2)] f s2 ->
    ks1 S1 [] b = Some (inr s0) -> img s0 = Some c2 ->
    LIFT s0 c2 f s2 (inl ty) g -> LIFT s0 c2 f s2 (inl ty) g' -> PI b b' ->
    eqM (Sb b g) (Sb b' g').
  Proof.
    intros f s2 s0 c2 ty g g' b b' Hf Hb Hi Hl Hl' Hbb.
    destruct (proj2 (Hdopf s0 c2 v _ _ (ens1 _ _ Hb) Hi Hf) _ _ _ _ Hl Hl')
      as [_ [L3 [HL3 HP]]].
    exists L3. split; [rewrite Hsch; exact HL3|].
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
      exact (R4.mor_const _ _ _ Hm).
    - eapply (R4.cong_subst (with_lits F L3) [(v, inr s0)] b b').
      + apply PA.pv_lits. exact Hbb.
      + exact Hm.
      + exact Hs'.
  Qed.

  Lemma elS : forall L (g : stm1) ty (b : tm1) s0,
    Forall (lit_ok java_tys obj_test (map_src M)) L ->
    ksS L [(v, inr s0)] g = Some (inl ty) -> ks1 S1 [] b = Some (inr s0) ->
    eqM (Sb b g) (Sb b g).
  Proof.
    intros L g ty b s0 HL Hs Hb.
    apply (R4.eqM_refl java_tys obj_test I ty).
    exists L. split; [rewrite Hsch; exact HL|].
    pose proof (PA.SORTall (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L g _ _ Hs) as Hs'.
    eapply (R4.sort_const (with_lits F L) [(v, inr s0)] b).
    - intros y s' Hy. unfold sort_of in Hy. apply lookup1 in Hy.
      destruct Hy as [_ ->]. unfold sort_of. apply PA.ks_lits. exact Hb.
    - exact Hs'.
  Qed.

  (* On entity-sorted target terms the two readings agree. *)
  Lemma DE : forall (f : stm2) L c e rho (a : tm1),
    ksD L c f = Some (inr e) -> (dM rho (lift f) a <-> denM rho (lift f) a).
  Proof.
    intros f. induction f as [z|fs args|at0 u IH|k u IH|gg|gg|o ty];
      intros L c e rho a H;
      destruct (ent_cases (map_dst M) L _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - cbn [col_sch_lift R.denA den]. reflexivity.
    - injection E as <- <-. cbn [col_sch_lift R.denA den].
      split; intros [b [Hb Hf]]; exists b; (split; [|exact Hf]);
        apply (IH _ _ _ rho b H1); exact Hb.
  Qed.

  (* Entity-sorted target terms have a value. *)
  Lemma NE : forall (f : stm2) L e rho (b0 : tm1) s0 c2,
    ksD L [(v, inr c2)] f = Some (inr e) -> rho v b0 ->
    ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
    exists b, denM rho (lift f) b /\ exists s, ks1 S1 [] b = Some (inr s) /\ img s = Some e.
  Proof.
    intros f. induction f as [z|fs args|at0 u IH|k u IH|gg|gg|o ty];
      intros L e rho b0 s0 c2 H Hr Hb Hi;
      destruct (ent_cases (map_dst M) L _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - apply lookup1 in H. destruct H as [-> E2]. injection E2 as ->.
      exists b0. split; [cbn [col_sch_lift den]; exact Hr | exists s0; split; assumption].
    - injection E as <- <-.
      destruct (IH _ _ _ _ _ _ H1 Hr Hb Hi) as [b [Hdb Heb]].
      assert (Hk : symJ (h_fk k) S2 = Some ([inr e1], inr e)).
      { rewrite ks_fk, (PA.Lfks (Gen := Gen) (Sk := Sk) (map_dst M) J HJ).
        unfold sch_collage. cbn [col_fks]. rewrite H2. reflexivity. }
      destruct (j_fk_tot java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ k e1 e b Hk Heb)
        as [a [Ha1 Ha2]].
      exists a. split; [cbn [col_sch_lift den]; exists b; split; assumption | exact Ha2].
  Qed.

  Definition Qf (f : stm2) : Prop :=
    forall ty s0 c2 (b0 : tm1) (rho : V -> tm1 -> Prop) (g : stm1),
      LSD [(v, inr c2)] f (inl ty) ->
      ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
      LIFT s0 c2 f (inl ty) (inl ty) g ->
      rho v b0 -> (forall b, rho v b -> PI b b0) ->
      forall a, (dM rho (lift f) a <-> eqM a (Sb b0 g)).

  Lemma QG : forall (f : stm2) ty s0 c2 (b0 : tm1) rho (g G : stm1),
    LSD [(v, inr c2)] f (inl ty) -> ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
    LIFT s0 c2 f (inl ty) (inl ty) G -> LIFT s0 c2 f (inl ty) (inl ty) g ->
    (forall a, dM rho (lift f) a <-> eqM a (Sb b0 G)) ->
    forall a, (dM rho (lift f) a <-> eqM a (Sb b0 g)).
  Proof.
    intros f ty s0 c2 b0 rho g G Hf Hb Hi HG Hg H a.
    pose proof (LU f (inl ty) s0 c2 ty G g b0 b0 Hf Hb Hi HG Hg (PIr _ _ Hb)) as E.
    rewrite H. split; intro Ha.
    - eapply R3.eqL_trans; [exact Ha | exact E].
    - eapply R3.eqL_trans; [exact Ha | apply R3.eqL_sym; exact E].
  Qed.

  Lemma Q_var : forall z, Qf (t_var z).
  Proof.
    intros z ty s0 c2 b0 rho g [L [_ Hs]].
    unfold sort_of in Hs. apply lookup1 in Hs. destruct Hs as [_ E]. discriminate.
  Qed.

  Lemma Q_fk : forall k (u : stm2), Qf (t_fk k u).
  Proof.
    intros k u ty s0 c2 b0 rho g [L [_ Hs]].
    unfold sort_of in Hs. apply ksort_fk_inv in Hs. destruct Hs as [s3 [Hk _]].
    rewrite fkS in Hk.
    destruct (assoc_lookup Fk2d k (sch_fks (map_dst M))) as [[x y]|]; discriminate.
  Qed.

  Lemma Q_obj : forall o ty0, Qf (t_obj o ty0).
  Proof.
    intros o ty0 ty s0 c2 b0 rho g Hf Hb Hi Hg Hr HP.
    pose proof Hf as Hf'. destruct Hf' as [L2 [HL2 Hs]].
    pose proof Hs as Hs0.
    unfold sort_of in Hs. apply ksort_obj_inv in Hs. unfold sch_theory in Hs.
    apply LPA.lkO_out in Hs. destruct Hs as [Ee Hin].
    injection Ee as Ee. subst ty.
    assert (Hlo : lit_ok java_tys obj_test (map_src M) (o, ty0)).
    { destruct Hin as [Hin|Hin].
      - rewrite <- Hsch. apply HoJ. eapply PA.objs_in; [exact HJ | exact Hin].
      - rewrite Forall_forall in HL2.
        apply (LPA.lok_ts java_tys obj_test (map_dst M) (map_src M));
          [symmetry; exact Hts | exact (HL2 _ Hin)]. }
    assert (HG : LIFT s0 c2 (t_obj o ty0) (inl ty0) (inl ty0) (t_obj o ty0)).
    { split; [|split; [reflexivity|]].
      - exists [(o, ty0)]. split; [constructor; [exact Hlo|constructor]|].
        unfold sort_of. apply ksort_obj_intro. unfold sch_theory.
        apply LPA.lkO_in. left; reflexivity.
      - exists (t_obj o ty0). split; [reflexivity|].
        exists L2. split; [exact HL2|].
        apply pv_refl with (s := inl ty0); [exact (Hcd0 _ _ _ L2 Hb Hi) | exact Hs0]. }
    apply (QG _ ty0 s0 c2 b0 rho g _ Hf Hb Hi HG Hg).
    intros a. cbn [col_sch_lift R.denA tm_subst]. unfold R3.OiL. reflexivity.
  Qed.

  Lemma Q_att : forall at0 (f' : stm2), Qf (t_att at0 f').
  Proof.
    intros at0 f' ty s0 c2 b0 rho g Hf Hb Hi Hg Hr HP.
    pose proof Hf as Hf0. destruct Hf0 as [L2 [HL2 Hs]].
    unfold sort_of in Hs. apply ksort_att_inv in Hs. destruct Hs as [s3 [Hat Hs']].
    rewrite LPA.lkX in Hat by (intros o0 ty0; discriminate).
    unfold sch_theory in Hat. rewrite LPA.lk_attI in Hat.
    destruct (assoc_lookup Att2d at0
      (col_atts (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M))))
      as [[e1 ty1]|] eqn:Ea; [|discriminate].
    assert (E : s3 = inr e1 /\ ty1 = ty) by (injection Hat; intros; split; congruence).
    destruct E as [-> ->]. clear Hat.
    assert (Ha : symJ (h_att at0) S2 = Some ([inr e1], inl ty)).
    { rewrite LPA.lk_attI, (PA.Latts (Gen := Gen) (Sk := Sk) (map_dst M) J HJ), Ea.
      reflexivity. }
    assert (Hf' : LSD [(v, inr c2)] f' (inr e1)) by (exists L2; split; [exact HL2 | exact Hs']).
    destruct (proj1 (Hdopf s0 c2 v _ _ (ens1 _ _ Hb) Hi Hf')) as (s1' & g0 & Hl0).
    pose proof Hl0 as Hl0'.
    destruct Hl0' as [[La0 [HLa0 Hsg0]] [Hsi0 [h0 [Ht0 [La [HFa Hpa]]]]]].
    destruct s1' as [t1|x]; [unfold sort_img in Hsi0; discriminate|].
    assert (Hix : img x = Some e1).
    { unfold sort_img in Hsi0. destruct (map_en_img En1d M x) as [e'|];
        [injection Hsi0 as ->; reflexivity | discriminate]. }
    unfold sort_of in Hsg0.
    set (b1 := Sb b0 g0).
    assert (Hb1 : ks1 S1 [] b1 = Some (inr x)).
    { apply (sortT (Gend := Gend) (Skd := Skd) (map_src M) I Hsch La0 [(v, inr s0)] g0 x
               (fun _ => b0) [] Hsg0).
      intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
      exact Hb. }
    assert (Hex : exists s, ks1 S1 [] b1 = Some (inr s) /\ img s = Some e1)
      by (exists x; split; assumption).
    destruct (R4.Ai_tot java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ at0 e1 ty b1 Ha Hex)
      as [[xa HxA] _].
    pose proof HxA as HxA'.
    destruct HxA' as (sA & cA & tyA & gA & HbA & HiA & HaA & HlA & HeA).
    rewrite Hb1 in HbA. injection HbA as <-.
    rewrite Hix in HiA. injection HiA as <-.
    rewrite Ha in HaA. injection HaA as <-.
    assert (Afun : forall b b' x1 y1, PI b b' -> AiM at0 b x1 -> AiM at0 b' y1 -> eqM x1 y1).
    { intros. eapply (R4.Ai_fun java_tys obj_test v M I J); eassumption. }
    assert (Aresp : forall b b' x1, PI b b' -> AiM at0 b x1 -> AiM at0 b' x1).
    { intros. eapply (R4.Ai_resp java_tys obj_test v M I J); eassumption. }
    assert (Hcore : forall y, AiM at0 b1 y <-> eqM y (Sb b1 gA)).
    { intros y. split; intro Hy.
      - eapply R3.eqL_trans; [exact (Afun b1 b1 y xa (PIr _ _ Hb1) Hy HxA) | exact HeA].
      - apply (R4.Ai_sat java_tys obj_test v M I J at0 b1 xa y HxA).
        eapply R3.eqL_trans; [exact HeA | apply R3.eqL_sym; exact Hy]. }
    (* the composite lift *)
    pose proof HlA as HlA'.
    destruct HlA' as [[Lb0 [HLb0 HsgA]] [_ [hA [HtA [Lb [HFb HpA]]]]]].
    unfold sort_of in HsgA.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpa)
      as [_ [s6 [E3 E4]]].
    unfold sort_of in E3, E4.
    rewrite (ent_L (map_dst M) L2 La _ _ _ Hs') in E4. injection E4 as <-.
    assert (HG : LIFT s0 c2 (t_att at0 f') (inl ty) (inl ty) (tm_subst (fun _ => g0) gA)).
    { split; [|split; [reflexivity|]].
      - exists (La0 ++ Lb0). split; [apply Forall_app; split; assumption|].
        assert (HsgA' : kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d
          (kb_syms (with_lits (sch_theory (map_src M)) (La0 ++ Lb0))) [(v, inr x)] gA
          = Some (inl ty)).
        { eapply PL.ksL_mono; [|exact HsgA]. apply incl_appr, incl_refl. }
        assert (Hm : ctx_morphism Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d
          (with_lits (sch_theory (map_src M)) (La0 ++ Lb0)) [(v, inr s0)] [(v, inr x)]
          (fun _ => g0)).
        { intros z s Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
          destruct Hz as [_ ->]. exact (ent_L (map_src M) La0 (La0 ++ Lb0) _ _ _ Hsg0). }
        rewrite (sort_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (with_lits (sch_theory (map_src M)) (La0 ++ Lb0)) [(v, inr s0)] [(v, inr x)]
          (fun _ => g0) Hm gA); unfold sort_of; rewrite HsgA'; [reflexivity | discriminate].
      - exists (tm_subst (fun _ => h0) hA). split.
        + pose proof (PA.TRSc Vd Fk1d Att1d M (@HAg Empty_set Empty_set) g0 h0 Ht0 gA hA HtA)
            as T.
          rewrite sch_term_lift_id, col_sch_lift_id in T. exact T.
        + exists (La ++ Lb). split; [apply Forall_app; split; assumption|].
          assert (Hh0 : ksD (La ++ Lb) [(v, inr c2)] h0 = Some (inr e1))
            by exact (ent_L (map_dst M) La (La ++ Lb) _ _ _ E3).
          assert (Hmor : ctx_morphism Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
                    (TD (La ++ Lb)) [(v, inr c2)] [(v, inr e1)] (fun _ => h0)).
          { intros z s Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
            destruct Hz as [_ ->]. exact Hh0. }
          assert (Pb : PD (La ++ Lb) [(v, inr e1)] hA (t_att at0 (t_var v))).
          { eapply PL.pvL_mono; [|exact HpA]. apply incl_appr, incl_refl. }
          assert (Pa : PD (La ++ Lb) [(v, inr c2)] h0 f').
          { eapply PL.pvL_mono; [|exact Hpa]. apply incl_appl, incl_refl. }
          pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        [(v, inr c2)] [(v, inr e1)] hA (t_att at0 (t_var v))
                        (fun _ => h0) Pb (Hcd0 _ _ _ (La ++ Lb) Hb Hi) Hmor) as P1.
          cbn [tm_subst] in P1.
          eapply pv_trans; [exact P1|].
          apply pv_att with (s := inl ty); [exact Pa | |];
            unfold sort_of; apply (ksort_att_intro _ _ _ _ (inr e1));
            try (rewrite LPA.lkX by (intros o0 ty0; discriminate);
                 unfold sch_theory; rewrite LPA.lk_attI, Ea; reflexivity).
          * exact Hh0.
          * exact (ent_L (map_dst M) L2 (La ++ Lb) _ _ _ Hs'). }
    apply (QG _ ty s0 c2 b0 rho g _ Hf Hb Hi HG Hg).
    intros a. rewrite comp_lift. cbn [col_sch_lift R.denA]. split.
    - intros [b [Hdb HAb]].
      apply (DE f' L2 [(v, inr c2)] e1 rho b Hs') in Hdb.
      pose proof (PL.PL java_tys obj_test v M I HsS Hdopf Hiwf Hsch f' e1 s0 c2 b0 rho
                    (inr x) g0 b Hf' Hb Hi Hl0 HP Hdb) as Hbb.
      apply Hcore. eapply Aresp; [exact Hbb | exact HAb].
    - intro Ha0. destruct (NE f' L2 e1 rho b0 s0 c2 Hs' Hr Hb Hi) as [b [Hdb _]].
      pose proof (PL.PL java_tys obj_test v M I HsS Hdopf Hiwf Hsch f' e1 s0 c2 b0 rho
                    (inr x) g0 b Hf' Hb Hi Hl0 HP Hdb) as Hbb.
      exists b. split; [apply (DE f' L2 _ e1 rho b Hs'); exact Hdb|].
      eapply Aresp; [apply pv_symm; exact Hbb | apply Hcore; exact Ha0].
  Qed.

  Lemma F2c : forall {A B : Type} (R0 : A -> B -> Prop) x y l l',
    Forall2 R0 (x :: l) (y :: l') -> R0 x y /\ Forall2 R0 l l'.
  Proof. intros A B R0 x y l l' H. inversion H. split; assumption. Qed.

  Lemma Q_sym : forall h (args : list stm2), Forall Qf args -> Qf (t_sym h args).
  Proof.
    intros h args IH ty s0 c2 b0 rho g Hf Hb Hi Hg Hr HP.
    pose proof Hf as Hf0. destruct Hf0 as [L2 [HL2 Hs]].
    unfold sort_of in Hs. pose proof Hs as Hs2'.
    apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
    rewrite LPA.lkX in Hlk by (intros o0 ty0; discriminate).
    unfold sch_theory in Hlk. rewrite LPA.lk_symI in Hlk.
    unfold sch_collage in Hlk. cbn [col_sig] in Hlk.
    match type of Hlk with
    | context [assoc_lookup ?D ?x ?l] => destruct (assoc_lookup D x l) as [[d c]|] eqn:Eh
    end; [|discriminate].
    assert (E : ss = map inl d /\ c = ty) by (injection Hlk; intros; split; congruence).
    destruct E as [-> ->]. clear Hlk.
    (* lifts of the arguments *)
    assert (K : forall (args0 : list stm2) d0, Forall Qf args0 ->
      Forall2 (fun a x => ksD L2 [(v, inr c2)] a = Some x) args0 (map inl d0) ->
      exists gs ws Lg Lw,
        Forall (lit_ok java_tys obj_test (map_src M)) Lg /\
        Forall (lit_ok java_tys obj_test (map_dst M)) Lw /\
        PA.trlG Vd Fk1d Att1d M gs = inl ws /\
        Forall2 (fun gi s => ksS Lg [(v, inr s0)] gi = Some s) gs (map inl d0) /\
        Forall2 (fun w t => PD Lw [(v, inr c2)] w t) ws args0 /\
        Forall2 (fun w s => ksD Lw [(v, inr c2)] w = Some s) ws (map inl d0) /\
        Forall2 (fun arg gi => forall a, dM rho (lift arg) a <-> eqM a (Sb b0 gi)) args0 gs /\
        Forall (fun gi => eqM (Sb b0 gi) (Sb b0 gi)) gs).
    { intros args0. induction args0 as [|t0 args' IHa]; intros [|d0 d'] HQ HA;
        cbn [map] in HA.
      - exists [], [], [], []. repeat split; constructor.
      - inversion HA.
      - inversion HA.
      - apply F2c in HA. destruct HA as [Hh HA].
        pose proof (Forall_inv HQ) as Q0. pose proof (Forall_inv_tail HQ) as HQ'.
        assert (Ht0 : LSD [(v, inr c2)] t0 (inl d0))
          by (exists L2; split; [exact HL2 | exact Hh]).
        destruct (proj1 (Hdopf s0 c2 v _ _ (ens1 _ _ Hb) Hi Ht0)) as (s1 & g0 & Hl0).
        assert (Es1 : s1 = inl d0).
        { destruct Hl0 as [_ [Hsi _]]. destruct s1 as [t1|x1]; cbn in Hsi.
          - injection Hsi as ->. reflexivity.
          - destruct (map_en_img En1d M x1); discriminate. }
        subst s1.
        pose proof Hl0 as Hl0'.
        destruct Hl0' as [[Lg0 [HLg0 Hsg]] [_ [w0 [Htw [Lw0 [HFw Hpw]]]]]].
        unfold sort_of in Hsg.
        pose proof (Q0 d0 s0 c2 b0 rho g0 Ht0 Hb Hi Hl0 Hr HP) as Hiff.
        pose proof (elS Lg0 g0 d0 b0 s0 HLg0 Hsg Hb) as Hrefl.
        destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpw)
          as [_ [s7 [E5 E6]]].
        unfold sort_of in E5, E6.
        assert (Es7 : s7 = inl d0).
        { assert (X1 : ksD (Lw0 ++ L2) [(v, inr c2)] t0 = Some s7)
            by (eapply PL.ksL_mono; [|exact E6]; apply incl_appl, incl_refl).
          assert (X2 : ksD (Lw0 ++ L2) [(v, inr c2)] t0 = Some (inl d0))
            by (eapply PL.ksL_mono; [|exact Hh]; apply incl_appr, incl_refl).
          congruence. }
        subst s7.
        destruct (IHa d' HQ' HA)
          as (gs & ws & Lg & Lw & HLg & HLw & Htr & Fsg & Fpw & Fsw & Fiff & Frefl).
        exists (g0 :: gs), (w0 :: ws), (Lg0 ++ Lg), (Lw0 ++ Lw).
        split; [apply Forall_app; split; assumption|].
        split; [apply Forall_app; split; assumption|].
        split.
        { cbn [PA.trlG]. unfold trans_sch in Htw. rewrite Htw, Htr. reflexivity. }
        split.
        { cbn [map]. constructor.
          - eapply PL.ksL_mono; [|exact Hsg]. apply incl_appl, incl_refl.
          - revert Fsg. apply Forall2_impl. intros a0 b2 H0.
            eapply PL.ksL_mono; [|exact H0]. apply incl_appr, incl_refl. }
        split.
        { constructor.
          - eapply PL.pvL_mono; [|exact Hpw]. apply incl_appl, incl_refl.
          - revert Fpw. apply Forall2_impl. intros a0 b2 H0.
            eapply PL.pvL_mono; [|exact H0]. apply incl_appr, incl_refl. }
        split.
        { cbn [map]. constructor.
          - eapply PL.ksL_mono; [|exact E5]. apply incl_appl, incl_refl.
          - revert Fsw. apply Forall2_impl. intros a0 b2 H0.
            eapply PL.ksL_mono; [|exact H0]. apply incl_appr, incl_refl. }
        split; constructor; assumption. }
    destruct (K args d IH Hargs)
      as (gs & ws & Lg & Lw & HLg & HLw & Htr & Fsg & Fpw & Fsw & Fiff & Frefl).
    assert (HsG : ksS Lg [(v, inr s0)] (t_sym h gs) = Some (inl ty)).
    { apply (ksort_sym_intro _ _ _ _ (map inl d)); [|exact Fsg].
      rewrite LPA.lkX by (intros o0 ty0; discriminate).
      unfold sch_theory. rewrite LPA.lk_symI. unfold sch_collage. cbn [col_sig].
      rewrite Hts, Eh. reflexivity. }
    assert (HG : LIFT s0 c2 (t_sym h args) (inl ty) (inl ty) (t_sym h gs)).
    { split; [|split; [reflexivity|]].
      - exists Lg. split; [exact HLg | exact HsG].
      - exists (t_sym h ws). split.
        + unfold trans_sch. rewrite PA.tr_symX, Htr. reflexivity.
        + exists (L2 ++ Lw). split; [apply Forall_app; split; assumption|].
          assert (PA2 : forall ts us,
            Forall2 (fun w t => PD (L2 ++ Lw) [(v, inr c2)] w t) ts us ->
            provable_args Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD (L2 ++ Lw))
              [(v, inr c2)] ts us).
          { intros ts us H0. induction H0; [apply pa_nil | apply pa_cons; assumption]. }
          apply pv_sym with (s := inl ty).
          * exact (Hcd0 _ _ _ (L2 ++ Lw) Hb Hi).
          * apply PA2. revert Fpw. apply Forall2_impl. intros a0 b2 H0.
            eapply PL.pvL_mono; [|exact H0]. apply incl_appr, incl_refl.
          * unfold sort_of. apply (ksort_sym_intro _ _ _ _ (map inl d)).
            -- rewrite LPA.lkX by (intros o0 ty0; discriminate).
               unfold sch_theory. rewrite LPA.lk_symI. unfold sch_collage. cbn [col_sig].
               rewrite Eh. reflexivity.
            -- revert Fsw. apply Forall2_impl. intros a0 b2 H0.
               eapply PL.ksL_mono; [|exact H0]. apply incl_appr, incl_refl.
          * unfold sort_of. eapply PL.ksL_mono; [|exact Hs2']. apply incl_appl, incl_refl. }
    apply (QG _ ty s0 c2 b0 rho g _ Hf Hb Hi HG Hg).
    assert (ESG : Sb b0 (t_sym h gs) = t_sym h (map (fun gi => Sb b0 gi) gs)).
    { cbn [col_sch_lift]. rewrite PA.tm_subst_symG, map_map. reflexivity. }
    pose proof (elS Lg (t_sym h gs) ty b0 s0 HLg HsG Hb) as HrG.
    rewrite ESG in HrG.
    assert (Z : forall args0 gs0 xs0,
      Forall2 (fun arg gi => forall a, dM rho (lift arg) a <-> eqM a (Sb b0 gi)) args0 gs0 ->
      Forall2 (dM rho) (map (col_sch_lift (Gen := Gen) (Sk := Sk)) args0) xs0 ->
      Forall2 eqM xs0 (map (fun gi => Sb b0 gi) gs0)).
    { intros args0. induction args0 as [|t0 r IHr]; intros [|g1 gs0'] [|x0 xs0'] H1 H2;
        cbn [map] in *; try (inversion H1; fail); try (inversion H2; fail).
      - constructor.
      - apply F2c in H1. apply F2c in H2. destruct H1 as [H1 H1']. destruct H2 as [H2 H2'].
        constructor; [apply H1; exact H2 | exact (IHr _ _ H1' H2')]. }
    assert (Z2 : forall args0 gs0,
      Forall2 (fun arg gi => forall a, dM rho (lift arg) a <-> eqM a (Sb b0 gi)) args0 gs0 ->
      Forall (fun gi => eqM (Sb b0 gi) (Sb b0 gi)) gs0 ->
      Forall2 (dM rho) (map (col_sch_lift (Gen := Gen) (Sk := Sk)) args0)
        (map (fun gi => Sb b0 gi) gs0)).
    { intros args0 gs0 H1. induction H1 as [|t0 g1 r gs0' H1 _ IH1]; intros H2; cbn [map].
      - constructor.
      - constructor; [apply H1; exact (Forall_inv H2) | exact (IH1 (Forall_inv_tail H2))]. }
    intros a. rewrite ESG. cbn [col_sch_lift]. split; intro H.
    - apply R.denA_sym in H. destruct H as [xs [Hxs HSi]].
      eapply R3.SiL_fun; [exact (Z _ _ _ Fiff Hxs) | exact HSi | exact HrG].
    - apply R.denA_sym. exists (map (fun gi => Sb b0 gi) gs). split; [|exact H].
      exact (Z2 _ _ Fiff Frefl).
  Qed.

  Lemma TLm : forall f, Qf f.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      Qf _ _ _ _ _ _ _).
    - exact Q_var.
    - exact Q_sym.
    - intros a u _. exact (Q_att a u).
    - intros k u _. exact (Q_fk k u).
    - intros gg. destruct gg.
    - intros gg. destruct gg.
    - exact Q_obj.
  Qed.

  Lemma TLs_sec : TLs (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J.
  Proof.
    intros f ty s0 c2 b0 rho s1 g a Hf Hb Hi Hl Hr HP.
    assert (Es1 : s1 = inl ty).
    { destruct Hl as [_ [Hsi _]]. destruct s1 as [t1|x1]; cbn in Hsi.
      - injection Hsi as ->. reflexivity.
      - destruct (map_en_img En1d M x1); discriminate. }
    subst s1.
    exact (TLm f ty s0 c2 b0 rho g Hf Hb Hi Hl Hr HP a).
  Qed.
End TLP.

Lemma TLl_proof : TLl.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o HS.
  unfold TLs. intros f ty.
  pose proof (Proofs.sigma_pointwise_types_refl5.refl4_objJ_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o ty HS) as HoJ.
  cbv zeta in HoJ.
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
  exact (TLs_sec (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
    (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
    (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I (sgt_out_pres o)
    Hws Hts Hwf Hdopf Hiwf Hsch HJ HoJ f ty).
Qed.

Print Assumptions TLl_proof.
