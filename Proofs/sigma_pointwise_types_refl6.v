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

(* ------------------------------------------------------------------ *)
(* Part A: den_ok for every closed type-sorted term, given it at         *)
(* attribute-headed terms (DA).                                         *)
(* ------------------------------------------------------------------ *)
Section D6.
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

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation LS := (lit_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1 []).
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

  (* OPEN (named, smaller): den_ok at attribute-headed closed terms. *)
  Definition DA : Prop :=
    forall (a : Att1) (w : tm1) ty (u' : tm2),
      LS (t_att a w) (inl ty) -> tr (t_att a w) = tr_ok u' ->
      dM (fun _ _ => False) u' (t_att a w).

  Lemma eqM_r : forall (a : tm1) ty, LS a (inl ty) -> eqM a a.
  Proof.
    intros a ty [L [HL Hs]]. exists L. split; [exact HL|].
    eapply pv_refl; [intros x s Hx; destruct Hx | exact Hs].
  Qed.

  Variable HDA : DA.

  Lemma den_all : forall (u : tm1) ty (u' : tm2),
    LS u (inl ty) -> tr u = tr_ok u' -> dM (fun _ _ => False) u' u.
  Proof.
    match goal with |- forall u, @?Q u =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj Q) end.
    - intros x ty u' [L [_ Hs]]. cbn in Hs. discriminate.
    - intros f args IH ty u' Hls Htr.
      rewrite PA.tr_symX in Htr.
      destruct (PA.trlG Vd Fk1d Att1d M args) as [rs|er] eqn:Etl; [|discriminate].
      injection Htr as <-.
      apply R.denA_sym. exists args. split; [|exact (eqM_r _ _ Hls)].
      destruct Hls as [L [HL Hs]]. unfold sort_of in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hf HA]].
      rewrite LPA.lkX in Hf by (intros o0 ty0; discriminate).
      rewrite LPA.lk_symI in Hf.
      destruct (assoc_lookup Symd f (sig_syms (col_sig (inst_collage I)))) as [[d c]|];
        [|discriminate].
      injection Hf as <- _.
      revert rs d HA Etl. induction IH as [|x args Hx _ IHl]; intros rs d HA Etl.
      + cbn in Etl. injection Etl as <-. constructor.
      + cbn [PA.trlG] in Etl.
        destruct (tr x) as [r|er] eqn:Ex; [|discriminate].
        destruct (PA.trlG Vd Fk1d Att1d M args) as [rs'|er] eqn:Etl'; [|discriminate].
        injection Etl as <-.
        destruct d as [|t0 d]; [inversion HA|]. cbn [map] in HA.
        inversion HA as [|? ? ? ? Hx0 HA']; subst.
        constructor.
        * apply (Hx t0 r); [exists L; split; [exact HL | exact Hx0] | first [exact Ex | reflexivity]].
        * exact (IHl rs' d HA' eq_refl).
    - intros a w _ ty u' Hls Htr. exact (HDA a w ty u' Hls Htr).
    - intros k w _ ty u' [L [_ Hs]] _. unfold sort_of in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hk _]].
      rewrite LPA.lkX in Hk by (intros o0 ty0; discriminate).
      rewrite ks_fk in Hk.
      destruct (assoc_lookup Fk1d k (col_fks (inst_collage I))) as [[e1 e2]|];
        discriminate.
    - intros g ty u' [L [_ Hs]] _. unfold sort_of in Hs.
      cbn [kb_sort] in Hs.
      rewrite LPA.lkX in Hs by (intros o0 ty0; discriminate).
      rewrite ks_gen in Hs.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))); cbn in Hs; discriminate.
    - intros s ty u' Hls Htr. cbn in Htr. injection Htr as <-.
      cbn [R.denA]. exact (eqM_r _ _ Hls).
    - intros o ty0 ty u' Hls Htr. cbn in Htr. injection Htr as <-.
      cbn [R.denA]. exact (eqM_r _ _ Hls).
  Qed.
End D6.

(* ------------------------------------------------------------------ *)
(* Global form of the open attribute case and the reduction            *)
(* refl4_den <- refl6_DA.                                              *)
(* ------------------------------------------------------------------ *)
Definition refl6_DA : Prop :=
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
    DA (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
       (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
       (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
       (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
       java_tys obj_test fk_var M I (sgt_out_pres o).

Theorem refl4_den_of_DA : refl6_DA -> R4.refl4_den.
Proof.
  intros HDA. unfold R4.refl4_den.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I TI o tau Hset u u' Hls Htr.
  unfold R4.den_ok.
  exact (den_all java_tys obj_test fk_var M I (sgt_out_pres o)
    (HDA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dv d fuel M I TI o Hset) u tau u' Hls Htr).
Qed.

Print Assumptions refl4_den_of_DA.
