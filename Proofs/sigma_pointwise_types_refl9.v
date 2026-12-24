(* Helper for piece sigma-pointwise:
   refl8_eqsT_sch (the type-sorted schema equations of J hold in the
   intended model), from the type-sorted lift lemma.
     TLs9 / TL9         copies of TLs / TLl of sigma_pointwise_types_tll.v
                        (same text), so TL9 is discharged by TLl_proof;
     unlift             a lifted schema term sorted in J's collage with
                        the values L2 is sorted in the target schema with
                        the values Lo (any sort);
     den_agree, ren     renaming the one variable of a schema equation to
                        fk_var keeps the denotation;
     LU                 two lifts of one arrow at one element are equal in
                        the model (copied from tll.v);
     sch_on             the schema part of eqsT_on, from TLs9;
     refl8_eqsT_sch_of_TL: TL9 -> refl8_eqsT_sch.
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
Module PL := Proofs.sigma_pw_reflect_pl.
From CqlCoq Require Proofs.sigma_pointwise_types_refl8.
Module R8 := Proofs.sigma_pointwise_types_refl8.

(* ------------------------------------------------------------------ *)
(* TLs9 / TL9: the same text as TLs / TLl of sigma_pointwise_types_tll. *)
(* ------------------------------------------------------------------ *)
Section TLS9.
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

  Definition TLs9 : Prop :=
    forall (f : stm2) ty s0 c2 (b0 : tm1) (rho : V -> tm1 -> Prop) s1 (g : stm1)
           (a : tm1),
      LSD [(v, inr c2)] f (inl ty) ->
      ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
      LIFT s0 c2 f (inl ty) s1 g ->
      rho v b0 -> (forall b, rho v b -> PI b b0) ->
      (dM rho (lift f) a <-> eqM a (tm_subst (fun _ => b0) (lift g))).
End TLS9.

Definition TL9 : Prop :=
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
    TLs9 (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
       (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
       (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
       (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
       java_tys obj_test fk_var M I (sgt_out_pres o).

(* ------------------------------------------------------------------ *)
(* Section P9: the schema part.                                         *)
(* ------------------------------------------------------------------ *)
Section P9.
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
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable HL2 : Forall (lit_ok java_tys obj_test (inst_sch J)) L2.
  Variable HoJ : forall p, In p (col_objs (inst_collage J)) ->
    lit_ok java_tys obj_test (inst_sch I) p.
  Variable HTL : TLs9 (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J.

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation img := (map_en_img En1d M).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation TD L := (with_lits (sch_theory (map_dst M)) L).
  Local Notation ksD L c t :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (kb_syms (TD L)) c t).
  Local Notation LSD c f s :=
    (lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
       (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c f s).
  Local Notation LIFT c c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       c c2 v f s2 s1 g).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Notation Sb b t := (tm_subst (fun _ : V => b) (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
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

  Local Abbreviation Lo := (col_objs (inst_collage J) ++ L2).

  Lemma Lo_ok : Forall (lit_ok java_tys obj_test (map_dst M)) Lo.
  Proof.
    apply Forall_app. split.
    - apply Forall_forall. intros p Hp.
      apply (LPA.lok_ts java_tys obj_test (inst_sch I) (map_dst M));
        [rewrite <- HJ; symmetry; exact Hts | exact (HoJ p Hp)].
    - rewrite <- HJ. exact HL2.
  Qed.

  (* A lifted schema term sorted in th2 is sorted in TD Lo. *)
  Lemma unlift : forall (t : stm2) c s,
    ks2 (kb_syms th2) c (lift t) = Some s -> ksD Lo c t = Some s.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall c s, ks2 (kb_syms th2) c (lift t) = Some s -> ksD Lo c t = Some s)
      _ _ _ _ _ _ _).
    - intros x c s H. exact H.
    - intros f args IH c s H. cbn [col_sch_lift] in H.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk HF]].
      rewrite LPA.lkX in Hlk by (intros o0 ty0; discriminate).
      rewrite LPA.lk_symI in Hlk.
      rewrite (PA.Lsig (Gen := Gen) (Sk := Sk) (map_dst M) J HJ) in Hlk.
      apply ksort_sym_intro with (ss := ss).
      + rewrite LPA.lkX by (intros o0 ty0; discriminate). unfold sch_theory.
        rewrite LPA.lk_symI. exact Hlk.
      + clear - IH HF. revert ss HF.
        induction IH as [|u args Hu IH' IHl]; intros ss HF; cbn [map] in HF;
          inversion HF; subst; constructor.
        * apply Hu. assumption.
        * apply IHl. assumption.
    - intros a u IH c s H. cbn [col_sch_lift] in H.
      apply ksort_att_inv in H. destruct H as [s1 [Hlk Hu]].
      rewrite LPA.lkX in Hlk by (intros o0 ty0; discriminate).
      rewrite LPA.lk_attI in Hlk.
      rewrite (PA.Latts (Gen := Gen) (Sk := Sk) (map_dst M) J HJ) in Hlk.
      apply (ksort_att_intro _ _ _ _ s1).
      + rewrite LPA.lkX by (intros o0 ty0; discriminate). unfold sch_theory.
        rewrite LPA.lk_attI. exact Hlk.
      + exact (IH _ _ Hu).
    - intros k u IH c s H. cbn [col_sch_lift] in H.
      apply ksort_fk_inv in H. destruct H as [s1 [Hlk Hu]].
      rewrite LPA.lkX in Hlk by (intros o0 ty0; discriminate).
      rewrite Proofs.sigma_pw_trans_sort.ks_fk in Hlk.
      rewrite (PA.Lfks (Gen := Gen) (Sk := Sk) (map_dst M) J HJ) in Hlk.
      apply (ksort_fk_intro _ _ _ _ s1).
      + rewrite LPA.lkX by (intros o0 ty0; discriminate). unfold sch_theory.
        rewrite Proofs.sigma_pw_trans_sort.ks_fk. exact Hlk.
      + exact (IH _ _ Hu).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty c s H. cbn [col_sch_lift] in H. apply ksort_obj_inv in H.
      destruct (LPA.lkO_out (inst_collage J) L2 o ty _ H) as [E Hin].
      injection E as ->.
      apply ksort_obj_intro. unfold sch_theory. apply LPA.lkO_in.
      apply in_app_iff. exact Hin.
  Qed.

  (* The denotation of a term sorted in a one-variable context only
     reads rho at that variable. *)
  Lemma den_agree : forall syms (t : tm2) x0 s0 s,
    ks2 syms [(x0, s0)] t = Some s ->
    forall rho rho' a, (forall b, rho x0 b <-> rho' x0 b) ->
      (dM rho t a <-> dM rho' t a).
  Proof.
    intros syms t. revert t.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj Q) end.
    - intros x x0 s0 s H rho rho' a Hr. apply lookup1 in H. destruct H as [-> _].
      cbn [R.denA]. apply Hr.
    - intros f args IH x0 s0 s H rho rho' a Hr. rewrite !R.denA_sym.
      apply ksort_sym_inv in H. destruct H as [ss [_ HF]].
      assert (HL : forall xs, Forall2 (dM rho) args xs <-> Forall2 (dM rho') args xs).
      { clear - IH HF Hr. revert ss HF.
        induction IH as [|u args Hu IH' IHl]; intros ss HF xs.
        - split; intro H0; inversion H0; constructor.
        - inversion HF as [|? ? ? ? Hu1 HF1]; subst.
          split; intro H0; inversion H0 as [|? ? ? ? Hd Hds]; subst; constructor.
          + exact (proj1 (Hu x0 s0 _ Hu1 rho rho' _ Hr) Hd).
          + exact (proj1 (IHl _ HF1 _) Hds).
          + exact (proj2 (Hu x0 s0 _ Hu1 rho rho' _ Hr) Hd).
          + exact (proj2 (IHl _ HF1 _) Hds). }
      split; intros [xs [H1 H2]]; exists xs; (split; [apply HL; exact H1 | exact H2]).
    - intros a0 u IH x0 s0 s H rho rho' a Hr. cbn [R.denA].
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [_ H2]].
      split; intros [b [Hb Hab]]; exists b; (split; [|exact Hab]);
        apply (IH x0 s0 s1 H2 rho rho' b Hr); exact Hb.
    - intros k u IH x0 s0 s H rho rho' a Hr. cbn [R.denA].
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [_ H2]].
      split; intros [b [Hb Hab]]; exists b; (split; [|exact Hab]);
        apply (IH x0 s0 s1 H2 rho rho' b Hr); exact Hb.
    - intros g x0 s0 s H rho rho' a Hr. cbn [R.denA]. reflexivity.
    - intros g x0 s0 s H rho rho' a Hr. cbn [R.denA]. reflexivity.
    - intros o ty x0 s0 s H rho rho' a Hr. cbn [R.denA]. reflexivity.
  Qed.

  Lemma ren : forall rho (t : stm2) a,
    dM rho (lift (tm_subst (fun _ => t_var v) t)) a <-> dM (fun _ => rho v) (lift t) a.
  Proof.
    intros rho t a. rewrite Proofs.delta_inst_provable.lift_subst, R.denA_subst.
    reflexivity.
  Qed.

  Lemma ren_sort : forall L (t : stm2) v' s0 s,
    ksD L [(v', s0)] t = Some s -> ksD L [(v, s0)] (tm_subst (fun _ => t_var v) t) = Some s.
  Proof.
    intros L t v' s0 s H.
    assert (Hm : ctx_morphism Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD L)
                   [(v, s0)] [(v', s0)] (fun _ => t_var v)).
    { intros z s1 Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
      destruct Hz as [_ ->]. apply PL.ks_var1. }
    pose proof (sort_subst V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
      Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD L) [(v, s0)] [(v', s0)]
      (fun _ => t_var v) Hm t) as E.
    unfold sort_of in E. rewrite E; [exact H | rewrite H; discriminate].
  Qed.

  Lemma ens1 : forall (b : tm1) s, ks1 S1 [] b = Some (inr s) ->
    In s (sch_ens (map_src M)).
  Proof. intros b s H. eapply ens_of; eassumption. Qed.

  Lemma PIr : forall (a : tm1) s, ks1 S1 [] a = Some s -> PI a a.
  Proof.
    intros a s H. apply pv_refl with (s := s); [intros x s' Hx; destruct Hx | exact H].
  Qed.

  (* Copied from sigma_pointwise_types_tll.v (LU). *)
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

  Lemma s1_ty : forall s0 c2 f ty s1 g, LIFT s0 c2 f (inl ty) s1 g -> s1 = inl ty.
  Proof.
    intros s0 c2 f ty s1 g [_ [Hsi _]].
    destruct s1 as [t1|x]; unfold sort_img in Hsi.
    - injection Hsi as ->. reflexivity.
    - destruct (map_en_img En1d M x); discriminate.
  Qed.

  Lemma sch_on :
    R8.eqsT_on (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
      (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d) (Gend := Gend)
      (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J L2
      (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))).
  Proof.
    intros c l r ty rho a Hin _ Hl Hr Hv _.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq Hq]].
    unfold col_eq_to_kb, sch_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    rewrite HJ in Hq.
    unfold sort_of in Hl, Hr.
    pose proof (unlift _ _ _ Hl) as Kl.
    pose proof (unlift _ _ _ Hr) as Kr.
    destruct (Hv (sch_eq_var q) (sch_eq_en q) ltac:(unfold sort_of; apply PL.ks_var1))
      as [[b0 [Hb0 Hel]] [_ Hpair]].
    destruct Hel as [s0 [Hs0 Hi0]].
    set (v' := sch_eq_var q) in *. set (c2 := sch_eq_en q) in *.
    set (fl := tm_subst (fun _ => t_var v) (sch_eq_lhs q) : stm2).
    set (fr := tm_subst (fun _ => t_var v) (sch_eq_rhs q) : stm2).
    assert (HFl : LSD [(v, inr c2)] fl (inl ty)).
    { exists Lo. split; [exact Lo_ok|]. unfold sort_of. exact (ren_sort _ _ _ _ _ Kl). }
    assert (HFr : LSD [(v, inr c2)] fr (inl ty)).
    { exists Lo. split; [exact Lo_ok|]. unfold sort_of. exact (ren_sort _ _ _ _ _ Kr). }
    pose proof (ens1 _ _ Hs0) as Hens.
    destruct (proj1 (Hdopf s0 c2 v fl (inl ty) Hens Hi0 HFl)) as (s1 & gl & Hll).
    destruct (proj1 (Hdopf s0 c2 v fr (inl ty) Hens Hi0 HFr)) as (s1r & gr & Hlr).
    set (rho' := fun _ : V => rho v').
    assert (Hrho : forall b, rho' v b -> PI b b0).
    { intros b Hb. exact (Hpair b b0 Hb Hb0). }
    pose proof (HTL fl ty s0 c2 b0 rho' s1 gl a HFl Hs0 Hi0 Hll Hb0 Hrho) as T1.
    pose proof (HTL fr ty s0 c2 b0 rho' s1r gr a HFr Hs0 Hi0 Hlr Hb0 Hrho) as T2.
    (* gr is also a lift of fl *)
    assert (Hlr' : LIFT s0 c2 fl (inl ty) s1r gr).
    { destruct Hlr as [HS [Hsi [g' [Ht [Lr [HFr' Hpr]]]]]].
      split; [exact HS|]. split; [exact Hsi|]. exists g'. split; [exact Ht|].
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpr)
        as [Hcd _].
      exists (Lr ++ Lo). split; [apply Forall_app; split; [exact HFr' | exact Lo_ok]|].
      eapply pv_trans; [eapply PL.pvL_mono; [apply incl_appl, incl_refl | exact Hpr]|].
      apply pv_symm. unfold fl, fr.
      apply pv_subst with (theta := [(v', inr c2)]).
      - apply pv_ax with (s := inl ty).
        + change (In ([(v', inr c2)], sch_eq_lhs q, sch_eq_rhs q)
            (map col_eq_to_kb (col_eqs (sch_collage (Gen := Empty_set) (Sk := Empty_set)
               (map_dst M))))).
          cbn [sch_collage col_eqs]. rewrite map_app. apply in_or_app. left.
          rewrite map_map. apply in_map_iff. exists q. split; [|exact Hq].
          unfold col_eq_to_kb, sch_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
          rewrite !col_sch_lift_id. reflexivity.
        + intros x s Hx. destruct Hx as [Ex|[]]. injection Ex as _ <-.
          exact (Hcd v (inr c2) (or_introl eq_refl)).
        + unfold sort_of.
          exact (PL.ksL_mono _ Lo (Lr ++ Lo) (incl_appr _ (incl_refl _)) _ _ _ Kl).
        + unfold sort_of.
          exact (PL.ksL_mono _ Lo (Lr ++ Lo) (incl_appr _ (incl_refl _)) _ _ _ Kr).
      - exact Hcd.
      - intros z s Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
        destruct Hz as [_ ->]. apply PL.ks_var1. }
    pose proof (s1_ty _ _ _ _ _ _ Hll) as E1. subst s1.
    pose proof (s1_ty _ _ _ _ _ _ Hlr) as E2. subst s1r.
    pose proof (LU fl (inl ty) s0 c2 ty gl gr b0 b0 HFl Hs0 Hi0 Hll Hlr' (PIr _ _ Hs0)) as E.
    assert (Dl : dM rho (lift (sch_eq_lhs q)) a <-> dM rho' (lift fl) a).
    { eapply iff_trans; [exact (den_agree _ _ _ _ _ Hl rho rho' a (fun b => iff_refl _))|].
      apply iff_sym. exact (ren rho' (sch_eq_lhs q) a). }
    assert (Dr : dM rho (lift (sch_eq_rhs q)) a <-> dM rho' (lift fr) a).
    { eapply iff_trans; [exact (den_agree _ _ _ _ _ Hr rho rho' a (fun b => iff_refl _))|].
      apply iff_sym. exact (ren rho' (sch_eq_rhs q) a). }
    rewrite Dl, Dr, T1, T2. split; intro H.
    - eapply R3.eqL_trans; [exact H | exact E].
    - eapply R3.eqL_trans; [exact H | apply R3.eqL_sym; exact E].
  Qed.
End P9.

Theorem refl8_eqsT_sch_of_TL : TL9 -> R8.refl8_eqsT_sch.
Proof.
  intros HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  pose proof (Proofs.sigma_pointwise_types_refl5.refl4_objJ_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as HoJ.
  pose proof (HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o HS) as HTL.
  cbv zeta in HoJ |- *.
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
  exact (sch_on (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
      (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
      (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I J L2
      Hws Hdopf Hiwf Hsch HJ ETs HL2 HoJ HTL).
Qed.

Print Assumptions refl8_eqsT_sch_of_TL.

From CqlCoq Require Proofs.sigma_pointwise_types_tll.

(* TL9 and TLl have the same text (TLs9 = TLs), so TLl_proof closes TL9. *)
Lemma refl8_eqsT_sch_proof : Proofs.sigma_pointwise_types_refl8.refl8_eqsT_sch.
Proof.
  apply refl8_eqsT_sch_of_TL.
  exact Proofs.sigma_pointwise_types_tll.TLl_proof.
Qed.

Print Assumptions refl8_eqsT_sch_proof.
