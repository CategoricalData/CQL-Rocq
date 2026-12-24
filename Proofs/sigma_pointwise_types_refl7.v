(* Piece sigma-pointwise: refl6_DA, den_ok at attribute-headed
   closed terms, from the type-sorted lift lemma TLl
   (sigma_pointwise_types_tll.v). *)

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
From CqlCoq Require Proofs.sigma_pointwise_types_tll Proofs.base_term_type.
Module TL := Proofs.sigma_pointwise_types_tll.

Section DA7.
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
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).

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
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation LS := (lit_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F lok1 []).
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

  (* The sort of a substituted attribute image in the target schema. *)
  Lemma subst_sortD : forall x en (t : stm2) srt Lo,
    has_sort obj_test (dst_decls java_tys M) [] [(x, en)] t srt ->
    (forall p, In p (term_objs t) -> In p Lo) ->
    ksD Lo [(v, inr en)]
      (term_subst1 Vd x (t_var v) (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t))
      = Some (LPA.sconv srt).
  Proof.
    intros x en.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall srt Lo, has_sort obj_test (dst_decls java_tys M) [] [(x, en)] t srt ->
        (forall p, In p (term_objs t) -> In p Lo) ->
        ksD Lo [(v, inr en)]
          (term_subst1 Vd x (t_var v) (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t))
          = Some (LPA.sconv srt))
      _ _ _ _ _ _ _).
    - intros y srt Lo H _. apply hs_var1 in H. destruct H as [-> ->].
      cbn [sch_term_lift term_subst1].
      destruct (Vd x x) as [_|C]; [|exfalso; apply C; reflexivity].
      cbn [kb_sort ctx_lookup LPA.sconv]. destruct (Vd v v) as [_|C]; [reflexivity|].
      exfalso. apply C. reflexivity.
    - intros f args HF srt Lo H Ho.
      destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 LPA.sconv].
      apply (ksort_sym_intro _ _ _ _ (map inl dom)).
      + rewrite LPA.lkX by discriminate. unfold sch_theory. rewrite LPA.lk_symI.
        cbn [sch_collage col_sig]. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Symd _ _ _ H1). reflexivity.
      + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
        * inversion HF as [|? ? Ha _]; subst. apply (Ha _ _ Had).
          intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
        * apply IH; [inversion HF; assumption|].
          intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
    - intros a arg IH srt Lo H Ho.
      destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 LPA.sconv].
      apply (ksort_att_intro _ _ _ _ (inr en')).
      + rewrite LPA.lkX by discriminate. unfold sch_theory. rewrite LPA.lk_attI.
        cbn [sch_collage col_atts]. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Att2d _ _ _ H1). reflexivity.
      + exact (IH _ _ H2 Ho).
    - intros k arg IH srt Lo H Ho.
      destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 LPA.sconv].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite fkS. cbn in H1.
        rewrite (Proofs.base_term_type.maps_to_lookup Fk2d _ _ _ H1). reflexivity.
      + exact (IH _ _ H2 Ho).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt Lo H Ho. apply hs_obj_inv in H. subst srt.
      cbn [sch_term_lift term_subst1 LPA.sconv].
      apply ksort_obj_intro. unfold sch_theory. apply LPA.lkO_in.
      apply Ho. left. reflexivity.
  Qed.

  (* On entity-sorted closed J terms the two readings agree. *)
  Lemma DJ : forall (r : tm2) e rho (a : tm1),
    ks2 S2 [] r = Some (inr e) -> (dM rho r a <-> denM rho r a).
  Proof.
    intros r. induction r as [z|fs args|at0 u IH|k u IH|gg|gg|o ty];
      intros e rho a H.
    - cbn in H. discriminate.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      eapply j_no_sym. exact H.
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      eapply j_no_att. exact H.
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (j_fk_shape (V := V) J _ _ _ H1) as [e1 ->].
      cbn [R.denA den].
      split; intros [b [Hb Hf]]; exists b; (split; [|exact Hf]);
        apply (IH _ rho b H2); exact Hb.
    - cbn [R.denA den]. reflexivity.
    - exfalso. cbn [kb_sort] in H.
      destruct (symJ (h_sk gg) S2) as [[[|s1 ss] r0]|] eqn:E; try discriminate.
      injection H as ->. eapply j_no_sk. exact E.
    - exfalso. apply ksort_obj_inv in H. eapply j_no_obj. exact H.
  Qed.

  Lemma HAg7 {G' S' : Type} : forall a img0, map_att_img Att1d M a = Some img0 ->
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

  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation validM := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G tm1 elM (fun a b => PI a b)).

  Variable HTL : TL.TLs (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J.

  Lemma DA_sec : R6.DA (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
    (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
    (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M I J.
  Proof.
    intros a w ty u' Hls Htr.
    pose proof Hls as [L [HL Hs]].
    pose proof Hs as Hs1. unfold sort_of in Hs.
    destruct (ksort_att_inv _ _ _ _ _ Hs) as [s0 [Ha Hw]].
    pose proof Ha as Ha'.
    rewrite LPA.lkX in Ha by discriminate.
    rewrite LPA.lk_attI in Ha.
    change (col_atts (inst_collage I)) with (sch_atts (inst_sch I)) in Ha.
    rewrite Hsch in Ha.
    destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[e ty0]|] eqn:Ea;
      [|discriminate].
    injection Ha as E1 E2. subst s0 ty0.
    pose proof (ON.strip_en (inst_collage I) L w e Hw) as Hw0.
    destruct (att_step (En1d := En1d) (Hwf := Hwf) a e ty Ea)
      as [img0 [Himg [Hin [Hen Hhs]]]].
    destruct (trans_sort_main (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
                (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d)
                (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
                java_tys obj_test v M Hwf I J Hsch HJ Hg w e (ai_en img0) Hw0 Hen)
      as [r [Er Hr]].
    set (c2 := ai_en img0) in *.
    set (g := t_att a (t_var v) : stm1).
    set (g' := term_subst1 Vd (ai_var img0) (t_var v)
                 (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img0)) : stm2).
    assert (Etr0 : map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd Fk1d Att1d M g
                   = tr_ok g').
    { unfold g. cbn [map_trans_term]. rewrite Himg. reflexivity. }
    assert (Eu : u' = tm_subst (fun _ => r) (lift g')).
    { pose proof (PA.TRSc Vd Fk1d Att1d M (@HAg7 Gen Sk) w r Er g g' Etr0) as T.
      unfold g in T. cbn [sch_term_lift tm_subst] in T.
      rewrite T in Htr. injection Htr as <-. reflexivity. }
    subst u'. apply R.denA_subst.
    set (rho0 := fun (_ : V) (_ : tm1) => False).
    assert (Hv : validM rho0 []).
    { intros x e0 H. unfold sort_of in H. cbn in H. discriminate. }
    pose (NS := j_no_sym (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NA := j_no_att (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NK := j_no_sk (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NO := j_no_obj (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (GO := j_gen_ok (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fk1d := Fk1d)
                  (Att1d := Att1d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) M I J Hg).
    pose (FS := j_fk_shape (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (FT := j_fk_tot (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ).
    pose (FE := j_fk_el (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J Hsch HJ).
    pose (FF := j_fk_fun (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ).
    destruct (den_good (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fk2d) (Attd := Att2d)
                (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := En2d) G tm1 elM
                (fun a b => PI a b) GiM FiM NS NA NK NO GO FS FT FE FF
                rho0 [] Hv r c2 Hr) as [[a0 [Ha0 _]] [_ Hpair]].
    pose proof (PL.K1_proof (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
            (En1d := En1d) (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d)
            (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
            java_tys obj_test v M I Hwf HsS Hdopf Hiwf Hsch w e r rho0 a0 Hw0 Er Ha0) as Hk1.
    assert (Hb0 : ks1 S1 [] a0 = Some (inr e)).
    { destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk1)
        as [_ [s [E1 E2]]]. unfold sort_of in E1, E2. congruence. }
    set (Lo := term_objs (ai_term img0)).
    assert (HLo : Forall (lit_ok java_tys obj_test (map_dst M)) Lo).
    { apply Forall_forall. intros p Hp.
      apply (LPA.lok_of_objP java_tys obj_test (map_dst M) (dst_decls java_tys M) p);
        [reflexivity | reflexivity |].
      exact (LPA.hs_objs obj_test _ _ _ _ _ Hhs p Hp). }
    assert (HsD : ksD Lo [(v, inr c2)] g' = Some (inl ty))
      by exact (subst_sortD (ai_var img0) c2 (ai_term img0) (s_ty ty) Lo Hhs (fun p Hp => Hp)).
    assert (HfD : LSD [(v, inr c2)] g' (inl ty)).
    { exists Lo. split; [exact HLo | exact HsD]. }
    assert (Hcd : ctx_declared (TD Lo) [(v, inr c2)]).
    { assert (Hvv : LSD [(v, inr c2)] (t_var v) (inr c2)).
      { exists []. split; [constructor|]. unfold sort_of. apply PL.ks_var1. }
      assert (He : In e (sch_ens (map_src M))) by (eapply ens_of; eassumption).
      destruct (proj1 (Hdopf e c2 v _ _ He Hen Hvv))
        as (s1 & g1 & [_ [_ [h [_ [Lp [_ Hp]]]]]]).
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) as [Hcd _].
      exact Hcd. }
    assert (HL7 : LIFT e c2 g' (inl ty) (inl ty) g).
    { split; [|split; [reflexivity|]].
      - exists []. split; [constructor|]. unfold sort_of, g.
        apply (ksort_att_intro _ _ _ _ (inr e)).
        + rewrite LPA.lkX by discriminate. unfold sch_theory. rewrite LPA.lk_attI.
          cbn [sch_collage col_atts]. rewrite Ea. reflexivity.
        + apply PL.ks_var1.
      - exists g'. split; [exact Etr0|].
        exists Lo. split; [exact HLo|].
        apply pv_refl with (s := inl ty); [exact Hcd | unfold sort_of; exact HsD]. }
    set (rho := fun (_ : V) (b : tm1) => dM rho0 r b).
    assert (Hrho : rho v a0) by (exact (proj2 (DJ r c2 rho0 a0 Hr) Ha0)).
    assert (Hall : forall b, rho v b -> PI b a0).
    { intros b Hb. apply (proj1 (DJ r c2 rho0 b Hr)) in Hb. exact (Hpair b a0 Hb Ha0). }
    pose proof (HTL g' ty e c2 a0 rho (inl ty) g (t_att a w) HfD Hb0 Hen HL7 Hrho Hall)
      as Hiff.
    change (dM rho (lift g') (t_att a w)).
    apply (proj2 Hiff).
    change (eqM (t_att a w) (t_att a a0)).
    exists L. split; [exact HL|].
    apply pv_att with (s := inl ty).
    - apply PA.pv_lits. apply pv_symm. exact Hk1.
    - exact Hs1.
    - unfold sort_of. apply (ksort_att_intro _ _ _ _ (inr e)); [exact Ha'|].
      apply PA.ks_lits. exact Hb0.
  Qed.
End DA7.

Lemma refl6_DA_proof : R6.refl6_DA.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o HS.
  pose proof (TL.TLl_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dv d fuel M I TI o HS) as HTL.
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
  exact (DA_sec (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
    (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
    (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I (sgt_out_pres o)
    Hws Hwf Hdopf Hiwf Hsch HJ Hg HTL).
Qed.

Print Assumptions refl6_DA_proof.

(* With refl6_DA proved, refl4_den holds. *)
Theorem refl4_den_proof : R4.refl4_den.
Proof. exact (R6.refl4_den_of_DA refl6_DA_proof). Qed.

Print Assumptions refl4_den_proof.
