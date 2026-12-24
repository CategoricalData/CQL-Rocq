(* Piece sigma-types-iff, gap G9 (gap_conserv), part 8: gap_conserv. *)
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
  Proofs.sigma_types_if_g9m4 Proofs.sigma_pointwise_types_refl8
  Proofs.sigma_types_if_g9m5 Proofs.sigma_types_if_g9m6 Proofs.sigma_pw_trans_prov
  Proofs.sigma_types_if_g9m7 Proofs.sigma_types_if_g6.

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


Module M7 := Proofs.sigma_types_if_g9m7.

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

(* ------------------------------------------------------------------ *)
(* G9.                                                                 *)
(* ------------------------------------------------------------------ *)
Lemma gap_conserv_proof : Proofs.sigma_types_if.gap_conserv.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv dI dJ M I fuelI fuelJ TI AI o Hset Hiwf Hsch Hrun HC.
  destruct Hset as (Hws1 & Hws2 & Hwf & Hre & Hts & _ & _).
  destruct Hrun as (_ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  assert (HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M))).
  { intros g en Hin. destruct Hiwf as (_ & _ & H3 & _ & _).
    rewrite <- Hsch. exact (H3 g en Hin). }
  assert (HME : forall e c2, map_en_img E1d M e = Some c2 -> In c2 (sch_ens (map_dst M))).
  { intros e c2 He. pose proof Hwf as W. destruct W as (_ & _ & _ & W4 & _).
    apply (W4 e c2). apply maps_to_in. apply (lk_some E1d). exact He. }
  assert (HA0 : forall a img, map_att_img A1d M a = Some img ->
    forall (R : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj)
           (sg : V -> term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj),
    tm_subst sg (term_subst1 Vd (ai_var img) R
      (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img)))
    = term_subst1 Vd (ai_var img) (tm_subst sg R)
        (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img))).
  { intros a img Ea R sg.
    pose proof Hwf as W. destruct W as [_ [_ [_ [_ [_ [W6 _]]]]]].
    assert (Hin : In (a, img) (map_atts M))
      by (apply maps_to_in; apply (lk_some A1d); exact Ea).
    destruct (W6 a img Hin) as [en' [ty' [_ [_ H3]]]].
    exact (Proofs.sigma_pointwise_types_pa.subst_comm_lift Vd obj_test _ sg _ _ R _ _ H3). }
  unfold Proofs.sigma_types_if.gap_conserv_at. cbv zeta.
  intros t t' u u' tau Hs Hs' Htr Htr' [l2 Hpv].
  set (J := sgt_out_pres o) in *.
  assert (Hts2 : sch_ts (inst_sch J) = sch_ts (inst_sch I)).
  { rewrite HJ, Hsch. symmetry. exact Hts. }
  destruct (Proofs.sigma_types_if_g6.sort_tr Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test
              fk_var M I o Hwf Hts Hsch HJ Hsk Hg t tau Hs) as [u0 [Hu0 Hus]].
  rewrite Htr in Hu0. injection Hu0 as <-.
  destruct (Proofs.sigma_types_if_g6.sort_tr Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test
              fk_var M I o Hwf Hts Hsch HJ Hsk Hg t' tau Hs') as [u1 [Hu1 Hus']].
  rewrite Htr' in Hu1. injection Hu1 as <-.
  set (L2 := l2 ++ term_objs u ++ term_objs u').
  assert (Ku : kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d
                 (kb_syms (with_lits (col_to_kb (inst_collage J)) L2)) [] u
               = Some (inl tau)).
  { unfold vals_sort, sort_of in Hus. eapply ksort_mono; [|exact Hus].
    exact (vl_syms (inst_collage J) (term_objs u) L2 ltac:(unfold L2; incl_tac)). }
  assert (Ku' : kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d
                 (kb_syms (with_lits (col_to_kb (inst_collage J)) L2)) [] u'
               = Some (inl tau)).
  { unfold vals_sort, sort_of in Hus'. eapply ksort_mono; [|exact Hus'].
    exact (vl_syms (inst_collage J) (term_objs u') L2 ltac:(unfold L2; incl_tac)). }
  assert (Kt : kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d
                 (kb_syms (with_lits (col_to_kb (inst_collage I)) (term_objs t))) [] t
               = Some (inl tau)).
  { unfold vals_sort, sort_of in Hs. eapply ksort_mono; [|exact Hs].
    exact (vl_syms (inst_collage I) (term_objs t) (term_objs t) (incl_refl _)). }
  assert (Kt' : kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d
                 (kb_syms (with_lits (col_to_kb (inst_collage I)) (term_objs t'))) [] t'
               = Some (inl tau)).
  { unfold vals_sort, sort_of in Hs'. eapply ksort_mono; [|exact Hs'].
    exact (vl_syms (inst_collage I) (term_objs t') (term_objs t') (incl_refl _)). }
  pose proof (pv_vl (inst_collage J) l2 L2 ltac:(unfold L2; incl_tac) [] u u' Hpv) as Hpv2.
  destruct (M7.FINAL fk_var M I Hsch HGE HC J HJ Hg L2 Hts2 Hsk HME java_tys obj_test
              Hwf HA0 Hiwf Heqs t t' u u' tau Kt Kt' Htr Htr' Ku Ku' Hpv2)
    as [L [_ P]].
  exists L. exact (pv_lv (inst_collage I) L [] t t' P).
Qed.

Print Assumptions gap_conserv_proof.
