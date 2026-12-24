(* sd-natural (lits): counit square with literals declared.
   Port of Section CounitSquare of Proofs/sd_natural.v.  Uses G1L, G6L',
   plain G7, and for the type case the proved
   Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits_proof (G8L with a
   pu_sort_with hypothesis; G8L itself is its plain-sort corollary). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_decide_sound
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.base_mapping_eqs Spec.delta_inst
  Spec.sigma_tables Spec.sigma_trans Spec.delta_trans Spec.sd_unit
  Spec.sd_counit Spec.sd_natural.
From CqlCoq Require Proofs.sd_unit Proofs.sd_counit Proofs.sigma_trans
  Proofs.delta_functor Proofs.sd_gaps Proofs.sigma_tables
  Proofs.sigma_sat_presents Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.sigma_pointwise Proofs.base_talg Proofs.base_transform_id_comp
  Proofs.sigma_types_if_eqs Proofs.base_saturate_correct.
From CqlCoq Require Import Proofs.sd_base Proofs.sd_natural.
From CqlCoq Require Spec.sd_natural_lits Proofs.sd_nat_lits_gaps
  Proofs.sd_nat_lits_g6p Proofs.sd_nat_lits_bridge
  Proofs.sd_nat_lits_sq_iface Proofs.sd_univ_lits_fs_tail.

Set Warnings "-register-all".

Section CounitSquareL.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable PresS2_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk2 Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable PresJ1_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                   Gen1 Sk1 Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable fk_var : V.
  Variable dJ1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                   (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Variable fuelJ1 : nat.
  Variable dJ2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                   (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Variable fuelJ2 : nat.
  Variable o1 : Spec.base_diverge_guard.diverge_opts.
  Variable d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk1 Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk1 Att2) Obj).
  Variable fuel1 : nat.
  Variable o2 : Spec.base_diverge_guard.diverge_opts.
  Variable d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk2 Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk2 Att2) Obj).
  Variable fuel2 : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1
                 Gen2 Sk2 Obj.
  Variable JT1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj.
  Variable JA1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj.
  Variable JT2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj.
  Variable JA2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj.
  Variable k1 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen1 Sk1 Obj.
  Variable k2 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen2 Sk2 Obj.

  Variable Gdt : Proofs.sd_nat_lits_gaps.sdnl_gap_dt_finishes.
  Variable Gts : Proofs.sd_nat_lits_g6p.sdnl_gap_trans_sort_w.
  Variable Grs : Proofs.sd_gaps.sdg_reprT_sort.

  Variable HM : sdn_mapping_ok java_tys obj_test fk_var M.
  Variable HI1 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
                     (Spec.base_transform.tf_src h).
  Variable HI2 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
                     (Spec.base_transform.tf_dst h).
  Variable Hh : Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec En2_eq_dec h.
  Variable HdJ1 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec dJ1.
  Variable HdJ2 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec dJ2.
  Variable HT1 : Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec
                     Gen1_eq_dec dJ1 fuelJ1 (Spec.base_transform.tf_src h)
                   = Spec.base_saturate.run_ok JT1.
  Variable HA1 : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                     (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                     (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h))
                     JT1 = Spec.base_talg.ta_ok JA1.
  Variable HT2 : Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec
                     Gen2_eq_dec dJ2 fuelJ2 (Spec.base_transform.tf_dst h)
                   = Spec.base_saturate.run_ok JT2.
  Variable HA2 : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                     (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
                     (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h))
                     JT2 = Spec.base_talg.ta_ok JA2.
  Variable Hk1 : Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                     En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M
                     (Spec.base_transform.tf_src h) JT1 JA1
                   = Spec.sd_counit.sdr_ok k1.
  Variable Hk2 : Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                     En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M
                     (Spec.base_transform.tf_dst h) JT2 JA2
                   = Spec.sd_counit.sdr_ok k2.

  Local Abbreviation P1 := (Spec.base_transform.tf_src h).
  Local Abbreviation P2 := (Spec.base_transform.tf_dst h).
  Local Abbreviation D1 := (Spec.sd_counit.sdo_delta k1).
  Local Abbreviation D2 := (Spec.sd_counit.sdo_delta k2).
  Local Abbreviation K1 := (Spec.sd_counit.sdo_sigma k1).
  Local Abbreviation K2 := (Spec.sd_counit.sdo_sigma k2).

  Lemma sdn_cs_sp1 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec P1 JT1.
  Proof. exact (sdn_presents_of_saturate _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ1 HT1). Qed.

  Lemma sdn_cs_sp2 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec P2 JT2.
  Proof. exact (sdn_presents_of_saturate _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ2 HT2). Qed.

  (* delta_M(h) finishes (gap G1). *)
  Lemma sdn_cs_dh :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh.
  Proof.
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 _].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 _].
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    pose proof HA1 as A1'. rewrite Hs1 in A1'.
    pose proof HA2 as A2'. rewrite Hs2 in A2'.
    exact (Gdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var M h JT1 JA1 JT2 JA2
      (Spec.base_collage.inst_collage P1) (Spec.base_collage.inst_collage P2)
      D1 D2 HM Hs1 Hs2 sdn_cs_sp1 sdn_cs_sp2 Hh (or_introl eq_refl)
      (or_introl eq_refl) A1' A2' E1 E2).
  Qed.

  Section CounitDh.
  Variable dh : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj.
  Variable s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk1 Att2)
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk2 Att2) Obj.
  Variable Hd : Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh.
  Variable Hs : Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s.

  Lemma sdn_cs_ends :
    Spec.delta_trans.dto_src dh = D1 /\ Spec.delta_trans.dto_dst dh = D2 /\
    Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres D1 /\
    Spec.base_transform.tf_dst (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres D2 /\
    Spec.sigma_trans.sto_src s = K1 /\ Spec.sigma_trans.sto_dst s = K2 /\
    Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres K1 /\
    Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres K2.
  Proof.
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 [Q2 _]].
    destruct (sdn_dt_ends _ _ _ _ _ _ _ Hd) as [F1 [F2 [G1 G2]]].
    rewrite E1 in F1. injection F1 as F1.
    rewrite E2 in F2. injection F2 as F2.
    pose proof Hs as H. apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in H.
    destruct H as [S1 [S2 [Ets [Etd _]]]].
    rewrite G1, <- F1, Q1 in S1. injection S1 as S1.
    rewrite G2, <- F2, Q2 in S2. injection S2 as S2.
    rewrite <- S1 in Ets. rewrite <- S2 in Etd. rewrite <- F1 in G1.
    rewrite <- F2 in G2.
    repeat split; auto.
  Qed.

  (* One generator of sigma_M(delta_M(J1)): both ways round the square. *)
  Lemma sdn_cs_gen g e :
    In (g, e) (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres K1)) ->
    exists v w v' w',
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sigma_trans.sto_trans s) g = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        (Spec.sd_counit.sdo_trans k2) v = inl w /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k1) g = Some v' /\
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h v' = inl w' /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
        P2 [] w w'.
  Proof.
    intro Hg.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 [Q2 _]].
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) Obj_eq_dec
      o1 d1 fuel1 M _ _ Q1) as PP1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
      o2 d2 fuel2 M _ _ Q2) as PP2.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP1) as [Hn1 _].
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP2) as [Hn2 _].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ E1)
      as [EKg1 _].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M _ _ _ E2)
      as [EKg2 _].
    assert (Hg1 : In g (map fst (Spec.base_instance.inst_gens
                                   (Spec.sigma_tables.sgt_out_pres K1)))).
    { apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
    rewrite Hn1, EKg1 in Hg1.
    apply in_map_iff in Hg1. destruct Hg1 as [[g' e1] [Eg Hrow]].
    cbn [fst] in Eg. subst g'.
    pose proof (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                        Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                        M _ _ _ g e1 E1) Hrow) as [He1 [en2 [x [Hme [Hx Eg]]]]].
    subst g.
    assert (Hin1 : In ((e1, x), e1) (Spec.base_instance.inst_gens
                      (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
    { rewrite F1, EKg1. exact Hrow. }
    destruct (sdn_dt_gen_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
      as [r0 [bt [x' [Hr0 [Ht0 [Hnf Eb]]]]]].
    subst b. cbn [fst snd] in Himg, Hr0.
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M _ s (e1, x) Hs)
      as [v1 [u' [Hv1 [Hmv Htv]]]].
    { apply in_map_iff. exists ((e1, x), e1). split; [reflexivity|exact Hin1]. }
    rewrite Himg in Hv1. injection Hv1 as <-.
    cbn in Hmv. injection Hmv as <-.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 (e1, x) e Hk1 Hg) as [t1 [Ht1 Hk1img]].
    cbn [snd] in Ht1. rewrite Hr0 in Ht1. injection Ht1 as <-.
    pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk1_eq_dec) _ _ _ Ht0)
      as Ha.
    pose proof sdn_cs_sp1 as SP1. pose proof sdn_cs_sp2 as SP2.
    destruct SP1 as [ND1 [Hent1 _]]. destruct SP2 as [ND2 [_ [Hall2 _]]].
    apply Proofs.sigma_pointwise.pw_sat_en_in in Hx. destruct Hx as [r Hxr].
    rewrite (sdb_sat_repr_row _ _ _ _ ND1 Hxr) in Hr0. injection Hr0 as Er.
    subst r.
    pose proof (Hent1 _ _ _ Hxr) as Hen1.
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    assert (Esch : Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2)
      by (rewrite Hs1, Hs2; reflexivity).
    pose proof (Proofs.sd_univ_lits_fs_tail.sdulft_B_sort
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  En2_eq_dec java_tys obj_test h Esch
                  (proj1 (proj2 (proj2 Hh))) r0 bt en2 Hen1 Ha) as Hen2.
    destruct (Hall2 en2 bt Hen2) as [x2 [r2 [Hnf2 [Hrow2 Hpv]]]].
    rewrite <- sdb_talg_nf_sat_nf, Hnf in Hnf2. injection Hnf2 as <-.
    assert (Hrow' : In ((e1, x'), e1) (Spec.delta_inst.dlo_rows D2)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                      M _ _ _ (e1, x') e1 E2)).
      split; [exact He1|]. exists en2, x'. split; [exact Hme|].
      split; [|reflexivity].
      apply Proofs.sigma_pointwise.pw_sat_en_in. exists r2. exact Hrow2. }
    assert (Hg2 : In (e1, x') (map fst (Spec.base_instance.inst_gens
                                          (Spec.sigma_tables.sgt_out_pres K2)))).
    { rewrite Hn2, EKg2. apply in_map_iff. exists ((e1, x'), e1).
      split; [reflexivity|exact Hrow']. }
    apply in_map_iff in Hg2. destruct Hg2 as [[g2 e2] [Eg2 Hg2]].
    cbn [fst] in Eg2. subst g2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 (e1, x') e2 Hk2 Hg2) as [t2 [Ht2 Hk2img]].
    cbn [snd] in Ht2. rewrite (sdb_sat_repr_row _ _ _ _ ND2 Hrow2) in Ht2.
    injection Ht2 as <-.
    exists (Spec.base_term.t_gen (e1, x')), r2, r0, bt.
    split; [exact Htv|]. split.
    { cbn [Spec.base_transform.tf_apply]. rewrite Hk2img. reflexivity. }
    split; [exact Hk1img|]. split; [exact Ha|].
    apply Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain.
    unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Hpv.
  Qed.

  (* One labelled null of sigma_M(delta_M(J1)): both ways round. *)
  Lemma sdn_cs_sk y ty :
    In (y, ty) (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres K1)) ->
    exists v w v' w',
      Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.sigma_trans.sto_trans s) y = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        (Spec.sd_counit.sdo_trans k2) v = inl w /\
      Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.sd_counit.sdo_trans k1) y = Some v' /\
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h v' = inl w' /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
        P2 [] w w'.
  Proof.
    intro Hy.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) Obj_eq_dec
      o1 d1 fuel1 M _ _ Q1) as PP1.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP1) as [_ Hk1'].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ E1)
      as [_ EKs1].
    assert (HyD : In (y, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D1)))
      by (rewrite <- Hk1'; exact Hy).
    assert (Hin1 : In (y, ty) (Spec.base_instance.inst_sks
                      (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh))))
      by (rewrite F1; exact HyD).
    destruct (sdn_dt_sk_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as [a [bt [v [Ha [Hbt [Hv Eb]]]]]].
    subst b. cbn [fst snd] in Himg, Ha.
    destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M _ s y Hs)
      as [v1 [u' [Hv1 [Hmv Htv]]]].
    { apply in_map_iff. exists (y, ty). split; [reflexivity|exact Hin1]. }
    rewrite Himg in Hv1. injection Hv1 as <-.
    destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 y ty Hk1 Hy) as [t1 [Ht1 Hk1img]].
    rewrite Ha in Ht1. injection Ht1 as <-.
    pose proof sdn_cs_sp1 as SP1.
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    assert (HI1s : sdn_inst_on java_tys obj_test (Spec.base_instance.inst_sch P1) P1).
    { pose proof HI1 as X. rewrite <- Hs1 in X. exact X. }
    assert (HyA : In (y, ty) (Spec.base_talg.talg_sks JA1))
      by (rewrite <- EKs1; exact HyD).
    pose proof (Grs _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  En2_eq_dec java_tys obj_test P1 JT1 JA1 y ty a
                  HI1s SP1 HA1 HyA Ha) as Hsa.
    assert (Esch : Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2)
      by (rewrite Hs1, Hs2; reflexivity).
    pose proof (Gts V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  java_tys obj_test En2_eq_dec h a bt (inl ty)
                  Esch Hh Hsa Hbt) as Hsb.
    destruct (Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                fk_var dJ2 fuelJ2 o2 d2 fuel2 M P2 JT2 JA2 k2 bt ty v
                HM HI2 HdJ2 HT2 HA2 Hk2 Hsb Hv) as [u [w [Hu [Hw Hpv]]]].
    rewrite Hmv in Hu. injection Hu as <-.
    exists u', w, a, bt.
    split; [exact Htv|]. split; [exact Hw|]. split; [exact Hk1img|].
    split; [exact Hbt|]. exact Hpv.
  Qed.

  Lemma sdn_cs_comps :
    exists c1 c2,
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        PresS2_eq_dec
        (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
      = inl c1 /\
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
        (Spec.sd_counit.sdo_trans k1) h
      = inl c2 /\
      Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
  Proof.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [_ [_ [Ks1 [Kd1 _]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [_ [_ [Ks2 [Kd2 _]]]].
    destruct (sdn_tf_comp_ok (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                PresS2_eq_dec (Spec.sigma_trans.sto_trans s)
                (Spec.sd_counit.sdo_trans k2)) as [c1 Hc1].
    { rewrite Etd, Ks2. reflexivity. }
    { intros [g e] Hp. rewrite Ets in Hp.
      destruct (sdn_cs_gen g e Hp) as [v [w [v' [w' [Q1 [Q2 _]]]]]].
      exists v, w. split; assumption. }
    { intros [y ty] Hp. rewrite Ets in Hp.
      destruct (sdn_cs_sk y ty Hp) as [v [w [v' [w' [Q1 [Q2 _]]]]]].
      exists v, w. split; assumption. }
    destruct (sdn_tf_comp_ok (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
                (Spec.sd_counit.sdo_trans k1) h Kd1) as [c2 Hc2].
    { intros [g e] Hp. rewrite Ks1 in Hp.
      destruct (sdn_cs_gen g e Hp) as [v [w [v' [w' [_ [_ [Q3 [Q4 _]]]]]]]].
      exists v', w'. split; assumption. }
    { intros [y ty] Hp. rewrite Ks1 in Hp.
      destruct (sdn_cs_sk y ty Hp) as [v [w [v' [w' [_ [_ [Q3 [Q4 _]]]]]]]].
      exists v', w'. split; assumption. }
    exists c1, c2. split; [exact Hc1|]. split; [exact Hc2|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1)
      as [Ecs1 [Ecd1 [Hcg1 Hcs1]]].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc2)
      as [Ecs2 [Ecd2 [Hcg2 Hcs2]]].
    rewrite Ets in Hcg1, Hcs1. rewrite Ks1 in Hcg2, Hcs2.
    unfold Spec.sd_natural_lits.tf_prov_same_lits.
    rewrite Ecs1, Ecs2, Ets, Ks1, Ecd1, Ecd2, Kd2.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg1 g Hg) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcg2 g Hg) as [v' [w' [R1 [R2 R3]]]].
      destruct Hg as [e He].
      destruct (sdn_cs_gen g e He) as [v0 [w0 [v0' [w0' [A1 [A2 [A3 [A4 A5]]]]]]]].
      rewrite Q1 in A1. injection A1 as <-. rewrite Q2 in A2. injection A2 as <-.
      rewrite R1 in A3. injection A3 as <-. rewrite R2 in A4. injection A4 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|]. exact A5.
    - intros y Hy.
      destruct (Hcs1 y Hy) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcs2 y Hy) as [v' [w' [R1 [R2 R3]]]].
      destruct Hy as [ty Hty].
      destruct (sdn_cs_sk y ty Hty) as [v0 [w0 [v0' [w0' [A1 [A2 [A3 [A4 A5]]]]]]]].
      rewrite Q1 in A1. injection A1 as <-. rewrite Q2 in A2. injection A2 as <-.
      rewrite R1 in A3. injection A3 as <-. rewrite R2 in A4. injection A4 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|]. exact A5.
  Qed.
  End CounitDh.

  Lemma sdn_cs_main :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh /\
      forall s,
        Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s ->
        exists c1 c2,
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
            PresS2_eq_dec
            (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
          = inl c1 /\
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
            (Spec.sd_counit.sdo_trans k1) h
          = inl c2 /\
          Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
  Proof.
    destruct sdn_cs_dh as [dh Hd]. exists dh. split; [exact Hd|].
    intros s Hs. exact (sdn_cs_comps dh s Hd Hs).
  Qed.
End CounitSquareL.
Lemma sdnl_counit_from_proof : Proofs.sd_nat_lits_sq_iface.sdnl_counit_from.
Proof.
  unfold Proofs.sd_nat_lits_sq_iface.sdnl_counit_from,
    Spec.sd_natural_lits.sd_counit_natural_lits.
  intros G1 G6 G7 G8. intros.
  eapply sdn_cs_main; eassumption.
Qed.
Print Assumptions sdnl_counit_from_proof.
