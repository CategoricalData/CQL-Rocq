(* Proof of the gap Proofs.sd_univ_reduce.sdu_gap_fs_tail (sd-universal).

   Given the unit u at I, delta_M(g) = dg and the counit k at J:
     1. f = u; dg exists (sdt_tf_comp_ok): a generator a of I goes to
        t_gen (e0, x) under u and on to t_gen (e0, x2) under dg; a
        labelled null s goes to t_sk (inl s) and on to dt_convert v.
     2. sigma_M(f) finishes (sdt_sigma_trans_finishes): generator images
        translate trivially; labelled-null images translate by
        sdg_counit_ty.
     3. g' = sigma_M(f); k exists (sdt_tf_comp_ok).
     4. g' and g agree up to provability in J: for a generator a,
        k(t_gen (e0, x2)) is the representative of row x2 of J, and x2 is
        the row of g(a) (sdg_trans_nf); for a labelled null, sdg_counit_ty.

   Uses only proved Proofs files.  Nothing assumed, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.sd_natural Spec.delta_trans
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.base_term_type Proofs.base_talg
  Proofs.sigma_tables Proofs.sigma_trans Proofs.sigma_pres
  Proofs.sigma_pointwise Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.sigma_sat_presents Proofs.base_transform_id_comp Proofs.sd_unit
  Proofs.sd_counit Proofs.sd_base Proofs.sd_triangles Proofs.sd_natural
  Proofs.sd_nat_gap_trans_nf Proofs.sd_nat_gap_trans_sort
  Proofs.sd_nat_gap_counit_ty Proofs.sd_univ_reduce.

Set Warnings "-register-all".

Lemma sdu_gap_fs_tail_proof : Proofs.sd_univ_reduce.sdu_gap_fs_tail.
Proof.
  unfold Proofs.sd_univ_reduce.sdu_gap_fs_tail.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 g
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Egs Egd Hg u dg k Hu Hdg Hk.
  (* ---- ends of the given runs ---- *)
  destruct (Proofs.sd_triangles.sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K
              u Hs1 HK Hu) as [Eus EuK].
  destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Usrc [Udst _]].
  destruct (Proofs.sd_natural.sdn_dt_ends _ _ _ _ _ _ _ Hdg)
    as [F1 [F2 [G1 G2]]].
  rewrite HK in F1. injection F1 as F1.
  rewrite HD in F2. injection F2 as F2.
  rewrite <- F1 in G1. rewrite <- F2 in G2.
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec oB dB fuelB M _ _ _ k Hk)
    as [EkD [EkS [Eksrc [Ekdst _]]]].
  rewrite HD in EkD. injection EkD as EkD.
  rewrite <- EkD, Hs2 in EkS. injection EkS as EkS.
  rewrite <- EkS in Eksrc.
  (* ---- names of the presentations ---- *)
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1) as PP1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I _ PP1) as [Hn1 Hk1].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
                     _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                     Att1_eq_dec M I _) PP1) as [Esch1 _].
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oB dB fuelB M _ s2 Hs2) as PP2.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _ PP2) as [Hn2 _].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K HK)
    as [EKg EKs].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ D HD)
    as [EDg _].
  (* ---- tables present their instances ---- *)
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 HdA Hs1) as SP1.
  pose proof (Proofs.sd_natural.sdn_presents_of_saturate
                _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ HT) as SPJ.
  pose proof SP1 as [ND1 [Hent1 _]].
  pose proof SPJ as [NDJ [_ [HallJ _]]].
  pose proof SP1 as SP1g. rewrite <- Egs in SP1g.
  pose proof SPJ as SPJg. rewrite <- Egd in SPJg.
  pose proof HI as [HschI [_ [_ [Hge _]]]].
  pose proof HJ as [HschJ _].
  assert (Esch : Spec.base_instance.inst_sch (Spec.base_transform.tf_src g)
                 = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst g))
    by (rewrite Egs, Egd, Esch1, HschJ; reflexivity).
  pose proof Hg as [Hgtot [_ [Hgsort [Hsksort _]]]].
  pose proof Hs1 as Hs1'.
  apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in Hs1'.
  destruct Hs1' as [_ [Hc1 [_ [_ Hta]]]].
  (* ---- one generator of sigma_M(I), all the way round ---- *)
  assert (GEN : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists e0 x x2 r2 b,
      Spec.base_transform.tf_gen_img Gen_eq_dec (Spec.sd_unit.sdu_out_trans u) a
        = Some (Spec.base_term.t_gen (e0, x)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.delta_trans.dto_trans dg) (e0, x)
        = Some (Spec.base_term.t_gen (e0, x2)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k) (e0, x2) = Some r2 /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J r2 b).
  { intros a [e2 Ha2].
    assert (HaI : In a (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn1. apply in_map_iff. exists (a, e2).
      split; [reflexivity|exact Ha2]. }
    apply in_map_iff in HaI. destruct HaI as [[a0 e] [Ea HinI]].
    cbn [fst] in Ea. subst a0.
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e HinI)
      as [e0 Hfk].
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec oA dA fuelA M I u a e0 Hu) as [_ [_ Him]].
    destruct (Him Hfk) as [x [Hx Hux]]. rewrite Eus in Hx.
    destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 a e0 Hs1 Hfk)
      as [e' [x' [tg [Hme [Hx' Hrow]]]]].
    rewrite Hx in Hx'. injection Hx' as <-.
    assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec
                          (Spec.sigma_tables.sgt_out_tables s1) e')).
    { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
    assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
    { rewrite <- HschI.
      exact (Hge a e0 (Proofs.sd_triangles.sdt_first_keys_in Gen_eq_dec _ _ Hfk)). }
    assert (Hrow2 : In ((e0, x), e0) (Spec.delta_inst.dlo_rows K)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                      M _ _ K (e0, x) e0 HK)).
      split; [exact He0|]. exists e', x. split; [exact Hme|].
      split; [exact Hxe|reflexivity]. }
    assert (Hin1 : In ((e0, x), e0) (Spec.base_instance.inst_gens
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)))).
    { rewrite G1, EKg. exact Hrow2. }
    destruct (Proofs.sd_natural.sdn_dt_gen_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
      as [r0 [bt [x2 [Hr0 [Ht0 [Hnf Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Hr0.
    pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk_eq_dec)
                  _ _ _ Ht0) as Hap.
    pose proof (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ ND1 Hrow) as Hrep.
    rewrite Hrep in Hr0. injection Hr0 as <-.
    pose proof (Hent1 _ _ _ Hrow) as Hen1.
    rewrite <- Egs in Hen1.
    pose proof (Proofs.sd_nat_gap_trans_sort.sdg_trans_sort_proof
                  _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
                  SkJ_eq_dec Obj_eq_dec En2_eq_dec g tg bt (inr e')
                  Esch Hg Hen1 Hap) as Hen2.
    rewrite Egd in Hen2.
    destruct (HallJ e' bt Hen2) as [x3 [r2 [Hnf3 [Hrow3 _]]]].
    rewrite <- Proofs.sd_base.sdb_talg_nf_sat_nf, Hnf in Hnf3.
    injection Hnf3 as <-.
    assert (HrowD : In ((e0, x2), e0) (Spec.delta_inst.dlo_rows D)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                      M _ _ D (e0, x2) e0 HD)).
      split; [exact He0|]. exists e', x2. split; [exact Hme|].
      split; [|reflexivity].
      apply Proofs.sigma_pointwise.pw_sat_en_in. exists r2. exact Hrow3. }
    assert (Hg2 : In (e0, x2) (map fst (Spec.base_instance.inst_gens
                                          (Spec.sigma_tables.sgt_out_pres s2)))).
    { rewrite Hn2, EDg. apply in_map_iff. exists ((e0, x2), e0).
      split; [reflexivity|exact HrowD]. }
    apply in_map_iff in Hg2. destruct Hg2 as [[r3 e3] [Er3 Hg2]].
    cbn [fst] in Er3. subst r3.
    rewrite EkS in Hg2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec oB dB fuelB M _ _ _ k (e0, x2) e3 Hk Hg2)
      as [t2 [Ht2 Hkimg]].
    cbn [snd] in Ht2.
    rewrite (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow3) in Ht2.
    injection Ht2 as <-.
    (* g at a *)
    assert (Hka : Spec.base_term_type.has_key
                    (Spec.base_instance.inst_gens (Spec.base_transform.tf_src g)) a)
      by (rewrite Egs; exists e2; exact Ha2).
    destruct (proj1 Hgtot a Hka) as [b Hb'].
    destruct Hka as [e2' Ha2'].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e2' Ha2')
      as [ea Hfka].
    pose proof (Proofs.sd_base.sdb_first_keys_maps_to Gen_eq_dec _ _ _ Hfka)
      as Hmta.
    pose proof (Hgsort a ea b Hmta Hb') as Hsb.
    pose proof (Proofs.base_term_type.maps_to_lookup Gen_eq_dec _ _ _ Hmta)
      as Hla.
    pose proof (Proofs.sd_triangles.sdt_gen_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En2_eq_dec _ a ea Hla) as Hena.
    assert (Hnfa : Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
                     (Spec.sigma_tables.sgt_out_tables s1)
                     (Spec.base_term.t_gen a) = Some x)
      by (cbn [Spec.base_talg.talg_nf]; exact Hx).
    assert (Hapa : Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g
                     (Spec.base_term.t_gen a) = inl b)
      by (cbn [Spec.base_transform.tf_apply]; rewrite Hb'; reflexivity).
    pose proof (Proofs.sd_nat_gap_trans_nf.sdg_trans_nf_proof
                  _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
                  SkJ_eq_dec Obj_eq_dec En2_eq_dec g _ JT ea x
                  (Spec.base_term.t_gen a) tg b bt
                  Esch SP1g SPJg Hg Hena Hnfa Hrep Hapa Hap) as Enf.
    rewrite Hnf in Enf.
    rewrite Egd in Hsb.
    destruct (HallJ ea b Hsb) as [x4 [r4 [Hnf4 [Hrow4 Hpv4]]]].
    rewrite <- Proofs.sd_base.sdb_talg_nf_sat_nf, Enf in Hnf4.
    injection Hnf4 as <-.
    assert (Er : r4 = r2).
    { pose proof (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow4) as Q4.
      rewrite (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow3) in Q4.
      injection Q4 as Q4. symmetry. exact Q4. }
    subst r4.
    exists e0, x, x2, r2, b.
    split; [exact Hux|]. split; [exact Himg|]. split; [exact Hkimg|].
    split; [exact Hb'|].
    unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Hpv4. }
  (* ---- one labelled null of sigma_M(I), all the way round ---- *)
  assert (SK : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v u' w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec (Spec.sd_unit.sdu_out_trans u) s
        = Some (Spec.base_term.t_sk (inl s)) /\
      Spec.base_transform.tf_sk_img
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_trans.dto_trans dg) (inl s) = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
        = Spec.base_translate.tr_ok u' /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) u' = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J w b).
  { intros s [ty Hs].
    pose proof Hs as HsI. rewrite Hk1 in HsI.
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Sk_eq_dec _ s ty HsI)
      as [ty0 Hfk].
    pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec oA dA fuelA M I u s ty0 Hu Hfk) as Hu1.
    assert (Hin' : In (s, ty0) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s1)))).
    { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
      rewrite Hk1. exact Hfk. }
    pose proof (Proofs.base_talg.talg_of_null_gens_proof
                  _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  _ _ _ _ s ty0 Hta Hin') as Hm.
    assert (Hin1 : In (inl s, ty0) (Spec.base_instance.inst_sks
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))))
      by (rewrite G1, EKs; exact Hm).
    destruct (Proofs.sd_natural.sdn_dt_sk_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as [a0 [bt [v [Ha0 [Hbt [Hv Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Ha0.
    simpl in Ha0. injection Ha0 as <-.
    assert (Hbs : Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some bt).
    { cbn [Spec.base_transform.tf_apply] in Hbt.
      destruct (Spec.base_transform.tf_sk_img Sk_eq_dec g s);
        [injection Hbt as <-; reflexivity|discriminate]. }
    pose proof (Proofs.sd_base.sdb_first_keys_maps_to Sk_eq_dec _ _ _ Hfk) as Hmt.
    rewrite <- Hk1, <- Egs in Hmt.
    pose proof (Hsksort s ty0 bt Hmt Hbs) as Hsb. rewrite Egd in Hsb.
    destruct (Proofs.sd_nat_gap_counit_ty.sdg_counit_ty_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test
                fk_var dJ fuelJ oB dB fuelB M J JT JA k bt ty0 v
                HM HJ HdJ HT HA Hk Hsb Hv) as [u' [w [Hmu [Hkw Hpw]]]].
    exists (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v),
      u', w, bt.
    split; [exact Hu1|]. split; [exact Himg|]. split; [exact Hmu|].
    split; [exact Hkw|]. split; [exact Hbs|exact Hpw]. }
  (* ---- 1. f = u; delta_M(g) ---- *)
  assert (Emid : Spec.base_transform.tf_dst (Spec.sd_unit.sdu_out_trans u)
                 = Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))
    by (rewrite Udst, G1, EuK; reflexivity).
  assert (HaP : forall a e, In (a, e) (Spec.base_instance.inst_gens I) ->
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a).
  { intros a e H.
    assert (Ha : In a (map fst (Spec.base_instance.inst_gens
                                  (Spec.sigma_tables.sgt_out_pres s1)))).
    { rewrite Hn1. apply in_map_iff. exists (a, e). split; [reflexivity|exact H]. }
    apply in_map_iff in Ha. destruct Ha as [[a0 e'] [Ea Ha]].
    cbn [fst] in Ea. subst a0. exists e'. exact Ha. }
  assert (HaI : forall a,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
            Spec.base_term_type.has_key (Spec.base_instance.inst_gens I) a).
  { intros a [e2 Ha].
    assert (Q : In a (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn1. apply in_map_iff. exists (a, e2).
      split; [reflexivity|exact Ha]. }
    apply in_map_iff in Q. destruct Q as [[a0 e] [Ea Q]].
    cbn [fst] in Ea. subst a0. exists e. exact Q. }
  destruct (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              PresDS_eq_dec (Spec.sd_unit.sdu_out_trans u)
              (Spec.delta_trans.dto_trans dg) Emid) as [f Hf].
  { intros [a e] Hp. rewrite Usrc in Hp. cbn [fst].
    destruct (GEN a (HaP a e Hp)) as [e0 [x [x2 [r2 [b [H1 [H2 _]]]]]]].
    exists (Spec.base_term.t_gen (e0, x)), (Spec.base_term.t_gen (e0, x2)).
    split; [exact H1|]. cbn [Spec.base_transform.tf_apply]. rewrite H2.
    reflexivity. }
  { intros [s ty] Hp. rewrite Usrc in Hp. cbn [fst].
    assert (Hp' : Spec.base_term_type.has_key
                    (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s)
      by (rewrite Hk1; exists ty; exact Hp).
    destruct (SK s Hp') as [v [u' [w [b [H1 [H2 _]]]]]].
    exists (Spec.base_term.t_sk (inl s)), v.
    split; [exact H1|]. cbn [Spec.base_transform.tf_apply]. rewrite H2.
    reflexivity. }
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf)
    as [Efs [Efd [Hfg Hfs]]].
  rewrite Usrc in Hfg, Hfs.
  assert (FG : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists e0 x2 r2 b,
      Spec.base_transform.tf_gen_img Gen_eq_dec f a
        = Some (Spec.base_term.t_gen (e0, x2)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k) (e0, x2) = Some r2 /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J r2 b).
  { intros a Ha.
    destruct (GEN a Ha) as [e0 [x [x2 [r2 [b [H1 [H2 [H3 [H4 H5]]]]]]]]].
    destruct (Hfg a (HaI a Ha)) as [v [w [Hv [Hw Hfw]]]].
    rewrite H1 in Hv. injection Hv as <-.
    cbn [Spec.base_transform.tf_apply] in Hw. rewrite H2 in Hw.
    injection Hw as <-.
    exists e0, x2, r2, b.
    split; [exact Hfw|]. split; [exact H3|]. split; [exact H4|exact H5]. }
  assert (FS : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v u' w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec f s = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
        = Spec.base_translate.tr_ok u' /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) u' = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J w b).
  { intros s Hs.
    destruct (SK s Hs) as [v [u' [w [b [H1 [H2 [H3 [H4 [H5 H6]]]]]]]]].
    assert (HsI : Spec.base_term_type.has_key (Spec.base_instance.inst_sks I) s)
      by (rewrite <- Hk1; exact Hs).
    destruct (Hfs s HsI) as [v0 [w0 [Hv [Hw Hfw]]]].
    rewrite H1 in Hv. injection Hv as <-.
    cbn [Spec.base_transform.tf_apply] in Hw. rewrite H2 in Hw.
    injection Hw as <-.
    exists v, u', w, b.
    split; [exact Hfw|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|exact H6]. }
  (* ---- 2. sigma_M(f) ---- *)
  pose proof Hs1 as Hs1f. rewrite <- Usrc, <- Efs in Hs1f.
  pose proof Hs2 as Hs2f. rewrite <- G2, <- Efd in Hs2f.
  destruct (Proofs.sd_triangles.sdt_sigma_trans_finishes V_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f s1 s2 Hs1f Hs2f)
    as [sf [Hsf [Esfs Esfd]]].
  { intros [a e2] Hp. cbn [fst].
    destruct (FG a (ex_intro _ e2 Hp)) as [e0 [x2 [r2 [b [H1 _]]]]].
    exists (Spec.base_term.t_gen (e0, x2)), (Spec.base_term.t_gen (e0, x2)).
    split; [exact H1|reflexivity]. }
  { intros [s ty] Hp. cbn [fst].
    destruct (FS s (ex_intro _ ty Hp)) as [v [u' [w [b [H1 [H2 _]]]]]].
    exists v, u'. split; [exact H1|exact H2]. }
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [_ [_ [Etsrc [Etdst _]]]].
  rewrite Esfs in Etsrc. rewrite Esfd in Etdst.
  assert (Hfn : forall a,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
            In a (map fst (Spec.base_instance.inst_gens
                             (Spec.base_transform.tf_src f)))).
  { intros a [e2 Ha]. rewrite Efs, Usrc, <- Hn1. apply in_map_iff.
    exists (a, e2). split; [reflexivity|exact Ha]. }
  assert (Hfk : forall s,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
            In s (map fst (Spec.base_instance.inst_sks
                             (Spec.base_transform.tf_src f)))).
  { intros s [ty Hs]. rewrite Efs, Usrc, <- Hk1. apply in_map_iff.
    exists (s, ty). split; [reflexivity|exact Hs]. }
  (* ---- 3. g' = sigma_M(f); k ---- *)
  assert (GG : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists v w b,
      Spec.base_transform.tf_gen_img Gen_eq_dec (Spec.sigma_trans.sto_trans sf) a
        = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) v = inl w /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J w b).
  { intros a Ha.
    destruct (FG a Ha) as [e0 [x2 [r2 [b [H1 [H2 [H3 H4]]]]]]].
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf (Hfn a Ha))
      as [v [v' [Hv [Hmv Htv]]]].
    rewrite H1 in Hv. injection Hv as <-. simpl in Hmv. injection Hmv as <-.
    exists (Spec.base_term.t_gen (e0, x2)), r2, b.
    split; [exact Htv|]. split.
    - cbn [Spec.base_transform.tf_apply]. rewrite H2. reflexivity.
    - split; [exact H3|exact H4]. }
  assert (GS : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec (Spec.sigma_trans.sto_trans sf) s
        = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) v = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
        J w b).
  { intros s Hs.
    destruct (FS s Hs) as [v [u' [w [b [H1 [H2 [H3 [H4 H5]]]]]]]].
    destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oA dA fuelA oB dB fuelB M f sf s Hsf (Hfk s Hs))
      as [v0 [v' [Hv [Hmv Htv]]]].
    rewrite H1 in Hv. injection Hv as <-. rewrite H2 in Hmv.
    injection Hmv as <-.
    exists u', w, b.
    split; [exact Htv|]. split; [exact H3|]. split; [exact H4|exact H5]. }
  assert (Emid2 : Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans sf)
                  = Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans k))
    by (rewrite Etdst, Eksrc; reflexivity).
  destruct (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              PresSD_eq_dec (Spec.sigma_trans.sto_trans sf)
              (Spec.sd_counit.sdo_trans k) Emid2) as [g' Hg'].
  { intros [a e] Hp. rewrite Etsrc in Hp. cbn [fst].
    destruct (GG a (ex_intro _ e Hp)) as [v [w [b [H1 [H2 _]]]]].
    exists v, w. split; [exact H1|exact H2]. }
  { intros [s ty] Hp. rewrite Etsrc in Hp. cbn [fst].
    destruct (GS s (ex_intro _ ty Hp)) as [v [w [b [H1 [H2 _]]]]].
    exists v, w. split; [exact H1|exact H2]. }
  exists f, sf, g'.
  split; [exact Hf|]. split; [exact Hsf|]. split; [exact Hg'|].
  (* ---- 4. g' is g ---- *)
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg')
    as [Ecs [Ecd [Hcg Hcs]]].
  rewrite Etsrc in Hcg, Hcs.
  unfold Spec.sd_natural.tf_prov_same.
  rewrite Ecs, Etsrc, Ecd, Ekdst, Egs, Egd.
  refine (conj eq_refl (conj eq_refl (conj _ _))).
  - intros a Ha.
    destruct (Hcg a Ha) as [v [w [H1 [H2 H3]]]].
    destruct (GG a Ha) as [v0 [w0 [b [H1' [H2' [H3' H4']]]]]].
    rewrite H1 in H1'. injection H1' as <-.
    rewrite H2 in H2'. injection H2' as <-.
    exists w, b. split; [exact H3|]. split; [exact H3'|exact H4'].
  - intros s Hs.
    destruct (Hcs s Hs) as [v [w [H1 [H2 H3]]]].
    destruct (GS s Hs) as [v0 [w0 [b [H1' [H2' [H3' H4']]]]]].
    rewrite H1 in H1'. injection H1' as <-.
    rewrite H2 in H2'. injection H2' as <-.
    exists w, b. split; [exact H3|]. split; [exact H3'|exact H4'].
Qed.
