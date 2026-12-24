(* sd-universal-lits: proof of Proofs.sd_univ_lits_fd_iface.sdul_fd_sf.
   Port of Proofs.sd_univ_gap_fd.sdu_fd_sf_proof; the image-sort clauses are
   read in pu_th_with, whose collage is pi_declare of the instance collage
   (same fks and atts), so sdf_sorted_names applies after dm_pu_th. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.sd_natural Spec.sd_natural_lits
  Spec.map_respects_lits Spec.pi_universal Spec.pi_inst Spec.declare_monotone.
From CqlCoq Require Proofs.base_term_type Proofs.sigma_trans Proofs.sd_triangles
  Proofs.base_translate Proofs.sd_univ_gap_fd Proofs.declare_monotone
  Proofs.sd_univ_lits_fd_iface.

Set Warnings "-register-all".

Lemma sdulf_sorted_names {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) c t s :
  Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P c t = Some s ->
  (forall k, In k (Spec.base_translate.term_fks t) ->
     has_key (Spec.base_collage.col_fks (Spec.base_collage.inst_collage P)) k) /\
  (forall a, In a (Spec.base_translate.term_atts t) ->
     has_key (Spec.base_collage.col_atts (Spec.base_collage.inst_collage P)) a).
Proof.
  intros H. unfold Spec.pi_universal.pu_sort_with in H.
  rewrite Proofs.declare_monotone.dm_pu_th in H.
  exact (Proofs.sd_univ_gap_fd.sdf_sorted_names Vd Tyd Symd Fkd Attd Gend Skd
    Objd End
    (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage P) _) _ _ _ H).
Qed.

Lemma sdul_fd_sf_proof : Proofs.sd_univ_lits_fd_iface.sdul_fd_sf.
Proof.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fd_sf.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk.
  destruct HM as [_ [_ [_ Hmw]]].
  unfold Spec.base_mapping_check.map_wf in Hmw.
  destruct Hmw as [_ [_ [_ [_ [_ [_ [_ [Hma Hmf]]]]]]]].
  pose proof (Proofs.sd_univ_gap_fd.sdf_delta_sch V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA D HD) as Esch.
  destruct Hfv as [[Htg Hts] [_ [Hsg [Hss _]]]].
  rewrite Hfs in Htg, Hts, Hsg, Hss. rewrite Hfd in Hsg, Hss.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I _
              (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 oA dA fuelA M I s1 Hs1)) as [Hn1 Hk1].
  assert (Hok : forall v js s,
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
      En1_eq_dec (Spec.delta_inst.dlo_pres D) js v = Some s ->
    exists w, Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec
                Att1_eq_dec M v = Spec.base_translate.tr_ok w).
  { intros v c s Hv.
    destruct (sdulf_sorted_names java_tys obj_test _ _ _ _ _ _ _ _ _ _ c v s Hv) as [H1 H2].
    apply Proofs.base_translate.map_trans_term_ok_if_images_proof.
    - intros k0 Hk0. unfold Spec.base_mapping.map_fk_img.
      apply (Proofs.base_term_type.has_key_lookup Fk1_eq_dec). apply Hmf.
      specialize (H1 k0 Hk0). cbn in H1. rewrite Esch in H1. exact H1.
    - intros a0 Ha0. unfold Spec.base_mapping.map_att_img.
      apply (Proofs.base_term_type.has_key_lookup Att1_eq_dec). apply Hma.
      specialize (H2 a0 Ha0). cbn in H2. rewrite Esch in H2. exact H2. }
  apply Proofs.sd_triangles.sdt_sigma_trans_finishes.
  - rewrite Hfs. exact Hs1.
  - rewrite Hfd. exact Hs2.
  - intros [g e'] Hp. cbn [fst].
    assert (Hg : In g (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn1. apply in_map_iff. exists (g, e').
      split; [reflexivity|exact Hp]. }
    apply in_map_iff in Hg. destruct Hg as [[g0 e] [Eg Hin]].
    cbn [fst] in Eg. subst g0.
    destruct (Htg g (ex_intro _ e Hin)) as [v Hv].
    destruct (Proofs.base_term_type.has_key_lookup Gen_eq_dec _ g
                (ex_intro _ e Hin)) as [en Hl].
    pose proof (Proofs.base_term_type.lk_some Gen_eq_dec _ g en Hl) as Hmt.
    destruct (Hok v [] _ (Hsg g en v Hmt Hv)) as [w Hw].
    exists v, w. split; [exact Hv|exact Hw].
  - intros [y ty'] Hp. cbn [fst]. rewrite Hk1 in Hp.
    destruct (Hts y (ex_intro _ ty' Hp)) as [v Hv].
    destruct (Proofs.base_term_type.has_key_lookup Sk_eq_dec _ y
                (ex_intro _ ty' Hp)) as [ty Hl].
    pose proof (Proofs.base_term_type.lk_some Sk_eq_dec _ y ty Hl) as Hmt.
    destruct (Hok v [] _ (Hss y ty v Hmt Hv)) as [w Hw].
    exists v, w. split; [exact Hv|exact Hw].
Qed.

Print Assumptions sdul_fd_sf_proof.
