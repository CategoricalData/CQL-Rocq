(* sd_univ_lits_fd_gfp: proofs of the two lits sub-gaps
     Proofs.sd_univ_lits_fd_iface.sdul_fd_g    (g = sigma_M(f); counit(J) exists)
     Proofs.sd_univ_lits_fd_iface.sdul_fd_fp   (f' = unit(I); delta_M(g) exists)
   Mechanical copy of the plain proofs sdu_fd_g_proof and sdu_fd_fp_proof
   (Proofs/sd_univ_gap_fd.v), with the validity hypothesis read as
   Spec.sd_natural_lits.sdn_tf_valid_lits and the mapping hypothesis as
   Spec.map_respects_lits.map_respects_lits.  The name clauses used
   (tf_total, tf_names_in_dst) are the same first conjuncts in both.
   Helpers renamed with prefix sdulf_.  Nothing admitted, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.sd_natural Spec.delta_trans Spec.sd_universal.
From CqlCoq Require Proofs.sd_univ_reduce Proofs.sd_triangles.
From CqlCoq Require Proofs.sd_unit Proofs.sigma_tables Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.base_talg Proofs.sigma_pointwise Proofs.sigma_trans.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_decide_free
  Proofs.map_trans_respects_tables Proofs.base_term_type Proofs.base_translate
  Spec.base_mapping_check.
From CqlCoq Require Proofs.sd_univ_lits_fd_iface Spec.sd_natural_lits Spec.map_respects_lits.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Sub-gap sdul_fd_fp: proved.                                         *)
(* ------------------------------------------------------------------ *)

Lemma sdul_fd_fp_proof : Proofs.sd_univ_lits_fd_iface.sdul_fd_fp.
Proof.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fd_fp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk
    sf g dg Hsf Hsrc Hdst Hg Hdg.
  rewrite Hsrc in Hdg.
  destruct (Proofs.delta_functor.df_dt_inv Hdg)
    as [o1 [o2 [gs [ss [E1 [E2 [Hgs [Hss Edg]]]]]]]].
  rewrite HK in E1. injection E1 as E1. subst o1.
  assert (Ets : Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)
                = Spec.delta_inst.dlo_pres K) by (rewrite Edg; reflexivity).
  destruct (Proofs.sd_triangles.sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec oA dA fuelA M I s1 K u Hs1 HK Hu) as [Eus Eud].
  destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Esrc [Edst _]].
  rewrite Eud in Edst.
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K HK)
    as [EKg EKs].
  pose proof HIon as [Hsch [_ [_ [Hge _]]]].
  assert (Edm : Spec.base_transform.tf_dst (Spec.sd_unit.sdu_out_trans u)
                = Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))
    by (rewrite Edst, Ets; reflexivity).
  apply (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
           PresDS_eq_dec (Spec.sd_unit.sdu_out_trans u)
           (Spec.delta_trans.dto_trans dg) Edm).
  - (* generators: a goes to the row (e0, x) of K *)
    intros [a e] Hp. rewrite Esrc in Hp. cbn [fst].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e Hp) as [e0 Hfk].
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I u a e0 Hu) as [_ [_ Him]].
    destruct (Him Hfk) as [x [Hx Hux]]. rewrite Eus in Hx.
    destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 a e0 Hs1 Hfk)
      as [e' [x' [tg [Hme [Hx' Hrow]]]]].
    rewrite Hx in Hx'. injection Hx' as <-.
    assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec
                          (Spec.sigma_tables.sgt_out_tables s1) e')).
    { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
    assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
    { rewrite <- Hsch. exact (Hge a e0 (Proofs.sd_triangles.sdt_first_keys_in Gen_eq_dec _ _ Hfk)). }
    assert (HrowK : In ((e0, x), e0) (Spec.delta_inst.dlo_rows K)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                      M _ _ K (e0, x) e0 HK)).
      split; [exact He0|]. exists e', x. split; [exact Hme|].
      split; [exact Hxe|reflexivity]. }
    assert (HpK : In ((e0, x), e0) (Spec.base_instance.inst_gens
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)))).
    { rewrite Ets, EKg. exact HrowK. }
    destruct (Proofs.sd_triangles.sdt_r_dt_gen_img _ _ _ _ _ _ dg Hdg _ HpK) as [b [_ Hib]].
    exists (Spec.base_term.t_gen (e0, x)), (snd b). split; [exact Hux|].
    cbn [Spec.base_transform.tf_apply]. cbn [fst] in Hib. rewrite Hib.
    reflexivity.
  - (* labelled nulls: s goes to inl s *)
    intros [s ty] Hp. rewrite Esrc in Hp. cbn [fst].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Sk_eq_dec _ s ty Hp) as [ty0 Hfk].
    pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  oA dA fuelA M I u s ty0 Hu Hfk) as Hu1.
    pose proof Hs1 as Hs1'.
    apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in Hs1'.
    destruct Hs1' as [_ [Hc [_ [_ Hta]]]].
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec M I _
                (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                   Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                   Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                   oA dA fuelA M I s1 Hs1)) as [_ Hk1].
    assert (Hin' : In (s, ty0) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s1)))).
    { rewrite Hc. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
      rewrite Hk1. exact Hfk. }
    pose proof (Proofs.base_talg.talg_of_null_gens_proof
                  _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  _ _ _ _ s ty0 Hta Hin') as Hm.
    assert (HpK : In (inl s, ty0) (Spec.base_instance.inst_sks
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)))).
    { rewrite Ets, EKs. exact Hm. }
    destruct (Proofs.sd_triangles.sdt_r_dt_sk_img _ _ _ _ _ _ dg Hdg _ HpK) as [b [_ Hib]].
    exists (Spec.base_term.t_sk (inl s)), (snd b). split; [exact Hu1|].
    cbn [Spec.base_transform.tf_apply]. cbn [fst] in Hib. rewrite Hib.
    reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Names survive a translation along a mapping (helpers of sdul_fd_g). *)
(* ------------------------------------------------------------------ *)

Lemma sdulf_hk_map {K A B : Type} (l1 : list (K * A)) (l2 : list (K * B)) :
  map fst l1 = map fst l2 ->
  forall k, Spec.base_term_type.has_key l1 k -> Spec.base_term_type.has_key l2 k.
Proof.
  intros E k [a Ha].
  assert (H : In k (map fst l2)).
  { rewrite <- E. apply in_map_iff. exists (k, a). split; [reflexivity|exact Ha]. }
  apply in_map_iff in H. destruct H as [[k' b] [Ek Hb]]. cbn [fst] in Ek. subst k'.
  exists b. exact Hb.
Qed.

Section NamesTr.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En En' : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables (gs : list (Gen * En)) (ss : list (Sk * Ty))
            (gs' : list (Gen * En')) (ss' : list (Sk * Ty)).
  Variable Hgk : forall g, Spec.base_term_type.has_key gs g ->
                           Spec.base_term_type.has_key gs' g.
  Variable Hsk : forall s, Spec.base_term_type.has_key ss s ->
                           Spec.base_term_type.has_key ss' s.

  Local Abbreviation NI := (Spec.base_transform_id_comp.tm_names_in gs' ss').

  Lemma sdulf_path_names (p : list Fk2) :
    forall r : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj,
      NI r -> NI (Spec.base_translate.apply_path p r).
  Proof.
    unfold Spec.base_translate.apply_path.
    induction p as [|k p IH]; intros r H; cbn [fold_left]; [exact H|].
    apply IH. exact H.
  Qed.

  Lemma sdulf_subst_names (x : V) (r : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj) :
    NI r ->
    forall t : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj,
      NI (Spec.base_translate.term_subst1 V_eq_dec x r
            (Spec.base_translate.sch_term_lift t)).
  Proof.
    intros Hr t. induction t using Proofs.base_transform_id_comp.term_ind2.
    - cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
      destruct (V_eq_dec x x0); [exact Hr|exact I].
    - cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
      apply Proofs.base_transform_id_comp.tm_sym_intro. intros y Hy.
      rewrite map_map in Hy. apply in_map_iff in Hy.
      destruct Hy as [a [<- Ha]]. exact (H a Ha).
    - exact IHt.
    - exact IHt.
    - destruct g.
    - destruct s.
    - exact I.
  Qed.

  Lemma sdulf_trl_in (args : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
    forall rs,
      Proofs.base_translate.tr_list V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Fk1_eq_dec Att1_eq_dec M args = inl rs ->
      forall y, In y rs -> exists x, In x args /\
        Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x
        = Spec.base_translate.tr_ok y.
  Proof.
    induction args as [|a args IH]; intros rs H y Hy;
      cbn [Proofs.base_translate.tr_list] in H.
    - injection H as <-. destruct Hy.
    - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a)
        as [r|e] eqn:Ea; [|discriminate].
      destruct (Proofs.base_translate.tr_list V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [rs'|e] eqn:Er;
        [|discriminate].
      injection H as <-. destruct Hy as [<-|Hy].
      + exists a. split; [left; reflexivity|exact Ea].
      + destruct (IH rs' eq_refl y Hy) as [x [Hx Ex]].
        exists x. split; [right; exact Hx|exact Ex].
  Qed.

  Lemma sdulf_mtt_names :
    forall v w,
      Spec.base_transform_id_comp.tm_names_in gs ss v ->
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
      = Spec.base_translate.tr_ok w ->
      NI w.
  Proof.
    intro v.
    induction v as [x|f args H|a arg IH|k arg IH|g|s|o ty]
      using Proofs.base_transform_id_comp.term_ind2; intros w Hn Hw.
    - cbn in Hw. injection Hw as <-. exact I.
    - rewrite (Proofs.base_translate.eq_sym _ _ _ _ _ _ _ _ _ _ _ _
                 V_eq_dec Fk1_eq_dec Att1_eq_dec) in Hw.
      destruct (Proofs.base_translate.tr_list V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [rs|e] eqn:Er;
        [|discriminate].
      injection Hw as <-.
      apply Proofs.base_transform_id_comp.tm_sym_intro. intros y Hy.
      destruct (sdulf_trl_in args rs Er y Hy) as [x [Hx Ex]].
      exact (H x Hx y (Proofs.base_transform_id_comp.tm_sym_all _ _ _ _ Hn x Hx) Ex).
    - cbn [Spec.base_translate.map_trans_term] in Hw.
      destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg)
        as [r|e] eqn:Ev; [|discriminate].
      destruct (Spec.base_mapping.map_att_img Att1_eq_dec M a) as [img|];
        [|discriminate].
      injection Hw as <-. apply sdulf_subst_names. exact (IH r Hn eq_refl).
    - cbn [Spec.base_translate.map_trans_term] in Hw.
      destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg)
        as [r|e] eqn:Ev; [|discriminate].
      destruct (Spec.base_mapping.map_fk_img Fk1_eq_dec M k) as [[z p]|];
        [|discriminate].
      injection Hw as <-. apply sdulf_path_names. exact (IH r Hn eq_refl).
    - cbn in Hw. injection Hw as <-. exact (Hgk g Hn).
    - cbn in Hw. injection Hw as <-. exact (Hsk s Hn).
    - cbn in Hw. injection Hw as <-. exact I.
  Qed.
End NamesTr.

(* ------------------------------------------------------------------ *)
(* Sub-gap sdul_fd_g: proved.                                          *)
(* ------------------------------------------------------------------ *)

Lemma sdul_fd_g_proof : Proofs.sd_univ_lits_fd_iface.sdul_fd_g.
Proof.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fd_g.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk
    sf Hsf Hsrc Hdst.
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [_ [_ [Etsrc [Etdst _]]]].
  rewrite Hsrc in Etsrc. rewrite Hdst in Etdst.
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              oB dB fuelB M _ _ _ k Hk) as [Ek1 [Ek2 [Eksrc _]]].
  rewrite HD in Ek1. injection Ek1 as Ek1.
  rewrite <- Ek1 in Ek2. rewrite Hs2 in Ek2. injection Ek2 as Ek2.
  (* names of sigma_M(I) and sigma_M(D) *)
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I _
              (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 oA dA fuelA M I s1 Hs1)) as [Hn1 Hk1].
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M (Spec.delta_inst.dlo_pres D) _
              (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec
                 (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                 (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                 Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D) s2 Hs2))
    as [Hn2 Hk2].
  destruct Hfv as [_ [[Hfng Hfns] _]].
  rewrite Hfs in Hfng, Hfns. rewrite Hfd in Hfng, Hfns.
  (* every term over sigma_M(D)'s names has an image under the counit *)
  assert (Happ : forall v,
    Spec.base_transform_id_comp.tm_names_in
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s2))
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s2)) v ->
    exists w, Spec.base_transform.tf_apply
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                (Spec.sd_counit.sdo_trans k) v = inl w).
  { apply Proofs.base_transform_id_comp.tm_apply_exists.
    - intros r [e Hr]. rewrite Ek2 in Hr.
      destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  oB dB fuelB M _ _ _ k r e Hk Hr) as [t [_ Ht]].
      exists t. exact Ht.
    - intros y [ty Hy]. rewrite Ek2 in Hy.
      destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  oB dB fuelB M _ _ _ k y ty Hk Hy) as [t [_ Ht]].
      exists t. exact Ht. }
  assert (HGk : forall r, Spec.base_term_type.has_key
                  (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres D)) r ->
                Spec.base_term_type.has_key
                  (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s2)) r).
  { apply sdulf_hk_map. symmetry. exact Hn2. }
  assert (HSk : forall y, Spec.base_term_type.has_key
                  (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D)) y ->
                Spec.base_term_type.has_key
                  (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s2)) y).
  { intros y Hy. rewrite Hk2. exact Hy. }
  assert (Edm : Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans sf)
                = Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans k))
    by (rewrite Etdst, Eksrc, Ek2; reflexivity).
  destruct (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              PresSD_eq_dec (Spec.sigma_trans.sto_trans sf)
              (Spec.sd_counit.sdo_trans k) Edm) as [c Hc].
  - intros [a e] Hp. rewrite Etsrc in Hp. cbn [fst].
    assert (Ha : In a (map fst (Spec.base_instance.inst_gens
                                  (Spec.base_transform.tf_src f)))).
    { rewrite Hfs, <- Hn1. apply in_map_iff. exists (a, e).
      split; [reflexivity|exact Hp]. }
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
                oA dA fuelA oB dB fuelB M f sf a Hsf Ha) as [v [v' [Hv [Hmv Htv]]]].
    rewrite Hfs in Ha. apply in_map_iff in Ha.
    destruct Ha as [[a' e'] [Ea Ha]]. cbn [fst] in Ea. subst a'.
    pose proof (Hfng a v (ex_intro _ e' Ha) Hv) as Hnv.
    pose proof (sdulf_mtt_names V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ _ _ HGk HSk
                  v v' Hnv Hmv) as Hnv'.
    destruct (Happ v' Hnv') as [w Hw].
    exists v', w. split; [exact Htv|exact Hw].
  - intros [s ty] Hp. rewrite Etsrc in Hp. cbn [fst].
    assert (Hs : In s (map fst (Spec.base_instance.inst_sks
                                  (Spec.base_transform.tf_src f)))).
    { rewrite Hfs, <- Hk1. apply in_map_iff. exists (s, ty).
      split; [reflexivity|exact Hp]. }
    destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
                oA dA fuelA oB dB fuelB M f sf s Hsf Hs) as [v [v' [Hv [Hmv Htv]]]].
    rewrite Hfs in Hs. apply in_map_iff in Hs.
    destruct Hs as [[s' ty'] [Es Hs]]. cbn [fst] in Es. subst s'.
    pose proof (Hfns s v (ex_intro _ ty' Hs) Hv) as Hnv.
    pose proof (sdulf_mtt_names V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ _ _ HGk HSk
                  v v' Hnv Hmv) as Hnv'.
    destruct (Happ v' Hnv') as [w Hw].
    exists v', w. split; [exact Htv|exact Hw].
  - exists c. exact Hc.
Qed.

Print Assumptions sdul_fd_g_proof.
Print Assumptions sdul_fd_fp_proof.
