(* rdec_sh_n_att_of (piece rel-delta-eq-eval).
   Closes the gap rdec_nao_wsort of Proofs/rel_delta_eq_eval_cv_sh_n_att_of.v
   by route 2: the att step gives peq (t_att a t) (rde_up w); rde_up w then
   has t_att a t's sort inl ty in P's theory, and the sort comes back to w
   in JA's theory (sort_back_col2, helper file _n_att_of_back.v). Objects:
   P's collage literals are shared values by rdec_sh_lits (hypothesis). *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct.
From CqlCoq Require Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.base_mapping Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_query Spec.pi_coquery
  Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check Spec.pi_universal
  Spec.eval_id_law Spec.rel_delta_eq_eval Spec.declare_monotone
  Spec.base_inst_model_sound Spec.base_typeside Spec.pi_inst.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_presents
  Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.eval_id_law_c4_onto Proofs.dpf_l_sort_a Proofs.declare_monotone
  Proofs.pu_eq_with_trans Proofs.base_saturate
  Proofs.eval_coeval_id_presents_two Proofs.base_decide_sound
  Proofs.rel_delta_eq_eval_cv_sh_n_att_of
  Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back
  Proofs.eval_id_law_c4_hyps_syms Proofs.pi_coquery Proofs.eval_coeval
  Proofs.eval_id_law_c4.
Import Proofs.rel_delta_eq_eval_cv_sh_n_att_of.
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

Theorem rdec_sh_n_att_of_of_lits :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_lits ->
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_att_of.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_att_of.
  intros Lits Hdok Honto Hatt.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd.
  intros a t ty Hps.
  destruct (Hdok TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as [dl Hdl].
  destruct (rdec_step_presents_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA
    gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as [_ [HPS [_ Hends]]].
  specialize (Honto TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl) as Honto.
  specialize (Hatt TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl) as Hatt.
  specialize (Lits TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd) as Lits.
  cbv zeta in Honto, Hatt, Lits.
  unfold Spec.eval_id_law.eil_pres_sort, Spec.pi_universal.pu_sort_with in Hps.
  rewrite Proofs.declare_monotone.dm_pu_th in Hps.
  unfold Spec.base_decide_sound.sort_of in Hps.
  apply ks_att_inv in Hps.
  destruct Hps as [s0 [Hsl Hs0]].
  cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hsl, Hs0.
  rewrite att_lk in Hsl.
  change (col_atts (Spec.pi_inst.pi_declare _ _)) with (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out))) in Hsl.
  change (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out))) with (sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres out))) in Hsl.
  rewrite HPS in Hsl.
  destruct (key_lookup Att1_eq_dec a (sch_atts (Spec.base_mapping.map_src F)))
    as [[e0 ty0]|] eqn:Hk; cbn in Hsl; [|discriminate Hsl].
  inversion Hsl; subst.
  assert (Hs0' := Hs0).
  apply ent_down in Hs0.
  pose proof (Hends a e0 ty (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk))
    as He.
  destruct (Honto e0 t He Hs0) as [l [r [gg [Hl [Hr [Hg Hpp]]]]]].
  destruct (Hatt a e0 ty l r gg Hk Hl Hr Hg) as [w [Hw Hpeq]].
  assert (Hfin : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      (t_att a t) (Spec.rel_delta_eq_eval.rde_up w)).
  { assert (Hk' : key_lookup Att1_eq_dec a
        (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
        = Some (e0, ty)).
    { change (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
        with (sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres out))).
      rewrite HPS. exact Hk. }
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpp) as [_ [s1 [Hs1 Hs2]]].
    assert (Hs3 : s1 = inr e0).
    { unfold Spec.base_decide_sound.sort_of in Hs1.
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hs1.
      rewrite Hs0 in Hs1. congruence. }
    subst s1.
    assert (H1 : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (t_att a t) (t_att a (t_gen gg))).
    { eapply pv_att with (s := inl ty); [exact Hpp| |].
      - eapply att_sort_intro; [exact Hk'|exact Hs0].
      - eapply att_sort_intro; [exact Hk'|exact Hs2]. }
    assert (H2 : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      (t_att a t) (t_att a (t_gen gg))).
    { unfold Spec.pi_universal.pu_eq_with.
      pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof
        as D.
      unfold Spec.declare_monotone.declare_monotone_th_with_provable in D.
      eapply D with (js1 := []) (ts1 := []).
      - intros p Hp. unfold Spec.declare_monotone.dm_declared,
          Spec.pi_universal.pu_term_values in Hp. cbn in Hp. destruct Hp.
      - exact H1. }
    refine (Proofs.pu_eq_with_trans.pu_eq_with_trans_in_proof _ _ _ _ _ _ _ _ _ _
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      _ _ Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      [t_att a t; Spec.rel_delta_eq_eval.rde_up w] (t_att a t)
      (t_att a (t_gen gg)) (Spec.rel_delta_eq_eval.rde_up w) _ H2 Hpeq).
    intros p Hp. unfold Spec.declare_monotone.dm_declared,
      Spec.pi_universal.pu_term_values in *.
    apply in_app_or in Hp. apply in_or_app.
    destruct Hp as [Hp|Hp]; [left; exact Hp|right].
    apply filter_In in Hp. destruct Hp as [Hp Ha']. apply filter_In.
    split; [|exact Ha'].
    apply in_flat_map in Hp. destruct Hp as (t0 & Ht & Hpt).
    apply in_flat_map. exists t0. split; [|exact Hpt].
    cbn in Ht. destruct Ht as [<-|[<-|[<-|[]]]].
    + left. reflexivity.
    + cbn in Hpt. destruct Hpt.
    + right. left. reflexivity. }
  exists w. split; [|exact Hfin].
  assert (Hk' : key_lookup Att1_eq_dec a
      (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
      = Some (e0, ty)).
  { change (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
      with (sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres out))).
    rewrite HPS. exact Hk. }
  pose proof (Proofs.eval_id_law_c4_hyps_syms.c4hs_cv_ok_pres o d fuel order
    reduction require fast XJ XQ _ _ _ _ out Hcoe) as ZHP.
  destruct (Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back.cep_sks_form V Ty Sym
    En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec _ _ _ _ _ ZHP) as [Zss [ZHsks ZHss]].
  assert (ZHsig : col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))
    = col_sig (inst_collage (Spec.eval_id_law.eil_talg_pres
                               (Spec.base_mapping.map_dst F) JA))).
  { unfold col_sig. cbn. rewrite HPS. exact (f_equal Spec.base_typeside.ts_sig HTS). }
  pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfin) as [_ [s1 [ZHs1 ZHs2]]].
  rewrite Proofs.declare_monotone.dm_pu_th in ZHs1, ZHs2.
  unfold Spec.base_decide_sound.sort_of in ZHs1.
  apply ks_att_inv in ZHs1. destruct ZHs1 as [s0 [ZHsl _]].
  cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in ZHsl.
  rewrite att_lk in ZHsl.
  change (col_atts (Spec.pi_inst.pi_declare _ _))
    with (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out))) in ZHsl.
  rewrite Hk' in ZHsl. cbn in ZHsl. injection ZHsl as _ ZEs1. subst s1.
  assert (ZEup : Spec.rel_delta_eq_eval.rde_up w
    = @Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back.up_tm V Ty Sym Fk1 Att1
        En2 Sk Att2 Obj w) by reflexivity.
  rewrite ZEup in ZHs2.
  unfold Spec.eval_id_law.eil_talg_sort, Spec.eval_id_law.eil_pres_sort,
    Spec.pi_universal.pu_sort_with.
  rewrite Proofs.declare_monotone.dm_pu_th.
  edestruct (Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back.sort_back_col2
    V Ty Sym Fk1 Att1 En1 En2 Sk Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec En1_eq_dec Sk_eq_dec Att2_eq_dec
    Obj_eq_dec
    (Spec.pi_inst.pi_declare
       (inst_collage (Spec.eval_id_law.eil_talg_pres (Spec.base_mapping.map_dst F) JA))
       (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
          (Spec.eval_id_law.eil_talg_pres (Spec.base_mapping.map_dst F) JA)
          (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
             (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
          [w]))
    (Spec.pi_inst.pi_declare (inst_collage (Spec.eval_coeval.cv_out_pres out))
       (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
          (Spec.eval_coeval.cv_out_pres out)
          (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
             (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
          [t_att a t; Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back.up_tm w])))
    as [s' [Es' Hs']];
    [| | |exact (fun o0 ty0 ZH0 => ZH0)|exact ZHs2|].
  - exact ZHsig.
  - intros y ty0 ZH0.
    change (key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
      Sk_eq_dec Att2_eq_dec) (inr y)
      (inst_sks (Spec.eval_coeval.cv_out_pres out)) = Some ty0) in ZH0.
    rewrite ZHsks in ZH0.
    change (key_lookup (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) y (talg_sks JA)
      = Some ty0).
    exact (Proofs.rel_delta_eq_eval_cv_sh_n_att_of_back.kl_inr_app _ _ _ _ ZHss
      y ty0 ZH0).
  - intros o0 ty0 ZHw ZHp.
    apply Proofs.eval_id_law_c4_onto.col_objs_decl in ZHp.
    apply Proofs.eval_id_law_c4_onto.col_objs_decl.
    destruct ZHp as [ZHp|ZHp].
    + right. unfold Spec.declare_monotone.dm_declared. apply in_or_app. left.
      apply (proj2 Lits). exact ZHp.
    + unfold Spec.declare_monotone.dm_declared in ZHp |- *.
      apply in_app_or in ZHp. destruct ZHp as [ZHp|ZHp].
      * right. apply in_or_app. left. exact ZHp.
      * unfold Spec.pi_universal.pu_term_values in ZHp |- *.
        apply filter_In in ZHp. destruct ZHp as [_ ZHacc].
        right. apply in_or_app. right. apply filter_In. split.
        -- cbn [flat_map]. rewrite app_nil_r. exact ZHw.
        -- rewrite <- ZHsig. exact ZHacc.
  - destruct s' as [ty'|[]]. cbn in Es'. injection Es' as <-. exact Hs'.
Qed.


Print Assumptions rdec_sh_n_att_of_of_lits.
