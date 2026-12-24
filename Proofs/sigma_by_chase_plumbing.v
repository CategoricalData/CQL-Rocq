(* sigma-by-chase: the whole chain from the open iface5
   pieces to the statement. Checks that every assembly fits. Once the
   ten open pieces are proved, Proofs/sigma_by_chase.v applies this. *)
From CqlCoq Require Spec.sigma_by_chase.
From CqlCoq Require Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface4 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_assembly Proofs.sigma_by_chase_assembly2
  Proofs.sigma_by_chase_assembly3 Proofs.sigma_by_chase_assembly4
  Proofs.sigma_by_chase_assembly5 Proofs.sigma_by_chase_sub_round_stage.
From CqlCoq Require
  Proofs.sigma_by_chase_step_unfold Proofs.sigma_by_chase_step_iso_rows
  Proofs.sigma_by_chase_step_iso_nulls Proofs.sigma_by_chase_step_iso_vals
  Proofs.sigma_by_chase_step_sig_pres Proofs.sigma_by_chase_step_sig_rows
  Proofs.sigma_by_chase_step_sig_nulls Proofs.sigma_by_chase_step_in_nulls
  Proofs.sigma_by_chase_step_done_nulls.
From CqlCoq Require
  Proofs.sigma_by_chase_sub_guarded_presents Proofs.sigma_by_chase_sub_sat_typed
  Proofs.sigma_by_chase_sub_sig_inst_check Proofs.sigma_by_chase_sub_sig_saturated
  Proofs.sigma_by_chase_sub_input_stage Proofs.sigma_by_chase_sub_loop_stage
  Proofs.sigma_by_chase_sub_stage_in Proofs.sigma_by_chase_sub_stage_done
  Proofs.sigma_by_chase_sub_stage_rows Proofs.sigma_by_chase_sub_stage_vals
  Proofs.sigma_by_chase_sub_talg_sound Proofs.sigma_by_chase_sub_talg_complete
  Proofs.sigma_by_chase_sub_read_r1 Proofs.sigma_by_chase_sub_read_r2
  Proofs.sigma_by_chase_sub_read_r3 Proofs.sigma_by_chase_sub_rules_of_no_triggers_done.
From CqlCoq Require
  Proofs.sigma_by_chase_sub3_parts_shape Proofs.sigma_by_chase_sub3_compose_img
  Proofs.sigma_by_chase_sub3_c_node Proofs.sigma_by_chase_sub3_rename_lit
  Proofs.sigma_by_chase_sub3_declared Proofs.sigma_by_chase_sub3_igens
  Proofs.sigma_by_chase_sub3_isks Proofs.sigma_by_chase_sub3_ieqs
  Proofs.sigma_by_chase_sub3_qsks Proofs.sigma_by_chase_sub3_qgens
  Proofs.sigma_by_chase_sub3_check Proofs.sigma_by_chase_sub3_qeqs.
From CqlCoq Require
  Proofs.sigma_by_chase_sub4_back_hom Proofs.sigma_by_chase_sub4_back_theta
  Proofs.sigma_by_chase_sub4_theta_hom_inst.
From CqlCoq Require
  Proofs.sigma_by_chase_sub5_sch Proofs.sigma_by_chase_sub5_sks_cls
  Proofs.sigma_by_chase_sub5_aaa_at Proofs.sigma_by_chase_sub5_rename_sort.

Module I5 := Proofs.sigma_by_chase_iface5.

Theorem sbc_from_iface5 :
  I5.sbc5_gens_cls -> I5.sbc5_eqs_cls -> I5.sbc5_ab_in -> I5.sbc5_litp_kit ->
  I5.sbc5_en_sort -> I5.sbc5_concl_sort -> I5.sbc5_trig_cover -> I5.sbc5_fired ->
  I5.sbc5_round_glue -> I5.sbc5_q_key -> I5.sbc5_rule_back ->
  I5.sbc5_qgens_glue -> I5.sbc5_check_glue -> I5.sbc5_qeqs_glue ->
  Spec.sigma_by_chase.sigma_by_chase_iso.
Proof.
  intros Hg He Hab Hkit Hen Hcs Htc Hf Hrg Hqk Hrb Hqg Hcg Hqe.
  pose proof Proofs.sigma_by_chase_sub5_sch.sbc5_sch_proof as Hs.
  pose proof Proofs.sigma_by_chase_sub5_sks_cls.sbc5_sks_cls_proof as Hk.
  pose proof Proofs.sigma_by_chase_sub5_aaa_at.sbc5_aaa_at_proof as Haaa.
  pose proof Proofs.sigma_by_chase_sub5_rename_sort.sbc5_rename_sort_proof as Hrs.
  (* level 3 *)
  pose proof (Proofs.sigma_by_chase_sub3_qgens.sq_main_of_AB
    (Proofs.sigma_by_chase_assembly5.sbc5_qgens_AB Hg Hab Haaa Hkit Htc Hf Hrg Hqk Hqg)) as Hqgens.
  pose proof (Proofs.sigma_by_chase_sub3_check.sbc3_check_of_rest
    (Proofs.sigma_by_chase_assembly5.sbc5_check_rest Hs Hg Hk He Hab Hrs Hen Hcs Hcg)) as Hcheck.
  pose proof (Proofs.sigma_by_chase_sub3_qeqs.sqe_qeqs_of_split
    (Proofs.sigma_by_chase_assembly5.sbc5_qeqs_split He Haaa Hkit Htc Hf Hrg Hqk Hrb Hqe)) as Hqeqs.
  pose proof (Proofs.sigma_by_chase_sub_round_stage.srs_reduce
    (Proofs.sigma_by_chase_assembly3.sbc3_assembly
      Proofs.sigma_by_chase_sub3_parts_shape.sbc3_parts_shape_proof
      Proofs.sigma_by_chase_sub3_compose_img.sbc3_compose_img_proof
      Proofs.sigma_by_chase_sub3_c_node.sbc3_c_node_proof
      Proofs.sigma_by_chase_sub3_rename_lit.sbc3_rename_lit_proof
      Hcheck
      Proofs.sigma_by_chase_sub3_declared.sbc3_declared_proof
      Proofs.sigma_by_chase_sub3_igens.sbc3_igens_proof
      Proofs.sigma_by_chase_sub3_isks.sbc3_isks_proof
      Proofs.sigma_by_chase_sub3_ieqs.sbc3_ieqs_proof
      Hqgens
      Proofs.sigma_by_chase_sub3_qsks.sbc3_qsks_proof
      Hqeqs)) as Hround.
  (* level 4 *)
  pose proof (Proofs.sigma_by_chase_assembly4.sbc4_assembly
    Proofs.sigma_by_chase_sub4_back_hom.sbc4_back_hom_proof
    Proofs.sigma_by_chase_sub4_back_theta.sbc4_back_theta_proof
    Proofs.sigma_by_chase_sub4_theta_hom_inst.sbc4_theta_hom_proof) as Hr4.
  (* level 2 *)
  pose proof Proofs.sigma_by_chase_sub_guarded_presents.sbc2_guarded_presents_proof as Hgp.
  pose proof Proofs.sigma_by_chase_sub_sat_typed.sbc2_sat_typed_proof as Hst.
  pose proof Proofs.sigma_by_chase_sub_sig_inst_check.sbc2_sig_inst_check_proof as Hsic.
  pose proof Proofs.sigma_by_chase_sub_talg_sound.sbc2_talg_sound_proof as Hts.
  pose proof Proofs.sigma_by_chase_sub_talg_complete.sbc2_talg_complete_proof as Htcp.
  pose proof Proofs.sigma_by_chase_sub_read_r1.sbc2_read_r1_proof as Hr1.
  pose proof Proofs.sigma_by_chase_sub_read_r2.sbc2_read_r2_proof as Hr2.
  pose proof Proofs.sigma_by_chase_sub_read_r3.sbc2_read_r3_proof as Hr3.
  pose proof Proofs.sigma_by_chase_sub_stage_rows.sbc2_stage_rows_proof as Hrows.
  pose proof Proofs.sigma_by_chase_sub_rules_of_no_triggers_done.sbc2_rules_of_no_triggers_proof as Hnt.
  assert (Hin : Proofs.sigma_by_chase_iface2.sbc2_input_stage)
    by (eapply Proofs.sigma_by_chase_sub_input_stage.sbc2_input_stage_proof; eauto).
  assert (Hloop : Proofs.sigma_by_chase_iface2.sbc2_loop_stage)
    by (eapply Proofs.sigma_by_chase_sub_loop_stage.sbc2_loop_stage_proof; eauto).
  assert (Hsin : Proofs.sigma_by_chase_iface2.sbc2_stage_in)
    by (eapply Proofs.sigma_by_chase_sub_stage_in.sbc2_stage_in_proof; eauto).
  assert (Hsdn : Proofs.sigma_by_chase_iface2.sbc2_stage_done)
    by (eapply Proofs.sigma_by_chase_sub_stage_done.sbc2_stage_done_proof; eauto).
  assert (Hsv : Proofs.sigma_by_chase_iface2.sbc2_stage_vals)
    by (eapply Proofs.sigma_by_chase_sub_stage_vals.sbc2_stage_vals_proof; eauto).
  assert (Hsat : Proofs.sigma_by_chase_iface2.sbc2_sig_saturated)
    by (eapply Proofs.sigma_by_chase_sub_sig_saturated.sbc2_sig_saturated_proof; eauto).
  destruct (Proofs.sigma_by_chase_assembly2.sbc2_assembly
    Hsat Hts Htcp Hsin Hsdn Hnt Hr1 Hr2 Hr3 Hr4 Hrows Hsv)
    as (Hsigv & Hinr & Hinv & Hdnr & Hdnv).
  (* level 1 *)
  exact (Proofs.sigma_by_chase_assembly.sbc_assembly
    Proofs.sigma_by_chase_step_unfold.sbc_step_unfold_proof
    Proofs.sigma_by_chase_step_iso_rows.sbc_step_iso_rows_proof
    Proofs.sigma_by_chase_step_iso_nulls.sbc_step_iso_nulls_proof
    Proofs.sigma_by_chase_step_iso_vals.sbc_step_iso_vals_proof
    Proofs.sigma_by_chase_step_sig_pres.sbc_step_sig_pres_proof
    Proofs.sigma_by_chase_step_sig_rows.sbc_step_sig_rows_proof
    Proofs.sigma_by_chase_step_sig_nulls.sbc_step_sig_nulls_proof
    Hsigv Hinr
    Proofs.sigma_by_chase_step_in_nulls.sbc_step_in_nulls_proof
    Hinv Hdnr
    Proofs.sigma_by_chase_step_done_nulls.sbc_step_done_nulls_proof
    Hdnv).
Qed.

Print Assumptions sbc_from_iface5.
