(* Assembly of interface 5 (piece sigma-by-chase).
   Three leaves (sq_qgens_AB, sk3_rest, sqe_split) from the pieces of
   Proofs.sigma_by_chase_iface5, with the proved sbc3_parts_shape_proof
   and sbc3_c_node_proof filled in. The pieces are proved in the
   Proofs/sigma_by_chase_sub5_*.v files. *)
From CqlCoq Require Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_qgens Proofs.sigma_by_chase_sub3_check
  Proofs.sigma_by_chase_sub3_qeqs Proofs.sigma_by_chase_sub3_parts_shape
  Proofs.sigma_by_chase_sub3_c_node.
Import Proofs.sigma_by_chase_iface5.

(* The A/B half of sbc3_qgens. *)
Theorem sbc5_qgens_AB :
  sbc5_gens_cls -> sbc5_ab_in -> sbc5_aaa_at -> sbc5_litp_kit ->
  sbc5_trig_cover -> sbc5_fired -> sbc5_round_glue -> sbc5_q_key ->
  sbc5_qgens_glue ->
  Proofs.sigma_by_chase_sub3_qgens.sq_qgens_AB.
Proof.
  intros Hg Hab Haaa Hkit Htc Hf Hrg Hk Hglue.
  pose proof (Hrg Htc Hf Hkit) as Hrr.
  exact (Hglue Hg Hab Haaa Hkit Hk Hrr).
Qed.
Print Assumptions sbc5_qgens_AB.

(* inst_wf clauses 3-5 of the pushout's presentation. *)
Theorem sbc5_check_rest :
  sbc5_sch -> sbc5_gens_cls -> sbc5_sks_cls -> sbc5_eqs_cls -> sbc5_ab_in ->
  sbc5_rename_sort -> sbc5_en_sort -> sbc5_concl_sort -> sbc5_check_glue ->
  Proofs.sigma_by_chase_sub3_check.sk3_rest.
Proof.
  intros Hs Hg Hk He Hab Hy1 Hy2 Hy3 Hglue.
  exact (Hglue Proofs.sigma_by_chase_sub3_parts_shape.sbc3_parts_shape_proof
    Proofs.sigma_by_chase_sub3_c_node.sbc3_c_node_proof
    Hs Hg Hk He Hab Hy1 Hy2 Hy3).
Qed.
Print Assumptions sbc5_check_rest.

(* The split of sbc3_qeqs (third target). *)
Theorem sbc5_qeqs_split :
  sbc5_eqs_cls -> sbc5_aaa_at -> sbc5_litp_kit ->
  sbc5_trig_cover -> sbc5_fired -> sbc5_round_glue -> sbc5_q_key ->
  sbc5_rule_back -> sbc5_qeqs_glue ->
  Proofs.sigma_by_chase_sub3_qeqs.sqe_split.
Proof.
  intros He Haaa Hkit Htc Hf Hrg Hk Hrb Hglue.
  pose proof (Hrg Htc Hf Hkit) as Hrr.
  exact (Hglue He Haaa Hk Hrr Hrb Hkit).
Qed.
Print Assumptions sbc5_qeqs_split.
