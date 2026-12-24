(* pi_universal_nodup_s06_HB: step s06, pun_step_onto_HB, assembled from
   its five parts with Proofs.pi_universal_nodup_s06.pun6_assemble. The
   taeqs part comes from pun6t_reduce and its two cores. *)
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_s06
  Proofs.pi_universal_nodup_s06_parts Proofs.pi_universal_nodup_s06_part
  Proofs.pi_universal_nodup_s06_build Proofs.pi_universal_nodup_s06_fkeqs
  Proofs.pi_universal_nodup_s06_atteqs Proofs.pi_universal_nodup_s06_taeqs
  Proofs.pi_universal_nodup_s06_tasch.

Definition pun6_HB_taeqs_proof : Proofs.pi_universal_nodup_s06_parts.pun6_HB_taeqs :=
  Proofs.pi_universal_nodup_s06_taeqs.pun6t_reduce
    Proofs.pi_universal_nodup_s06_taeqs.pun6t_core_col_proof
    Proofs.pi_universal_nodup_s06_tasch.pun6t_core_sch_proof.

Definition pun_step_onto_HB_proof : Proofs.pi_universal_nodup_iface.pun_step_onto_HB :=
  Proofs.pi_universal_nodup_s06.pun6_assemble
    Proofs.pi_universal_nodup_s06_part.pun6_HB_part_proof
    Proofs.pi_universal_nodup_s06_build.pun6_HB_build_proof
    Proofs.pi_universal_nodup_s06_fkeqs.pun6_HB_fkeqs_proof
    Proofs.pi_universal_nodup_s06_atteqs.pun6_HB_atteqs_proof
    pun6_HB_taeqs_proof.

Print Assumptions pun_step_onto_HB_proof.
