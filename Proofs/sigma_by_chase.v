(* sigma-by-chase: proof of the statement
   Spec.sigma_by_chase.sigma_by_chase_iso.
   The whole chain of levels is in sigma_by_chase_plumbing.v
   (sbc_from_iface5); this file supplies its fourteen iface5 pieces. *)
From CqlCoq Require Spec.sigma_by_chase Proofs.sigma_by_chase_plumbing.
From CqlCoq Require
  Proofs.sigma_by_chase_sub5_gens_cls Proofs.sigma_by_chase_sub5_eqs_cls
  Proofs.sigma_by_chase_sub5_ab_in Proofs.sigma_by_chase_sub5_litp_kit
  Proofs.sigma_by_chase_sub5_en_sort Proofs.sigma_by_chase_sub5_concl_sort
  Proofs.sigma_by_chase_sub5_trig_cover Proofs.sigma_by_chase_sub5_fired
  Proofs.sigma_by_chase_sub5_round_glue Proofs.sigma_by_chase_sub5_q_key
  Proofs.sigma_by_chase_sub5_rule_back Proofs.sigma_by_chase_sub5_qgens_glue
  Proofs.sigma_by_chase_sub5_check_glue Proofs.sigma_by_chase_sub5_qeqs_glue.

Theorem sigma_by_chase_iso_proof : Spec.sigma_by_chase.sigma_by_chase_iso.
Proof.
  exact (Proofs.sigma_by_chase_plumbing.sbc_from_iface5
    Proofs.sigma_by_chase_sub5_gens_cls.sbc5_gens_cls_proof
    Proofs.sigma_by_chase_sub5_eqs_cls.sbc5_eqs_cls_proof
    Proofs.sigma_by_chase_sub5_ab_in.sbc5_ab_in_proof
    Proofs.sigma_by_chase_sub5_litp_kit.sbc5_litp_kit_proof
    Proofs.sigma_by_chase_sub5_en_sort.sbc5_en_sort_proof
    Proofs.sigma_by_chase_sub5_concl_sort.sbc5_concl_sort_proof
    Proofs.sigma_by_chase_sub5_trig_cover.sbc5_trig_cover_proof
    Proofs.sigma_by_chase_sub5_fired.sbc5_fired_proof
    Proofs.sigma_by_chase_sub5_round_glue.sbc5_round_glue_proof
    Proofs.sigma_by_chase_sub5_q_key.sbc5_q_key_proof
    Proofs.sigma_by_chase_sub5_rule_back.sbc5_rule_back_proof
    Proofs.sigma_by_chase_sub5_qgens_glue.sbc5_qgens_glue_proof
    Proofs.sigma_by_chase_sub5_check_glue.sbc5_check_glue_proof
    Proofs.sigma_by_chase_sub5_qeqs_glue.sbc5_qeqs_glue_proof).
Qed.

Print Assumptions sigma_by_chase_iso_proof.
