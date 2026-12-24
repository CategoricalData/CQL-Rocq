(* sigma-by-chase: sbc2_rules_of_no_triggers, closed.
   Combines rnt_assembly with the six rnt pieces. *)
From CqlCoq Require Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_rnt_assembly
  Proofs.sigma_by_chase_sub_rnt_map_att Proofs.sigma_by_chase_sub_rnt_map_fk
  Proofs.sigma_by_chase_sub_rnt_C_sorts Proofs.sigma_by_chase_sub_rnt_lit_sort
  Proofs.sigma_by_chase_sub_rnt_lift_sort Proofs.sigma_by_chase_sub_rnt_subst_sort.

Theorem sbc2_rules_of_no_triggers_proof :
  Proofs.sigma_by_chase_iface2.sbc2_rules_of_no_triggers.
Proof.
  exact (Proofs.sigma_by_chase_rnt_assembly.sbc2_rules_of_no_triggers_proof_of
    Proofs.sigma_by_chase_sub_rnt_map_att.rnt_map_att_proof
    Proofs.sigma_by_chase_sub_rnt_map_fk.rnt_map_fk_proof
    Proofs.sigma_by_chase_sub_rnt_C_sorts.rnt_C_sorts_proof
    Proofs.sigma_by_chase_sub_rnt_lit_sort.rnt_lit_sort_proof
    Proofs.sigma_by_chase_sub_rnt_lift_sort.rnt_lift_sort_proof
    Proofs.sigma_by_chase_sub_rnt_subst_sort.rnt_subst_sort_proof).
Qed.

Print Assumptions sbc2_rules_of_no_triggers_proof.
