(* rel_delta_eval_finish for piece rel-delta-eq-eval: the
   assembly (rel_delta_eq_eval_fin_asm.v) applied to the four proved steps
   of rel_delta_eq_eval_fin_iface.v. No axioms, nothing admitted. *)
From CqlCoq Require Spec.rel_delta_eq_eval
  Proofs.rel_delta_eq_eval_fin_asm Proofs.rel_delta_eq_eval_fin_e1
  Proofs.rel_delta_eq_eval_fin_attok Proofs.rel_delta_eq_eval_fin_fkrow
  Proofs.rel_delta_eq_eval_fin_attrow.

Definition rel_delta_eval_finish_proof : Spec.rel_delta_eq_eval.rel_delta_eval_finish :=
  Proofs.rel_delta_eq_eval_fin_asm.rdef_assembly
    Proofs.rel_delta_eq_eval_fin_e1.rdef_step_e1_proof
    Proofs.rel_delta_eq_eval_fin_attok.rdef_step_att_ok_proof
    Proofs.rel_delta_eq_eval_fin_fkrow.rdef_step_fk_row_proof
    Proofs.rel_delta_eq_eval_fin_attrow.rdef_step_att_row_proof.

Print Assumptions rel_delta_eval_finish_proof.
