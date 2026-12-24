(* Proofs for piece rel-delta-eq-eval. Statements: Spec/rel_delta_eq_eval.v.
   rel_delta_eval_iso_proof: proved in Proofs/rel_delta_eq_eval_iso.v.
   rel_delta_eval_finish_proof: proved in Proofs/rel_delta_eq_eval_fin.v.
   rel_delta_coeval_iso_proof: open.
   No axioms, nothing admitted. *)
From CqlCoq Require Spec.rel_delta_eq_eval Proofs.rel_delta_eq_eval_iso
  Proofs.rel_delta_eq_eval_fin.

Definition rel_delta_eval_iso_proof : Spec.rel_delta_eq_eval.rel_delta_eval_iso :=
  Proofs.rel_delta_eq_eval_iso.rel_delta_eval_iso_proof.

Definition rel_delta_eval_finish_proof : Spec.rel_delta_eq_eval.rel_delta_eval_finish :=
  Proofs.rel_delta_eq_eval_fin.rel_delta_eval_finish_proof.
