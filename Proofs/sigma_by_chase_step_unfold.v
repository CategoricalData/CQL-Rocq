(* Proof of the step sbc_step_unfold (piece sigma-by-chase).
   Statement: Proofs/sigma_by_chase_iface.v (Definition sbc_step_unfold).
   The proof unfolds sbc_chase, case-splits on its matches, and rebuilds
   the run (sbc_in_run / sbc_done_run) from the equalities found. *)

From CqlCoq Require Import Proofs.sigma_by_chase_iface.

Theorem sbc_step_unfold_proof : Proofs.sigma_by_chase_iface.sbc_step_unfold.
Proof.
  unfold Proofs.sigma_by_chase_iface.sbc_step_unfold.
  intros.
  split.
  - intros v Hv.
    unfold Spec.sigma_by_chase.sbc_chase in Hv.
    cbv zeta in Hv.
    repeat match type of Hv with
    | context [match ?e with _ => _ end] => destruct e eqn:? in Hv
    end.
    all: try discriminate.
    injection Hv as <-.
    match goal with
    | H : _ = Spec.rel_chase.cho_input_satisfied ?J ?t |- _ =>
        exists J, t
    end.
    split.
    + unfold Proofs.sigma_by_chase_iface.sbc_in_run.
      cbv zeta.
      do 3 eexists.
      repeat split; eassumption.
    + reflexivity.
  - intros r v Hv.
    unfold Spec.sigma_by_chase.sbc_chase in Hv.
    cbv zeta in Hv.
    repeat match type of Hv with
    | context [match ?e with _ => _ end] => destruct e eqn:? in Hv
    end.
    all: try discriminate.
    injection Hv as <- <-.
    match goal with
    | H : _ = Spec.rel_chase.cho_done ?r' ?J ?t |- _ =>
        exists J, t
    end.
    split.
    + unfold Proofs.sigma_by_chase_iface.sbc_done_run.
      cbv zeta.
      do 3 eexists.
      repeat split; eassumption.
    + reflexivity.
Qed.

Print Assumptions sbc_step_unfold_proof.
