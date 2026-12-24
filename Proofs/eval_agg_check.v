(* Proofs for piece eval-agg-check. Assembly of the four
   step files:
     eval_agg_check_gate.v     agc_gate, agc_switch
     eval_agg_check_noagg.v    agc_no_agg
     eval_agg_check_accepted.v agc_accepted
     eval_agg_check_okval.v    agc_ok_validated        *)
From CqlCoq Require Import Spec.eval_agg_check.
From CqlCoq Require Proofs.eval_agg_check_gate Proofs.eval_agg_check_noagg
  Proofs.eval_agg_check_accepted Proofs.eval_agg_check_okval.

Definition agc_gate_proof : agc_gate := Proofs.eval_agg_check_gate.agc_gate_step.
Definition agc_no_agg_proof : agc_no_agg := Proofs.eval_agg_check_noagg.agc_no_agg_step.
Definition agc_switch_proof : agc_switch := Proofs.eval_agg_check_gate.agc_switch_step.
Definition agc_accepted_proof : agc_accepted := Proofs.eval_agg_check_accepted.agc_accepted_step.
Definition agc_ok_validated_proof : agc_ok_validated := Proofs.eval_agg_check_okval.agc_ok_validated_step.
