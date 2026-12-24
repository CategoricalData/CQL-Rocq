(* Step rdec_step_talg_eq_bwd (piece rel-delta-eq-eval, co-eval half).
   Not proved in this file: it holds imports and checks only. Nothing
   admitted, no axioms. *)
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.
Set Warnings "-register-all".
Check Proofs.rel_delta_eq_eval_cv_iface.rdec_step_talg_eq_bwd.
Check Proofs.eval_id_law_c4.c4_model_weak_of.
