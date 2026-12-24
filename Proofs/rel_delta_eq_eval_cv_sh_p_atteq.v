(* rdec_sh_p_atteq is not proved; it is stated below as a gap. The
   extraction lemmas for P (pae_where_in, pae_att_in, pae_fksk_in, all
   closed) are in Proofs/rel_delta_eq_eval_cv_sh_p_atteq_eqs.v.
   No Admitted, no axioms. *)
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_p_atteq_eqs.

(* Remaining goal, as a gap. *)
Definition rdec_sh_p_atteq_gap : Prop :=
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_p_atteq.

Print Assumptions rdec_sh_p_atteq_gap.
