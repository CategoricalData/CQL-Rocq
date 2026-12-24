(* Proofs for piece pi-fk-path-comp-wide.

   pi_fk_path_comp_wide_proof below is closed, with no axioms.
   The statement is Spec/pi_fk_path_comp_wide.v.

   Route: pi_fk_path_comp_wide_of_long derives the theorem from one named
   Prop, pfcw_want_long_all (Proofs/pi_fk_path_comp_wide_reduce.v),
   the wide reading of pfc_want_long: for paths of length >= 2 the wanted
   values are related by lit_provable rather than by the narrow EQI.
   Lengths 0 and 1 are already discharged there (via pfcw_of_narrow_gen).
   That Prop is proved in Proofs/pi_fk_path_comp_wide_long.v from the
   steps of _shift.v and _kept.v. A generalised congruence step for the
   chain is Proofs/pi_fk_path_comp_wide_cong.v (gcw_main). *)

From CqlCoq Require Import Spec.pi_fk_path_comp_wide.
From CqlCoq Require Proofs.pi_fk_path_comp_wide_reduce.
From CqlCoq Require Proofs.pi_fk_path_comp_wide_long
  Proofs.pi_fk_path_comp_wide_shift Proofs.pi_fk_path_comp_wide_kept.

Lemma pi_fk_path_comp_wide_of_long :
  Proofs.pi_fk_path_comp_wide_reduce.pfcw_want_long_all -> pi_fk_path_comp_wide.
Proof. exact Proofs.pi_fk_path_comp_wide_reduce.pfcw_main_of_long_all. Qed.

Print Assumptions pi_fk_path_comp_wide_of_long.

(* The remaining chain, split as
   _iface.v (step statements), _long.v (assembly), _shift.v, _kept.v. *)
Theorem pi_fk_path_comp_wide_proof : pi_fk_path_comp_wide.
Proof.
  exact (pi_fk_path_comp_wide_of_long
    (Proofs.pi_fk_path_comp_wide_long.pfcw_want_long_all_of_steps
       Proofs.pi_fk_path_comp_wide_shift.pflw_shift_all_proof
       Proofs.pi_fk_path_comp_wide_kept.pflw_kept_all_proof)).
Qed.

Print Assumptions pi_fk_path_comp_wide_proof.
