(* Proofs for Spec/sigma_types_iff.v: the final assembly.

   - sigma_types_repr_proof: proved here, from the base reduction
     sigma_types_repr_of_bridge_rows_gap and the proved pieces
     map-trans-respects, sigma-talg-presents-repr, sigma-types-commute.
   - sigma_types_if_of_open, sigma_types_iff_of_open: closed reductions.
     Each takes two Props as hypotheses:
       Proofs.sigma_types_if_g35.faith_bwd_gen  (G3/G5 backward half)
       Proofs.sigma_types_if.gap_conserv        (G9)
   - sigma_types_if_proof, sigma_types_iff_proof: those two reductions
     applied to faith_bwd_gen_proof (Proofs/sigma_types_if_fbg.v) and
     gap_conserv_proof (Proofs/sigma_types_if_g9m8.v).

   The base lemmas live in Proofs.sigma_types_iff_base; every name from
   another proof file is written in full. *)

From CqlCoq Require Import Spec.sigma_types_iff.
From CqlCoq Require Spec.map_trans_respects Spec.sigma_talg_presents_repr
  Spec.sigma_types_commute.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.map_trans_respects
  Proofs.sigma_talg_presents_repr Proofs.sigma_types_commute.
From CqlCoq Require Proofs.sigma_types_if Proofs.sigma_types_if_fbg Proofs.sigma_types_if_g9m8
  Proofs.sigma_types_if_g124
  Proofs.sigma_types_if_g35 Proofs.sigma_types_if_g6 Proofs.sigma_types_if_g7
  Proofs.sigma_types_if_g8 Proofs.sigma_types_if_eqs Proofs.sigma_types_if_ffg.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Proposition 7.12, the represented step: proved outright.             *)
(* ------------------------------------------------------------------ *)

(* The base's br_commute gap is the sigma_types_commute. *)
Lemma sigma_commute_gap_proof : Proofs.sigma_types_iff_base.sigma_commute_gap.
Proof.
  exact Proofs.sigma_types_commute.sigma_types_commute_proof.
Qed.

Theorem sigma_types_repr_proof : sigma_types_repr.
Proof.
  exact (Proofs.sigma_types_iff_base.sigma_types_repr_of_bridge_rows_gap
           Proofs.map_trans_respects.map_trans_sorted_obs_proof
           Proofs.map_trans_respects.map_trans_eq_obs_proof
           Proofs.sigma_talg_presents_repr.sigma_talg_presents_repr_proof
           sigma_commute_gap_proof).
Qed.

(* ------------------------------------------------------------------ *)
(* sigma_types_if: reduced to the two open Props.                       *)
(* ------------------------------------------------------------------ *)

Lemma gap_faith_I_of_open :
  Proofs.sigma_types_if_g35.faith_bwd_gen -> Proofs.sigma_types_if.gap_faith_I.
Proof.
  intro FB.
  exact (Proofs.sigma_types_if_g35.gap_faith_I_of
           Proofs.sigma_types_if_ffg.faith_fwd_gen_proof FB
           Proofs.sigma_types_if_eqs.eqs_sorted_I_proof).
Qed.

Lemma gap_faith_J_of_open :
  Proofs.sigma_types_if_g35.faith_bwd_gen -> Proofs.sigma_types_if.gap_faith_J.
Proof.
  intro FB.
  exact (Proofs.sigma_types_if_g35.gap_faith_J_of
           Proofs.sigma_types_if_ffg.faith_fwd_gen_proof FB
           Proofs.sigma_types_if_eqs.eqs_sorted_J_proof).
Qed.

Lemma sigma_types_if_of_open :
  Proofs.sigma_types_if_g35.faith_bwd_gen ->
  Proofs.sigma_types_if.gap_conserv ->
  sigma_types_if.
Proof.
  intros FB G9.
  exact (Proofs.sigma_types_if.sigma_types_if_of_gaps
           Proofs.sigma_types_if_g124.gap_tot_I_proof
           Proofs.sigma_types_if_g124.gap_back_I_proof
           (gap_faith_I_of_open FB)
           Proofs.sigma_types_if_g124.gap_back_J_proof
           (gap_faith_J_of_open FB)
           Proofs.sigma_types_if_g6.gap_commute_proof
           Proofs.sigma_types_if_g7.gap_trans_eq_proof
           Proofs.sigma_types_if_g8.gap_full_proof
           G9).
Qed.

(* sigma_types_if_proof: faith_bwd_gen (sigma_types_if_fbg.v) and
   gap_conserv (sigma_types_if_g9m8.v) plugged into sigma_types_if_of_open. *)
Theorem sigma_types_if_proof : sigma_types_if.
Proof.
  exact (sigma_types_if_of_open
           Proofs.sigma_types_if_fbg.faith_bwd_gen_proof
           Proofs.sigma_types_if_g9m8.gap_conserv_proof).
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition 7.12, from the same two Props.                           *)
(* ------------------------------------------------------------------ *)

Lemma sigma_types_iff_of_open :
  Proofs.sigma_types_if_g35.faith_bwd_gen ->
  Proofs.sigma_types_if.gap_conserv ->
  sigma_types_iff.
Proof.
  intros FB G9.
  exact (Proofs.sigma_types_iff_base.sigma_types_iff_of
           (sigma_types_if_of_open FB G9) sigma_types_repr_proof).
Qed.

(* sigma_types_iff_proof: the same two proofs plugged into
   sigma_types_iff_of_open. *)
Theorem sigma_types_iff_proof : sigma_types_iff.
Proof.
  exact (sigma_types_iff_of_open
           Proofs.sigma_types_if_fbg.faith_bwd_gen_proof
           Proofs.sigma_types_if_g9m8.gap_conserv_proof).
Qed.

Print Assumptions sigma_types_repr_proof.
Print Assumptions sigma_types_if_of_open.
Print Assumptions sigma_types_iff_of_open.
Print Assumptions sigma_types_if_proof.
Print Assumptions sigma_types_iff_proof.
