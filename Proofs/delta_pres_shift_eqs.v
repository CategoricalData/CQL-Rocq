(* Proofs for piece delta-pres-shift-eqs (Spec/delta_pres_shift_eqs.v).
   dpse_row_is_pfc_proof holds by unfolding. delta_pres_shift_eqs_proof
   applies the reduction dpse_from_gaps2 (Proofs/delta_pres_shift_eqs_reduce2.v)
   to the gap proofs in Proofs/delta_pres_shift_eqs_gap_*.v. Both are closed
   under the global context. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.delta_pres_shift_eqs.

Set Warnings "-register-all".

Lemma dpse_row_is_pfc_proof : dpse_row_is_pfc.
Proof.
  unfold dpse_row_is_pfc. intros. reflexivity.
Qed.

Print Assumptions dpse_row_is_pfc_proof.

(* Assembly: the reduction dpse_from_gaps2
   (Proofs/delta_pres_shift_eqs_reduce2.v) applied to the gap proofs. *)
From CqlCoq Require Proofs.delta_pres_shift_eqs_reduce2
  Proofs.delta_pres_shift_eqs_gap_att Proofs.delta_pres_shift_eqs_gap_fk
  Proofs.delta_pres_shift_eqs_gap_struct Proofs.delta_pres_shift_eqs_gap_att2
  Proofs.delta_pres_shift_eqs_gap_att3 Proofs.delta_pres_shift_eqs_gap_att4
  Proofs.delta_pres_shift_eqs_gap_eqs Proofs.delta_pres_shift_eqs_gap_cong
  Proofs.delta_pres_shift_eqs_gap_vals.

Theorem delta_pres_shift_eqs_proof : delta_pres_shift_eqs.
Proof.
  apply Proofs.delta_pres_shift_eqs_reduce2.dpse_from_gaps2.
  - exact Proofs.delta_pres_shift_eqs_gap_fk.dpse_gap_fk_proof.
  - apply Proofs.delta_pres_shift_eqs_gap_att.dga_gap_att_from_steps.
    + exact Proofs.delta_pres_shift_eqs_gap_att2.dga_att_same_proof.
    + apply Proofs.delta_pres_shift_eqs_gap_att4.dga_att_sorted_from_same.
      exact Proofs.delta_pres_shift_eqs_gap_att2.dga_att_same_proof.
  - apply Proofs.delta_pres_shift_eqs_gap_att.dga_gap_talg_from_steps.
    + exact Proofs.delta_pres_shift_eqs_gap_att3.dga_talg_col_proof.
    + exact Proofs.delta_pres_shift_eqs_gap_att2.dga_talg_sch_proof.
  - exact Proofs.delta_pres_shift_eqs_gap_struct.dpse_gap_gens_sks_proof.
  - exact Proofs.delta_pres_shift_eqs_gap_eqs.dpse_gap_eqs_proof.
  - exact Proofs.delta_pres_shift_eqs_gap_cong.dpse_gap_cong2_proof.
  - exact Proofs.delta_pres_shift_eqs_gap_vals.dpse_gap_vals_proof.
Qed.

Print Assumptions delta_pres_shift_eqs_proof.
