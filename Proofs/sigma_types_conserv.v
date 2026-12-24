(* Proofs for sigma-types-conserv (gap G9 of sigma-types-iff).
   The Prop is convertible to Proofs.sigma_types_if.gap_conserv
   (encodings E1/E2: unused lets dropped, TI/AI bound only in
   the quantified form), which is proved in sigma_types_if_g9m8.v. *)
From CqlCoq Require Import Spec.sigma_types_conserv.
From CqlCoq Require Proofs.sigma_types_if Proofs.sigma_types_if_g9m8.

Theorem sigma_types_conserv_proof :
  Spec.sigma_types_conserv.sigma_types_conserv.
Proof.
  exact Proofs.sigma_types_if_g9m8.gap_conserv_proof.
Qed.

Print Assumptions sigma_types_conserv_proof.
