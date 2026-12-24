(* sd-natural: the counit square, assembled.
   Spec.sd_natural.sd_counit_natural follows from sd_counit_natural_from
   (Proofs/sd_natural.v) and the four proved gap Props G1, G6, G7, G8 of
   Proofs/sd_gaps.v.  The unit square of Spec/sd_natural.v is proved FALSE
   (Proofs/sd_nat_refute_unit.v); it is restated in Spec/sd_natural_lits.v. *)
From CqlCoq Require Import Spec.sd_natural Proofs.sd_gaps Proofs.sd_natural
  Proofs.sd_nat_gap_dt_finishes Proofs.sd_nat_gap_trans_sort
  Proofs.sd_nat_gap_reprT_sort Proofs.sd_nat_gap_counit_ty.

Definition sd_counit_natural_proof : Spec.sd_natural.sd_counit_natural :=
  Proofs.sd_natural.sd_counit_natural_from
    Proofs.sd_nat_gap_dt_finishes.sdg_dt_finishes_proof
    Proofs.sd_nat_gap_trans_sort.sdg_trans_sort_proof
    Proofs.sd_nat_gap_reprT_sort.sdg_reprT_sort_proof
    Proofs.sd_nat_gap_counit_ty.sdg_counit_ty_proof.

Print Assumptions sd_counit_natural_proof.
