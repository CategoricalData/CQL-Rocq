(* Proofs for piece lit-bridge: assembled from three helper
   files proved in parallel.
     Proofs/lit_bridge_b1.v  B1 (pi_declare / pi_dec_collage vs with_lits), closed
     Proofs/lit_bridge_b2.v  B2, B2' (lit_ok_iff closed; the others take B1 props)
     Proofs/lit_bridge_b3.v  B3 (lit_provable is an equivalence and a congruence), closed *)

From CqlCoq Require Spec.lit_bridge.
From CqlCoq Require Proofs.lit_bridge_b1 Proofs.lit_bridge_b2 Proofs.lit_bridge_b3.

Definition lit_bridge_declare_sort_proof : Spec.lit_bridge.lit_bridge_declare_sort :=
  Proofs.lit_bridge_b1.lit_bridge_declare_sort_proof.
Definition lit_bridge_declare_provable_proof : Spec.lit_bridge.lit_bridge_declare_provable :=
  Proofs.lit_bridge_b1.lit_bridge_declare_provable_proof.
Definition lit_bridge_dec_collage_sort_proof : Spec.lit_bridge.lit_bridge_dec_collage_sort :=
  Proofs.lit_bridge_b1.lit_bridge_dec_collage_sort_proof.
Definition lit_bridge_dec_collage_provable_proof : Spec.lit_bridge.lit_bridge_dec_collage_provable :=
  Proofs.lit_bridge_b1.lit_bridge_dec_collage_provable_proof.

Definition lit_bridge_lit_ok_iff_proof : Spec.lit_bridge.lit_bridge_lit_ok_iff :=
  Proofs.lit_bridge_b2.lit_bridge_lit_ok_iff_proof.
Definition lit_bridge_col_eq_proof : Spec.lit_bridge.lit_bridge_col_eq :=
  Proofs.lit_bridge_b2.lit_bridge_col_eq_proof_from
    lit_bridge_declare_provable_proof.
Definition lit_bridge_col_eq_iff_proof : Spec.lit_bridge.lit_bridge_col_eq_iff :=
  Proofs.lit_bridge_b2.lit_bridge_col_eq_iff_proof_from
    lit_bridge_declare_provable_proof.
Definition lit_bridge_pu_eq_proof : Spec.lit_bridge.lit_bridge_pu_eq :=
  Proofs.lit_bridge_b2.lit_bridge_pu_eq_proof_from
    lit_bridge_declare_provable_proof lit_bridge_dec_collage_provable_proof.
Definition lit_bridge_pu_sort_proof : Spec.lit_bridge.lit_bridge_pu_sort :=
  Proofs.lit_bridge_b2.lit_bridge_pu_sort_proof_from
    lit_bridge_dec_collage_sort_proof.

Definition lit_provable_refl_proof : Spec.lit_bridge.lit_provable_refl :=
  Proofs.lit_bridge_b3.lit_provable_refl_proof.
Definition lit_provable_sym_proof : Spec.lit_bridge.lit_provable_sym :=
  Proofs.lit_bridge_b3.lit_provable_sym_proof.
Definition lit_provable_trans_proof : Spec.lit_bridge.lit_provable_trans :=
  Proofs.lit_bridge_b3.lit_provable_trans_proof.
Definition lit_provable_well_sorted_proof : Spec.lit_bridge.lit_provable_well_sorted :=
  Proofs.lit_bridge_b3.lit_provable_well_sorted_proof.
Definition lit_provable_cong_sym_proof : Spec.lit_bridge.lit_provable_cong_sym :=
  Proofs.lit_bridge_b3.lit_provable_cong_sym_proof.
Definition lit_provable_cong_att_proof : Spec.lit_bridge.lit_provable_cong_att :=
  Proofs.lit_bridge_b3.lit_provable_cong_att_proof.
Definition lit_provable_cong_fk_proof : Spec.lit_bridge.lit_provable_cong_fk :=
  Proofs.lit_bridge_b3.lit_provable_cong_fk_proof.
