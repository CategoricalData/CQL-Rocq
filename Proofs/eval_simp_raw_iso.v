(* Proofs for piece eval-simp-raw-iso.
   Statement: Spec/eval_simp_raw_iso.v. Each <thm>_proof: <thm>.
   esr_same_rows, esr_fwd_builds, esr_bwd_fwd_id: Proofs/eval_simp_raw_iso_core.v.
   The other claims: Proofs/eval_simp_raw_iso_assembly.v from the ten steps of
   Proofs/eval_simp_raw_iso_steps.v, each proved in Proofs/eval_simp_raw_iso_step_<name>.v
   (helpers: _nv.v, _talg.v, _bwd_lift.v). *)
From CqlCoq Require Import Spec.eval_simp_raw_iso.
From CqlCoq Require Proofs.eval_simp_raw_iso_core Proofs.eval_simp_raw_iso_assembly.
From CqlCoq Require Proofs.eval_simp_raw_iso_step_fks_related
  Proofs.eval_simp_raw_iso_step_fk_targets_inl Proofs.eval_simp_raw_iso_step_bwd_apply_id
  Proofs.eval_simp_raw_iso_step_P2_closed Proofs.eval_simp_raw_iso_step_bwd_provable
  Proofs.eval_simp_raw_iso_step_sorted_closed Proofs.eval_simp_raw_iso_step_fwd_img_names
  Proofs.eval_simp_raw_iso_step_fwd_img_provable Proofs.eval_simp_raw_iso_step_fwd_images
  Proofs.eval_simp_raw_iso_step_fwd_sorts.

Definition esr_same_rows_proof : esr_same_rows :=
  Proofs.eval_simp_raw_iso_core.esr_same_rows_proof.
Definition esr_fwd_builds_proof : esr_fwd_builds :=
  Proofs.eval_simp_raw_iso_core.esr_fwd_builds_proof.
Definition esr_bwd_fwd_id_proof : esr_bwd_fwd_id :=
  Proofs.eval_simp_raw_iso_core.esr_bwd_fwd_id_proof.

Definition esr_same_fks_proof : esr_same_fks :=
  Proofs.eval_simp_raw_iso_assembly.esr_same_fks_from_steps
    Proofs.eval_simp_raw_iso_step_fks_related.step_fks_related_proof
    Proofs.eval_simp_raw_iso_step_fk_targets_inl.step_fk_targets_inl_proof.

Definition step_fwd_sorts_proof : Proofs.eval_simp_raw_iso_steps.step_fwd_sorts :=
  Proofs.eval_simp_raw_iso_step_fwd_sorts.step_fwd_sorts_from_img
    Proofs.eval_simp_raw_iso_step_fwd_img_names.step_fwd_img_names_proof
    Proofs.eval_simp_raw_iso_step_fwd_img_provable.step_fwd_img_provable_proof.

Definition esr_fwd_bwd_provable_proof : esr_fwd_bwd_provable :=
  Proofs.eval_simp_raw_iso_assembly.esr_fwd_bwd_provable_from_steps
    Proofs.eval_simp_raw_iso_step_bwd_apply_id.step_bwd_apply_id_proof
    Proofs.eval_simp_raw_iso_step_sorted_closed.step_sorted_closed_proof
    Proofs.eval_simp_raw_iso_step_fwd_img_names.step_fwd_img_names_proof
    Proofs.eval_simp_raw_iso_step_fwd_img_provable.step_fwd_img_provable_proof.

Definition esr_fwd_respects_proof : esr_fwd_respects :=
  Proofs.eval_simp_raw_iso_assembly.esr_fwd_respects_from_steps
    Proofs.eval_simp_raw_iso_step_fwd_images.step_fwd_images_proof
    step_fwd_sorts_proof.

Definition esr_bwd_respects_proof : esr_bwd_respects :=
  Proofs.eval_simp_raw_iso_assembly.esr_bwd_respects_from_steps
    Proofs.eval_simp_raw_iso_step_bwd_apply_id.step_bwd_apply_id_proof
    Proofs.eval_simp_raw_iso_step_P2_closed.step_P2_closed_proof
    Proofs.eval_simp_raw_iso_step_bwd_provable.step_bwd_provable_proof.

Definition eval_simp_raw_iso_proof : eval_simp_raw_iso :=
  Proofs.eval_simp_raw_iso_assembly.eval_simp_raw_iso_from_steps
    Proofs.eval_simp_raw_iso_step_fks_related.step_fks_related_proof
    Proofs.eval_simp_raw_iso_step_fk_targets_inl.step_fk_targets_inl_proof
    Proofs.eval_simp_raw_iso_step_bwd_apply_id.step_bwd_apply_id_proof
    Proofs.eval_simp_raw_iso_step_P2_closed.step_P2_closed_proof
    Proofs.eval_simp_raw_iso_step_bwd_provable.step_bwd_provable_proof
    Proofs.eval_simp_raw_iso_step_sorted_closed.step_sorted_closed_proof
    Proofs.eval_simp_raw_iso_step_fwd_img_names.step_fwd_img_names_proof
    Proofs.eval_simp_raw_iso_step_fwd_img_provable.step_fwd_img_provable_proof
    Proofs.eval_simp_raw_iso_step_fwd_images.step_fwd_images_proof
    step_fwd_sorts_proof.
