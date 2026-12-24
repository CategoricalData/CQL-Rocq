(* dlt-h-fs-en, proof file.

   dlt_h_FS_en_all_proof is the sibling piece's closed
   proof Proofs.dlt_h_fs_ty_lift.fsty_en_all, which has exactly the
   statement Spec.dlt_h_fs_en.dlt_h_FS_en_all. Nothing Admitted, no axiom.

   Lookups: none (no tactic or library lemma used beyond exact). *)
From CqlCoq Require Import Spec.dlt_h_fs_en.
From CqlCoq Require Proofs.dlt_h_fs_ty_lift.

Theorem dlt_h_FS_en_all_proof : Spec.dlt_h_fs_en.dlt_h_FS_en_all.
Proof. exact Proofs.dlt_h_fs_ty_lift.fsty_en_all. Qed.

Print Assumptions dlt_h_FS_en_all_proof.
