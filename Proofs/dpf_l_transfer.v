(* Proved, closed under the global context.
   dlt_reduce (Proofs/dpf_l_transfer_reduce.v) reduces the statement
   to six obligations, each a helper piece with its own spec:
     dlt-h-tot     Spec.dlt_h_tot      (Proofs/dlt_h_tot.v)
     dlt-h-ax-ts   Spec.dlt_h_ax_ts    (Proofs/dlt_h_ax_ts.v)
     dlt-h-ax-obs  Spec.dlt_h_ax_obs   (Proofs/dlt_h_ax_obs.v)
     dlt-h-ax-ent  Spec.dlt_h_ax_ent   (Proofs/dlt_h_ax_ent.v)
     dlt-h-fs-en   Spec.dlt_h_fs_en    (Proofs/dlt_h_fs_en.v)
     dlt-h-fs-ty   Spec.dlt_h_fs_ty    (Proofs/dlt_h_fs_ty.v)
   Each helper spec has the same bodies as Proofs.dpf_l_transfer_defs
   (checked convertible in Examples/dlt_h_*_conv.v), so the helper proofs
   are passed to dlt_reduce directly. *)

From CqlCoq Require Spec.dpf_l_transfer.
From CqlCoq Require Proofs.dpf_l_transfer_reduce.
From CqlCoq Require Proofs.dlt_h_tot Proofs.dlt_h_ax_ts Proofs.dlt_h_ax_obs
  Proofs.dlt_h_ax_ent Proofs.dlt_h_fs_en Proofs.dlt_h_fs_ty.

Theorem dpf_l_transfer_proof : Spec.dpf_l_transfer.dpf_l_transfer.
Proof.
  exact (Proofs.dpf_l_transfer_reduce.dlt_reduce
           Proofs.dlt_h_tot.dlt_h_TOT_all_proof
           Proofs.dlt_h_ax_ts.dlt_h_AX_ts_all_proof
           Proofs.dlt_h_ax_obs.dlt_h_AX_obs_all_proof
           Proofs.dlt_h_ax_ent.dlt_h_AX_ent_all_proof
           Proofs.dlt_h_fs_en.dlt_h_FS_en_all_proof
           Proofs.dlt_h_fs_ty.dlt_h_FS_ty_all_proof).
Qed.

Print Assumptions dpf_l_transfer_proof.
