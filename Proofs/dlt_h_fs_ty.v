(* dlt-h-fs-ty, proof file. PROVED.

   The parts: the readback helpers nf_read / sat_repr_read
   (Proofs.dlt_h_fs_ty_en), and
   - Proofs.dlt_h_fs_ty_read: reading of subst1 on col_sch_lift (only_var),
     of fk paths, and of typeside symbols, through dm_interp / talg_nf.
   - Proofs.dlt_h_fs_ty_core: core_main, by induction on closed D-terms
     u with kb_sort u = Some srt in D's own collage theory and
     delta_translate u = dl_ok u': entity sort inr en gives talg_nf u' =
     Some x and u provably t_gen (en, x); type sort inl ty gives a
     reading inr R of u' with u provably R. Cases: var (no sort), gen
     (pv_refl), fk (pv_fk + D's fk equation via ge_fk_fwd), att (pv_att +
     D's att equation via ge_att_fwd, sort of the rhs by dpo_tc /
     dpo_emb_sort), sym (pv_sym over the argument list), sk and obj
     (pv_refl).
   - Proofs.dlt_h_fs_ty_lift: transfer to dlt_DT g s by declare_monotone,
     fsty_ty_all (this piece) and fsty_en_all (the sibling piece's
     dlt_h_FS_en_all, word for word).
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.dlt_h_fs_ty.
From CqlCoq Require Proofs.dlt_h_fs_ty_lift.
Set Warnings "-register-all".

Theorem dlt_h_FS_ty_all_proof : Spec.dlt_h_fs_ty.dlt_h_FS_ty_all.
Proof. exact Proofs.dlt_h_fs_ty_lift.fsty_ty_all. Qed.

Print Assumptions dlt_h_FS_ty_all_proof.
Print Assumptions Proofs.dlt_h_fs_ty_lift.fsty_en_all.
