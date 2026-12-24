(* Proofs for piece base-typeside. Statements: Spec/base_typeside.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside.

Definition ts_empty_sig_wf_proof : ts_empty_sig_wf.
Proof.
  intros V Ty Sym Obj.
  unfold ts_empty, base_sig_wf, sig_syms_agree, syms_agree, sig_has_sym.
  simpl.
  split.
  - intros f d1 d2 H. contradiction.
  - intros f args res H. contradiction.
Qed.
