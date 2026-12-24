(* Proofs for piece eval-query-comp. Statements: Spec/eval_query_comp.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. The proofs live in part files:
     Proofs/eval_query_comp_core.v   helpers; src_dst, keys
     Proofs/eval_query_comp_from.v   from, fk_vars
     Proofs/eval_query_comp_decl.v   blocks, atts, fks
     Proofs/eval_query_comp_ok.v     ok
   This file only collects them. No axioms. *)

From CqlCoq Require Import Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_query_comp_core.

Definition query_comp_src_dst_proof : query_comp_src_dst :=
  Proofs.eval_query_comp_core.query_comp_src_dst_proof.
Definition query_comp_keys_proof : query_comp_keys :=
  Proofs.eval_query_comp_core.query_comp_keys_proof.

From CqlCoq Require Proofs.eval_query_comp_from.
Definition query_comp_from_proof : query_comp_from :=
  Proofs.eval_query_comp_from.query_comp_from_proof.
Definition query_comp_fk_vars_proof : query_comp_fk_vars :=
  Proofs.eval_query_comp_from.query_comp_fk_vars_proof.

From CqlCoq Require Proofs.eval_query_comp_ok.
Definition query_comp_ok_proof : query_comp_ok :=
  Proofs.eval_query_comp_ok.query_comp_ok_proof.

From CqlCoq Require Proofs.eval_query_comp_decl.
Definition query_comp_blocks_proof : query_comp_blocks :=
  Proofs.eval_query_comp_decl.query_comp_blocks_proof.
Definition query_comp_atts_proof : query_comp_atts :=
  Proofs.eval_query_comp_decl.query_comp_atts_proof.
Definition query_comp_fks_proof : query_comp_fks :=
  Proofs.eval_query_comp_decl.query_comp_fks_proof.
