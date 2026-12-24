(* Step ecl_s_decl of eval_comp_law (see Proofs/eval_comp_law_iface.v).
   Plan. The composite block of e is qc_block_decl Q1 Q2 e, which the
   proposition query_comp_blocks (proved in
   Proofs/eval_query_comp_decl.v) says is the block of e in Q.  Unfolding
   qc_block_decl gives the Q2 block b2, the pairs ps, and the two WHERE
   runs w1, w2; the block is Build_q_block (qc_from_of ps) (w1 ++ w1 ++ w2).
   The existence of the block of e in Q, for e an entity of the target of
   Q2, comes from the two qc_map runs inside query_comp. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Proofs.eval_comp_law_iface.
From CqlCoq Require Spec.eval_query_comp Spec.rel_query Spec.base_schema.
From CqlCoq Require Proofs.eval_query_comp_core Proofs.eval_query_comp_decl.
Set Warnings "-register-all".

Theorem ecl_s_decl_proof : ecl_s_decl.
Proof.
  unfold ecl_s_decl.
  intros.
  match goal with Hqc : _ = inl Q |- _ => rename Hqc into HQC end.
  match goal with Hin : In e _ |- _ => rename Hin into HIN end.
  (* (1) Q has a block for e. *)
  assert (Hex : exists b, Spec.rel_query.q_block_of En3_eq_dec Q e = Some b).
  { unfold Spec.eval_query_comp.query_comp in HQC.
    apply Proofs.eval_query_comp_core.qc_bind_inv in HQC as [tabs [E1 HQC]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in HQC as [ens [E2 HQC]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in HQC as [fks [E3 HQC]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in HQC as [atts [E4 HQC]].
    injection HQC as <-.
    assert (K1 : map fst tabs
                 = map (fun x : En3 => x)
                       (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2))).
    { refine (Proofs.eval_query_comp_core.qc_map_keys _ fst (fun x => x) _ _ ?[HK1] E1).
      intros x0 y0 Hx. cbv beta in Hx.
      match type of Hx with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [st|er] eqn:Hm; [|discriminate]
      end.
      simpl in Hx. injection Hx as <-. reflexivity. }
    assert (K2 : map fst ens = map fst tabs).
    { refine (Proofs.eval_query_comp_core.qc_map_keys _ fst fst _ _ ?[HK2] E2).
      intros x0 y0 Hx. cbv beta in Hx.
      match type of Hx with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [es|er] eqn:Hm; [|discriminate]
      end.
      simpl in Hx. injection Hx as <-. reflexivity. }
    assert (Hin1 : In e (map fst tabs)).
    { rewrite K1. apply in_map_iff. exists e. split; [reflexivity | exact HIN]. }
    assert (Hin2 : In e (map fst ens)) by (rewrite K2; exact Hin1).
    destruct (Proofs.eval_query_comp_core.qc_assoc_lookup_some
                En3_eq_dec e ens Hin2) as [v Hv].
    exists v. unfold Spec.rel_query.q_block_of. cbn [Spec.rel_query.q_ens].
    exact Hv. }
  destruct Hex as [b Hb].
  (* (2) the composite block of e is qc_block_decl. *)
  pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q e b HQC Hb) as Hd.
  unfold Spec.eval_query_comp.qc_block_decl in Hd.
  (* (3) read off the parts of qc_block_decl. *)
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [b2|er2] eqn:G2; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [ps|er3] eqn:G3; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w1|er4] eqn:G4; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w2|er5] eqn:G5; [|discriminate]
  end.
  injection Hd as <-.
  unfold Spec.eval_query_comp.qc_q2_block in G2.
  match type of G2 with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [c|] eqn:Gq2; [|discriminate]
  end.
  injection G2 as <-.
  exists (Spec.rel_query.Build_q_block (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)
            (w1 ++ w1 ++ w2)).
  exists c, ps, w1, w2.
  split; [exact Hb|].
  split; [first [exact Gq2 | reflexivity]|].
  split; [first [exact G3 | reflexivity]|].
  split; [first [exact G4 | reflexivity]|].
  split; [first [exact G5 | reflexivity]|].
  split; reflexivity.
Qed.

Print Assumptions ecl_s_decl_proof.
