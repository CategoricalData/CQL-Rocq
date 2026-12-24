(* Step cwf_q1_vars_perm of eval-coeval-chain-wf: the FROM
   variables of qc_q1_vars are a permutation of the deduplicated FROM list,
   with no NoDup hypothesis. No axioms. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.eval_query_comp
  Spec.rel_query.
From CqlCoq Require Proofs.eval_coeval_chain_wf_iface Proofs.eval_query_comp_decl.
Import Proofs.eval_coeval_chain_wf_iface.
Set Warnings "-register-all".

(* Deduplication keeps type-sorted entries out only when they are absent:
   if the FROM list has no type-sorted entry, neither does its dedup. *)
Lemma cwf_sks_dedup {V Ty En1 : Type} (dec : forall x y : V, {x = y} + {x <> y}) :
  forall (seen : list V) (l : list (V * (En1 + Ty))),
    qb_sks_of l = [] -> qb_sks_of (Spec.eval_query_comp.qc_dedup dec seen l) = [].
Proof.
  intros seen l. revert seen.
  induction l as [|[x [e|t]] l IH]; intros seen H; simpl in *.
  - reflexivity.
  - destruct (Spec.base_term_type.mem_dec dec x seen).
    + apply IH. exact H.
    + simpl. apply IH. exact H.
  - discriminate H.
Qed.

Lemma cwf_gens_back {V En Ty : Type} (l : list (V * (En + Ty))) :
  qb_sks_of l = [] ->
  map (fun p : V * En => (fst p, @inl En Ty (snd p))) (qb_gens_of l) = l.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intro Hs; [reflexivity| |discriminate].
  rewrite IH; [reflexivity | exact Hs].
Qed.

Lemma cwf_qc_sort_nil {V X : Type} (cmp : V * X -> V * X -> comparison) :
  Spec.eval_query_comp.qc_sort cmp [] = [].
Proof. unfold Spec.eval_query_comp.qc_sort. reflexivity. Qed.

Theorem cwf_q1_vars_perm_proof : cwf_q1_vars_perm.
Proof.
  unfold cwf_q1_vars_perm.
  intros V Ty En1 Sym Fk1 Att1 Obj c1 cT dec b Hs.
  unfold Spec.eval_query_comp.qc_q1_vars. cbv zeta.
  rewrite (cwf_sks_dedup dec [] (qb_from b) Hs).
  rewrite cwf_qc_sort_nil, app_nil_r.
  set (D := Spec.eval_query_comp.qc_dedup dec [] (qb_from b)).
  assert (Hsd : qb_sks_of D = []) by (apply (cwf_sks_dedup dec [] (qb_from b) Hs)).
  apply (Permutation_trans
           (l' := map (fun p : V * En1 => (fst p, @inl En1 Ty (snd p))) (qb_gens_of D))).
  - apply Permutation_map. apply Proofs.eval_query_comp_decl.qcd_sort_perm.
  - rewrite (cwf_gens_back D Hsd). apply Permutation_refl.
Qed.

Print Assumptions cwf_q1_vars_perm_proof.
