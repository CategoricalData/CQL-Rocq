(* Step cwf_dedup_nodup of eval-coeval-chain-wf: qc_dedup gives
   pairwise distinct names, none in seen. No axioms. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_coeval_chain_wf_iface.
Import Proofs.eval_coeval_chain_wf_iface.
Set Warnings "-register-all".

Lemma cwf_mem_true {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|a l IH]; simpl.
  - split; [discriminate | intros [] ].
  - destruct (dec x a) as [E|E].
    + split; [intros _; left; symmetry; exact E | intros _; reflexivity].
    + rewrite IH. split; [intros H; right; exact H|].
      intros [H|H]; [exfalso; apply E; symmetry; exact H | exact H].
Qed.

Theorem cwf_dedup_nodup_proof : cwf_dedup_nodup.
Proof.
  unfold cwf_dedup_nodup.
  intros V X V_eq_dec l.
  induction l as [|[x t] l IH]; intros seen; simpl.
  - split; [constructor | intros x0 []].
  - destruct (Spec.base_term_type.mem_dec V_eq_dec x seen) eqn:Em.
    + exact (IH seen).
    + assert (Hxn : ~ In x seen).
      { intro H. apply (cwf_mem_true V_eq_dec x seen) in H.
        rewrite H in Em. discriminate. }
      destruct (IH (x :: seen)) as [Hnd Hsn].
      split.
      * constructor.
        -- intro Hin. exact (Hsn x Hin (or_introl eq_refl)).
        -- exact Hnd.
      * intros y [Ey | Hy].
        -- subst y. exact Hxn.
        -- intro H. exact (Hsn y Hy (or_intror H)).
Qed.

Print Assumptions cwf_dedup_nodup_proof.
