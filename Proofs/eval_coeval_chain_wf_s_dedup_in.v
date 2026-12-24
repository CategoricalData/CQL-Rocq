(* Step cwf_dedup_in of eval-coeval-chain-wf: membership in
   qc_dedup, for a sort-functional FROM list. No axioms. *)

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

Theorem cwf_dedup_in_proof : cwf_dedup_in.
Proof.
  unfold cwf_dedup_in.
  intros V X V_eq_dec l.
  induction l as [|[x t] l IH]; intros seen v s Hf; simpl.
  - split; [intros [] | intros [[] _]].
  - assert (Hf' : forall (v0 : V) (s0 s0' : X), In (v0, s0) l -> In (v0, s0') l ->
                    s0 = s0').
    { intros v0 s0 s0' H1 H2. apply (Hf v0 s0 s0'); right; assumption. }
    destruct (Spec.base_term_type.mem_dec V_eq_dec x seen) eqn:Em.
    + (* x already seen: the head is dropped *)
      assert (Hxs : In x seen) by (apply (cwf_mem_true V_eq_dec x seen); exact Em).
      rewrite (IH seen v s Hf'). split.
      * intros [H1 H2]. split; [right; exact H1 | exact H2].
      * intros [[H1|H1] H2].
        -- exfalso. apply H2. injection H1 as Ev _. subst v. exact Hxs.
        -- split; assumption.
    + (* x not yet seen: the head is kept *)
      simpl.
      assert (Hxn : ~ In x seen).
      { intro H. apply (cwf_mem_true V_eq_dec x seen) in H.
        rewrite H in Em. discriminate. }
      rewrite (IH (x :: seen) v s Hf'). split.
      * intros [H1 | [H1 H2]].
        -- injection H1 as Ev Es. subst v s.
           split; [left; reflexivity|].
           intro H. apply Hxn. exact H.
        -- split; [right; exact H1|].
           intro H. apply H2. right. exact H.
      * intros [[H1|H1] H2].
        -- left. exact H1.
        -- destruct (V_eq_dec v x) as [Ev|Ev].
           ++ subst v.
              assert (Hst : s = t) by (apply (Hf x s t); [right; exact H1 | left; reflexivity]).
              subst s. left. reflexivity.
           ++ right. split; [exact H1|].
              intros [H|H]; [apply Ev; symmetry; exact H | exact (H2 H)].
Qed.

Print Assumptions cwf_dedup_in_proof.
