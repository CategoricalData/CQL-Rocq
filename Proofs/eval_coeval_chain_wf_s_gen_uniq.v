(* Step cwf_gen_uniq of eval-coeval-chain-wf: a generator of a
   coeval_pres has one entity, given that each FROM list gives each
   variable one sort (no NoDup). No axioms. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.eval_query_comp
  Spec.rel_query Spec.base_schema Spec.base_instance Spec.eval_coeval_pres.
From CqlCoq Require Proofs.eval_coeval_chain_wf_iface Proofs.eval_coeval_chain_pres.
Import Proofs.eval_coeval_chain_wf_iface.
Set Warnings "-register-all".

Lemma cwf_gens_inl {V En Ty : Type} (l : list (V * (En + Ty))) (v : V) (e : En) :
  In (v, e) (qb_gens_of l) -> In (v, @inl En Ty e) l.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl.
  - intros [].
  - intros [H|H]; [left; injection H as <- <-; reflexivity | right; apply IH; exact H].
  - intro H. right. apply IH. exact H.
Qed.

Theorem cwf_gen_uniq_proof : cwf_gen_uniq.
Proof.
  unfold cwf_gen_uniq.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    JS JT JA Q P HP Hf g e1 e2 Hg1 Hg2.
  destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP _ _ Hg1)
    as (v & j & t & b & E & _ & _ & Hb & Hgv).
  destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP _ _ Hg2)
    as (v' & j' & t' & b' & E' & _ & _ & Hb' & Hgv').
  rewrite E in E'. injection E' as Ev Ej Et.
  subst v' j' t'.
  rewrite Hb in Hb'. injection Hb' as Eb. subst b'.
  pose proof (Hf t b Hb v (inl e1) (inl e2)
                 (cwf_gens_inl _ _ _ Hgv) (cwf_gens_inl _ _ _ Hgv')) as H.
  injection H as H. exact H.
Qed.

Print Assumptions cwf_gen_uniq_proof.
