(* Helpers for cwf_F_eqs_w2: NoDup-free forms of ecl helper facts. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.rel_query Spec.eval_inst.
From CqlCoq Require Spec.base_term_type Spec.eval_coeval_pres Spec.base_saturate_correct.
From CqlCoq Require Proofs.eval_coeval_chain_pres Proofs.eval_comp_law_s_where_q_terms
  Proofs.eval_comp_law_coeval_kit.
Import Proofs.eval_comp_law_coeval_kit.

(* assoc_lookup in the generators of a sort-functional list is unchanged
   by passing to a list with the same members. *)
Lemma cwf_w2_assoc_gens {V Ty En : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (l l' : list (V * (En + Ty))) :
  (forall v s s', In (v, s) l -> In (v, s') l -> s = s') ->
  (forall v s, In (v, s) l' <-> In (v, s) l) ->
  forall k, Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l')
          = Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l).
Proof.
  intros Hf Hiff k.
  destruct (Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l)) as [e|] eqn:E.
  - apply cv_kit_assoc_in in E.
    apply cv_kit_assoc.
    + apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in.
      apply Hiff. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E. exact E.

    + intros e' He'. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in He'.
      apply Hiff in He'.
      apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E.
      pose proof (Hf _ _ _ He' E) as H. congruence.
  - destruct (Spec.base_term_type.assoc_lookup Vd k (qb_gens_of l')) as [e|] eqn:E'; [|reflexivity].
    exfalso. apply cv_kit_assoc_in in E'.
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in E'.
    apply Hiff in E'.
    assert (Hg : In (k, e) (qb_gens_of l))
      by (apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in; exact E').
    assert (Hu : forall e', In (k, e') (qb_gens_of l) -> e' = e).
    { intros e' He'. apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in He'.
      pose proof (Hf _ _ _ He' E') as H. congruence. }
    rewrite (cv_kit_assoc Vd _ k e Hg Hu) in E. discriminate E.
Qed.

Lemma cwf_w2_fsort_gens {V Ty Sym Att G K Obj En Fk' : Type}
    (Fkd : forall x y : Fk', {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    fks (g1 g2 : list (G * En)) (t : term V Ty Sym Fk' Att G K Obj) :
  (forall k, Spec.base_term_type.assoc_lookup Gd k g1
           = Spec.base_term_type.assoc_lookup Gd k g2) ->
  cv_kit_fsort Fkd End Gd fks g1 t = cv_kit_fsort Fkd End Gd fks g2 t.
Proof.
  intro H. induction t; cbn [cv_kit_fsort]; try reflexivity;
    try (rewrite IHt; reflexivity); try apply H.
Qed.
