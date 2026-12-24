(* Proofs for piece eval-query-id. Statements: Spec/eval_query_id.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term_type Spec.base_schema
  Spec.rel_query Spec.eval_query_id.

(* ------------------------------------------------------------------ *)
(* Lookups in association lists built by map.                          *)
(* ------------------------------------------------------------------ *)

(* A list of (e, g e) pairs: the lookup of k is g k when k is in the list. *)
Lemma eqf_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (g : K -> X) (L : list K) (k : K) :
  In k L -> assoc_lookup dec k (map (fun e => (e, g e)) L) = Some (g k).
Proof.
  induction L as [|e L IH]; intro Hin.
  - contradiction.
  - cbn [map assoc_lookup].
    destruct (dec k e) as [Hk|Hne].
    + subst e. reflexivity.
    + cbn in Hin. destruct Hin as [Heq|Hin].
      * exfalso. apply Hne. symmetry. exact Heq.
      * apply IH. exact Hin.
Qed.

Lemma eqf_lookup_not_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (g : K -> X) (L : list K) (k : K) :
  ~ In k L -> assoc_lookup dec k (map (fun e => (e, g e)) L) = None.
Proof.
  induction L as [|e L IH]; intro H.
  - reflexivity.
  - cbn [map assoc_lookup].
    destruct (dec k e) as [Hk|Hne].
    + exfalso. apply H. left. symmetry. exact Hk.
    + apply IH. intro Hin. apply H. right. exact Hin.
Qed.

(* A list of pairs (a, y) turned into (a, g a) pairs: same keys. *)
Lemma pair_map_fst {K Y X : Type} (g : K -> X) (L : list (K * Y)) :
  map (fun p => (fst p, g (fst p))) L = map (fun e => (e, g e)) (map fst L).
Proof.
  induction L as [|[e y] L IH].
  - reflexivity.
  - cbn [map fst]. f_equal. exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Proofs of the three propositions.                                   *)
(* ------------------------------------------------------------------ *)

Lemma query_id_block_of_proof : Spec.eval_query_id.query_id_block_of.
Proof.
  intros V Ty En Sym Fk Att Obj En_eq_dec v S en.
  unfold Spec.rel_query.q_block_of, Spec.eval_query_id.query_id.
  cbn [Spec.rel_query.q_ens].
  split.
  - intro Hin. apply eqf_lookup_in. exact Hin.
  - intro Hnin. apply eqf_lookup_not_in. exact Hnin.
Qed.

Lemma query_id_att_of_proof : Spec.eval_query_id.query_id_att_of.
Proof.
  intros V Ty En Sym Fk Att Obj Att_eq_dec v S a.
  unfold Spec.rel_query.q_att_of, Spec.eval_query_id.query_id.
  cbn [Spec.rel_query.q_atts].
  rewrite pair_map_fst.
  split.
  - intro Hin. apply eqf_lookup_in. exact Hin.
  - intro Hnin. apply eqf_lookup_not_in. exact Hnin.
Qed.

Lemma query_id_fk_of_proof : Spec.eval_query_id.query_id_fk_of.
Proof.
  intros V Ty En Sym Fk Att Obj Fk_eq_dec v S k.
  unfold Spec.rel_query.q_fk_of, Spec.eval_query_id.query_id.
  cbn [Spec.rel_query.q_fks].
  rewrite pair_map_fst.
  split.
  - intro Hin. apply eqf_lookup_in. exact Hin.
  - intro Hnin. apply eqf_lookup_not_in. exact Hnin.
Qed.
