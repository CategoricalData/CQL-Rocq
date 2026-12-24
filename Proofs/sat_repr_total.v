(* Proofs for piece sat-repr-total. Statements: Spec/sat_repr_total.v
  : sat_repr_total_proof and sat_repr_total_rows_proof.
   Both follow from one fact: sat_repr T x is Some exactly when x is a key
   of sat_rows T (key_lookup), and sat_en T en is a map of a filter of
   sat_rows T, so every id it lists is a key of sat_rows T. No hypothesis
   on the table is used. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.sat_repr_total.

Set Warnings "-register-all".

Lemma sat_repr_key_found {X : Type} : forall (l : list (nat * X)) (x : nat),
  In x (map fst l) ->
  exists v, Spec.base_saturate.key_lookup Nat.eq_dec x l = Some v.
Proof.
  induction l as [|[k v] l IH]; simpl; intros x H.
  - contradiction.
  - destruct (Nat.eq_dec x k) as [_|Hne].
    + exists v; reflexivity.
    + destruct H as [H|H]; [congruence | apply IH; exact H].
Qed.

Lemma sat_repr_total_rows_proof : Spec.sat_repr_total.sat_repr_total_rows.
Proof.
  unfold Spec.sat_repr_total.sat_repr_total_rows.
  intros V Ty En Sym Fk Att Gen Sk Obj T x H.
  unfold Spec.base_saturate.sat_repr.
  destruct (sat_repr_key_found _ _ H) as [[e t] Hv].
  rewrite Hv. exists t; reflexivity.
Qed.

Lemma sat_repr_total_proof : Spec.sat_repr_total.sat_repr_total.
Proof.
  unfold Spec.sat_repr_total.sat_repr_total.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec T en x H.
  apply (sat_repr_total_rows_proof V Ty En Sym Fk Att Gen Sk Obj T x).
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in H.
  apply in_map_iff in H as [[y p] [Hy H]]. simpl in Hy; subst y.
  apply in_map_iff in H as [r [Hr H]].
  apply filter_In in H as [H _].
  injection Hr as Hr _. subst.
  apply in_map; exact H.
Qed.

Print Assumptions sat_repr_total_proof.
Print Assumptions sat_repr_total_rows_proof.
