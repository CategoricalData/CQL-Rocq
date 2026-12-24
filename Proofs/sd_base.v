(* Shared helpers for the sigma-delta rows (sd-natural, sd-triangles,
   sd-universal).  Imports: the standard library and Spec files only;
   no theorem's Proofs file.  All Qed, nothing assumed.

   The delta_trans run lemmas (named sdn_dt_...) stay in Proofs/sd_natural.v:
   they use Proofs.delta_functor, a theorem's Proofs file. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct.

(* A key with an entry has a first entry. *)
Lemma sdn_first_keys_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  Spec.base_term_type.has_key l k ->
  exists v, In (k, v) (Spec.base_saturate.first_keys dec l).
Proof.
  intros [v Hv]. revert v Hv.
  induction l as [|[k' v'] l IH]; intros v Hv; [contradiction|].
  cbn. destruct (dec k k') as [->|N].
  - exists v'. left. reflexivity.
  - destruct Hv as [Hv|Hv]; [injection Hv as -> ->; contradiction N; reflexivity|].
    destruct (IH v Hv) as [w Hw]. exists w. right.
    apply filter_In. split; [exact Hw|]. cbn.
    destruct (dec k k') as [E|_]; [contradiction|reflexivity].
Qed.

(* A first entry is the entry the list maps its key to. *)
Lemma sdb_first_keys_maps_to {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  In (k, v) (Spec.base_saturate.first_keys dec l) ->
  Spec.base_term_type.maps_to l k v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [contradiction|].
  intros [E|H].
  - injection E as -> ->. exists [], l. split; [reflexivity|].
    intros w [].
  - apply filter_In in H. destruct H as [H Hk]. cbn in Hk.
    destruct (dec k k') as [_|N]; [discriminate|].
    destruct (IH H) as [l1 [l2 [El Hn]]].
    exists ((k', v') :: l1), l2. split; [rewrite El; reflexivity|].
    intros w [E|Hw]; [injection E as E _; exact (N (eq_sym E))|exact (Hn w Hw)].
Qed.

(* A first entry is an entry. *)
Lemma sdb_first_keys_in {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) p :
  In p (Spec.base_saturate.first_keys dec l) -> In p l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intros [E|H]; [left; exact E|].
  right. apply filter_In in H. destruct H as [H _]. exact (IH H).
Qed.

(* An entry's key has a first entry. *)
Lemma sdb_first_keys_cover {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  In (k, v) l -> exists v0, In (k, v0) (Spec.base_saturate.first_keys dec l).
Proof.
  intro H. exact (sdn_first_keys_has dec l k (ex_intro _ v H)).
Qed.

(* A key with an entry is found by assoc_lookup. *)
Lemma sdb_assoc_some {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  In (k, v) l -> exists v', Spec.base_term_type.assoc_lookup dec k l = Some v'.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intro H. destruct (dec k k0) as [_|N].
  - exists v0. reflexivity.
  - destruct H as [E|H].
    + injection E as E1 _. subst k0. contradiction N. reflexivity.
    + exact (IH H).
Qed.

(* base_talg's talg_nf and base_saturate_correct's sat_nf are the same
   function. *)
Lemma sdb_talg_nf_sat_nf {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  talg_nf Fk_eq_dec Gen_eq_dec T t = sat_nf Fk_eq_dec Gen_eq_dec T t.
Proof.
  induction t; cbn [talg_nf sat_nf]; try reflexivity.
  all: rewrite IHt; reflexivity.
Qed.

(* With row ids not repeated, a row's representative is what sat_repr
   reads. *)
Lemma sdb_sat_repr_row {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
  NoDup (map fst (sat_rows T)) ->
  In (x, (en, r)) (sat_rows T) ->
  sat_repr T x = Some r.
Proof.
  unfold sat_repr. induction (sat_rows T) as [|[x0 [e0 r0]] l IH]; intros Hn H.
  - destruct H.
  - cbn [map fst] in Hn. inversion Hn as [|? ? Hx Hl]; subst.
    cbn [key_lookup]. destruct (Nat.eq_dec x x0) as [->|N].
    + destruct H as [E|H].
      * inversion E; subst; cbn; reflexivity.
      * exfalso. apply Hx. apply in_map_iff. exists (x0, (en, r)). split; [reflexivity|exact H].
    + destruct H as [E|H].
      * inversion E; subst; contradiction N; reflexivity.
      * exact (IH Hl H).
Qed.
