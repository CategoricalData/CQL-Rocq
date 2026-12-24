(* Helpers for the empty-FROM case of step ecl_s_maps (ecl_maps_gap in
   Proofs/eval_comp_law_s_maps.v). Generic facts about sorts in an empty
   typeside and about the list functions of Spec.eval_query_comp.
   Nothing here is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.rel_query.
From CqlCoq Require Spec.eval_query_comp.
Set Warnings "-register-all".

Lemma maps_gap_maps_to_nil {K X : Type} (k : K) (v : X) :
  ~ maps_to ([] : list (K * X)) k v.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

Lemma maps_gap_maps_to_in {K X : Type} (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

(* Over declarations with no type sort and no variables, a term has no
   type sort, and an entity sort only if a property E closed under the
   foreign keys holds of the entity of some generator. *)
Lemma maps_gap_hs {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls) (P : En -> Prop)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  sig_sorts (td_sig D) = [] ->
  (forall g en, maps_to (td_gens D) g en -> P en) ->
  (forall k e1 e2, maps_to (td_fks D) k (e1, e2) -> P e1 -> P e2) ->
  has_sort obj_test D (@nil (V * Ty)) (@nil (V * En)) t s ->
  match s with s_en en => P en | s_ty _ => False end.
Proof.
  intros E Hg Hk H.
  induction H as [x ty Hm _ Hd|x en Hm _ Hd|o ty c Hm Ho Hd|f args dom cod Hm Ha Hd|
                  a arg en ty Hm Ha IH Hd|k arg en1 en2 Hm Ha IH Hd|g en Hm Hd|s ty Hm Hd].
  - destruct (maps_gap_maps_to_nil _ _ Hm).
  - destruct (maps_gap_maps_to_nil _ _ Hm).
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - exact (Hk k en1 en2 Hm IH).
  - exact (Hg g en Hm).
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
Qed.

Lemma maps_gap_insert_in {V X : Type} (cmp : V * X -> V * X -> comparison)
    (p x : V * X) (l : list (V * X)) :
  In x (Spec.eval_query_comp.qc_insert cmp p l) <-> x = p \/ In x l.
Proof.
  induction l as [|q l IH]; simpl.
  - split; [intros [H|[]]; left; symmetry; exact H|intros [H|[]]; left; symmetry; exact H].
  - destruct (cmp p q); simpl; rewrite ?IH; split; intros H;
      repeat (destruct H as [H|H]); subst; auto.
Qed.

Lemma maps_gap_fold_in {V X : Type} (cmp : V * X -> V * X -> comparison)
    (x : V * X) (l acc : list (V * X)) :
  In x (fold_left (fun acc p => Spec.eval_query_comp.qc_insert cmp p acc) l acc)
  <-> In x l \/ In x acc.
Proof.
  revert acc. induction l as [|p l IH]; intros acc; simpl.
  - split; [intros H; right; exact H|intros [[]|H]; exact H].
  - rewrite IH, maps_gap_insert_in. split; intros H;
      repeat (destruct H as [H|H]); subst; auto.
Qed.

Lemma maps_gap_sort_in {V X : Type} (cmp : V * X -> V * X -> comparison)
    (x : V * X) (l : list (V * X)) :
  In x l -> In x (Spec.eval_query_comp.qc_sort cmp l).
Proof.
  intros H. unfold Spec.eval_query_comp.qc_sort.
  apply (proj2 (maps_gap_fold_in cmp x l [])). left. exact H.
Qed.

Lemma maps_gap_sort_nil {V X : Type} (cmp : V * X -> V * X -> comparison)
    (l : list (V * X)) :
  Spec.eval_query_comp.qc_sort cmp l = [] -> l = [].
Proof.
  intros H. destruct l as [|x l]; [reflexivity|exfalso].
  pose proof (maps_gap_sort_in cmp x (x :: l) (or_introl eq_refl)) as Hx.
  rewrite H in Hx. exact Hx.
Qed.

Lemma maps_gap_dedup_nil {V X : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (l : list (V * X)) :
  Spec.eval_query_comp.qc_dedup V_eq_dec [] l = [] -> l = [].
Proof.
  destruct l as [|[x s] l]; [reflexivity|]. simpl. discriminate.
Qed.

Lemma maps_gap_dedup_id {V X : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (l : list (V * X)) (seen : list V) :
  NoDup (map fst l) -> (forall x, In x (map fst l) -> ~ In x seen) ->
  Spec.eval_query_comp.qc_dedup V_eq_dec seen l = l.
Proof.
  revert seen. induction l as [|[x s] l IH]; intros seen Hnd Hs; simpl; [reflexivity|].
  simpl in Hnd. inversion Hnd as [|? ? Hx Hnd']; subst.
  assert (Hm : mem_dec V_eq_dec x seen = false).
  { pose proof (Hs x (or_introl eq_refl)) as Hn. clear -Hn.
    induction seen as [|z seen IHs]; simpl; [reflexivity|].
    destruct (V_eq_dec x z) as [->|_]; [exfalso; apply Hn; left; reflexivity|].
    apply IHs. intros H. apply Hn. right. exact H. }
  rewrite Hm. f_equal. apply IH; [exact Hnd'|].
  intros z Hz [<-|Hz']; [exact (Hx Hz)|]. exact (Hs z (or_intror Hz) Hz').
Qed.

Lemma maps_gap_gens_sks_nil {V Ty En : Type} (l : list (V * (En + Ty))) :
  qb_gens_of l = [] -> qb_sks_of l = [] -> l = [].
Proof.
  destruct l as [|[x [en|ty]] l]; simpl; [reflexivity|discriminate|].
  intros _ H. discriminate H.
Qed.

Lemma maps_gap_concat_nil {A : Type} (ls : list (list A)) :
  concat ls = [] -> forall l, In l ls -> l = [].
Proof.
  induction ls as [|l0 ls IH]; simpl; intros H l Hl; [destruct Hl|].
  apply app_eq_nil in H. destruct H as [H1 H2].
  destruct Hl as [<-|Hl]; [exact H1|exact (IH H2 l Hl)].
Qed.

Lemma maps_gap_concat_all_nil {A : Type} (ls : list (list A)) :
  (forall l, In l ls -> l = []) -> concat ls = [].
Proof.
  induction ls as [|l0 ls IH]; simpl; intros H; [reflexivity|].
  rewrite (H l0 (or_introl eq_refl)). apply IH. intros l Hl. apply H. right. exact Hl.
Qed.

Lemma maps_gap_q1_vars_nil {V Ty En1 Sym Fk1 Att1 Obj : Type}
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (b : q_block V Ty En1 Sym Fk1 Att1 Obj) :
  Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec b = [] -> qb_from b = [].
Proof.
  unfold Spec.eval_query_comp.qc_q1_vars. intros H.
  apply app_eq_nil in H. destruct H as [H1 H2].
  apply map_eq_nil in H1. apply map_eq_nil in H2.
  apply maps_gap_sort_nil in H1. apply maps_gap_sort_nil in H2.
  apply (maps_gap_dedup_nil V_eq_dec).
  exact (maps_gap_gens_sks_nil _ H1 H2).
Qed.

Lemma maps_gap_from_of_nil {V Ty En1 : Type} (nm : nat -> V)
    (ps : list ((V * V) * (En1 + Ty))) :
  Spec.eval_query_comp.qc_from_of V Ty En1 nm ps = [] -> ps = [].
Proof.
  unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
  destruct ps as [|p ps]; [reflexivity|]. simpl. discriminate.
Qed.

Lemma maps_gap_f2_left {A B : Type} (R : A -> B -> Prop) (l : list A) (r : list B) x :
  Forall2 R l r -> In x l -> exists y, In y r /\ R x y.
Proof.
  intros H. induction H as [|a b l' r' Hab H IH]; intros Hx; [destruct Hx|].
  destruct Hx as [<-|Hx].
  - exists b. split; [left; reflexivity|exact Hab].
  - destruct (IH Hx) as (y & Hy & Hr). exists y. split; [right; exact Hy|exact Hr].
Qed.
