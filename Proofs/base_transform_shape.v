(* Proofs for piece base-transform-shape. Statements: Spec/base_transform_shape.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix bt_) are above the proofs. No axioms.
   All six are proved, closed under the global context:
   sch_sameb_correct_proof, sch_xp_sameb_correct_proof,
   tf_shape_check_correct_proof, tf_shape_check_error_true_proof,
   tf_shape_error_refutes_wf_proof, tf_shape_gen_image_fk_path_proof.
   Note: the last two statements carry no equality deciders, so their proofs
   use no decider (bt_excl: has_sort and first_fault exclude each other by
   induction; bt_dn_maps_to: double-negation to pick the first entry). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_shape.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type.

(* ------------------------------------------------------------------ *)
(* Boolean equality and decisions.                                     *)
(* ------------------------------------------------------------------ *)

Lemma bt_dec_eqb_iff {A : Type} (d : forall x y : A, {x = y} + {x <> y}) (x y : A) :
  dec_eqb d x y = true <-> x = y.
Proof.
  unfold dec_eqb. destruct (d x y) as [e|n].
  - split; intro H; [exact e | reflexivity].
  - split; intro H; [discriminate | exfalso; apply n; exact H].
Qed.

Lemma bt_pair_eqb_iff {A B : Type} (fa : A -> A -> bool) (fb : B -> B -> bool)
    (p q : A * B) :
  (forall a b, fa a b = true <-> a = b) ->
  (forall a b, fb a b = true <-> a = b) ->
  pair_eqb fa fb p q = true <-> p = q.
Proof.
  intros Ha Hb. destruct p as [a1 b1], q as [a2 b2]. unfold pair_eqb; simpl.
  rewrite andb_true_iff, (Ha a1 a2), (Hb b1 b2). split.
  - intros [E1 E2]. subst. reflexivity.
  - intro E. injection E as E1 E2. split; assumption.
Qed.

Lemma bt_list_eqb_iff {A : Type} (f : A -> A -> bool) :
  (forall a b, f a b = true <-> a = b) ->
  forall (xs ys : list A), list_eqb f xs ys = true <-> xs = ys.
Proof.
  intro Hf. induction xs as [|x xs IH]; intros [|y ys].
  - simpl. split; intro; reflexivity.
  - simpl. split; discriminate.
  - simpl. split; discriminate.
  - simpl. rewrite andb_true_iff, (Hf x y), (IH ys). split.
    + intros [E1 E2]. subst. reflexivity.
    + intro E. injection E as E1 E2. split; assumption.
Qed.

Lemma bt_opt_eqb_iff {X : Type} (xe : X -> X -> bool) :
  (forall a b, xe a b = true <-> a = b) ->
  forall (a b : option X), opt_eqb xe a b = true <-> a = b.
Proof.
  intro Hx. destruct a as [x|], b as [y|]; simpl.
  - rewrite (Hx x y). split; intro E; [subst; reflexivity | injection E as E; exact E].
  - split; discriminate.
  - split; discriminate.
  - split; intro; reflexivity.
Qed.

Lemma bt_mem_dec_iff {X : Type} (d : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) :
  mem_dec d x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (d x y) as [e|n].
    + split; [intros _; left; symmetry; exact e | intros _; reflexivity].
    + rewrite IH. split; [intro H; right; exact H | intros [E|H]; [exfalso; exact (n (eq_sym E)) | exact H]].
Qed.

(* ------------------------------------------------------------------ *)
(* Association lists.                                                  *)
(* ------------------------------------------------------------------ *)

Lemma bt_alk_some_in {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dK k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - discriminate.
  - destruct (dK k k') as [e|n]; intro H.
    + subst k'. injection H as E. subst v'. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma bt_alk_in {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  In (k, v) l -> exists v', assoc_lookup dK k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H.
  - contradiction.
  - destruct H as [H|H].
    + injection H as E1 E2. subst k' v'.
      destruct (dK k k) as [_|n].
      * eexists. reflexivity.
      * exfalso. apply n. reflexivity.
    + destruct (dK k k') as [e|n].
      * exists v'. reflexivity.
      * apply IH. exact H.
Qed.

Lemma bt_alk_key {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dK k l = Some v -> In k (map fst l).
Proof.
  intro H. apply (in_map fst l (k, v)). exact (bt_alk_some_in dK k v l H).
Qed.

Lemma bt_alk_outside {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  ~ In k (map fst l) -> assoc_lookup dK k l = None.
Proof.
  intro H. destruct (assoc_lookup dK k l) as [v|] eqn:E; [|reflexivity].
  exfalso. apply H. exact (bt_alk_key dK k v l E).
Qed.

Lemma bt_mt_iff {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v <-> assoc_lookup dK k l = Some v.
Proof.
  symmetry. exact (assoc_lookup_correct_proof K X dK l k v).
Qed.

Lemma bt_opt_eq_of_iff {X : Type} (a b : option X) :
  (forall v, a = Some v <-> b = Some v) -> a = b.
Proof.
  destruct a as [x|], b as [y|]; intro H.
  - pose proof (proj1 (H x) eq_refl) as E. congruence.
  - pose proof (proj1 (H x) eq_refl) as E. discriminate.
  - pose proof (proj2 (H y) eq_refl) as E. discriminate.
  - reflexivity.
Qed.

(* same_map as a statement about lookups. *)
Lemma bt_same_map_assoc {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (l1 l2 : list (K * X)) :
  same_map l1 l2 <-> (forall k, assoc_lookup dK k l1 = assoc_lookup dK k l2).
Proof.
  unfold same_map. split.
  - intros H k. apply bt_opt_eq_of_iff. intro v.
    exact (iff_trans (iff_sym (bt_mt_iff dK l1 k v))
             (iff_trans (H k v) (bt_mt_iff dK l2 k v))).
  - intros H k v. rewrite !(bt_mt_iff dK). rewrite (H k). reflexivity.
Qed.

(* same_mapb as a statement about lookups, given the value test. *)
Lemma bt_same_mapb_gen {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (xe : X -> X -> bool) (hx : forall a b, xe a b = true <-> a = b)
    (l1 l2 : list (K * X)) :
  same_mapb dK xe l1 l2 = true <-> same_map l1 l2.
Proof.
  rewrite (bt_same_map_assoc dK l1 l2). unfold same_mapb. rewrite forallb_forall.
  split.
  - intros H k.
    destruct (in_dec dK k (map fst (l1 ++ l2))) as [Hin|Hout].
    + exact (proj1 (bt_opt_eqb_iff xe hx _ _) (H k Hin)).
    + assert (N1 : ~ In k (map fst l1)).
      { intro H'. apply Hout. rewrite map_app, in_app_iff. left. exact H'. }
      assert (N2 : ~ In k (map fst l2)).
      { intro H'. apply Hout. rewrite map_app, in_app_iff. right. exact H'. }
      rewrite (bt_alk_outside dK k l1 N1), (bt_alk_outside dK k l2 N2).
      reflexivity.
  - intros H k _.
    exact (proj2 (bt_opt_eqb_iff xe hx _ _) (H k)).
Qed.

Lemma bt_same_mapb_iff {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (dX : forall x y : X, {x = y} + {x <> y}) (l1 l2 : list (K * X)) :
  same_mapb dK (dec_eqb dX) l1 l2 = true <-> same_map l1 l2.
Proof.
  exact (bt_same_mapb_gen dK (dec_eqb dX) (bt_dec_eqb_iff dX) l1 l2).
Qed.

(* Existence in lists of pairs, and the same for a relation given as a test. *)
Lemma bt_exb_eq_iff {A : Type} (f : A -> A -> bool)
    (hf : forall a b, f a b = true <-> a = b) (x : A) (l : list A) :
  existsb (fun y => f x y) l = true <-> In x l.
Proof.
  rewrite existsb_exists. split.
  - intros [y [Hy Hf]]. apply (proj1 (hf x y)) in Hf. rewrite Hf. exact Hy.
  - intro Hx. exists x. split; [exact Hx | apply (proj2 (hf x x)); reflexivity].
Qed.

Lemma bt_exb_eq_iff2 {A : Type} (f : A -> A -> bool)
    (hf : forall a b, f a b = true <-> a = b) (y : A) (l : list A) :
  existsb (fun x => f x y) l = true <-> In y l.
Proof.
  rewrite existsb_exists. split.
  - intros [x [Hx Hf]]. apply (proj1 (hf x y)) in Hf. rewrite <- Hf. exact Hx.
  - intro Hy. exists y. split; [exact Hy | apply (proj2 (hf y y)); reflexivity].
Qed.

Lemma bt_same_elems_by_iff {A : Type} (f : A -> A -> bool)
    (hf : forall a b, f a b = true <-> a = b) (l1 l2 : list A) :
  same_elems_by f l1 l2 = true <-> same_elems l1 l2.
Proof.
  unfold same_elems_by, same_elems. rewrite andb_true_iff, !forallb_forall.
  split.
  - intros [H1 H2] x. split; intro Hx.
    + exact (proj1 (bt_exb_eq_iff f hf x l2) (H1 x Hx)).
    + exact (proj1 (bt_exb_eq_iff2 f hf x l1) (H2 x Hx)).
  - intro H. split; intros x Hx.
    + exact (proj2 (bt_exb_eq_iff f hf x l2) ((proj1 (H x)) Hx)).
    + exact (proj2 (bt_exb_eq_iff2 f hf x l1) ((proj2 (H x)) Hx)).
Qed.

Lemma bt_same_elemsb_iff {X : Type} (d : forall x y : X, {x = y} + {x <> y})
    (l1 l2 : list X) :
  same_elemsb d l1 l2 = true <-> same_elems l1 l2.
Proof.
  unfold same_elemsb, same_elems. rewrite andb_true_iff, !forallb_forall.
  split.
  - intros [H1 H2] x. split; intro Hx.
    + exact (proj1 (bt_mem_dec_iff d x l2) (H1 x Hx)).
    + exact (proj1 (bt_mem_dec_iff d x l1) (H2 x Hx)).
  - intro H. split; intros x Hx.
    + exact (proj2 (bt_mem_dec_iff d x l2) ((proj1 (H x)) Hx)).
    + exact (proj2 (bt_mem_dec_iff d x l1) ((proj2 (H x)) Hx)).
Qed.

(* Generic: a "same by a relation" check on two lists. *)
Lemma bt_same_by_iff {A : Type} (f : A -> A -> bool) (R : A -> A -> Prop)
    (hf : forall a b, f a b = true <-> R a b) (l1 l2 : list A) :
  (forallb (fun x => existsb (fun y => f x y) l2) l1
   && forallb (fun y => existsb (fun x => f x y) l1) l2) = true
  <-> ((forall x, In x l1 -> exists y, In y l2 /\ R x y)
       /\ (forall y, In y l2 -> exists x, In x l1 /\ R x y)).
Proof.
  rewrite andb_true_iff, !forallb_forall. split.
  - intros [H1 H2]. split.
    + intros x Hx. destruct (proj1 (existsb_exists _ _) (H1 x Hx)) as [y [Hy Hf]].
      exists y. split; [exact Hy | exact (proj1 (hf x y) Hf)].
    + intros y Hy. destruct (proj1 (existsb_exists _ _) (H2 y Hy)) as [x [Hx Hf]].
      exists x. split; [exact Hx | exact (proj1 (hf x y) Hf)].
  - intros [H1 H2]. split.
    + intros x Hx. apply existsb_exists.
      destruct (H1 x Hx) as [y [Hy Hr]]. exists y. split; [exact Hy | exact (proj2 (hf x y) Hr)].
    + intros y Hy. apply existsb_exists.
      destruct (H2 y Hy) as [x [Hx Hr]]. exists x. split; [exact Hx | exact (proj2 (hf x y) Hr)].
Qed.

(* ------------------------------------------------------------------ *)
(* Terms: equality is the term equality of base_term.v.                *)
(* ------------------------------------------------------------------ *)

Lemma bt_sch_term_eqb_iff {V Ty Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (t u : sch_term V Ty Sym Fk Att Obj) :
  sch_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec t u = true
  <-> t = u.
Proof.
  unfold sch_term_eqb.
  exact (term_eqb_correct_proof V Ty Sym Fk Att Empty_set Empty_set Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           empty_eq_dec empty_eq_dec Obj_eq_dec t u).
Qed.

Lemma bt_ts_term_eqb_iff {V Ty Sym Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (t u : ts_term V Ty Sym Obj) :
  ts_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec t u = true <-> t = u.
Proof.
  unfold ts_term_eqb.
  exact (term_eqb_correct_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec empty_eq_dec empty_eq_dec
           empty_eq_dec empty_eq_dec Obj_eq_dec t u).
Qed.

(* ------------------------------------------------------------------ *)
(* Schemas.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma bt_sch_eq_eqb_iff {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (e1 e2 : sch_eq V Ty En Sym Fk Att Obj) :
  sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec e1 e2 = true
  <-> e1 = e2.
Proof.
  destruct e1 as [v1 n1 l1 r1], e2 as [v2 n2 l2 r2].
  unfold sch_eq_eqb; simpl.
  rewrite !andb_true_iff, (bt_dec_eqb_iff V_eq_dec), (bt_dec_eqb_iff En_eq_dec),
    (bt_sch_term_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec),
    (bt_sch_term_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).
  split.
  - intros [[[E1 E2] E3] E4]. subst. reflexivity.
  - intro E. injection E as E1 E2 E3 E4. subst. repeat split; reflexivity.
Qed.

Lemma bt_ts_eq_sameb_iff {V Ty Sym Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (e1 e2 : ts_eq V Ty Sym Obj) :
  ts_eq_sameb V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec e1 e2 = true
  <-> ts_eq_same e1 e2.
Proof.
  unfold ts_eq_sameb, ts_eq_same.
  rewrite !andb_true_iff, (bt_same_mapb_iff V_eq_dec Ty_eq_dec),
    (bt_ts_term_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec),
    (bt_ts_term_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  tauto.
Qed.

Lemma bt_ts_sameb_iff {V Ty Sym Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (T1 T2 : typeside V Ty Sym Obj) :
  ts_sameb V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec T1 T2 = true <-> ts_same T1 T2.
Proof.
  assert (Hq : ts_eqs_sameb V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec (ts_eqs T1) (ts_eqs T2) = true
               <-> ts_eqs_same (ts_eqs T1) (ts_eqs T2)).
  { exact (bt_same_by_iff _ ts_eq_same (bt_ts_eq_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec) _ _). }
  unfold ts_sameb, ts_same.
  rewrite !andb_true_iff, Hq.
  assert (Hp : forall a b : list Ty * Ty,
            pair_eqb (list_eqb (dec_eqb Ty_eq_dec)) (dec_eqb Ty_eq_dec) a b = true <-> a = b).
  { intros a b. apply bt_pair_eqb_iff.
    - exact (bt_list_eqb_iff _ (bt_dec_eqb_iff Ty_eq_dec)).
    - exact (bt_dec_eqb_iff Ty_eq_dec). }
  rewrite (bt_same_mapb_gen Sym_eq_dec _ Hp), (bt_same_elemsb_iff Ty_eq_dec).
  tauto.
Qed.

Lemma bt_sch_sameb_correct : sch_sameb_correct.
Proof.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S1 S2.
  unfold sch_sameb, sch_same.
  rewrite !andb_true_iff.
  rewrite (bt_same_elemsb_iff En_eq_dec).
  assert (H1 : forall a b : En * En,
            pair_eqb (dec_eqb En_eq_dec) (dec_eqb En_eq_dec) a b = true <-> a = b).
  { intros a b. apply bt_pair_eqb_iff; exact (bt_dec_eqb_iff En_eq_dec). }
  assert (H2 : forall a b : En * Ty,
            pair_eqb (dec_eqb En_eq_dec) (dec_eqb Ty_eq_dec) a b = true <-> a = b).
  { intros a b. apply bt_pair_eqb_iff; [exact (bt_dec_eqb_iff En_eq_dec) | exact (bt_dec_eqb_iff Ty_eq_dec)]. }
  rewrite (bt_same_mapb_gen Fk_eq_dec _ H1), (bt_same_mapb_gen Att_eq_dec _ H2),
    (bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  assert (H3 : sch_eqs_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Obj_eq_dec (sch_eqs S1) (sch_eqs S2) = true <-> same_elems (sch_eqs S1) (sch_eqs S2)).
  { exact (bt_same_elems_by_iff _ (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
             Fk_eq_dec Att_eq_dec Obj_eq_dec) _ _). }
  rewrite H3. tauto.
Qed.

Definition sch_sameb_correct_proof : sch_sameb_correct := bt_sch_sameb_correct.

Lemma bt_sch_xp_sameb_correct : sch_xp_sameb_correct.
Proof.
  intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.
  unfold sch_xp_sameb, sch_xp_same.
  rewrite !andb_true_iff.
  rewrite (bt_dec_eqb_iff TE_eq_dec), (bt_same_elemsb_iff IM_eq_dec),
    (bt_same_mapb_iff OK_eq_dec OV_eq_dec), (bt_same_elemsb_iff NM_eq_dec).
  assert (Hn : forall a b, nm_eqb NM_eq_dec a b = true <-> a = b) by exact (bt_dec_eqb_iff NM_eq_dec).
  assert (Hd : forall a b, decl_eqb NM_eq_dec a b = true <-> a = b).
  { intros a b. unfold decl_eqb. apply bt_pair_eqb_iff; [exact Hn|].
    intros c d. apply bt_pair_eqb_iff; exact Hn. }
  assert (Hp : forall a b, peq_eqb NM_eq_dec a b = true <-> a = b).
  { intros a b. unfold peq_eqb. apply bt_pair_eqb_iff; intros c d;
    exact (bt_list_eqb_iff _ Hn c d). }
  assert (Ht : forall a b, teq_eqb NM_eq_dec RT_eq_dec a b = true <-> a = b).
  { intros a b. unfold teq_eqb. apply bt_pair_eqb_iff; [|intros c d; exact (bt_dec_eqb_iff RT_eq_dec c d)].
    intros c d. apply bt_pair_eqb_iff; [|intros e f; exact (bt_dec_eqb_iff RT_eq_dec e f)].
    intros c' d'. apply bt_pair_eqb_iff; [exact Hn | intros e f; exact (bt_opt_eqb_iff _ Hn e f)]. }
  rewrite (bt_same_elems_by_iff _ Hd), (bt_same_elems_by_iff _ Hp),
    (bt_same_elems_by_iff _ Hd), (bt_same_elems_by_iff _ Ht).
  tauto.
Qed.

Definition sch_xp_sameb_correct_proof : sch_xp_sameb_correct := bt_sch_xp_sameb_correct.

(* ------------------------------------------------------------------ *)
(* Step 1: two images for one key.                                     *)
(* ------------------------------------------------------------------ *)

Section BtFti.

  Variables V Ty Sym Fk Att Gen2 Sk2 Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable K : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  Local Abbreviation dtm := (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj).

  Lemma bt_dtm_eqb_iff (u v : dtm) :
    dtm_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec u v = true <-> u = v.
  Proof.
    exact (term_eqb_correct_proof V Ty Sym Fk Att Gen2 Sk2 Obj V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec u v).
  Qed.

  Lemma bt_fti_none (l : list (K * dtm)) :
    forall (seen : list (K * dtm)),
    first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec K_eq_dec seen l = None ->
    (forall k v1 v2, In (k, v1) seen -> In (k, v2) seen -> v1 = v2) ->
    forall k v1 v2, (In (k, v1) seen \/ In (k, v1) l) ->
                    (In (k, v2) seen \/ In (k, v2) l) -> v1 = v2.
  Proof.
    induction l as [|[k u] l IH]; intros seen H Hs k0 v1 v2 H1 H2.
    - simpl in H1, H2. destruct H1 as [H1|[]], H2 as [H2|[]]. exact (Hs k0 v1 v2 H1 H2).
    - simpl in H. destruct (assoc_lookup K_eq_dec k seen) as [u0|] eqn:E.
      + destruct (dtm_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
                    Sk2_eq_dec Obj_eq_dec u0 u) eqn:Eb; [|discriminate].
        apply bt_dtm_eqb_iff in Eb. subst u0.
        pose proof (bt_alk_some_in K_eq_dec k u seen E) as Hin.
        refine (IH seen H Hs k0 v1 v2 _ _).
        * destruct H1 as [H1|[H1|H1]]; [left; exact H1 | | right; exact H1].
          injection H1 as E1 E2. subst. left. exact Hin.
        * destruct H2 as [H2|[H2|H2]]; [left; exact H2 | | right; exact H2].
          injection H2 as E1 E2. subst. left. exact Hin.
      + refine (IH ((k, u) :: seen) H _ k0 v1 v2 _ _).
        * intros k1 w1 w2 Ha Hb.
          assert (Hn : forall w, ~ In (k, w) seen).
          { intros w Hw. destruct (bt_alk_in K_eq_dec k w seen Hw) as [w' Hw'].
            rewrite E in Hw'. discriminate. }
          simpl in Ha, Hb.
          destruct Ha as [Ha|Ha], Hb as [Hb|Hb].
          -- injection Ha as E1 E2. injection Hb as E3 E4. congruence.
          -- injection Ha as E1 E2. subst. exfalso. exact (Hn _ Hb).
          -- injection Hb as E1 E2. subst. exfalso. exact (Hn _ Ha).
          -- exact (Hs k1 w1 w2 Ha Hb).
        * destruct H1 as [H1|H1]; [left; right; exact H1 | ].
          destruct H1 as [H1|H1]; [left; left; exact H1 | right; exact H1].
        * destruct H2 as [H2|H2]; [left; right; exact H2 | ].
          destruct H2 as [H2|H2]; [left; left; exact H2 | right; exact H2].
  Qed.

  Lemma bt_fti_some (L : list (K * dtm)) (l : list (K * dtm)) :
    forall (seen : list (K * dtm)) k u0 u,
    first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec K_eq_dec seen l = Some (k, u0, u) ->
    (forall p, In p seen -> In p L) -> (forall p, In p l -> In p L) ->
    In (k, u0) L /\ In (k, u) L /\ u0 <> u.
  Proof.
    induction l as [|[k' u'] l IH]; intros seen k u0 u H Hs Hl.
    - simpl in H. discriminate.
    - simpl in H. destruct (assoc_lookup K_eq_dec k' seen) as [u1|] eqn:E.
      + destruct (dtm_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
                    Sk2_eq_dec Obj_eq_dec u1 u') eqn:Eb.
        * refine (IH seen k u0 u H Hs _). intros p Hp. apply Hl. right. exact Hp.
        * injection H as E1 E2 E3. subst.
          refine (conj (Hs _ (bt_alk_some_in K_eq_dec _ _ seen E)) (conj (Hl _ (or_introl eq_refl)) _)).
          intro Heq. rewrite (proj2 (bt_dtm_eqb_iff _ _) Heq) in Eb. discriminate.
      + refine (IH ((k', u') :: seen) k u0 u H _ _).
        * intros p [Hp|Hp]; [subst p; apply Hl; left; reflexivity | apply Hs; exact Hp].
        * intros p Hp. apply Hl. right. exact Hp.
  Qed.

End BtFti.

(* ------------------------------------------------------------------ *)
(* A term with a sort has no fault. No equality test needed.           *)
(* ------------------------------------------------------------------ *)

Lemma bt_f2_mid {A B : Type} (R : A -> B -> Prop) (a1 : list A) :
  forall (d1 : list B) x y a2 d2,
  Forall2 R (a1 ++ x :: a2) (d1 ++ y :: d2) -> length a1 = length d1 -> R x y.
Proof.
  induction a1 as [|a a1 IH]; intros [|d d1] x y a2 d2 H L; simpl in H, L.
  - inversion H. assumption.
  - discriminate.
  - discriminate.
  - inversion H; subst. exact (IH d1 x y a2 d2 H5 (eq_add_S _ _ L)).
Qed.

Section BtExcl.

  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variable ctxt : list (V * Ty).
  Variable ctxe : list (V * En).

  Lemma bt_excl (t w : term V Ty Sym Fk Att Gen Sk Obj)
      (r : type_reason V Ty En Sym Fk Att Gen Sk Obj Cls) :
    first_fault obj_test D ctxt ctxe t w r ->
    forall s, has_sort obj_test D ctxt ctxe t s -> False.
  Proof.
    intro H. induction H; intros s0 Hs; inversion Hs; subst;
    repeat match goal with
    | Ha : maps_to ?l ?k _, Hb : no_key ?l ?k |- _ =>
        exfalso; exact (maps_to_no_key _ _ _ Ha Hb)
    | Ha : has_key ?l ?k, Hb : no_key ?l ?k |- _ =>
        destruct Ha as [? Ha]; exfalso; exact (Hb _ Ha)
    | Ha : maps_to ?l ?k ?v1, Hb : maps_to ?l ?k ?v2 |- _ =>
        generalize (maps_to_fun l k v1 v2 Ha Hb); clear Hb; intro; subst
    end.
    all: try (exfalso; contradiction).
    all: try congruence.
    all: repeat match goal with E : (_, _) = (_, _) |- _ => inversion E; clear E; subst end.
    all: try match goal with
      | Hn : length ?d <> length ?a, Hf : Forall2 _ ?a ?d |- _ =>
          exact (Hn (eq_sym (Forall2_length Hf))) end.
    all: try (match goal with Hn : ~ sort_declared _ ?s, Hd : sort_declared _ ?s |- _ => exact (Hn Hd) end).
    all: try match goal with
      | H6 : Forall2 _ (?a1 ++ ?u :: ?a2) (?d1 ++ ?d :: ?d2), H1 : Forall2 _ ?a1 ?d1,
        IH : forall s, has_sort _ _ _ _ ?u s -> False |- _ =>
          exact (IH _ (bt_f2_mid _ a1 d1 u d a2 d2 H6 (Forall2_length H1)))
      end.
    all: try match goal with
      | H6 : Forall2 _ (?a1 ++ ?u :: ?a2) (?d1 ++ ?d :: ?d2), H1 : Forall2 _ ?a1 ?d1,
        Hu : has_sort _ _ _ _ ?u ?s, Hne : ?s <> s_ty ?d |- _ =>
          exact (Hne (has_sort_unique_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hu
                 (bt_f2_mid _ a1 d1 u d a2 d2 H6 (Forall2_length H1))))
      end.
    all: try match goal with
      | IH : forall s, has_sort _ _ _ _ ?u s -> False, H : has_sort _ _ _ _ ?u ?s |- _ =>
          exact (IH _ H) end.
    all: try match goal with
      | Hu : has_sort _ _ _ _ ?u ?s1, H4 : has_sort _ _ _ _ ?u ?s2 |- _ =>
          pose proof (has_sort_unique_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hu H4);
          congruence end.
  Qed.

End BtExcl.

(* ------------------------------------------------------------------ *)
(* The shape check.                                                    *)
(* ------------------------------------------------------------------ *)

Section BtMain.

  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variables TE IM OK OV NM RT : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.
  Variables XS XD : sch_xp TE IM OK OV NM RT.
  Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation dtm := (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj).

  Lemma bt_tsh_type_ok (u : dtm) (s : sort Ty En) :
    tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u = type_ok s
    <-> tsh_has_sort java_tys obj_test T u s.
  Proof.
    exact (term_type_correct_proof V Ty En Sym Fk Att Gen2 Sk2 Obj Cls obj_test
             (tsh_decls java_tys T) [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
             Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec u s).
  Qed.

  Lemma bt_tsh_type_bad (u w : dtm) r :
    tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u = type_bad w r
    <-> first_fault obj_test (tsh_decls java_tys T) [] [] u w r.
  Proof.
    exact (term_type_first_fault_proof V Ty En Sym Fk Att Gen2 Sk2 Obj Cls obj_test
             (tsh_decls java_tys T) [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
             Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec u w r).
  Qed.

  Lemma bt_sort_not_fault (u w : dtm) (s : sort Ty En) r :
    tsh_has_sort java_tys obj_test T u s ->
    ~ first_fault obj_test (tsh_decls java_tys T) [] [] u w r.
  Proof.
    intros H F.
    exact (bt_excl V Ty En Sym Fk Att Gen2 Sk2 Obj Cls obj_test (tsh_decls java_tys T)
             [] [] u w r F s H).
  Qed.

  Lemma bt_fbg_none (l : list (Gen1 * dtm)) :
    first_bad_gen_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec T l = None ->
    forall k u, In (k, u) l ->
      has_key (inst_gens (tf_src T)) k /\
      forall e, maps_to (inst_gens (tf_src T)) k e -> tsh_has_sort java_tys obj_test T u (s_en e).
  Proof.
    induction l as [|[k0 u0] l IH]; intros H k u Hin; [contradiction|].
    simpl in H.
    destruct (assoc_lookup Gen1_eq_dec k0 (inst_gens (tf_src T))) as [e0|] eqn:E; [|discriminate].
    destruct (tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u0) as [s|w r] eqn:Et; [|discriminate].
    destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_en e0)) eqn:Es; [|discriminate].
    destruct Hin as [Hin|Hin].
    - injection Hin as E1 E2. subst k0 u0. split.
      + exists e0. exact (bt_alk_some_in _ _ _ _ E).
      + intros e Hm. apply (bt_mt_iff Gen1_eq_dec) in Hm. rewrite E in Hm.
        injection Hm as Hm. subst e. apply sort_eqb_true in Es. subst s.
        exact (proj1 (bt_tsh_type_ok _ _) Et).
    - exact (IH H k u Hin).
  Qed.

  Lemma bt_fbg_some (l : list (Gen1 * dtm)) (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    first_bad_gen_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec T l = Some err ->
    (forall p, In p l -> In p (tf_gens T)) ->
    tf_shape_error_holds java_tys obj_test XS XD T err.
  Proof.
    induction l as [|[k0 u0] l IH]; intros H Hsub; simpl in H; [discriminate|].
    destruct (assoc_lookup Gen1_eq_dec k0 (inst_gens (tf_src T))) as [e0|] eqn:E.
    - destruct (tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u0) as [s|w r] eqn:Et.
      + destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_en e0)) eqn:Es.
        * exact (IH H (fun p Hp => Hsub p (or_intror Hp))).
        * injection H as <-. simpl. exists u0.
          refine (conj (Hsub _ (or_introl eq_refl)) (conj (proj2 (bt_mt_iff _ _ _ _) E)
                    (conj (proj1 (bt_tsh_type_ok _ _) Et) _))).
          intro Heq. rewrite Heq in Es. rewrite sort_eqb_refl in Es. discriminate.
      + injection H as <-. simpl. exists u0, e0.
        refine (conj (Hsub _ (or_introl eq_refl)) (conj (proj2 (bt_mt_iff _ _ _ _) E) _)).
        exact (proj1 (bt_tsh_type_bad _ _ _) Et).
    - injection H as <-. simpl. split.
      + exists u0. exact (Hsub _ (or_introl eq_refl)).
      + intros v Hv. destruct (bt_alk_in Gen1_eq_dec _ _ _ Hv) as [v' Hv'].
        rewrite E in Hv'. discriminate.
  Qed.

  Lemma bt_fgw_none (gs : list (Gen1 * En)) :
    @first_gen_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls Gen1_eq_dec T gs = None ->
    forall k e, In (k, e) gs -> has_key (tf_gens T) k.
  Proof.
    induction gs as [|[k0 e0] gs IH]; intros H k e Hin; [contradiction|].
    simpl in H. destruct (assoc_lookup Gen1_eq_dec k0 (tf_gens T)) as [u|] eqn:E; [|discriminate].
    destruct Hin as [Hin|Hin].
    - injection Hin as E1 E2. subst k0. exists u. exact (bt_alk_some_in _ _ _ _ E).
    - exact (IH H k e Hin).
  Qed.

  Lemma bt_fgw_some (gs : list (Gen1 * En)) (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    @first_gen_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls Gen1_eq_dec T gs = Some err ->
    (forall p, In p gs -> In p (inst_gens (tf_src T))) ->
    tf_shape_error_holds java_tys obj_test XS XD T err.
  Proof.
    induction gs as [|[k0 e0] gs IH]; intros H Hsub; simpl in H; [discriminate|].
    destruct (assoc_lookup Gen1_eq_dec k0 (tf_gens T)) as [u|] eqn:E.
    - exact (IH H (fun p Hp => Hsub p (or_intror Hp))).
    - injection H as <-. simpl. split.
      + exists e0. exact (Hsub _ (or_introl eq_refl)).
      + intros v Hv. destruct (bt_alk_in Gen1_eq_dec _ _ _ Hv) as [v' Hv'].
        rewrite E in Hv'. discriminate.
  Qed.

  Lemma bt_fbs_none (l : list (Sk1 * dtm)) :
    first_bad_sk_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T l = None ->
    forall k u, In (k, u) l ->
      has_key (inst_sks (tf_src T)) k /\
      forall e, maps_to (inst_sks (tf_src T)) k e -> tsh_has_sort java_tys obj_test T u (s_ty e).
  Proof.
    induction l as [|[k0 u0] l IH]; intros H k u Hin; [contradiction|].
    simpl in H.
    destruct (assoc_lookup Sk1_eq_dec k0 (inst_sks (tf_src T))) as [e0|] eqn:E; [|discriminate].
    destruct (tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u0) as [s|w r] eqn:Et; [|discriminate].
    destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_ty e0)) eqn:Es; [|discriminate].
    destruct Hin as [Hin|Hin].
    - injection Hin as E1 E2. subst k0 u0. split.
      + exists e0. exact (bt_alk_some_in _ _ _ _ E).
      + intros e Hm. apply (bt_mt_iff Sk1_eq_dec) in Hm. rewrite E in Hm.
        injection Hm as Hm. subst e. apply sort_eqb_true in Es. subst s.
        exact (proj1 (bt_tsh_type_ok _ _) Et).
    - exact (IH H k u Hin).
  Qed.

  Lemma bt_fbs_some (l : list (Sk1 * dtm)) (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    first_bad_sk_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T l = Some err ->
    (forall p, In p l -> In p (tf_sks T)) ->
    tf_shape_error_holds java_tys obj_test XS XD T err.
  Proof.
    induction l as [|[k0 u0] l IH]; intros H Hsub; simpl in H; [discriminate|].
    destruct (assoc_lookup Sk1_eq_dec k0 (inst_sks (tf_src T))) as [e0|] eqn:E.
    - destruct (tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u0) as [s|w r] eqn:Et.
      + destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_ty e0)) eqn:Es.
        * exact (IH H (fun p Hp => Hsub p (or_intror Hp))).
        * injection H as <-. simpl. exists u0.
          refine (conj (Hsub _ (or_introl eq_refl)) (conj (proj2 (bt_mt_iff _ _ _ _) E)
                    (conj (proj1 (bt_tsh_type_ok _ _) Et) _))).
          intro Heq. rewrite Heq in Es. rewrite sort_eqb_refl in Es. discriminate.
      + injection H as <-. simpl. exists u0, e0.
        refine (conj (Hsub _ (or_introl eq_refl)) (conj (proj2 (bt_mt_iff _ _ _ _) E) _)).
        exact (proj1 (bt_tsh_type_bad _ _ _) Et).
    - injection H as <-. simpl. split.
      + exists u0. exact (Hsub _ (or_introl eq_refl)).
      + intros v Hv. destruct (bt_alk_in Sk1_eq_dec _ _ _ Hv) as [v' Hv'].
        rewrite E in Hv'. discriminate.
  Qed.

  Lemma bt_fsw_none (gs : list (Sk1 * Ty)) :
    @first_sk_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls Sk1_eq_dec T gs = None ->
    forall k e, In (k, e) gs -> has_key (tf_sks T) k.
  Proof.
    induction gs as [|[k0 e0] gs IH]; intros H k e Hin; [contradiction|].
    simpl in H. destruct (assoc_lookup Sk1_eq_dec k0 (tf_sks T)) as [u|] eqn:E; [|discriminate].
    destruct Hin as [Hin|Hin].
    - injection Hin as E1 E2. subst k0. exists u. exact (bt_alk_some_in _ _ _ _ E).
    - exact (IH H k e Hin).
  Qed.

  Lemma bt_fsw_some (gs : list (Sk1 * Ty)) (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    @first_sk_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls Sk1_eq_dec T gs = Some err ->
    (forall p, In p gs -> In p (inst_sks (tf_src T))) ->
    tf_shape_error_holds java_tys obj_test XS XD T err.
  Proof.
    induction gs as [|[k0 e0] gs IH]; intros H Hsub; simpl in H; [discriminate|].
    destruct (assoc_lookup Sk1_eq_dec k0 (tf_sks T)) as [u|] eqn:E.
    - exact (IH H (fun p Hp => Hsub p (or_intror Hp))).
    - injection H as <-. simpl. split.
      + exists e0. exact (Hsub _ (or_introl eq_refl)).
      + intros v Hv. destruct (bt_alk_in Sk1_eq_dec _ _ _ Hv) as [v' Hv'].
        rewrite E in Hv'. discriminate.
  Qed.

  Local Abbreviation CHECK :=
    (tf_shape_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T).

  Lemma bt_check_error_true (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    CHECK = tf_shape_bad err -> tf_shape_error_holds java_tys obj_test XS XD T err.
  Proof.
    intro H. unfold tf_shape_check in H.
    destruct (first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Gen1_eq_dec [] (tf_gens T))
      as [[[g u0] u]|] eqn:E1.
    { injection H as <-. simpl.
      exact (bt_fti_some V Ty Sym Fk Att Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Gen1 Gen1_eq_dec (tf_gens T)
               (tf_gens T) [] g u0 u E1 (fun p Hp => match Hp with end) (fun p Hp => Hp)). }
    destruct (first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Sk1_eq_dec [] (tf_sks T))
      as [[[s u0] u]|] eqn:E2.
    { injection H as <-. simpl.
      exact (bt_fti_some V Ty Sym Fk Att Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Sk1 Sk1_eq_dec (tf_sks T)
               (tf_sks T) [] s u0 u E2 (fun p Hp => match Hp with end) (fun p Hp => Hp)). }
    destruct (sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD
              && sch_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                   Att_eq_dec Obj_eq_dec (inst_sch (tf_src T)) (inst_sch (tf_dst T)))%bool eqn:Ec.
    2:{ injection H as <-. simpl. intros [A B]. apply (proj2 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD)) in A.
        apply (proj2 (bt_sch_sameb_correct V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec (inst_sch (tf_src T)) (inst_sch (tf_dst T)))) in B. rewrite A, B in Ec. discriminate. }
    destruct (first_bad_gen_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec T (tf_gens T)) as [e|] eqn:E3.
    { injection H as <-. exact (bt_fbg_some _ e E3 (fun p Hp => Hp)). }
    destruct (first_bad_sk_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T (tf_sks T)) as [e|] eqn:E4.
    { injection H as <-. exact (bt_fbs_some _ e E4 (fun p Hp => Hp)). }
    destruct (@first_gen_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
                Gen1_eq_dec T (inst_gens (tf_src T))) as [e|] eqn:E5.
    { injection H as <-. exact (bt_fgw_some _ e E5 (fun p Hp => Hp)). }
    destruct (@first_sk_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
                Sk1_eq_dec T (inst_sks (tf_src T))) as [e|] eqn:E6.
    { injection H as <-. exact (bt_fsw_some _ e E6 (fun p Hp => Hp)). }
    discriminate.
  Qed.

  Lemma bt_check_ok_wf :
    CHECK = tf_shape_ok -> tf_shape_wf java_tys obj_test XS XD T.
  Proof.
    intro H. unfold tf_shape_check in H.
    destruct (first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Gen1_eq_dec [] (tf_gens T))
      as [[[g u0] u]|] eqn:E1; [discriminate|].
    destruct (first_two_images V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Sk1_eq_dec [] (tf_sks T))
      as [[[s u0] u]|] eqn:E2; [discriminate|].
    destruct (sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD
              && sch_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                   Att_eq_dec Obj_eq_dec (inst_sch (tf_src T)) (inst_sch (tf_dst T)))%bool eqn:Ec;
      [|discriminate].
    destruct (first_bad_gen_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec T (tf_gens T)) as [e|] eqn:E3;
      [discriminate|].
    destruct (first_bad_sk_entry java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T (tf_sks T)) as [e|] eqn:E4;
      [discriminate|].
    destruct (@first_gen_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
                Gen1_eq_dec T (inst_gens (tf_src T))) as [e|] eqn:E5; [discriminate|].
    destruct (@first_sk_without_image V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
                Sk1_eq_dec T (inst_sks (tf_src T))) as [e|] eqn:E6; [discriminate|].
    apply andb_true_iff in Ec. destruct Ec as [Ec1 Ec2].
    apply (proj1 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD)) in Ec1. apply (proj1 (bt_sch_sameb_correct V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec (inst_sch (tf_src T)) (inst_sch (tf_dst T)))) in Ec2.
    unfold tf_shape_wf.
    refine (conj _ (conj _ (conj Ec1 (conj Ec2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - intros k v1 v2 H1 H2.
      exact (bt_fti_none V Ty Sym Fk Att Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Gen1 Gen1_eq_dec (tf_gens T) []
               E1 (fun k v1 v2 A => match A with end) k v1 v2 (or_intror H1) (or_intror H2)).
    - intros k v1 v2 H1 H2.
      exact (bt_fti_none V Ty Sym Fk Att Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Sk1 Sk1_eq_dec (tf_sks T) []
               E2 (fun k v1 v2 A => match A with end) k v1 v2 (or_intror H1) (or_intror H2)).
    - intros g u Hin. exact (proj1 (bt_fbg_none _ E3 g u Hin)).
    - intros g u en Hin Hm. exact (proj2 (bt_fbg_none _ E3 g u Hin) en Hm).
    - intros s u Hin. exact (proj1 (bt_fbs_none _ E4 s u Hin)).
    - intros s u ty Hin Hm. exact (proj2 (bt_fbs_none _ E4 s u Hin) ty Hm).
    - intros g en Hin. exact (bt_fgw_none _ E5 g en Hin).
    - intros s ty Hin. exact (bt_fsw_none _ E6 s ty Hin).
  Qed.

  Lemma bt_error_refutes (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) :
    tf_shape_error_holds java_tys obj_test XS XD T err ->
    ~ tf_shape_wf java_tys obj_test XS XD T.
  Proof.
    intros Hh Hwf.
    destruct Hwf as [W1 [W2 [W3 [W4 [W5 [W6 [W7 [W8 [W9 W10]]]]]]]]].
    destruct err; simpl in Hh.
    - destruct Hh as [A [B C]]. exact (C (W1 _ _ _ A B)).
    - destruct Hh as [A [B C]]. exact (C (W2 _ _ _ A B)).
    - apply Hh. split; assumption.
    - destruct Hh as [[u Hu] Hn]. destruct (W5 _ _ Hu) as [v Hv]. exact (Hn v Hv).
    - destruct Hh as [u [en [Hin [Hm F]]]].
      exact (bt_sort_not_fault _ _ _ _ (W6 _ _ _ Hin Hm) F).
    - destruct Hh as [u [Hin [Hm [Hs Hne]]]].
      apply Hne.
      exact (has_sort_unique_proof V Ty En Sym Fk Att Gen2 Sk2 Obj Cls obj_test
               (tsh_decls java_tys T) [] [] u got (s_en want) Hs (W6 _ _ _ Hin Hm)).
    - destruct Hh as [[u Hu] Hn]. destruct (W7 _ _ Hu) as [v Hv]. exact (Hn v Hv).
    - destruct Hh as [u [ty [Hin [Hm F]]]].
      exact (bt_sort_not_fault _ _ _ _ (W8 _ _ _ Hin Hm) F).
    - destruct Hh as [u [Hin [Hm [Hs Hne]]]].
      apply Hne.
      exact (has_sort_unique_proof V Ty En Sym Fk Att Gen2 Sk2 Obj Cls obj_test
               (tsh_decls java_tys T) [] [] u got (s_ty want) Hs (W8 _ _ _ Hin Hm)).
    - destruct Hh as [[en Hen] Hn]. destruct (W9 _ _ Hen) as [v Hv]. exact (Hn v Hv).
    - destruct Hh as [[ty Hty] Hn]. destruct (W10 _ _ Hty) as [v Hv]. exact (Hn v Hv).
  Qed.

  Lemma bt_check_correct :
    CHECK = tf_shape_ok <-> tf_shape_wf java_tys obj_test XS XD T.
  Proof.
    split; [exact bt_check_ok_wf|]. intro Hwf.
    destruct CHECK as [|err] eqn:E; [reflexivity|].
    exfalso. exact (bt_error_refutes err (bt_check_error_true err E) Hwf).
  Qed.

End BtMain.

(* ------------------------------------------------------------------ *)
(* A generator's image is a path of foreign keys.                      *)
(* ------------------------------------------------------------------ *)

Lemma bt_dn_maps_to {K X : Type} (l : list (K * X)) (k : K) (v : X) :
  In (k, v) l -> ~ ~ (exists v', maps_to l k v').
Proof.
  induction l as [|[k' v'] l IH]; intros Hin Hn.
  - destruct Hin.
  - destruct Hin as [E|Hin].
    + injection E as E1 E2. subst. apply Hn. exists v. exists [], l.
      split; [reflexivity | intros w Hw; destruct Hw].
    + apply (IH Hin). intros [v2 [l1 [l2 [E Hnk]]]].
      assert (Hxm : ~ ~ (k = k' \/ k <> k')).
      { intro H. apply H. right. intro E'. apply H. left. exact E'. }
      apply Hxm. intros [E1|Ne].
      * subst k'. apply Hn. exists v'. exists [], l.
        split; [reflexivity | intros w Hw; destruct Hw].
      * apply Hn. exists v2, ((k', v') :: l1), l2.
        split; [simpl; rewrite E; reflexivity|].
        intros w [Hw|Hw]; [injection Hw as E1 _; exact (Ne (eq_sym E1)) | exact (Hnk w Hw)].
Qed.

Lemma bt_hs_en_fk {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (u : term V Ty Sym Fk Att Gen Sk Obj) (en : En) :
  has_sort obj_test D [] [] u (s_en en) -> term_is_fk_path u = true.
Proof.
  intro H. remember (s_en en) as so eqn:Eso. revert en Eso.
  induction H; intros en0 Eso; try discriminate Eso.
  - destruct H as [l1 [l2 [E _]]]. destruct l1; discriminate E.
  - simpl. exact (IHhas_sort en1 eq_refl).
  - reflexivity.
Qed.

Lemma bt_fk_path : tf_shape_gen_image_fk_path.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT java_tys obj_test
    XS XD T g u Hwf Hin.
  destruct Hwf as [W1 [W2 [W3 [W4 [W5 [W6 _]]]]]].
  destruct (term_is_fk_path u) eqn:Eb; [reflexivity|]. exfalso.
  destruct (W5 g u Hin) as [en Hen].
  apply (bt_dn_maps_to _ _ _ Hen). intros [en' Hm].
  pose proof (bt_hs_en_fk obj_test (tsh_decls java_tys T) u en' (W6 g u en' Hin Hm)) as Hp.
  rewrite Eb in Hp. discriminate.
Qed.

Definition tf_shape_gen_image_fk_path_proof : tf_shape_gen_image_fk_path := bt_fk_path.

Definition tf_shape_check_correct_proof : tf_shape_check_correct.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec XS XD T.
  exact (bt_check_correct V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT
           java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec
           OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T).
Defined.

Definition tf_shape_check_error_true_proof : tf_shape_check_error_true.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec XS XD T err.
  exact (bt_check_error_true V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT
           java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec
           OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T err).
Defined.

Definition tf_shape_error_refutes_wf_proof : tf_shape_error_refutes_wf.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT java_tys obj_test
    XS XD T err.
  apply bt_error_refutes.
Defined.
