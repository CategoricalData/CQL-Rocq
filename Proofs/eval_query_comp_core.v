(* Proofs for piece eval-query-comp, part "core": generic helpers and the
   proofs of query_comp_src_dst and query_comp_keys. Statements:
   Spec/eval_query_comp.v. The other propositions are proved in
   Proofs/eval_query_comp_from.v, _decl.v and _ok.v, which import this file;
   Proofs/eval_query_comp.v collects every <thm>_proof. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.rel_query Spec.eval_query_comp.
Import Spec.eval_query_comp.

(* Implicit arguments of the spec's functions, for use in this file only
   (the spec file is not changed). *)
#[local] Arguments qc_map {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B} f l.
#[local] Arguments qc_phase1 {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
  nm y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec} Q1 Q2 e.
#[local] Arguments qc_fk {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
  mid_java_tys obj_test hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
  Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec} Q1 Q2 tabs k e1 e2.
#[local] Arguments qc_phase2 {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
  mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
  Fk2_eq_dec Att2_eq_dec En3_eq_dec} Q1 Q2 e st.
#[local] Arguments qc_att {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
  mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
  Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec} Q1 Q2 tabs a e.

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

(* Reading a match on a sum whose inl branch continues the computation. *)
Lemma qc_bind_inv {A X E : Type} (m : A + E) (k : A -> X + E) (r : X) :
  (match m with inl a => k a | inr e => inr e end) = inl r ->
  exists a, m = inl a /\ k a = inl r.
Proof.
  destruct m as [a|e]; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate.
Qed.

(* qc_map succeeds exactly when each element is mapped to an inl value. *)
Lemma qc_map_forall2 {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B : Type}
  (f : A -> B + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
  (l : list A) (r : list B) :
  qc_map f l = inl r -> Forall2 (fun x y => f x = inl y) l r.
Proof.
  revert r. induction l as [|a l IH]; intros r H; simpl in H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|er] eqn:Ha; [|discriminate].
    destruct (qc_map f l) as [bs|er2] eqn:Hl; [|discriminate].
    injection H as <-. constructor; [exact Ha | exact (IH bs eq_refl)].
Qed.

(* The keys of a successful qc_map, read off its outputs. *)
Lemma qc_map_keys {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B K : Type}
  (f : A -> B + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
  (g : B -> K) (key : A -> K) (l : list A) (r : list B) :
  (forall x y, f x = inl y -> g y = key x) ->
  qc_map f l = inl r -> map g r = map key l.
Proof.
  intros Hk H. apply qc_map_forall2 in H.
  induction H as [|x y l' r' Hxy H IH]; simpl.
  - reflexivity.
  - f_equal; [apply Hk; exact Hxy | exact IH].
Qed.

(* A successful lookup finds an entry. *)
Lemma qc_assoc_lookup_in {K X : Type} (eqd : forall a b : K, {a = b} + {a <> b})
  (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup eqd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (eqd k k') as [->|Hn]; intro H.
  - injection H as <-. left. reflexivity.
  - right. apply IH. exact H.
Qed.

(* A present key is found. *)
Lemma qc_assoc_lookup_some {K X : Type} (eqd : forall a b : K, {a = b} + {a <> b})
  (k : K) (l : list (K * X)) :
  In k (map fst l) -> exists v, assoc_lookup eqd k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [intros []|].
  destruct (eqd k k') as [->|Hn]; intro H.
  - eexists. reflexivity.
  - apply IH. destruct H as [H|H]; [congruence | exact H].
Qed.

(* qc_map succeeds when every element is mapped to an inl value. *)
Lemma qc_map_total {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B : Type}
  (f : A -> B + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
  (l : list A) :
  (forall x, In x l -> exists y, f x = inl y) -> exists r, qc_map f l = inl r.
Proof.
  induction l as [|a l IH]; intro H; simpl.
  - eexists. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b ->].
    destruct IH as [bs ->]; [intros x Hx; apply H; right; exact Hx|].
    eexists. reflexivity.
Qed.

(* Every output of a successful qc_map comes from some input. *)
Lemma qc_map_in_inv {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B : Type}
  (f : A -> B + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
  (l : list A) (r : list B) :
  qc_map f l = inl r -> forall y, In y r -> exists x, In x l /\ f x = inl y.
Proof.
  intro H. apply qc_map_forall2 in H.
  induction H as [|x y' l' r' Hxy H IH]; intros y Hy; [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity | exact Hxy].
  - destruct (IH y Hy) as [x' [Hx' Hf]]. exists x'. split; [right; exact Hx' | exact Hf].
Qed.

(* Looking up a key in the input of a successful qc_map (that keeps
   keys) gives a lookup in the output. *)
Lemma qc_map_assoc {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls K A B : Type}
  (eqd : forall a b : K, {a = b} + {a <> b})
  (f : (K * A) -> (K * B) + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
  (l : list (K * A)) (r : list (K * B)) (k : K) (v : A) :
  (forall x y, f x = inl y -> fst y = fst x) ->
  qc_map f l = inl r -> assoc_lookup eqd k l = Some v ->
  exists c, assoc_lookup eqd k r = Some c /\ f (k, v) = inl (k, c).
Proof.
  intros Hk H. apply qc_map_forall2 in H.
  induction H as [|[k0 v0] [k1 c1] l' r' Hxy H IH]; simpl; [discriminate|].
  pose proof (Hk _ _ Hxy) as E. simpl in E. subst k1.
  destruct (eqd k k0) as [->|Hn]; intro Hl.
  - injection Hl as <-. exists c1. split; [|exact Hxy].
    destruct (eqd k0 k0); [reflexivity | congruence].
  - destruct (IH Hl) as [c [Hc Hf]]. exists c. split; [|exact Hf].
    destruct (eqd k k0); [congruence | exact Hc].
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition 1: src and dst.                                         *)
(* ------------------------------------------------------------------ *)

Lemma query_comp_src_dst_proof : query_comp_src_dst.
Proof.
  unfold query_comp_src_dst.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hq.
  unfold query_comp in Hq.
  apply qc_bind_inv in Hq as [tabs [_ Hq]].
  apply qc_bind_inv in Hq as [ens [_ Hq]].
  apply qc_bind_inv in Hq as [fks [_ Hq]].
  apply qc_bind_inv in Hq as [atts [_ Hq]].
  injection Hq as <-.
  split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition 2: keys.                                                *)
(* ------------------------------------------------------------------ *)

Lemma query_comp_keys_proof : query_comp_keys.
Proof.
  unfold query_comp_keys.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hq.
  unfold query_comp in Hq.
  apply qc_bind_inv in Hq as [tabs [E1 Hq]].
  apply qc_bind_inv in Hq as [ens [E2 Hq]].
  apply qc_bind_inv in Hq as [fks [E3 Hq]].
  apply qc_bind_inv in Hq as [atts [E4 Hq]].
  injection Hq as <-.
  assert (K1 : map fst tabs
               = Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2)).
  { assert (K1' : map fst tabs
                 = map (fun e : En3 => e) (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2))).
    { refine (qc_map_keys _ fst (fun e : En3 => e) _ _ ?[Hk] E1).
      intros x w H. cbn in H.
      destruct (qc_phase1 (Cls:=Cls) Q1 Q2 x) as [st|er]; [|discriminate].
      injection H as <-. reflexivity. }
    rewrite K1'. apply map_id. }
  assert (K2 : map fst ens = map fst tabs).
  { refine (qc_map_keys _ fst fst _ _ ?[Hk] E2).
    intros x w H. cbn in H.
    destruct (qc_phase2 (Cls:=Cls) Q1 Q2 (fst x) (snd x)) as [es|er]; [|discriminate].
    injection H as <-. reflexivity. }
  assert (K3 : map fst fks = map fst (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2))).
  { refine (qc_map_keys _ fst fst _ _ ?[Hk] E3).
    intros x w H. cbn in H.
    destruct (qc_fk (Cls:=Cls) Q1 Q2 tabs (fst x) (fst (snd x)) (snd (snd x))) as [c|er];
      [|discriminate].
    injection H as <-. reflexivity. }
  assert (K4 : map fst atts = map fst (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2))).
  { refine (qc_map_keys _ fst fst _ _ ?[Hk] E4).
    intros x w H. cbn in H.
    destruct (qc_att (Cls:=Cls) Q1 Q2 tabs (fst x) (fst (snd x))) as [t|er];
      [|discriminate].
    injection H as <-. reflexivity. }
  simpl.
  split; [|split].
  - rewrite K2, K1. reflexivity.
  - exact K4.
  - exact K3.
Qed.
