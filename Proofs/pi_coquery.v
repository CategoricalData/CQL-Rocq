(* Proofs for piece pi-coquery. Statements: Spec/pi_coquery.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Status: to_coquery_schemas, to_coquery_prep_stop done;
   to_coquery_keys, to_coquery_from, to_coquery_where_proper,
   cq_search_found_equal not yet done (see the note at the end of the file). *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.pi_coquery.
From CqlCoq Require Proofs.base_term.

(* Inversion of the error monad: a bind that gives a value gives the
   value of its first part and then of its second. *)
Section Helpers.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma bind_inv {A B : Type}
    (r : cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A)
    (f : A -> cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj B) (b : B) :
  @cq_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A B r f = cq_ok b ->
  exists a, r = cq_ok a /\ f a = cq_ok b.
Proof.
  intros H. destruct r as [a | w].
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

End Helpers.

(* The first occurrence of each key, and where every key of l ends up. *)
Lemma existsb_key_in {K : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (x : K) (seen : list K) :
  existsb (fun k => if Kd x k then true else false) seen = true <-> In x seen.
Proof.
  rewrite existsb_exists. split.
  - intros [k [Hk Hd]]. destruct (Kd x k) as [E | NE].
    + subst k. exact Hk.
    + discriminate Hd.
  - intros Hin. exists x. split; [exact Hin |].
    destruct (Kd x x) as [_ | NE].
    + reflexivity.
    + contradiction NE. reflexivity.
Qed.

Lemma first_go_cover {A K : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (key : A -> K) : forall (l : list A) (seen : list K) (a : A),
  In a l ->
  In (key a) seen \/
  exists b, In b (cq_first_go Kd key seen l) /\ key b = key a.
Proof.
  induction l as [| a0 l IH]; intros seen a Hin.
  - contradiction.
  - cbn [cq_first_go].
    destruct (existsb (fun k => if Kd (key a0) k then true else false) seen) eqn:Hs.
    + cbn.
      destruct Hin as [Heq | Hin].
      * left. destruct Heq. apply (proj1 (existsb_key_in Kd _ _)). exact Hs.
      * exact (IH seen a Hin).
    + cbn.
      destruct Hin as [Heq | Hin].
      * right. exists a0. split.
        -- left. reflexivity.
        -- destruct Heq. reflexivity.
      * destruct (IH (key a0 :: seen) a Hin) as [[Hk0 | Hseen] | [b [Hb Hk]]].
        -- right. exists a0. split.
           ++ left. reflexivity.
           ++ exact Hk0.
        -- left. exact Hseen.
        -- right. exists b. split.
           ++ right. exact Hb.
           ++ exact Hk.
Qed.

Lemma first_go_not_seen {A K : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (key : A -> K) : forall (l : list A) (seen : list K) (b : A),
  In b (cq_first_go Kd key seen l) -> ~ In (key b) seen.
Proof.
  induction l as [| a0 l IH]; intros seen b Hin.
  - cbn in Hin. contradiction.
  - cbn [cq_first_go] in Hin.
    destruct (existsb (fun k => if Kd (key a0) k then true else false) seen) eqn:Hs.
    + exact (IH seen b Hin).
    + cbn in Hin. destruct Hin as [Heq | Hin].
      * subst b. intro Hc.
        pose proof (proj2 (existsb_key_in Kd _ _) Hc) as Ht. congruence.
      * intro Hc. apply (IH (key a0 :: seen) b Hin). right. exact Hc.
Qed.

Lemma first_go_nodup {A K : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (key : A -> K) : forall (l : list A) (seen : list K),
  NoDup (map key (cq_first_go Kd key seen l)).
Proof.
  induction l as [| a0 l IH]; intros seen.
  - cbn. constructor.
  - cbn [cq_first_go].
    destruct (existsb (fun k => if Kd (key a0) k then true else false) seen) eqn:Hs.
    + exact (IH seen).
    + cbn. constructor.
      * intro Hm. apply in_map_iff in Hm as [b [Hk Hb]].
        apply (first_go_not_seen Kd key l (key a0 :: seen) b Hb).
        rewrite <- Hk. left. reflexivity.
      * exact (IH (key a0 :: seen)).
Qed.

(* ------------------------------------------------------------------ *)
(* to_coquery_schemas                                                  *)
(* ------------------------------------------------------------------ *)

Lemma to_coquery_schemas_proof : Spec.pi_coquery.to_coquery_schemas.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    java_tys obj_test Q H1 H2 H.
  unfold to_coquery_n in H.
  apply bind_inv in H as [cs [_ H]]. cbn in H.
  apply bind_inv in H as [fks [_ H]]. cbn in H.
  apply bind_inv in H as [atts [_ H]]. cbn in H.
  injection H as <-.
  split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* to_coquery_prep_stop                                                *)
(* ------------------------------------------------------------------ *)

Lemma to_coquery_prep_stop_proof : Spec.pi_coquery.to_coquery_prep_stop.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    java_tys obj_test e w Q H1 H2 He Hprep Hq.
  assert (Hall : forall l sk0 cs, In e l ->
      cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M l sk0 = cq_ok cs -> False).
  { induction l as [| e0 l IH]; intros sk0 cs Hin Hc.
    - contradiction.
    - cbn in Hc.
      apply bind_inv in Hc as [c [Hc1 Hc]]. cbn in Hc.
      apply bind_inv in Hc as [cs' [Hc2 Hc]].
      destruct Hin as [Heq | Hin].
      + subst e0. unfold cq_entity in Hc1. rewrite Hprep in Hc1. cbn in Hc1.
        discriminate Hc1.
      + exact (IH _ _ Hin Hc2). }
  assert (Hin' : In e (cq_first_by En2_eq_dec (fun x => x)
                         (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)))).
  { unfold cq_first_by.
    destruct (first_go_cover En2_eq_dec (fun x => x)
                (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) [] e He)
      as [Hf | [b [Hb Hk]]].
    - cbn in Hf. contradiction.
    - cbn in Hk. subst b. exact Hb. }
  unfold to_coquery_n in Hq.
  apply bind_inv in Hq as [cs [Hcs _]].
  exact (Hall _ 0 cs Hin' Hcs).
Qed.

(* ------------------------------------------------------------------ *)
(* cq_search_found_equal                                               *)
(* ------------------------------------------------------------------ *)

Section SearchLemmas.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

Lemma cq_find_equal (e : En2)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    (p : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty) :
  forall l s,
  cq_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Ty_eq_dec En1_eq_dec e q p ty l
    = cq_ok (Some s) ->
  q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj p) (cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s)
    = Spec.base_decide.d_equal.
Proof.
  induction l as [| [s0 so] l IH]; intros s H.
  - cbn in H. discriminate H.
  - cbn in H.
    destruct (cq_srt_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty)).
    + destruct (q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj p) (cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s0)) eqn:Hq.
      * injection H as <-. exact Hq.
      * exact (IH s H).
      * discriminate H.
    + exact (IH s H).
Qed.

Lemma cq_rounds_equal (e : En2) (sc : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (rows : list (Spec.delta_inst.delta_row En1 * En1))
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    (p : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty) :
  forall n set s,
  cq_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec e sc rows q p ty n set
    = cq_ok (Some s) ->
  q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj p) (cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s)
    = Spec.base_decide.d_equal.
Proof.
  induction n as [| n IH]; intros set s H.
  - cbn in H. discriminate H.
  - cbn in H.
    destruct (cq_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Ty_eq_dec En1_eq_dec e q p ty
                (cq_apply_all V Ty Sym En1 Fk1 Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                   En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec sc rows set)) as [[s1 |] | w] eqn:Hf.
    + injection H as <-. exact (cq_find_equal e q p ty _ _ Hf).
    + exact (IH _ _ H).
    + discriminate H.
Qed.

End SearchLemmas.

Lemma cq_search_found_equal_proof : Spec.pi_coquery.cq_search_found_equal.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    java_tys obj_test e sc rows q size p ty s _ H.
  exact (cq_rounds_equal V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec e sc rows q p ty size [] s H).
Qed.

(* ------------------------------------------------------------------ *)
(* Shared lemmas for to_coquery_keys, _from and _where_proper          *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

Lemma assoc_lookup_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) : forall l : list (K * X),
  Spec.base_term_type.assoc_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [| [k' v'] l IH]; intros H.
  - discriminate H.
  - cbn in H. destruct (Kd k k') as [E | NE].
    + injection H as <-. subst k'. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma cq_numbered_snd {A : Type} (l : list A) : forall n,
  map snd (cq_numbered n l) = l.
Proof.
  induction l as [| a l IH]; intros n.
  - reflexivity.
  - unfold cq_numbered in *. cbn [length seq combine map]. f_equal. apply IH.
Qed.

Lemma gens_of_inl {V En1 Ty A : Type} (f : A -> V) (h : A -> En1) (l : list A) :
  Spec.rel_query.qb_gens_of (map (fun x => (f x, @inl En1 Ty (h x))) l)
  = map (fun x => (f x, h x)) l.
Proof. induction l as [| a l IH]; [reflexivity | cbn; f_equal; exact IH]. Qed.

Lemma gens_of_inr {V En1 Ty A : Type} (f : A -> V) (h : A -> Ty) (l : list A) :
  Spec.rel_query.qb_gens_of (map (fun x => (f x, @inr En1 Ty (h x))) l) = [].
Proof. induction l as [| a l IH]; [reflexivity | cbn; exact IH]. Qed.

Lemma sks_of_inl {V En1 Ty A : Type} (f : A -> V) (h : A -> En1) (l : list A) :
  Spec.rel_query.qb_sks_of (map (fun x => (f x, @inl En1 Ty (h x))) l) = [].
Proof. induction l as [| a l IH]; [reflexivity | cbn; exact IH]. Qed.

Lemma sks_of_inr {V En1 Ty A : Type} (f : A -> V) (h : A -> Ty) (l : list A) :
  Spec.rel_query.qb_sks_of (map (fun x => (f x, @inr En1 Ty (h x))) l)
  = map (fun x => (f x, h x)) l.
Proof. induction l as [| a l IH]; [reflexivity | cbn; f_equal; exact IH]. Qed.

Lemma gens_of_app {V En1 Ty : Type} (l m : list (V * (En1 + Ty))) :
  Spec.rel_query.qb_gens_of (l ++ m)
  = Spec.rel_query.qb_gens_of l ++ Spec.rel_query.qb_gens_of m.
Proof.
  induction l as [| [x [a | b]] l IH]; [reflexivity | | ]; cbn; [rewrite IH | ]; trivial.
Qed.

Lemma sks_of_app {V En1 Ty : Type} (l m : list (V * (En1 + Ty))) :
  Spec.rel_query.qb_sks_of (l ++ m)
  = Spec.rel_query.qb_sks_of l ++ Spec.rel_query.qb_sks_of m.
Proof.
  induction l as [| [x [a | b]] l IH]; [reflexivity | | ]; cbn; [ | rewrite IH]; trivial.
Qed.

Section Lemmas2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma cq_map_in {A B : Type}
    (f : A -> cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj B) (l : list A) :
  forall (r : list B) (x : B),
  cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj f l = cq_ok r ->
  In x r -> exists a, In a l /\ f a = cq_ok x.
Proof.
  induction l as [| a l IH]; intros r x H Hin.
  - cbn in H. injection H as <-. contradiction.
  - cbn in H.
    apply bind_inv in H as [b [Hb H]]. cbn in H.
    apply bind_inv in H as [bs [Hbs H]]. cbn in H.
    injection H as <-.
    destruct Hin as [<- | Hin].
    + exists a. split; [left; reflexivity | exact Hb].
    + destruct (IH _ _ Hbs Hin) as [a' [Ha' Hf]].
      exists a'. split; [right; exact Ha' | exact Hf].
Qed.

Lemma cq_map_map {A B C : Type}
    (f : A -> cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj B) (l : list A)
    (g : B -> C) (h : A -> C) :
  forall (r : list B),
  cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj f l = cq_ok r ->
  (forall a b, f a = cq_ok b -> g b = h a) ->
  map g r = map h l.
Proof.
  induction l as [| a l IH]; intros r H Hf.
  - cbn in H. injection H as <-. reflexivity.
  - cbn in H.
    apply bind_inv in H as [b [Hb H]]. cbn in H.
    apply bind_inv in H as [bs [Hbs H]]. cbn in H.
    injection H as <-. cbn. f_equal.
    + exact (Hf _ _ Hb).
    + exact (IH _ Hbs Hf).
Qed.

Lemma found_term_not_sk
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}) (gen_name : nat -> V)
    (rows : list (Spec.delta_inst.delta_row En1 * En1))
    (t : Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) Empty_set Obj)
    (u : Spec.base_term.term V Ty Sym Fk1 Att1 V V Obj) :
  cq_found_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec gen_name rows t
    = cq_ok u -> forall x, u <> Spec.base_term.t_sk x.
Proof.
  intros H x Hu. subst u.
  destruct t; cbn in H.
  - discriminate H.
  - apply bind_inv in H as [a0 [_ H]]. cbn in H. discriminate H.
  - apply bind_inv in H as [a0 [_ H]]. cbn in H. discriminate H.
  - apply bind_inv in H as [a0 [_ H]]. cbn in H. discriminate H.
  - apply bind_inv in H as [a0 [_ H]]. cbn in H. discriminate H.
  - destruct s.
  - discriminate H.
Qed.

End Lemmas2.

#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

Section EntityLemmas.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Local Abbreviation ent_of := (cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M).
Local Abbreviation ents_of := (cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M).
Local Abbreviation prep_of := (cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M).

Lemma null_reading_ok rows m p found r eqs :
  cq_null_reading V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec gen_name sk_name
    rows m p found = cq_ok (r, eqs) ->
  forall eq, In eq eqs ->
  Spec.base_instance.ieq_lhs eq <> Spec.base_instance.ieq_rhs eq.
Proof.
  intros H eq Hin.
  destruct found as [s |]; cbn in H.
  - apply bind_inv in H as [u [Hu H]]. cbn in H. injection H as <- <-.
    destruct Hin as [<- | []]. cbn. intro Hc.
    exact (found_term_not_sk En1_eq_dec gen_name rows s u Hu _ (eq_sym Hc)).
  - injection H as <- <-. contradiction.
Qed.

Lemma where_eq_ok rows surj ieq l :
  cq_where_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec gen_name rows surj ieq
    = cq_ok l ->
  forall eq, In eq l ->
  Spec.base_instance.ieq_lhs eq <> Spec.base_instance.ieq_rhs eq.
Proof.
  intros H eq Hin. unfold cq_where_eq in H.
  apply bind_inv in H as [a [_ H]]. cbn in H.
  apply bind_inv in H as [b [_ H]]. cbn in H.
  injection H as <-.
  destruct (cq_qtm_eqb V Ty Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Obj_eq_dec a b) eqn:Hb.
  - contradiction.
  - destruct Hin as [<- | []]. cbn. intro Hc. subst b.
    unfold cq_qtm_eqb in Hb.
    pose proof (proj2 (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk1 Att1 V V Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec a a)
      eq_refl) as Ht. congruence.
Qed.

Lemma entity_inv e sk0 c :
  ent_of e sk0 = cq_ok c ->
  ce_en c = e
  /\ (forall YT YA DO qY, prep_of e = cq_ok (YT, YA, DO, qY) ->
        map snd (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c)))
          = map snd (Spec.delta_inst.dlo_rows DO)
        /\ map snd (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from (ce_block c)))
          = map snd (Spec.base_talg.talg_sks (Spec.delta_inst.dlo_talg DO)))
  /\ (forall eq, In eq (Spec.rel_query.qb_where (ce_block c)) ->
        Spec.base_instance.ieq_lhs eq <> Spec.base_instance.ieq_rhs eq).
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  split; [reflexivity |]. split.
  - intros YT' YA' DO' qY' Hp. rewrite Hprep in Hp. injection Hp as <- <- <- <-.
    cbn [ce_block Spec.rel_query.qb_from].
    rewrite gens_of_app, sks_of_app, gens_of_inl, gens_of_inr, sks_of_inl, sks_of_inr.
    rewrite app_nil_r, app_nil_l. split.
    + rewrite !map_map. cbn.
      replace (map (fun x => snd (snd x)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows DO)))
        with (map snd (map snd (cq_numbered 1000 (Spec.delta_inst.dlo_rows DO)))).
      * rewrite cq_numbered_snd. reflexivity.
      * rewrite map_map. reflexivity.
    + rewrite !map_map. cbn.
      replace (map (fun x => snd (snd x)) (cq_numbered sk0 (cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj DO)))
        with (map snd (map snd (cq_numbered sk0 (cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj DO)))).
      * rewrite cq_numbered_snd. reflexivity.
      * rewrite map_map. reflexivity.
  - intros eq Hin. cbn [ce_block Spec.rel_query.qb_where] in Hin.
    apply in_app_or in Hin as [Hin | Hin].
    + apply in_flat_map in Hin as [x [Hx Hin]].
      destruct (cq_map_in _ _ _ _ Hreads Hx) as [[m [p ty]] [_ Hf]].
      cbn in Hf.
      apply bind_inv in Hf as [found [_ Hf]].
      destruct x as [r0 eqs0]. cbn in Hin.
      exact (null_reading_ok _ _ _ _ _ _ Hf eq Hin).
    + apply in_concat in Hin as [l [Hl Hin]].
      destruct (cq_map_in _ _ _ _ Hjeqs Hl) as [ie [_ Hf]].
      exact (where_eq_ok _ _ _ _ Hf eq Hin).
Qed.

Lemma entities_inv : forall l sk0 cs,
  ents_of l sk0 = cq_ok cs ->
  map ce_en cs = l
  /\ forall c, In c cs -> exists e sk, ent_of e sk = cq_ok c.
Proof.
  induction l as [| e l IH]; intros sk0 cs H.
  - cbn in H. injection H as <-. split; [reflexivity | intros c []].
  - cbn in H.
    apply bind_inv in H as [c [Hc H]]. cbn in H.
    apply bind_inv in H as [cs' [Hcs H]]. cbn in H.
    injection H as <-.
    destruct (IH _ _ Hcs) as [IH1 IH2].
    destruct (entity_inv _ _ _ Hc) as [Hen _].
    split.
    + cbn. rewrite Hen, IH1. reflexivity.
    + intros c' [<- | Hin].
      * exists e, sk0. exact Hc.
      * exact (IH2 _ Hin).
Qed.

End EntityLemmas.

Section Final.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Lemma coquery_inv (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
  exists cs,
    cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M
        (cq_first_by En2_eq_dec (fun x => x)
           (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) 0 = cq_ok cs
    /\ Spec.rel_query.q_ens Q = map (fun c => (ce_en c, ce_block c)) cs
    /\ cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
         (cq_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec gen_name cs)
         (cq_first_by Att2_eq_dec fst
            (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M)))
       = cq_ok (Spec.rel_query.q_atts Q)
    /\ cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
         (cq_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec gen_name sk_name cs)
         (cq_first_by Fk2_eq_dec fst
            (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)))
       = cq_ok (Spec.rel_query.q_fks Q).
Proof.
  intros H. unfold to_coquery_n in H.
  apply bind_inv in H as [cs [Hcs H]]. cbn in H.
  apply bind_inv in H as [fks [Hfks H]]. cbn in H.
  apply bind_inv in H as [atts [Hatts H]]. cbn in H.
  injection H as <-.
  exists cs. cbn. repeat split; assumption.
Qed.

Lemma ents_en_keys : forall (l : list En2) sk0 cs,
  cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M l sk0 = cq_ok cs ->
  map fst (map (fun c => (ce_en c, ce_block c)) cs) = l.
Proof.
  intros l sk0 cs H.
  rewrite map_map. cbn.
  exact (proj1 (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M l sk0 cs H)).
Qed.

Lemma block_of_entity e b cs :
  (forall c, In c cs -> exists e0 sk, cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e0 sk = cq_ok c) ->
  In (e, b) (map (fun c => (ce_en c, ce_block c)) cs) ->
  exists c e0 sk, cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e0 sk = cq_ok c /\ ce_en c = e /\ ce_block c = b.
Proof.
  intros Hall Hin. apply in_map_iff in Hin as [c [Hc Hin]].
  injection Hc as Hc1 Hc2.
  destruct (Hall c Hin) as [e0 [sk Hent]].
  exists c, e0, sk. repeat split; assumption.
Qed.

End Final.

Lemma to_coquery_keys_proof : Spec.pi_coquery.to_coquery_keys.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    java_tys obj_test Q H1 H2 H.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M Q H)
    as [cs [Hcs [Hq [Hatts Hfks]]]].
  assert (Hens := ents_en_keys V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    _ _ _ Hcs).
  rewrite <- Hq in Hens.
  assert (Hatt : map fst (Spec.rel_query.q_atts Q)
    = map fst (cq_first_by Att2_eq_dec fst
         (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M)))).
  { apply (cq_map_map _ _ fst fst _ Hatts).
    intros [a [e ty]] b Hb. cbn in Hb.
    repeat (apply bind_inv in Hb as [? [? Hb]]; cbn in Hb).
    injection Hb as <-. reflexivity. }
  assert (Hfk : map fst (Spec.rel_query.q_fks Q)
    = map fst (cq_first_by Fk2_eq_dec fst
         (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)))).
  { apply (cq_map_map _ _ fst fst _ Hfks).
    intros [k [e1 e2]] b Hb. cbn in Hb.
    repeat (apply bind_inv in Hb as [? [? Hb]]; cbn in Hb).
    injection Hb as <-. reflexivity. }
  repeat split.
  - exact Hens.
  - exact Hatt.
  - exact Hfk.
  - rewrite Hens. unfold cq_first_by. pose proof (first_go_nodup En2_eq_dec (fun x : En2 => x)
                (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) []) as N.
    rewrite (map_id (cq_first_go En2_eq_dec (fun x : En2 => x) []
                (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)))) in N.
    exact N.
  - rewrite Hatt. unfold cq_first_by. exact (first_go_nodup Att2_eq_dec fst _ []).
  - rewrite Hfk. unfold cq_first_by. exact (first_go_nodup Fk2_eq_dec fst _ []).
Qed.

Lemma to_coquery_from_proof : Spec.pi_coquery.to_coquery_from.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    java_tys obj_test Q e YT YA DO qY b H1 H2 H Hprep Hb.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M Q H)
    as [cs [Hcs [Hq _]]].
  apply assoc_lookup_in in Hb. rewrite Hq in Hb.
  destruct (block_of_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    e b cs
    (proj2 (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M _ _ _ Hcs)) Hb) as [c [e0 [sk [Hent [Hen Hbl]]]]].
  destruct (entity_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e0 sk c Hent) as [Hen' [Hfrom _]].
  subst b. rewrite Hen' in Hen. subst e0.
  exact (Hfrom YT YA DO qY Hprep).
Qed.

Lemma to_coquery_where_proper_proof : Spec.pi_coquery.to_coquery_where_proper.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    java_tys obj_test Q e b eq H1 H2 H Hb Hw.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M Q H)
    as [cs [Hcs [Hq _]]].
  rewrite Hq in Hb.
  destruct (block_of_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    e b cs
    (proj2 (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M _ _ _ Hcs)) Hb) as [c [e0 [sk [Hent [Hen Hbl]]]]].
  destruct (entity_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e0 sk c Hent) as [_ [_ Hwh]].
  subst b. exact (Hwh eq Hw).
Qed.
