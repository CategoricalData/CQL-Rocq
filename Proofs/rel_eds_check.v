(* Proofs of the statements of Spec/rel_eds_check.v. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside_check Spec.base_schema Spec.base_schema_check
  Spec.rel_sigma_eds Spec.rel_eds_check Proofs.base_term_type Proofs.rel_sigma_eds.

(* ------------------------------------------------------------------ *)
(* Keys and lists.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma rq_maps_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) {L : list (K * X)} (Hn : NoDup (map fst L)) :
  maps_to L k v <-> In (k, v) L.
Proof.
  rewrite (maps_to_lookup_dd dec L k v). split.
  - exact (assoc_lookup_in_dd dec L k v).
  - intro H. exact (assoc_lookup_nodup_dd dec L k v Hn H).
Qed.

Lemma rq_nodup_in_eq {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    {L : list (K * X)} {x : K} {a b : X}
    (Hn : NoDup (map fst L)) (Ha : In (x, a) L) (Hb : In (x, b) L) :
  a = b.
Proof.
  pose proof (assoc_lookup_nodup_dd dec L x a Hn Ha) as H1.
  pose proof (assoc_lookup_nodup_dd dec L x b Hn Hb) as H2.
  rewrite H1 in H2. injection H2 as H3. exact H3.
Qed.

Lemma rq_ty_entries_in {V Ty En : Type} (L : list (V * sort Ty En))
    (x : V) (ty : Ty) :
  In (x, ty) (ty_entries L) <-> In (x, s_ty ty) L.
Proof.
  induction L as [|[y s] L IH].
  - simpl. split; intro H; contradiction.
  - destruct s as [t | en]; simpl.
    + split.
      * intros [H | H].
        -- injection H as Hx Ht. subst. left. reflexivity.
        -- right. exact (proj1 IH H).
      * intros [H | H].
        -- injection H as Hx Ht. subst. left. reflexivity.
        -- right. exact (proj2 IH H).
    + split.
      * intro H. right. exact (proj1 IH H).
      * intros [H | H].
        -- inversion H.
        -- exact (proj2 IH H).
Qed.

Lemma rq_en_entries_in {V Ty En : Type} (L : list (V * sort Ty En))
    (x : V) (en : En) :
  In (x, en) (en_entries L) <-> In (x, s_en en) L.
Proof.
  induction L as [|[y s] L IH].
  - simpl. split; intro H; contradiction.
  - destruct s as [t | e']; simpl.
    + split.
      * intro H. right. exact (proj1 IH H).
      * intros [H | H].
        -- inversion H.
        -- exact (proj2 IH H).
    + split.
      * intros [H | H].
        -- injection H as Hx Ht. subst. left. reflexivity.
        -- right. exact (proj1 IH H).
      * intros [H | H].
        -- injection H as Hx Ht. subst. left. reflexivity.
        -- right. exact (proj2 IH H).
Qed.

Lemma rq_ty_keys_sub {V Ty En : Type} (L : list (V * sort Ty En)) (x : V) :
  In x (map fst (ty_entries L)) -> In x (map fst L).
Proof.
  induction L as [|[y s] L IH]; intro Hx.
  - simpl in Hx. contradiction.
  - destruct s as [t | e']; simpl in Hx |- *.
    + destruct Hx as [H | H].
      * left. exact H.
      * right. exact (IH H).
    + right. exact (IH Hx).
Qed.

Lemma rq_en_keys_sub {V Ty En : Type} (L : list (V * sort Ty En)) (x : V) :
  In x (map fst (en_entries L)) -> In x (map fst L).
Proof.
  induction L as [|[y s] L IH]; intro Hx.
  - simpl in Hx. contradiction.
  - destruct s as [t | e']; simpl in Hx |- *.
    + right. exact (IH Hx).
    + destruct Hx as [H | H].
      * left. exact H.
      * right. exact (IH H).
Qed.

Lemma rq_ty_entries_nodup {V Ty En : Type} (L : list (V * sort Ty En)) :
  NoDup (map fst L) -> NoDup (map fst (ty_entries L)).
Proof.
  induction L as [|[y s] L IH]; intro Hn.
  - simpl. constructor.
  - simpl in Hn. inversion Hn as [|? ? Hy Hn'].
    destruct s as [t | e']; simpl.
    + constructor.
      * intro Hin. apply Hy. exact (rq_ty_keys_sub L y Hin).
      * exact (IH Hn').
    + exact (IH Hn').
Qed.

Lemma rq_en_entries_nodup {V Ty En : Type} (L : list (V * sort Ty En)) :
  NoDup (map fst L) -> NoDup (map fst (en_entries L)).
Proof.
  induction L as [|[y s] L IH]; intro Hn.
  - simpl. constructor.
  - simpl in Hn. inversion Hn as [|? ? Hy Hn'].
    destruct s as [t | e']; simpl.
    + exact (IH Hn').
    + constructor.
      * intro Hin. apply Hy. exact (rq_en_keys_sub L y Hin).
      * exact (IH Hn').
Qed.

(* ------------------------------------------------------------------ *)
(* The two contexts of an ED.                                          *)
(* ------------------------------------------------------------------ *)

Lemma rq_ctx_maps_ty {V Ty En Sym Fk Att Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {x : V} {ty : Ty} :
  maps_to (ed_ctxt V_eq_dec e) x ty
  <-> maps_to (Spec.rel_sigma_eds.ed_as e) x (s_ty ty).
Proof.
  unfold ed_ctxt.
  rewrite (rq_maps_nodup V_eq_dec x ty
    (rq_ty_entries_nodup _ (dedup_keys_nodup_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e)))).
  rewrite (rq_ty_entries_in (dedup_keys V_eq_dec (Spec.rel_sigma_eds.ed_as e)) x ty).
  rewrite (in_dedup_keys_iff_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e) x (s_ty ty)).
  rewrite (maps_to_lookup_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e) x (s_ty ty)).
  reflexivity.
Qed.

Lemma rq_ctx_maps_en {V Ty En Sym Fk Att Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {x : V} {en : En} :
  maps_to (ed_ctxe V_eq_dec e) x en
  <-> maps_to (Spec.rel_sigma_eds.ed_as e) x (s_en en).
Proof.
  unfold ed_ctxe.
  rewrite (rq_maps_nodup V_eq_dec x en
    (rq_en_entries_nodup _ (dedup_keys_nodup_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e)))).
  rewrite (rq_en_entries_in (dedup_keys V_eq_dec (Spec.rel_sigma_eds.ed_as e)) x en).
  rewrite (in_dedup_keys_iff_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e) x (s_en en)).
  rewrite (maps_to_lookup_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e) x (s_en en)).
  reflexivity.
Qed.

Lemma rq_ctx_no_both {V Ty En Sym Fk Att Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {x : V} :
  has_key (ed_ctxt V_eq_dec e) x -> has_key (ed_ctxe V_eq_dec e) x -> False.
Proof.
  intros Hk1 Hk2. destruct Hk1 as [ty Hty]. destruct Hk2 as [en Hen].
  unfold ed_ctxt in Hty. unfold ed_ctxe in Hen.
  rewrite (rq_ty_entries_in (dedup_keys V_eq_dec (Spec.rel_sigma_eds.ed_as e)) x ty) in Hty.
  rewrite (rq_en_entries_in (dedup_keys V_eq_dec (Spec.rel_sigma_eds.ed_as e)) x en) in Hen.
  pose proof (rq_nodup_in_eq V_eq_dec (dedup_keys_nodup_dd V_eq_dec (Spec.rel_sigma_eds.ed_as e)) Hty Hen) as Heq.
  discriminate Heq.
Qed.

(* ------------------------------------------------------------------ *)
(* The sort check of one term.                                         *)
(* ------------------------------------------------------------------ *)

Lemma rq_tc_iff {V Ty En Sym Fk Att Obj Cls : Type}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {D : Spec.base_term_type.term_decls Ty En Sym Fk Att Empty_set Empty_set Cls}
    {ctxt : list (V * Ty)} {ctxe : list (V * En)}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {t} {s} :
  term_type obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Spec.base_typeside_check.empty_eq_dec
            Spec.base_typeside_check.empty_eq_dec t = type_ok s
  <-> has_sort obj_test D ctxt ctxe t s.
Proof.
  exact (term_type_correct_proof V Ty En Sym Fk Att Empty_set Empty_set Obj Cls
           obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec Spec.base_typeside_check.empty_eq_dec
           Spec.base_typeside_check.empty_eq_dec t s).
Qed.

Lemma rq_tf_iff {V Ty En Sym Fk Att Obj Cls : Type}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {D : Spec.base_term_type.term_decls Ty En Sym Fk Att Empty_set Empty_set Cls}
    {ctxt : list (V * Ty)} {ctxe : list (V * En)}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {t} {w} {r} :
  term_type obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Spec.base_typeside_check.empty_eq_dec
            Spec.base_typeside_check.empty_eq_dec t = type_bad w r
  <-> first_fault obj_test D ctxt ctxe t w r.
Proof.
  exact (term_type_first_fault_proof V Ty En Sym Fk Att Empty_set Empty_set Obj Cls
           obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec Spec.base_typeside_check.empty_eq_dec
           Spec.base_typeside_check.empty_eq_dec t w r).
Qed.

Lemma rq_lhs_ok_iff {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {t} {s} :
  ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e t = type_ok s
  <-> ed_has_sort java_tys obj_test V_eq_dec S e t s.
Proof.
  unfold ed_lhs_type, ed_has_sort. apply rq_tc_iff.
Qed.

Lemma rq_lhs_bad_iff {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {t} {w} {r} :
  ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e t = type_bad w r
  <-> first_fault obj_test (ed_decls java_tys S) (ed_ctxt V_eq_dec e)
        (ed_ctxe V_eq_dec e) t w r.
Proof.
  unfold ed_lhs_type. apply rq_tf_iff.
Qed.

Lemma rq_lhs_congr {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e1 e2 : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {t}
    (H : Spec.rel_sigma_eds.ed_as e1 = Spec.rel_sigma_eds.ed_as e2) :
  ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e1 t
  = ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e2 t.
Proof.
  unfold ed_lhs_type, ed_ctxt, ed_ctxe. rewrite H. try reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* awh_check: the loop over the forall-where equations.                *)
(* ------------------------------------------------------------------ *)

Lemma rq_awh_cons_ok {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {l r} {eqs} {s0}
    (E : ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec S e l = type_ok s0) :
  awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e ((l, r) :: eqs)
  = awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e eqs.
Proof.
  simpl. rewrite E. try reflexivity.
Qed.

Lemma rq_awh_cons_bad {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {l r} {eqs} {w0 r1}
    (E : ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec S e l = type_bad w0 r1) :
  awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e ((l, r) :: eqs)
  = edc_bad w0 r1.
Proof.
  simpl. rewrite E. try reflexivity.
Qed.

Lemma rq_awh_ok {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj}
    (eqs : list (Spec.base_schema.sch_term V Ty Sym Fk Att Obj
                 * Spec.base_schema.sch_term V Ty Sym Fk Att Obj)) :
  awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e eqs = edc_ok
  <-> (forall l r, In (l, r) eqs -> exists s, ed_has_sort java_tys obj_test V_eq_dec S e l s).
Proof.
  pose proof (@rq_lhs_ok_iff V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e) as HO.
  induction eqs as [|[l r0] eqs IH].
  - split.
    + intros _ l r H. simpl in H. contradiction.
    + intros _. reflexivity.
  - destruct (ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S e l) as [s0 | w0 r1] eqn:E.
    + rewrite (rq_awh_cons_ok E). rewrite IH. split.
      * intros H l' r' [Heq | Hin].
        -- injection Heq as Hl Hr'. subst l'. exists s0.
           rewrite <- HO. exact E.
        -- exact (H l' r' Hin).
      * intros H l' r' Hin. exact (H l' r' (or_intror Hin)).
    + rewrite (rq_awh_cons_bad E). split.
      * intro H. discriminate H.
      * intro H. exfalso.
        destruct (H l r0 (or_introl eq_refl)) as [s Hs].
        rewrite <- HO in Hs. rewrite E in Hs. discriminate Hs.
Qed.

Lemma rq_awh_bad {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {w} {r}
    (eqs : list (Spec.base_schema.sch_term V Ty Sym Fk Att Obj
                 * Spec.base_schema.sch_term V Ty Sym Fk Att Obj)) :
  awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e eqs = edc_bad w r
  <-> exists pre l r' post,
        eqs = pre ++ (l, r') :: post
        /\ (forall l0 r0, In (l0, r0) pre ->
              exists s, ed_has_sort java_tys obj_test V_eq_dec S e l0 s)
        /\ first_fault obj_test (ed_decls java_tys S) (ed_ctxt V_eq_dec e)
             (ed_ctxe V_eq_dec e) l w r.
Proof.
  pose proof (@rq_lhs_ok_iff V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e) as HO.
  pose proof (@rq_lhs_bad_iff V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e) as HB.
  induction eqs as [|[l0 r0] eqs IH].
  - split.
    + intro H. simpl in H. discriminate H.
    + intros [pre [l [r' [post [Heq _]]]]].
      destruct pre as [|p pre']; simpl in Heq; discriminate Heq.
  - destruct (ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S e l0) as [s0 | w0 r1] eqn:E.
    + rewrite (rq_awh_cons_ok E). rewrite IH. split.
      * intros [pre [l [r' [post [Heq [Hs Hff]]]]]].
        exists ((l0, r0) :: pre), l, r', post. split.
        -- simpl. rewrite Heq. reflexivity.
        -- split.
           ++ intros l1 r1' [Hh | Hi].
              ** injection Hh as Hl Hr1. subst l1. exists s0.
                 rewrite <- HO. exact E.
              ** exact (Hs l1 r1' Hi).
           ++ exact Hff.
      * intros [pre [l [r' [post [Heq [Hs Hff]]]]]].
        destruct pre as [|[l1 r1'] pre'].
        -- exfalso. simpl in Heq. injection Heq as Hl Hr' Hp.
           subst l. rewrite <- HB in Hff. rewrite E in Hff. discriminate Hff.
        -- simpl in Heq. injection Heq as Hl1 Hr1 Hp.
           exists pre', l, r', post. split.
           ++ exact Hp.
           ++ split.
              ** intros l2 r2 Hi. exact (Hs l2 r2 (or_intror Hi)).
              ** exact Hff.
    + rewrite (rq_awh_cons_bad E). split.
      * intro H. injection H as Hw Hr. subst.
        exists [], l0, r0, eqs. split.
        -- reflexivity.
        -- split.
           ++ intros l2 r2 Hi. simpl in Hi. contradiction.
           ++ rewrite <- HB. exact E.
      * intros [pre [l [r' [post [Heq [Hs Hff]]]]]].
        destruct pre as [|[l1 r1'] pre'].
        -- simpl in Heq. injection Heq as Hl Hr' Hp.
           subst l. rewrite <- HB in Hff. rewrite E in Hff.
           injection Hff as Hw Hr. subst. reflexivity.
        -- simpl in Heq. injection Heq as Hl1 Hr1 Hp.
           exfalso. destruct (Hs l1 r1' (or_introl eq_refl)) as [s Hsort].
           rewrite <- Hl1 in Hsort. rewrite <- HO in Hsort.
           rewrite E in Hsort. discriminate Hsort.
Qed.

Lemma rq_awh_congr {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e1 e2 : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj}
    (Has : Spec.rel_sigma_eds.ed_as e1 = Spec.rel_sigma_eds.ed_as e2) :
  forall (eqs1 eqs2 : list (Spec.base_schema.sch_term V Ty Sym Fk Att Obj
                           * Spec.base_schema.sch_term V Ty Sym Fk Att Obj)),
    map fst eqs1 = map fst eqs2 ->
    awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e1 eqs1
    = awh_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e2 eqs2.
Proof.
  intros eqs1. induction eqs1 as [|[l1 r1] eqs1 IH]; intros eqs2 Hk.
  - destruct eqs2 as [|[l2 r2] eqs2]; [reflexivity | simpl in Hk; discriminate Hk].
  - destruct eqs2 as [|[l2 r2] eqs2]; [simpl in Hk; discriminate Hk|].
    simpl in Hk. injection Hk as Hl Hk'. subst l2.
    destruct (ed_lhs_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S e1 l1) as [s | w0 r0] eqn:E1.
    + pose proof (@rq_lhs_congr V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e1 e2 l1 Has) as C. rewrite E1 in C.
      rewrite (rq_awh_cons_ok E1). rewrite (rq_awh_cons_ok (eq_sym C)).
      exact (IH eqs2 Hk').
    + pose proof (@rq_lhs_congr V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e1 e2 l1 Has) as C. rewrite E1 in C.
      rewrite (rq_awh_cons_bad E1). rewrite (rq_awh_cons_bad (eq_sym C)).
      reflexivity.
Qed.

Lemma rq_ev_ok {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} :
  ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e = edc_ok
  <-> ed_valid java_tys obj_test V_eq_dec S e.
Proof.
  unfold ed_validate, ed_valid. apply rq_awh_ok.
Qed.

Lemma rq_ev_bad {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {w} {r} :
  ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S e = edc_bad w r
  <-> exists pre l r' post,
        Spec.rel_sigma_eds.ed_awh e = pre ++ (l, r') :: post
        /\ (forall l0 r0, In (l0, r0) pre ->
              exists s, ed_has_sort java_tys obj_test V_eq_dec S e l0 s)
        /\ first_fault obj_test (ed_decls java_tys S) (ed_ctxt V_eq_dec e)
             (ed_ctxe V_eq_dec e) l w r.
Proof.
  unfold ed_validate. apply rq_awh_bad.
Qed.

(* ------------------------------------------------------------------ *)
(* eds_validate: the loop over the EDs of a constraints value.         *)
(* ------------------------------------------------------------------ *)

Lemma rq_eds_cons_ok {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {l}
    (E : ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec S e = edc_ok) :
  eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S (e :: l)
  = eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S l.
Proof.
  simpl. rewrite E. try reflexivity.
Qed.

Lemma rq_eds_cons_bad {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    {e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj} {l} {w0 r0}
    (E : ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec S e = edc_bad w0 r0) :
  eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S (e :: l)
  = edc_bad w0 r0.
Proof.
  simpl. rewrite E. try reflexivity.
Qed.

Lemma rq_eds_ok {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj}
    (l : list (Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj)) :
  eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S l = edc_ok
  <-> (forall e0, In e0 l -> ed_valid java_tys obj_test V_eq_dec S e0).
Proof.
  induction l as [|e l IH].
  - split.
    + intros _ e0 H. simpl in H. contradiction.
    + intros _. reflexivity.
  - destruct (ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S e) as [|w0 r0] eqn:E.
    + rewrite (rq_eds_cons_ok E). rewrite IH. split.
      * intros H e0 [Heq | Hin].
        -- rewrite <- Heq. rewrite rq_ev_ok in E. exact E.
        -- exact (H e0 Hin).
      * intros H e0 Hin. exact (H e0 (or_intror Hin)).
    + rewrite (rq_eds_cons_bad E). split.
      * intro H. discriminate H.
      * intro H. exfalso.
        pose proof (H e (or_introl eq_refl)) as Hv.
        rewrite <- (rq_ev_ok (java_tys := java_tys) (obj_test := obj_test) (V_eq_dec := V_eq_dec) (Ty_eq_dec := Ty_eq_dec) (En_eq_dec := En_eq_dec) (Sym_eq_dec := Sym_eq_dec) (Fk_eq_dec := Fk_eq_dec) (Att_eq_dec := Att_eq_dec) (S := S) (e := e)) in Hv. rewrite E in Hv. discriminate Hv.
Qed.

Lemma rq_eds_bad {V Ty En Sym Fk Att Obj Cls : Type}
    {java_tys : list (Ty * Cls)}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {S : Spec.base_schema.schema V Ty En Sym Fk Att Obj} {w} {r}
    (l : list (Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj)) :
  eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec S l = edc_bad w r
  <-> exists pre e0 post,
        l = pre ++ e0 :: post
        /\ (forall e1, In e1 pre -> ed_valid java_tys obj_test V_eq_dec S e1)
        /\ ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
             Fk_eq_dec Att_eq_dec S e0 = edc_bad w r.
Proof.
  induction l as [|e l IH].
  - split.
    + intro H. simpl in H. discriminate H.
    + intros [pre [e0 [post [Heq _]]]].
      destruct pre as [|p pre']; simpl in Heq; discriminate Heq.
  - destruct (ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S e) as [|w0 r0] eqn:E.
    + rewrite (rq_eds_cons_ok E). rewrite IH. split.
      * intros [pre [e0 [post [Heq [Hs Hv]]]]].
        exists (e :: pre), e0, post. split.
        -- rewrite Heq. try reflexivity.
        -- split.
           ++ intros e1 [Heq1 | Hi].
              ** rewrite <- Heq1. rewrite rq_ev_ok in E. exact E.
              ** exact (Hs e1 Hi).
           ++ exact Hv.
      * intros [pre [e0 [post [Heq [Hs Hv]]]]].
        destruct pre as [|e1 pre'].
        -- exfalso. simpl in Heq. injection Heq as He _.
           rewrite <- He in Hv. rewrite E in Hv. discriminate Hv.
        -- simpl in Heq. injection Heq as He Hl.
           exists pre', e0, post. split.
           ++ exact Hl.
           ++ split.
              ** intros e2 Hi. exact (Hs e2 (or_intror Hi)).
              ** exact Hv.
    + rewrite (rq_eds_cons_bad E). split.
      * intro H. injection H as Hw Hr. subst.
        exists [], e, l. split.
        -- reflexivity.
        -- split.
           ++ intros e1 He1. simpl in He1. contradiction.
           ++ exact E.
      * intros [pre [e0 [post [Heq [Hs Hv]]]]].
        destruct pre as [|e1 pre'].
        -- simpl in Heq. injection Heq as He _.
           rewrite <- He in Hv. rewrite E in Hv. exact Hv.
        -- simpl in Heq. injection Heq as He _.
           exfalso. pose proof (Hs e1 (or_introl eq_refl)) as Hvalid.
           rewrite <- He in Hvalid. rewrite <- (rq_ev_ok (java_tys := java_tys) (obj_test := obj_test) (V_eq_dec := V_eq_dec) (Ty_eq_dec := Ty_eq_dec) (En_eq_dec := En_eq_dec) (Sym_eq_dec := Sym_eq_dec) (Fk_eq_dec := Fk_eq_dec) (Att_eq_dec := Att_eq_dec) (S := S) (e := e)) in Hvalid.
           rewrite E in Hvalid. discriminate Hvalid.
Qed.

(* ------------------------------------------------------------------ *)
(* The collision refusal needs both contexts to hold the variable.     *)
(* ------------------------------------------------------------------ *)

Lemma rq_ff_coll {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}
    {D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls}
    {ctxt : list (V * Ty)} {ctxe : list (V * En)} {r} {t} {w}
    (H : first_fault obj_test D ctxt ctxe t w r) :
  forall y, r = tr_var_collision y -> has_key ctxt y /\ has_key ctxe y.
Proof.
  induction H; intros y Hy;
    first [ discriminate Hy
          | (injection Hy as <-; split; assumption)
          | exact (IHfirst_fault _ Hy) ].
Qed.

(* ------------------------------------------------------------------ *)
(* Statements.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma ed_ctx_spec_proof : ed_ctx_spec.
Proof.
  unfold ed_ctx_spec. intros V Ty En Sym Fk Att Obj V_eq_dec e.
  split; [| split].
  - intros x ty. apply rq_ctx_maps_ty.
  - intros x en. apply rq_ctx_maps_en.
  - intros x Hk. unfold no_key. intros v Hv.
    exact (rq_ctx_no_both (V_eq_dec := V_eq_dec) (e := e) (x := x) Hk (ex_intro _ v Hv)).
Qed.

Lemma ed_validate_ok_iff_proof : ed_validate_ok_iff.
Proof.
  unfold ed_validate_ok_iff. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e.
  apply rq_ev_ok.
Qed.

Lemma ed_validate_bad_iff_proof : ed_validate_bad_iff.
Proof.
  unfold ed_validate_bad_iff. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e w r.
  apply rq_ev_bad.
Qed.

Lemma ed_validate_no_collision_proof : ed_validate_no_collision.
Proof.
  unfold ed_validate_no_collision. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e w x Hbad.
  rewrite rq_ev_bad in Hbad.
  destruct Hbad as [pre [l [r' [post [_ [_ Hff]]]]]].
  destruct (rq_ff_coll Hff x eq_refl) as [H1 H2].
  exact (rq_ctx_no_both H1 H2).
Qed.

Lemma ed_validate_reads_only_proof : ed_validate_reads_only.
Proof.
  unfold ed_validate_reads_only. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e1 e2 Has Hk.
  unfold ed_validate.
  exact (rq_awh_congr Has _ _ Hk).
Qed.

Lemma constraints_validate_ok_iff_proof : constraints_validate_ok_iff.
Proof.
  unfold constraints_validate_ok_iff. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec C.
  unfold constraints_validate. apply rq_eds_ok.
Qed.

Lemma constraints_validate_bad_iff_proof : constraints_validate_bad_iff.
Proof.
  unfold constraints_validate_bad_iff. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec C w r.
  unfold constraints_validate. apply rq_eds_bad.
Qed.

Lemma constraints_make_checked_spec_proof : constraints_make_checked_spec.
Proof.
  unfold constraints_make_checked_spec. intros V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 S l.
  cbv zeta.
  unfold constraints_make_checked, constraints_validate, Spec.rel_sigma_eds.constraints_make.
  cbv zeta.
  cbn [Spec.rel_sigma_eds.cs_schema Spec.rel_sigma_eds.cs_eds].
  set (ds := Spec.rel_sigma_eds.desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Obj_eq_dec des0 l) in *.
  split.
  - intro c.
    destruct (eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S ds) as [|w0 r0] eqn:E.
    + simpl. split.
      * intro H. injection H as Hc. split.
        -- symmetry. exact Hc.
        -- rewrite rq_eds_ok in E. exact E.
      * intros [Hc _]. subst c. reflexivity.
    + split.
      * intro H. simpl in H. discriminate H.
      * intros [_ Hv]. exfalso.
        assert (H2 : eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                       Fk_eq_dec Att_eq_dec S ds = edc_ok).
        { rewrite rq_eds_ok. exact Hv. }
        rewrite E in H2. discriminate H2.
  - intros w r.
    destruct (eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec S ds) as [|w0 r0] eqn:E.
    + simpl. split; intro H; discriminate H.
    + simpl. split.
      * intro H. injection H as Hw Hr. subst. reflexivity.
      * intro H. injection H as Hw Hr. subst. reflexivity.
Qed.
