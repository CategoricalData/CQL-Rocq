(* Helper for ecl_s_where_q: typing facts
   about terms and lists. Over decls with no type sorts (the empty
   typeside), a renaming of generators (qc_rename) and a transform
   (tf_apply) keep a term's sort when each generator goes to a name or
   term of the same entity. Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_transform Spec.rel_query
  Spec.eval_query_comp.
From CqlCoq Require Proofs.sort_with_check_agree.
Set Warnings "-register-all".

(* ---------------------------------------------------------------- *)
(* Lists.                                                            *)
(* ---------------------------------------------------------------- *)

Lemma ecl_s_where_q_nodup_fun {K X : Type} (l : list (K * X)) :
  NoDup (map fst l) -> forall k a b, In (k, a) l -> In (k, b) l -> a = b.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intros Hnd k a b Ha Hb; [destruct Ha|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct Ha as [Ea|Ha]; destruct Hb as [Eb|Hb].
  - injection Ea as -> ->. injection Eb as ->. reflexivity.
  - injection Ea as -> ->. exfalso. apply Hni. exact (in_map fst _ _ Hb).
  - injection Eb as -> ->. exfalso. apply Hni. exact (in_map fst _ _ Ha).
  - exact (IH Hnd' k a b Ha Hb).
Qed.

Lemma ecl_s_where_q_nodup_maps {K X : Type} (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l -> maps_to l k v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intros Hnd Hin; [destruct Hin|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct Hin as [E|Hin].
  - injection E as -> ->. exists [], l. split; [reflexivity|]. intros w [].
  - destruct (IH Hnd' Hin) as (l1 & l2 & E & Hnk).
    exists ((k', v') :: l1), l2. split; [rewrite E; reflexivity|].
    intros w [E'|Hw].
    + injection E' as -> _. apply Hni. rewrite E, map_app. apply in_or_app.
      right. left. reflexivity.
    + exact (Hnk w Hw).
Qed.

Lemma ecl_s_where_q_gens_in {V Ty En : Type} (l : list (V * (En + Ty))) x a :
  In (x, a) (Spec.rel_query.qb_gens_of l) <-> In (x, inl a) l.
Proof.
  induction l as [|[x' [e|t]] l IH]; cbn; [tauto| |].
  - split.
    + intros [E|H]; [injection E as -> ->; left; reflexivity|right; apply IH, H].
    + intros [E|H]; [injection E as -> ->; left; reflexivity|right; apply IH, H].
  - split.
    + intro H. right. apply IH, H.
    + intros [E|H]; [discriminate E|apply IH, H].
Qed.

Lemma ecl_s_where_q_sks_in {V Ty En : Type} (l : list (V * (En + Ty))) x a :
  In (x, a) (Spec.rel_query.qb_sks_of l) <-> In (x, inr a) l.
Proof.
  induction l as [|[x' [e|t]] l IH]; cbn; [tauto| |].
  - split.
    + intro H. right. apply IH, H.
    + intros [E|H]; [discriminate E|apply IH, H].
  - split.
    + intros [E|H]; [injection E as -> ->; left; reflexivity|right; apply IH, H].
    + intros [E|H]; [injection E as -> ->; left; reflexivity|right; apply IH, H].
Qed.

Lemma ecl_s_where_q_gens_fst {V Ty En : Type} (l : list (V * (En + Ty))) :
  incl (map fst (Spec.rel_query.qb_gens_of l)) (map fst l).
Proof.
  intros x Hx. apply in_map_iff in Hx as ([x' a] & <- & Hin).
  apply ecl_s_where_q_gens_in in Hin. exact (in_map fst _ _ Hin).
Qed.

Lemma ecl_s_where_q_nodup_gens {V Ty En : Type} (l : list (V * (En + Ty))) :
  NoDup (map fst l) -> NoDup (map fst (Spec.rel_query.qb_gens_of l)).
Proof.
  induction l as [|[x' [e|t]] l IH]; cbn; intro Hnd; [constructor| |].
  - inversion Hnd as [|? ? Hni Hnd']; subst. constructor; [|exact (IH Hnd')].
    intro H. apply Hni. exact (ecl_s_where_q_gens_fst l _ H).
  - inversion Hnd; subst. exact (IH ltac:(assumption)).
Qed.

Lemma ecl_s_where_q_dedup_in {V X : Type} (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (l : list (V * X)) : forall seen p,
  In p (Spec.eval_query_comp.qc_dedup V_eq_dec seen l) -> In p l.
Proof.
  induction l as [|[x s] l IH]; intros seen p Hp; cbn in Hp; [destruct Hp|].
  destruct (mem_dec V_eq_dec x seen).
  - right. exact (IH _ _ Hp).
  - destruct Hp as [<-|Hp]; [left; reflexivity|right; exact (IH _ _ Hp)].
Qed.

Lemma ecl_s_where_q_iso_fwd_in {V : Type} (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (iso : list ((V * V) * V)) v u w :
  Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u = Some w -> In ((v, u), w) iso.
Proof.
  induction iso as [|[[a b] w'] iso IH]; cbn; [discriminate|].
  destruct (V_eq_dec a v) as [->|]; [destruct (V_eq_dec b u) as [->|]|].
  - intro E. injection E as ->. left. reflexivity.
  - intro H. right. exact (IH H).
  - intro H. right. exact (IH H).
Qed.

Lemma ecl_s_where_q_combine_swap {A N S : Type} (ps : list (A * S)) :
  forall (ns : list N) a w, length ns = length ps ->
  In (a, w) (combine (map fst ps) ns) ->
  exists s, In (a, s) ps /\ In (w, s) (combine ns (map snd ps)).
Proof.
  induction ps as [|[a' s'] ps IH]; intros [|n ns] a w Hl Hin; cbn in Hl, Hin;
    try contradiction; try discriminate.
  destruct Hin as [E|Hin].
  - injection E as -> ->. exists s'. split; left; reflexivity.
  - injection Hl as Hl. destruct (IH ns a w Hl Hin) as (s & H1 & H2).
    exists s. split; right; assumption.
Qed.

(* ---------------------------------------------------------------- *)
(* Sorts over decls with no type sorts.                              *)
(* ---------------------------------------------------------------- *)

Section Typ.
  Context {V Ty En Sym Fk Att Obj Cls : Type}
          (obj_test : Cls -> Obj -> obj_verdict).
  Local Abbreviation DT := (term_decls Ty En Sym Fk Att V V Cls).

  Lemma ecl_s_where_q_rename {En2 Fk2 Att2 En3 Fk3 Att3 : Type}
      (D1 D : DT) (do_sk : bool)
      (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
      (Hns : forall ty, ~ In ty (Spec.base_sig.sig_sorts (td_sig D1)))
      (Hfk : td_fks D1 = td_fks D) (Hen : td_ens D1 = td_ens D)
      (Hf : forall g en w, maps_to (td_gens D1) g en -> f g = inl w ->
              maps_to (td_gens D) w en) :
    forall t s, has_sort obj_test D1 [] [] t s -> forall t',
      Spec.eval_query_comp.qc_rename V Ty Sym Fk Att En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
        do_sk f t = inl t' ->
      has_sort obj_test D [] [] t' s.
  Proof.
    intros t s H. induction H; intros t' Ht.
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - exfalso. exact (Hns ty H1).
    - exfalso. exact (Hns cod H1).
    - exfalso. exact (Hns ty H1).
    - cbn in Ht.
      destruct (Spec.eval_query_comp.qc_rename V Ty Sym Fk Att En2 Fk2 Att2 En3 Fk3 Att3
                  Obj Cls do_sk f arg) as [a'|er] eqn:E; [|discriminate Ht].
      injection Ht as <-.
      eapply hs_fk.
      + rewrite <- Hfk. exact H.
      + exact (IHhas_sort a' eq_refl).
      + cbn in H1 |- *. rewrite <- Hen. exact H1.
    - cbn in Ht. destruct (f g) as [w|er] eqn:E; [|discriminate Ht].
      injection Ht as <-. eapply hs_gen.
      + exact (Hf _ _ _ H E).
      + cbn in H0 |- *. rewrite <- Hen. exact H0.
    - exfalso. exact (Hns ty H0).
  Qed.

  Lemma ecl_s_where_q_tfap (V_eq_dec : forall x z : V, {x = z} + {x <> z})
      (h : Spec.base_transform.transform V Ty En Sym Fk Att V V V V Obj)
      (D1 D : DT)
      (Hns : forall ty, ~ In ty (Spec.base_sig.sig_sorts (td_sig D1)))
      (Hfk : td_fks D1 = td_fks D) (Hen : td_ens D1 = td_ens D)
      (Hg : forall g en u, maps_to (td_gens D1) g en ->
              assoc_lookup V_eq_dec g (Spec.base_transform.tf_gens h) = Some u ->
              has_sort obj_test D [] [] u (s_en en)) :
    forall t s, has_sort obj_test D1 [] [] t s -> forall t',
      Spec.base_transform.tf_apply V_eq_dec V_eq_dec h t = inl t' ->
      has_sort obj_test D [] [] t' s.
  Proof.
    intros t s H. induction H; intros t' Ht.
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - exfalso. exact (Hns ty H1).
    - exfalso. exact (Hns cod H1).
    - exfalso. exact (Hns ty H1).
    - cbn in Ht.
      destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec h arg) as [a'|er] eqn:E;
        [|discriminate Ht].
      injection Ht as <-.
      eapply hs_fk.
      + rewrite <- Hfk. exact H.
      + exact (IHhas_sort a' eq_refl).
      + cbn in H1 |- *. rewrite <- Hen. exact H1.
    - cbn in Ht. unfold Spec.base_transform.tf_gen_img in Ht.
      destruct (assoc_lookup V_eq_dec g (Spec.base_transform.tf_gens h)) as [u|] eqn:E;
        [|discriminate Ht].
      injection Ht as <-. exact (Hg _ _ _ H E).
    - exfalso. exact (Hns ty H0).
  Qed.

End Typ.
