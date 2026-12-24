(* Proofs for piece eval-id-law. Statements: Spec/eval_id_law.v.
   eval_id_iso_proof: the eval half. coeval_id_iso_proof: the co-eval half,
   from coeval_id_iso_of_c4 and coeval_id_c4_proof (end of file).
   Conjuncts 1-2 come from Proofs/eval_id_law_c4_nulls.v (cv_ok_pres,
   ce_all_nil, coeval_id_sks, coeval_id_nulls); conjunct 3 is
   Proofs.eval_id_law_c3a.coeval_id_c3; conjunct 4 is stated and split
   into steps in Proofs/eval_id_law_c4.v (c4_assemble), each step proved
   in Proofs/eval_id_law_c4_<step>.v. No axioms. *)
From Stdlib Require Import List PeanoNat Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Proofs.eval_query_id Proofs.talg_nf_sorts.

Section Helpers.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* Bind on a run: a run that finishes with b was ok at the first step. *)
  Lemma ev_bind_ok_inv {A B : Type}
      (m : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
      (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
      (b : B) :
    Spec.eval_inst.ev_bind m f = Spec.eval_inst.ev_ok b ->
    exists a, m = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
  Proof.
    destruct m as [a|w]; simpl.
    - intro H. exists a. split; [reflexivity | exact H].
    - discriminate.
  Qed.

  (* A map that finishes gives each element its value. *)
  Lemma ev_map_forall2 {A B : Type}
      (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
      (L : list A) :
    forall (M : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list B))
      (R : list B),
    Spec.eval_inst.ev_map f L = M -> M = Spec.eval_inst.ev_ok R ->
    Forall2 (fun a b => f a = Spec.eval_inst.ev_ok b) L R.
  Proof.
    induction L as [|a L IH]; intros M R HM HR; simpl in HM.
    - subst M. injection HR as <-. constructor.
    - destruct (f a) as [b|w] eqn:Fa; simpl in HM.
      + destruct (Spec.eval_inst.ev_map f L) as [bs|w'] eqn:HL.
        * simpl in HM. subst M. injection HR as <-. constructor.
          -- exact Fa.
          -- exact (IH _ bs eq_refl eq_refl).
        * simpl in HM. subst M. congruence.
      + subst M. congruence.
  Qed.

  (* A map whose elements have known values finishes with the mapped list. *)
  Lemma ev_map_congr {A B : Type}
      (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
      (g : A -> B) (L : list A) :
    (forall a, In a L -> f a = Spec.eval_inst.ev_ok (g a)) ->
    Spec.eval_inst.ev_map f L = Spec.eval_inst.ev_ok (map g L).
  Proof.
    induction L as [|a L IH]; intro H; simpl.
    - reflexivity.
    - rewrite (H a (or_introl eq_refl)). simpl.
      rewrite IH.
      + reflexivity.
      + intros a' Hin. apply H. right. exact Hin.
  Qed.

End Helpers.

(* A list of pairs related to the keys: the first entry of a key gives its
   value. *)
Lemma key_lookup_forall2 {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (Rel : K -> (K * X) -> Prop)
    (Hfun : forall a p p', Rel a p -> Rel a p' -> p = p')
    (Hkey : forall a p, Rel a p -> fst p = a)
    (L : list K) (R : list (K * X)) :
  Forall2 Rel L R ->
  forall a p, In a L -> Rel a p ->
  Spec.base_saturate.key_lookup dec a R = Some (snd p).
Proof.
  intro HF. induction HF as [|a0 p0 L' R' Hr HF IH]; intros a p Hin Hp.
  - contradiction.
  - destruct p0 as [k0 x0]. simpl in Hr.
    pose proof (Hkey _ _ Hr) as Hk0. simpl in Hk0. subst k0.
    simpl.
    destruct (dec a a0) as [Ea|Ena].
    + subst a. rewrite (Hfun _ _ _ Hp Hr). reflexivity.
    + simpl in Hin. destruct Hin as [Hin|Hin]; [congruence|].
      apply IH; assumption.
Qed.

(* A combined list of rows and values: the first row equal to r gives its
   value. *)
Lemma comb_lookup_forall2 {R X : Type} (eqb : R -> R -> bool)
    (Hrefl : forall r, eqb r r = true)
    (Heq : forall r r', eqb r r' = true -> r = r')
    (Rel : R -> X -> Prop)
    (Hfun : forall r x x', Rel r x -> Rel r x' -> x = x')
    (rows : list R) (vals : list X) :
  Forall2 Rel rows vals ->
  forall r x, In r rows -> Rel r x ->
  Spec.eval_id_law.eil_row_lookup eqb r (combine rows vals) = Some x.
Proof.
  intro HF. induction HF as [|r0 x0 rows' vals' Hr HF IH]; intros r x Hin Hrx.
  - contradiction.
  - simpl.
    destruct (eqb r r0) eqn:Ee.
    + apply Heq in Ee. subst r0. f_equal. eapply Hfun; eassumption.
    + simpl in Hin. destruct Hin as [Hin|Hin].
      * subst r0. rewrite Hrefl in Ee. discriminate.
      * apply IH; assumption.
Qed.

Lemma concat_map_single {A B : Type} (g : A -> B) (L : list A) :
  List.concat (map (fun x => [g x]) L) = map g L.
Proof. induction L as [|a L IH]; simpl; [reflexivity|]. f_equal. exact IH. Qed.

Lemma key_lookup_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' x] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma key_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (p : X) :
  Spec.base_saturate.key_lookup dec k l = Some p -> In (k, p) l.
Proof.
  induction l as [|[k' x] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|N].
  - intro H. injection H as <-. left. rewrite E. reflexivity.
  - intro H. right. apply IH. exact H.
Qed.

Section GenLookup.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Local Abbreviation run := (Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ok := (@Spec.eval_inst.ev_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma ev_map_pair_lookup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (f : K -> run X) (L : list K) (l : list (K * X)) :
    Spec.eval_inst.ev_map (fun k => Spec.eval_inst.ev_bind (f k) (fun y => ok (k, y))) L
      = ok l ->
    forall k, In k L -> exists y, f k = ok y /\ Spec.base_saturate.key_lookup dec k l = Some y.
  Proof.
    revert l. induction L as [|k0 L IH]; intros l Hm k Hin; [contradiction|].
    cbn [Spec.eval_inst.ev_map] in Hm.
    destruct (f k0) as [y0|w] eqn:Hf; cbn [Spec.eval_inst.ev_bind] in Hm; [|discriminate].
    destruct (Spec.eval_inst.ev_map (fun k => Spec.eval_inst.ev_bind (f k) (fun y => ok (k, y))) L)
      as [l'|w'] eqn:Hl; [|discriminate].
    injection Hm as <-.
    cbn [Spec.base_saturate.key_lookup].
    destruct (dec k k0) as [E|N].
    - subst k0. exists y0. split; [exact Hf|reflexivity].
    - destruct Hin as [Hin|Hin]; [congruence|].
      destruct (IH l' eq_refl k Hin) as [y [H1 H2]].
      exists y. split; assumption.
  Qed.

  Lemma ev_map_comb_lookup {R X : Type} (eqb : R -> R -> bool) (F : R -> run X)
      (rows : list R) (fks : list X) :
    Spec.eval_inst.ev_map F rows = ok fks ->
    (forall r r', In r rows -> In r' rows -> eqb r r' = true -> r = r') ->
    (forall r, In r rows -> eqb r r = true) ->
    forall r, In r rows ->
      exists l, F r = ok l /\
        Spec.eval_id_law.eil_row_lookup eqb r (combine rows fks) = Some l.
  Proof.
    revert fks. induction rows as [|r0 rows IH]; intros fks Hm Heq Hrefl r Hin;
      [contradiction|].
    cbn [Spec.eval_inst.ev_map] in Hm.
    destruct (F r0) as [b|w] eqn:Hf; [|discriminate].
    destruct (Spec.eval_inst.ev_map F rows) as [bs|w'] eqn:Hl; [|discriminate].
    injection Hm as <-.
    cbn [combine Spec.eval_id_law.eil_row_lookup].
    destruct (eqb r r0) eqn:Ee.
    - assert (r = r0) by (apply Heq; [exact Hin|left; reflexivity|exact Ee]).
      subst r0. exists b. split; [exact Hf|reflexivity].
    - destruct Hin as [Hin|Hin].
      + subst r0. rewrite Hrefl in Ee; [discriminate|left; reflexivity].
      + destruct (IH bs eq_refl
          (fun r1 r2 H1 H2 => Heq r1 r2 (or_intror H1) (or_intror H2))
          (fun r1 H1 => Hrefl r1 (or_intror H1)) r Hin) as [l [H1 H2]].
        exists l. split; assumption.
  Qed.
End GenLookup.

Section IdEval.
  Variables V Ty Sym En Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.

  Definition rowof (v : V) (e : En) (x : nat)
    : Spec.eval_inst.eval_row V Ty En Sym Fk Att Gen Sk Obj :=
    Spec.eval_inst.mk_eval_row e [(v, inl x)].

  Lemma ev_block_id (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (v : V) (e : En) :
    Spec.eval_inst.ev_block V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec En_eq_dec T q e (Spec.eval_query_id.query_id_block v e)
    = Spec.eval_inst.ev_ok ([v], map (rowof v e) (sat_en En_eq_dec T e)).
  Proof.
    unfold Spec.eval_inst.ev_block. cbn [Spec.eval_query_id.query_id_block
      Spec.eval_inst.ev_first_type_var Spec.rel_query.qb_sks_of
      Spec.rel_query.qb_from].
    cbn [Spec.eval_inst.ev_loop Spec.rel_query.qb_from Spec.eval_query_id.query_id_block].
    unfold Spec.eval_inst.ev_extend.
    cbn [Spec.rel_query.qb_where Spec.eval_query_id.query_id_block].
    cbn [Spec.eval_inst.ev_map].
    cbv [Spec.eval_inst.er_en Spec.eval_inst.er_cells].
    rewrite ev_map_congr with (g := fun x => [rowof v e x]).
    2:{ intros; reflexivity. }
    cbn [Spec.eval_inst.ev_bind].
    rewrite concat_map_single. cbn [Spec.eval_inst.ev_bind].
    cbn [map fst concat]. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma ev_ens_id (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (v : V) :
    Spec.eval_inst.ev_ens V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec En_eq_dec En_eq_dec (Spec.eval_query_id.query_id v S) T q
    = Spec.eval_inst.ev_ok
        (map (fun e => (e, ([v], map (rowof v e) (sat_en En_eq_dec T e))))
           (Spec.base_schema.sch_ens S)).
  Proof.
    unfold Spec.eval_inst.ev_ens. cbn [Spec.rel_query.q_dst Spec.eval_query_id.query_id].
    apply ev_map_congr. intros e Hin.
    rewrite (proj1 (query_id_block_of_proof V Ty En Sym Fk Att Obj En_eq_dec v S e) Hin).
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    rewrite ev_block_id. reflexivity.
  Qed.

  Lemma vrefl (d : forall x y : V, {x = y} + {x <> y}) (a : V) :
    exists p, d a a = left p.
  Proof. destruct (d a a) as [p|n]; [exists p; reflexivity|exfalso; apply n; reflexivity]. Qed.

  Lemma eval_fk_id (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) (v : V) (k : Fk) (e e' : En) (x : nat)
      (r' : Spec.eval_inst.eval_row V Ty En Sym Fk Att Gen Sk Obj) :
    key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks S) = Some (e, e') ->
    In e (Spec.base_schema.sch_ens S) ->
    In e' (Spec.base_schema.sch_ens S) ->
    Spec.eval_inst.eval_fk V Ty Sym En Fk Att En Fk Att Gen Sk Obj V_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Sk_eq_dec
      (Spec.eval_query_id.query_id v S) T A k (rowof v e x) = Spec.eval_inst.ev_ok r' ->
    exists y, sat_fk Fk_eq_dec T k x = Some y /\ r' = rowof v e' y.
  Proof.
    intros Hk He He'.
    pose proof Hk as Hk0. rewrite key_lookup_assoc in Hk.
    unfold Spec.eval_inst.eval_fk, Spec.rel_query.q_fk_transform.
    cbn [Spec.rel_query.q_dst Spec.rel_query.q_src Spec.eval_query_id.query_id Spec.base_schema.sch_fks].
    rewrite Hk.
    rewrite (proj1 (query_id_block_of_proof V Ty En Sym Fk Att Obj En_eq_dec v S e') He').
    rewrite (proj1 (query_id_block_of_proof V Ty En Sym Fk Att Obj En_eq_dec v S e) He).
    assert (Hkin : In k (map fst (Spec.base_schema.sch_fks S))).
    { apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
      exact (key_lookup_in _ _ _ _ Hk0). }
    rewrite (proj1 (query_id_fk_of_proof V Ty En Sym Fk Att Obj Fk_eq_dec v S k) Hkin).
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    cbn [snd].
    rewrite (proj1 (query_id_block_of_proof V Ty En Sym Fk Att Obj En_eq_dec v S e') He').
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind
      Spec.base_instance.inst_gens Spec.rel_query.qb_frozen
      Spec.base_transform.tf_src Spec.base_transform.tf_gens
      Spec.base_transform.tf_sks Spec.rel_query.qk_gens Spec.rel_query.qk_sks
      Spec.eval_query_id.query_id_fk Spec.eval_query_id.query_id_block
      Spec.rel_query.qb_gens_of Spec.rel_query.qb_from map fst
      Spec.eval_inst.ev_map Spec.eval_inst.ev_mem existsb].
    destruct (vrefl V_eq_dec v) as [p Hp].
    rewrite Hp.
    cbn [orb Spec.base_term_type.assoc_lookup Spec.eval_inst.ev_of_option
      Spec.eval_inst.ev_bind Spec.eval_inst.ev_trans2 Spec.eval_inst.ev_cell].
    try rewrite Hp.
    cbn [orb Spec.base_term_type.assoc_lookup Spec.eval_inst.ev_of_option
      Spec.eval_inst.ev_bind Spec.eval_inst.ev_trans2 Spec.eval_inst.ev_cell rowof
      Spec.eval_inst.er_cells].
    try rewrite Hp.
    cbn [orb Spec.base_term_type.assoc_lookup Spec.eval_inst.ev_of_option
      Spec.eval_inst.ev_bind Spec.eval_inst.ev_trans2 Spec.eval_inst.ev_cell rowof
      Spec.eval_inst.er_cells].
    unfold Spec.eval_inst.ev_cell, rowof.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    try rewrite Hp.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    destruct (sat_fk Fk_eq_dec T k x) as [m|] eqn:Hs;
      cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind rev app]; intro H.
    - injection H as <-. exists m. split; reflexivity.
    - discriminate.
  Qed.

  Lemma eval_att_id (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) (v : V) (a : Att) (e : En) (ty : Ty)
      (x : nat) (w : talg_term V Ty Sym Sk Att Obj)
      (Hrepr : forall i u, sat_repr T i = Some u ->
                 talg_nf Fk_eq_dec Gen_eq_dec T u = Some i) :
    key_lookup Att_eq_dec a (Spec.base_schema.sch_atts S) = Some (e, ty) ->
    Spec.eval_inst.eval_att V Ty Sym En Fk Att En Fk Att Gen Sk Obj V_eq_dec
      Fk_eq_dec Att_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.eval_query_id.query_id v S) T A a (rowof v e x) = Spec.eval_inst.ev_ok w ->
    talg_att_value Att_eq_dec Sk_eq_dec A x a = Some w.
  Proof.
    intros Ha. pose proof Ha as Ha0. rewrite key_lookup_assoc in Ha.
    assert (Hain : In a (map fst (Spec.base_schema.sch_atts S))).
    { apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
      exact (key_lookup_in _ _ _ _ Ha0). }
    unfold Spec.eval_inst.eval_att.
    rewrite (proj1 (query_id_att_of_proof V Ty En Sym Fk Att Obj Att_eq_dec v S a) Hain).
    cbn [Spec.rel_query.q_dst Spec.eval_query_id.query_id].
    rewrite Ha.
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind
      Spec.eval_query_id.query_id_att Spec.eval_inst.ev_trans1x
      Spec.eval_inst.ev_cell_row Spec.eval_inst.ev_cell].
    destruct (vrefl V_eq_dec v) as [p Hp].
    unfold Spec.eval_inst.ev_cell, rowof.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    try rewrite Hp.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    unfold Spec.eval_inst.ev_cell_row, Spec.eval_inst.ev_cell, Spec.eval_inst.ev_repr.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    try rewrite Hp.
    cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup
      Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    destruct (sat_repr T x) as [u|] eqn:Hu; cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind]; [|discriminate].
    cbn [Spec.eval_inst.ev_intoY Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    rewrite (Hrepr x u Hu).
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
    destruct (talg_att_value Att_eq_dec Sk_eq_dec A x a) as [y|] eqn:Hy;
      cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind]; intro H.
    - injection H as <-. reflexivity.
    - discriminate.
  Qed.

  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Lemma rowof_eqb (v : V) (e e' : En) (x x' : nat) :
    Spec.eval_inst.eval_row_eqb V Ty Sym Fk Att En Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (rowof v e x) (rowof v e' x') = true <-> (e = e' /\ x = x').
  Proof.
    unfold Spec.eval_inst.eval_row_eqb, rowof.
    cbn [Spec.eval_inst.er_en Spec.eval_inst.er_cells Spec.eval_inst.eval_cells_eqb
      Spec.eval_inst.eval_cell_eqb].
    destruct (vrefl V_eq_dec v) as [p Hp]. rewrite Hp.
    destruct (En_eq_dec e e') as [E|N]; cbn.
    - rewrite Bool.andb_true_r, Nat.eqb_eq. split.
      + intro H. split; [exact E|exact H].
      + intros [_ H]. exact H.
    - split; [discriminate|]. intros [H _]. contradiction.
  Qed.
  Definition id_ens (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :=
    map (fun e => (e, ([v], map (rowof v e) (sat_en En_eq_dec T e))))
        (Spec.base_schema.sch_ens S).

  Definition id_rows (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
      list (Spec.eval_inst.eval_row V Ty En Sym Fk Att Gen Sk Obj) :=
    List.concat (map (fun p => snd (snd p)) (id_ens v S T)).

  Lemma id_rows_in (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) r :
    In r (id_rows v S T) <->
    exists e x, In e (Spec.base_schema.sch_ens S) /\ In x (sat_en En_eq_dec T e)
                /\ r = rowof v e x.
  Proof.
    unfold id_rows, id_ens. rewrite in_concat. split.
    - intros [l [Hl Hr]]. apply in_map_iff in Hl. destruct Hl as [p [Hp Hpin]].
      apply in_map_iff in Hpin. destruct Hpin as [e [He Hein]]. subst p.
      cbn in Hp. subst l. apply in_map_iff in Hr. destruct Hr as [x [Hx Hxin]].
      exists e, x. repeat split; auto.
    - intros [e [x [He [Hx Hr]]]]. subst r.
      exists (map (rowof v e) (sat_en En_eq_dec T e)). split.
      + apply in_map_iff. exists (e, ([v], map (rowof v e) (sat_en En_eq_dec T e))).
        split; [reflexivity|]. apply in_map_iff. exists e. split; [reflexivity|exact He].
      + apply in_map_iff. exists x. split; [reflexivity|exact Hx].
  Qed.

  Lemma key_lookup_map_fn {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (g : K -> X) (L : list K) (k : K) :
    In k L -> key_lookup dec k (map (fun e => (e, g e)) L) = Some (g k).
  Proof. intro H. rewrite key_lookup_assoc. apply eqf_lookup_in. exact H. Qed.

End IdEval.

Arguments rowof {V Ty Sym En Fk Att Gen Sk Obj} v e x.
Arguments ev_bind_ok_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} m f b _.
Arguments ev_map_pair_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj K X}
  dec f L l _ k _.
Arguments ev_map_comb_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj R X}
  eqb F rows fks _ _ _ r _.
Arguments eval_fk_id {V Ty Sym En Fk Att Gen Sk Obj V_eq_dec En_eq_dec Fk_eq_dec
  Att_eq_dec Sk_eq_dec} S T A v k e e' x r' _ _ _ _.
Arguments eval_att_id {V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Att_eq_dec
  Gen_eq_dec Sk_eq_dec} S T A v a e ty x w _ _ _.
Arguments rowof_eqb {V Ty Sym En Fk Att Gen Sk Obj V_eq_dec En_eq_dec Fk_eq_dec
  Att_eq_dec Gen_eq_dec Sk_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec} v e e' x x'.
Arguments ev_ens_id {V Ty Sym En Fk Att Gen Sk Obj V_eq_dec En_eq_dec} S T q v.
Arguments id_rows {V Ty Sym En Fk Att Gen Sk Obj} En_eq_dec v S T.
Arguments id_ens {V Ty Sym En Fk Att Gen Sk Obj} En_eq_dec v S T.
Arguments id_rows_in {V Ty Sym En Fk Att Gen Sk Obj} En_eq_dec v S T r.

Lemma dec_refl {A : Type} (d : forall x y : A, {x = y} + {x <> y}) (a : A) :
  exists p, d a a = left p.
Proof. destruct (d a a) as [p|n]; [exists p; reflexivity|exfalso; apply n; reflexivity]. Qed.

Lemma eval_id_iso_proof : Spec.eval_id_law.eval_id_iso.
Proof.
  intros V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test
    v I d fuel T A q o S Hsch Hinst Hsat Htalg Hev.
  unfold Spec.eval_inst.eval_inst in Hev.
  rewrite (ev_ens_id S T q v) in Hev.
  cbn [Spec.eval_inst.ev_bind] in Hev.
  apply ev_bind_ok_inv in Hev. destruct Hev as [fks [Hfks Hev]].
  apply ev_bind_ok_inv in Hev. destruct Hev as [atts [Hatts Hev]].
  injection Hev as <-.
  destruct Hsch as (_ & _ & _ & Hsa & Hsf & _).
  assert (Hrepr : forall i u, sat_repr T i = Some u ->
                    talg_nf Fk_eq_dec Gen_eq_dec T u = Some i).
  { intros i u H. exact (talg_nf_sorts_repr_proof V Ty En Sym Fk Att Gen Sk Obj
      En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I T i u Hsat H). }
  set (eqb := Spec.eval_inst.eval_row_eqb V Ty Sym Fk Att En Gen Sk Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec).
  assert (Heq : forall r r', In r (id_rows En_eq_dec v S T) -> In r' (id_rows En_eq_dec v S T) ->
                  eqb r r' = true -> r = r').
  { intros r r' H1 H2 H3.
    apply (id_rows_in En_eq_dec v S T) in H1. destruct H1 as (e & x & _ & _ & ->).
    apply (id_rows_in En_eq_dec v S T) in H2. destruct H2 as (e' & x' & _ & _ & ->).
    apply (rowof_eqb (Ty_eq_dec := Ty_eq_dec) (Sym_eq_dec := Sym_eq_dec)
      (Obj_eq_dec := Obj_eq_dec) (V_eq_dec := V_eq_dec) (En_eq_dec := En_eq_dec)
      (Fk_eq_dec := Fk_eq_dec) (Att_eq_dec := Att_eq_dec)
      (Gen_eq_dec := Gen_eq_dec) (Sk_eq_dec := Sk_eq_dec)) in H3.
    destruct H3 as [<- <-]. reflexivity. }
  assert (Hrefl : forall r, In r (id_rows En_eq_dec v S T) -> eqb r r = true).
  { intros r H1. apply (id_rows_in En_eq_dec v S T) in H1. destruct H1 as (e & x & _ & _ & ->).
    apply (rowof_eqb (Ty_eq_dec := Ty_eq_dec) (Sym_eq_dec := Sym_eq_dec)
      (Obj_eq_dec := Obj_eq_dec) (V_eq_dec := V_eq_dec) (En_eq_dec := En_eq_dec)
      (Fk_eq_dec := Fk_eq_dec) (Att_eq_dec := Att_eq_dec)
      (Gen_eq_dec := Gen_eq_dec) (Sk_eq_dec := Sk_eq_dec)).
    split; reflexivity. }
  assert (Hin_row : forall e x, In e (sch_ens S) -> In x (sat_en En_eq_dec T e) ->
                      In (rowof v e x) (id_rows En_eq_dec v S T)).
  { intros e x He Hx. apply (id_rows_in En_eq_dec v S T). exists e, x. repeat split; auto. }
  pose proof (ev_map_comb_lookup eqb _ _ _ Hfks Heq Hrefl) as HF.
  pose proof (ev_map_comb_lookup eqb _ _ _ Hatts Heq Hrefl) as HG.
  split; [reflexivity|].
  exists (fun e x => rowof v e x).
  refine (conj _ (conj _ _)).
  - intros e He.
    exists (sat_en En_eq_dec T e), (map (rowof v e) (sat_en En_eq_dec T e)).
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_eval_view
      Spec.eval_id_law.eil_tables_view Spec.eval_inst.evo_ens].
    fold (id_ens En_eq_dec v S T).
    unfold id_ens.
    rewrite (key_lookup_map_fn En_eq_dec
      (fun e => ([v], map (rowof v e) (sat_en En_eq_dec T e))) _ e He).
    cbn [snd].
    refine (conj eq_refl (conj eq_refl (conj (Permutation_refl _) _))).
    intros x y _ _ H. unfold rowof in H. inversion H. reflexivity.
  - intros k e e' x l1 Hk Hrw Hin.
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_tables_view] in Hrw.
    injection Hrw as <-.
    destruct (Hsf k e e' (key_lookup_in _ _ _ _ Hk)) as [He' He].
    destruct (HF (rowof v e x) (Hin_row e x He Hin)) as [l [Hl Hlk]].
    cbv beta in Hl.
    assert (Hkin : In k (Spec.eval_inst.ev_fks_from V Ty Sym En Fk Att En Fk Att Obj
              En_eq_dec (Spec.eval_query_id.query_id v S) e)).
    { unfold Spec.eval_inst.ev_fks_from. cbn [Spec.eval_inst.er_en rowof Spec.rel_query.q_dst
        Spec.eval_query_id.query_id].
      apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
      apply filter_In. split.
      - exact (key_lookup_in _ _ _ _ Hk).
      - cbn [fst snd]. destruct (dec_refl En_eq_dec e) as [p Hp]. rewrite Hp. reflexivity. }
    destruct (ev_map_pair_lookup Fk_eq_dec _ _ _ Hl k Hkin) as [y' [Hfy Hkl]].
    destruct (eval_fk_id S T A v k e e' x y' Hk He He' Hfy) as [y [Hy Hy']].
    exists y. split.
    + cbn [Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_tables_view]. exact Hy.
    + cbn [Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_eval_view Spec.eval_inst.evo_fks].
      cbn beta. subst eqb. rewrite Hlk. rewrite Hkl, Hy'. reflexivity.
  - intros a e ty x l1 Ha Hrw Hin.
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_tables_view] in Hrw.
    injection Hrw as <-.
    destruct (Hsa a e ty (key_lookup_in _ _ _ _ Ha)) as [_ He].
    destruct (HG (rowof v e x) (Hin_row e x He Hin)) as [l [Hl Hlk]].
    cbv beta in Hl.
    assert (Hain : In a (Spec.eval_inst.ev_atts_from V Ty Sym En Fk Att En Fk Att Obj
              En_eq_dec (Spec.eval_query_id.query_id v S) e)).
    { unfold Spec.eval_inst.ev_atts_from. cbn [Spec.eval_inst.er_en rowof Spec.rel_query.q_dst
        Spec.eval_query_id.query_id].
      apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
      apply filter_In. split.
      - exact (key_lookup_in _ _ _ _ Ha).
      - cbn [fst snd]. destruct (dec_refl En_eq_dec e) as [p Hp]. rewrite Hp. reflexivity. }
    destruct (ev_map_pair_lookup Att_eq_dec _ _ _ Hl a Hain) as [w [Hfw Hkl]].
    pose proof (eval_att_id S T A v a e ty x w Hrepr Ha Hfw) as Hw.
    exists w, w. split; [|split; [|reflexivity]].
    + cbn [Spec.eval_id_law.eil_att Spec.eval_id_law.eil_tables_view]. exact Hw.
    + cbn [Spec.eval_id_law.eil_att Spec.eval_id_law.eil_eval_view Spec.eval_inst.evo_atts].
      cbn beta. subst eqb. rewrite Hlk. exact Hkl.
Qed.

(* ------------------------------------------------------------------ *)
(* Co-eval half: what is proved so far (helpers toward coeval_id_iso). *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Import Proofs.eval_id_law_c4_nulls.

(* ------------------------------------------------------------------ *)
(* coeval_id_iso from its fourth conjunct. Conjuncts 1-2:      *)
(* coeval_id_nulls above; conjunct 3: Proofs.eval_id_law_c3a.           *)
(* coeval_id_c3. coeval_id_c4 is conjunct 4 alone, under the same       *)
(* hypotheses, and is NOT proved yet.                                   *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Proofs.eval_id_law_c3a.
From CqlCoq Require Import Spec.base_collage Spec.base_diverge_guard.
From Stdlib Require Import ZArith.

(* coeval_id_c4 is stated in Proofs/eval_id_law_c4.v (moved there, same
   text), with its steps and their assembly. *)
From CqlCoq Require Import Proofs.eval_id_law_c4.

Lemma coeval_id_iso_of_c4 : coeval_id_c4 -> Spec.eval_id_law.coeval_id_iso.
Proof.
  intros H4. unfold Spec.eval_id_law.coeval_id_iso. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HJ HT HA Hcv Hd.
  split; [|split].
  - exact (proj1 (coeval_id_nulls TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen
      Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
      (inst_sch IJ) JT JA v out Hcv)).
  - exact (proj2 (coeval_id_nulls TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen
      Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
      (inst_sch IJ) JT JA v out Hcv)).
  - destruct (Proofs.eval_id_law_c3a.coeval_id_c3 TE IM OK OV NM RT OX V Ty Sym
      En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ
      dJ fuelJ JT JA o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd) as [f Hf].
    exists f. split; [exact Hf|].
    exact (H4 TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
        HwfS HwfI HJ HT HA Hcv Hd).
Qed.

Print Assumptions coeval_id_iso_of_c4.

(* Conjunct 4 from its proved steps (Proofs/eval_id_law_c4_*.v), then
   coeval_id_iso.. *)
From CqlCoq Require Proofs.eval_id_law_c4_rename_sort Proofs.eval_id_law_c4_rename_pv
  Proofs.eval_id_law_c4_hyps_syms Proofs.eval_id_law_c4_hyps_eqs Proofs.eval_id_law_c4_lits
  Proofs.eval_id_law_c4_eval_up Proofs.eval_id_law_c4_vals_up Proofs.eval_id_law_c4_ij_weak
  Proofs.eval_id_law_c4_model_weak Proofs.eval_id_law_c4_onto.

Lemma coeval_id_c4_proof : coeval_id_c4.
Proof.
  pose proof Proofs.eval_id_law_c4_rename_sort.c4_rename_sort_proof as HRS.
  pose proof Proofs.eval_id_law_c4_rename_pv.c4_rename_pv_proof as HPV.
  pose proof Proofs.eval_id_law_c4_hyps_syms.c4_hyps_syms_proof as HS.
  pose proof Proofs.eval_id_law_c4_hyps_eqs.c4_hyps_eqs_proof as HE.
  pose proof Proofs.eval_id_law_c4_lits.c4_lits_proof as HL.
  pose proof Proofs.eval_id_law_c4_eval_up.c4_eval_up_proof as HEV.
  pose proof Proofs.eval_id_law_c4_vals_up.c4_vals_up_proof as HVU.
  pose proof Proofs.eval_id_law_c4_ij_weak.c4_ij_eqs_weak_proof as HIJ.
  pose proof Proofs.eval_id_law_c4_model_weak.c4_model_weak_of_proof as HMW.
  pose proof Proofs.eval_id_law_c4_onto.c4_onto_proof as HO.
  pose proof (c4_keeps_of HRS HS HL) as HK.
  apply (c4_assemble HK (c4_fwd_of HRS HPV HS HE HL)
           (c4_back_of HK (HMW HIJ) HEV HVU HL) HO).
Qed.

Lemma coeval_id_iso_proof : Spec.eval_id_law.coeval_id_iso.
Proof. exact (coeval_id_iso_of_c4 coeval_id_c4_proof). Qed.

Print Assumptions coeval_id_iso_proof.
