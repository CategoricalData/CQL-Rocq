(* Proof of agc_accepted (Spec/eval_agg_check.v). No axioms. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term_type Spec.rel_query Spec.eval_query_check
  Spec.eval_query_redundancy Spec.eval_agg_query Spec.eval_agg_check
  Proofs.eval_query_check Proofs.eval_agg_query.

Lemma agc_repeat_none {A : Type} (dec : forall x y : A, {x = y} + {x <> y})
    (l seen : list A) :
  ac_repeat A dec seen l = None ->
  NoDup l /\ (forall x, In x l -> ~ In x seen).
Proof.
  revert seen. induction l as [|a l IH]; intros seen H; simpl in H.
  - split; [constructor | intros x []].
  - destruct (mem_dec dec a seen) eqn:E; [discriminate|].
    destruct (IH _ H) as [Hn Hd].
    assert (Hna : ~ In a seen).
    { intro Hin. apply (proj2 (mem_dec_iff dec a seen)) in Hin. congruence. }
    split.
    + constructor; [|exact Hn].
      intro Hin. exact (Hd a Hin (or_introl eq_refl)).
    + intros x [<-|Hx].
      * exact Hna.
      * intro Hin. apply (Hd x Hx). right. exact Hin.
Qed.

Lemma agc_lfrom_none {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (dec : forall x y : V, {x = y} + {x <> y}) (a : Att2)
    (bv : list V) (l : list (V * En1)) :
  forall seen,
  ac_lfrom_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls dec a bv seen l = None ->
  NoDup (map fst l) /\
  (forall x, In x (map fst l) -> ~ In x bv /\ ~ In x seen).
Proof.
  induction l as [|p l IH]; intros seen H; simpl in H.
  - split; [constructor | intros x []].
  - destruct (mem_dec dec (fst p) bv) eqn:E1; [discriminate|].
    destruct (mem_dec dec (fst p) seen) eqn:E2; [discriminate|].
    destruct (IH _ H) as [Hn Hd].
    assert (H1 : ~ In (fst p) bv).
    { intro Hin. apply (proj2 (mem_dec_iff dec _ _)) in Hin. congruence. }
    assert (H2 : ~ In (fst p) seen).
    { intro Hin. apply (proj2 (mem_dec_iff dec _ _)) in Hin. congruence. }
    simpl. split.
    + constructor; [|exact Hn].
      intro Hin. exact (proj2 (Hd _ Hin) (or_introl eq_refl)).
    + intros x [<-|Hx].
      * split; assumption.
      * destruct (Hd x Hx) as [Ha Hb]. split; [exact Ha|].
        intro Hin. apply Hb. right. exact Hin.
Qed.

Lemma agc_want_none {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (ty : Ty) r bad wrong :
  ac_want V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls Ty_eq_dec En1_eq_dec ty r bad wrong = None ->
  r = type_ok (s_ty ty).
Proof.
  intro H. unfold ac_want in H.
  destruct r as [s|w why]; [|discriminate].
  destruct (sort_eqb Ty_eq_dec En1_eq_dec s (s_ty ty)) eqn:E; [|discriminate].
  apply sort_eqb_iff in E. subst. reflexivity.
Qed.

Section Main.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
  Variable src_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Lemma agc_read_one_none (A : agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (p : Att2 * q_agg V Ty En1 Sym Fk1 Att1 Obj) :
    ac_read_one V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec A p = None ->
    ac_agg_read V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec A (fst p) (snd p).
  Proof.
    intro H. unfold ac_read_one in H.
    destruct (assoc_lookup Att2_eq_dec (fst p)
      (Spec.base_schema.sch_atts (aq_dst A))) as [[e ty]|] eqn:E1; [|discriminate].
    destruct (q_block_of En2_eq_dec (aq_base A) e) as [b|] eqn:E2; [|discriminate].
    lazymatch type of H with context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:E3 end; [discriminate|].
    lazymatch type of H with context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:E4 end; [discriminate|].
    lazymatch type of H with context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:E5 end; [discriminate|].
    lazymatch type of H with context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:E6 end; [discriminate|].
    apply agc_want_none in E3, E4, E6.
    destruct (agc_lfrom_none _ _ _ _ _ E5) as [Hn Hd].
    cbv match in H.
    pose proof (proj1 (eqc_first_none_iff _ _) H) as H'. clear H. rename H' into H.
    exists e, ty, b. repeat split; try assumption.
    - intros x Hx. exact (proj1 (Hd x Hx)).
    - intros w Hw. specialize (H w Hw). simpl in H.
      unfold ac_leq_check in H.
      lazymatch type of H with context [match ?x with type_bad _ _ => _ | type_ok _ => _ end] => destruct x as [s|? ?] eqn:L1 end; [|discriminate].
      lazymatch type of H with context [match ?x with type_bad _ _ => _ | type_ok _ => _ end] => destruct x as [s0|? ?] eqn:L2 end; [|discriminate].
      destruct (sort_eqb Ty_eq_dec En1_eq_dec s s0) eqn:L3; [|discriminate].
      apply sort_eqb_iff in L3. subst.
      eexists. split; reflexivity.
  Qed.
End Main.

Ltac agc_bad H := destruct H as [H|H]; discriminate H.

Ltac agc_opt H E :=
  lazymatch type of H with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:E
  end.

Theorem agc_accepted_step : agc_accepted.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel allow_agg remove fk_dv q_dv A H.
  unfold eval_agg_check in H.
  lazymatch type of H with
  | context [if ?x then _ else _] => destruct x eqn:E0
  end; [agc_bad H|].
  agc_opt H E1; [agc_bad H|].
  agc_opt H E2; [agc_bad H|].
  lazymatch type of H with
  | context [if ?x then _ else _] => destruct x eqn:E3
  end; [agc_bad H|].
  agc_opt H E4; [agc_bad H|].
  agc_opt H E5; [agc_bad H|].
  agc_opt H E6; [agc_bad H|].
  clear H.
  assert (Hiff := aq_has_agg_iff_proof V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A).
  unfold ac_lift in E4, E5, E6.
  agc_opt E4 T4; [discriminate|].
  agc_opt E5 T5; [discriminate|].
  agc_opt E6 T6; [discriminate|].
  clear E4 E5 E6.
  apply (proj1 (q_totality_none_iff V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    En2_eq_dec Fk2_eq_dec Att2_eq_dec _)) in T4.
  apply (proj1 (q_blocks_check_none_iff V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src ot V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec _)) in T5.
  pose proof (q_total_fks _ _ _ _ _ _ _ _ _ _ _ T4) as Tf.
  pose proof (proj1 (q_fks_built_none_iff V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src ot V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec d_of fuel fk_dv _ Tf) T6) as T7.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  7: exact T5.
  7: exact T7.
  6: exact T4.
  - destruct allow_agg; [left; reflexivity|right].
    simpl in E0.
    destruct (aq_aggs A) as [|x l] eqn:Ea; [reflexivity|].
    exfalso. assert (aq_has_agg A = true) by (apply Hiff; discriminate).
    congruence.
  - unfold ac_shape in E1.
    destruct (ac_repeat Att2 Att2_eq_dec [] (aq_agg_atts A)) eqn:Er; [discriminate|].
    exact (proj1 (agc_repeat_none _ _ _ Er)).
  - intros a Ha [v Hv].
    unfold ac_shape in E1.
    destruct (ac_repeat Att2 Att2_eq_dec [] (aq_agg_atts A)) eqn:Er; [discriminate|].
    rewrite eqc_first_none_iff in E1.
    specialize (E1 a Ha).
    destruct (mem_dec Att2_eq_dec a (map fst (q_atts (aq_base A)))) eqn:Em; [discriminate|].
    assert (In a (map fst (q_atts (aq_base A)))).
    { apply in_map_iff. exists (a, v). split; [reflexivity|exact Hv]. }
    apply (proj2 (mem_dec_iff Att2_eq_dec _ _)) in H. congruence.
  - intros a g Hin.
    unfold ac_read in E2.
    rewrite eqc_first_none_iff in E2.
    exact (agc_read_one_none V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src ot
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec A (a, g) (E2 _ Hin)).
  - intros Hr Hne.
    assert (Hh : aq_has_agg A = true) by (apply Hiff; exact Hne).
    rewrite Hr, Hh in E3. simpl in E3.
    unfold ac_redundant in E3.
    destruct (qr_find En2_eq_dec (qr_gen_cand V_eq_dec) [] (q_ens (aq_base A))) eqn:F1;
      [discriminate|].
    destruct (qr_find En2_eq_dec (qr_sk_cand V_eq_dec) [] (q_ens (aq_base A))) eqn:F2;
      [discriminate|].
    split; reflexivity.
Qed.
