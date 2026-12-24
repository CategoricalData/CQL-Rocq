(* Proofs for piece delta-trans-check (statements in Spec/delta_trans_check.v). *)

From Stdlib Require Import List Bool Arith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_transform Spec.base_transform_shape Spec.base_saturate Spec.base_talg
  Spec.base_decide Spec.base_collage Spec.delta_trans Spec.delta_trans_check.
From CqlCoq Require Import Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

(* A decidable equality from a boolean test that answers exactly equality. *)
Definition dtc_eqd_of_iff {A : Type} (eqb : A -> A -> bool)
    (H : forall a b, eqb a b = true <-> a = b) :
  forall x y : A, {x = y} + {x <> y}.
Proof.
  intros x y. destruct (eqb x y) eqn:E.
  - left. exact (proj1 (H x y) E).
  - right. intro Hxy. subst y.
    pose proof (proj2 (H x x) eq_refl) as K. congruence.
Defined.

(* The stdlib count_occ is the counting test of dtc_count_by. *)
Lemma dtc_count_occ_eq {A : Type} (eqd : forall x y : A, {x = y} + {x <> y})
    (eqb : A -> A -> bool) (H : forall a b, eqb a b = true <-> a = b)
    (l : list A) (x : A) :
  count_occ eqd l x = dtc_count_by eqb x l.
Proof.
  induction l as [|y l IH].
  - reflexivity.
  - assert (E : dtc_count_by eqb x (y :: l)
                = if eqb x y then S (dtc_count_by eqb x l) else dtc_count_by eqb x l).
    { unfold dtc_count_by. simpl. destruct (eqb x y); reflexivity. }
    rewrite E, <- IH. cbn [count_occ].
    destruct (eqd y x) as [Hyx | Hyx]; destruct (eqb x y) eqn:Ex.
    + reflexivity.
    + exfalso. pose proof (proj2 (H x y) (eq_sym Hyx)) as K. congruence.
    + exfalso. apply Hyx. symmetry. exact (proj1 (H x y) Ex).
    + reflexivity.
Qed.

Lemma dtc_perm_by_iff {A : Type} (eqb : A -> A -> bool)
    (H : forall a b, eqb a b = true <-> a = b) (l1 l2 : list A) :
  dtc_perm_by eqb l1 l2 = true <-> Permutation l1 l2.
Proof.
  pose proof (dtc_eqd_of_iff eqb H) as eqd.
  split.
  - intro Hb. unfold dtc_perm_by in Hb. rewrite forallb_forall in Hb.
    apply (proj2 (Permutation_count_occ eqd l1 l2)). intro x.
    destruct (in_dec eqd x (l1 ++ l2)) as [Hin | Hout].
    + rewrite (dtc_count_occ_eq eqd eqb H l1 x), (dtc_count_occ_eq eqd eqb H l2 x).
      apply Nat.eqb_eq. exact (Hb x Hin).
    + assert (N1 : ~ In x l1).
      { intro Hi. apply Hout. apply in_or_app. left. exact Hi. }
      assert (N2 : ~ In x l2).
      { intro Hi. apply Hout. apply in_or_app. right. exact Hi. }
      rewrite (proj1 (count_occ_not_In eqd l1 x) N1), (proj1 (count_occ_not_In eqd l2 x) N2).
      reflexivity.
  - intro Hp. unfold dtc_perm_by. rewrite forallb_forall. intros x Hx.
    cbv beta. apply Nat.eqb_eq.
    rewrite <- (dtc_count_occ_eq eqd eqb H l1 x), <- (dtc_count_occ_eq eqd eqb H l2 x).
    exact (proj1 (Permutation_count_occ eqd l1 l2) Hp x).
Qed.

(* The computed list-set test of sch_eqs_sameb says exactly same_elems. *)
Lemma dtc_sch_eqs_sameb_iff {A : Type} (f : A -> A -> bool)
    (hf : forall a b, f a b = true <-> a = b) (l1 l2 : list A) :
  (forallb (fun e1 => existsb (fun e2 => f e1 e2) l2) l1
   && forallb (fun e2 => existsb (fun e1 => f e1 e2) l1) l2) = true
  <-> (forall x, In x l1 <-> In x l2).
Proof.
  rewrite andb_true_iff, !forallb_forall.
  split.
  - intros [H1 H2] x. split; intro Hx.
    + pose proof (H1 x Hx) as K. apply existsb_exists in K.
      destruct K as [y [Hy Hf]]. cbv beta in Hf.
      rewrite (proj1 (hf x y) Hf). exact Hy.
    + pose proof (H2 x Hx) as K. apply existsb_exists in K.
      destruct K as [y [Hy Hf]]. cbv beta in Hf.
      rewrite (proj1 (hf y x) Hf) in Hy. exact Hy.
  - intro Hs. split.
    + intros e1 He1. apply existsb_exists. exists e1. split.
      * exact (proj1 (Hs e1) He1).
      * cbv beta. exact (proj2 (hf e1 e1) eq_refl).
    + intros e2 He2. apply existsb_exists. exists e2. split.
      * exact (proj2 (Hs e2) He2).
      * cbv beta. exact (proj2 (hf e2 e2) eq_refl).
Qed.

Lemma dtc_pair_iff {A B : Type} (dA : forall x y : A, {x = y} + {x <> y})
    (dB : forall x y : B, {x = y} + {x <> y}) (p q : A * B) :
  pair_eqb (dec_eqb dA) (dec_eqb dB) p q = true <-> p = q.
Proof.
  exact (bt_pair_eqb_iff _ _ p q (bt_dec_eqb_iff dA) (bt_dec_eqb_iff dB)).
Qed.

Lemma dtc_andb3_iff (a b c : bool) (A B C : Prop)
    (Ha : a = true <-> A) (Hb : b = true <-> B) (Hc : c = true <-> C) :
  (a && b && c) = true <-> A /\ B /\ C.
Proof.
  rewrite !andb_true_iff. tauto.
Qed.

(* Glue for delta_trans_check_correct: the four conjuncts from the shape
   of the nested if. *)
Lemma dtc_glue {TE IM OK OV NM RT V Ty En Sym Fk Att Obj : Type}
    (XT XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
    (T S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (b1 bo bs : bool) (P1 Po Ps : Prop)
    (H1 : b1 = true <-> P1) (Ho : bo = true <-> Po) (Hs : bs = true <-> Ps)
    (r : delta_trans_check_result TE IM OK OV NM RT V Ty En Sym Fk Att Obj)
    (Hr : r = (if b1
               then (if bo then (if bs then dtc_ok else dtc_wrong_value T S)
                     else dtc_eq_order_bad)
               else dtc_wrong_written XT XH)) :
  (r = dtc_ok <-> (P1 /\ Po /\ Ps)) /\
  (forall c x, r = dtc_wrong_written c x <-> (~ P1 /\ c = XT /\ x = XH)) /\
  (r = dtc_eq_order_bad <-> (P1 /\ ~ Po)) /\
  (forall t x, r = dtc_wrong_value t x
               <-> (P1 /\ Po /\ ~ Ps /\ t = T /\ x = S)).
Proof.
  subst r.
  destruct b1 eqn:E1.
  - assert (HP1 : P1) by exact (proj1 H1 eq_refl).
    destruct bo eqn:Eo.
    + assert (HPo : Po) by exact (proj1 Ho eq_refl).
      destruct bs eqn:Es.
      * assert (HPs : Ps) by exact (proj1 Hs eq_refl).
        cbn.
        refine (conj _ (conj _ (conj _ _))).
        -- split.
           ++ intros _. exact (conj HP1 (conj HPo HPs)).
           ++ intros _. reflexivity.
        -- intros c x. split.
           ++ intro H. discriminate H.
           ++ intros [N _]. exfalso. exact (N HP1).
        -- split.
           ++ intro H. discriminate H.
           ++ intros [_ N]. exfalso. exact (N HPo).
        -- intros t x. split.
           ++ intro H. discriminate H.
           ++ intros [_ [_ [N _]]]. exfalso. exact (N HPs).
      * assert (NPs : ~ Ps).
        { intro p. pose proof (proj2 Hs p) as K. discriminate K. }
        cbn.
        refine (conj _ (conj _ (conj _ _))).
        -- split.
           ++ intro H. discriminate H.
           ++ intros [_ [_ HPs']]. exfalso. exact (NPs HPs').
        -- intros c x. split.
           ++ intro H. discriminate H.
           ++ intros [N _]. exfalso. exact (N HP1).
        -- split.
           ++ intro H. discriminate H.
           ++ intros [_ N]. exfalso. exact (N HPo).
        -- intros t x. split.
           ++ intro H. injection H as Ht Hx.
              exact (conj HP1 (conj HPo (conj NPs (conj (eq_sym Ht) (eq_sym Hx))))).
           ++ intros [_ [_ [_ [Ht Hx]]]]. subst t x. reflexivity.
    + assert (NPo : ~ Po).
      { intro p. pose proof (proj2 Ho p) as K. discriminate K. }
      cbn.
      refine (conj _ (conj _ (conj _ _))).
      * split.
        -- intro H. discriminate H.
        -- intros [_ [HPo' _]]. exfalso. exact (NPo HPo').
      * intros c x. split.
        -- intro H. discriminate H.
        -- intros [N _]. exfalso. exact (N HP1).
      * split.
        -- intros _. exact (conj HP1 NPo).
        -- intros _. reflexivity.
      * intros t x. split.
        -- intro H. discriminate H.
        -- intros [_ [HPo' _]]. exfalso. exact (NPo HPo').
  - assert (N1 : ~ P1).
    { intro p. pose proof (proj2 H1 p) as K. discriminate K. }
    cbn.
    refine (conj _ (conj _ (conj _ _))).
    + split.
      * intro H. discriminate H.
      * intros [HP1' _]. exfalso. exact (N1 HP1').
    + intros c x. split.
      * intro H. injection H as Hc Hx.
        exact (conj N1 (conj (eq_sym Hc) (eq_sym Hx))).
      * intros [_ [Hc Hx]]. subst c x. reflexivity.
    + split.
      * intro H. discriminate H.
      * intros [HP1' _]. exfalso. exact (N1 HP1').
    + intros t x. split.
      * intro H. discriminate H.
      * intros [HP1' _]. exfalso. exact (N1 HP1').
Qed.

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

Lemma dtc_sch_same_orderedb_correct_proof : dtc_sch_same_orderedb_correct.
Proof.
  unfold dtc_sch_same_orderedb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S1 S2 E1 E2.
  unfold dtc_sch_same_orderedb, dtc_sch_same_ordered.
  rewrite !andb_true_iff.
  rewrite (bt_same_elemsb_iff En_eq_dec).
  rewrite (bt_same_mapb_gen Fk_eq_dec _ (dtc_pair_iff En_eq_dec En_eq_dec)).
  rewrite (bt_same_mapb_gen Att_eq_dec _ (dtc_pair_iff En_eq_dec Ty_eq_dec)).
  rewrite (bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  rewrite (bt_list_eqb_iff _ (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)).
  tauto.
Qed.

Lemma dtc_eqs_order_okb_correct_proof : dtc_eqs_order_okb_correct.
Proof.
  unfold dtc_eqs_order_okb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S E.
  unfold dtc_eqs_order_okb, dtc_eqs_order_ok, Spec.base_transform_shape.sch_eqs_sameb.
  exact (dtc_sch_eqs_sameb_iff _
    (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
    E (Spec.base_schema.sch_eqs S)).
Qed.

Lemma dtc_eqs_permb_correct_proof : dtc_eqs_permb_correct.
Proof.
  unfold dtc_eqs_permb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec E1 E2.
  unfold dtc_eqs_permb.
  exact (dtc_perm_by_iff _
    (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
    E1 E2).
Qed.

Lemma dtc_sch_same_ordered_refines_proof : dtc_sch_same_ordered_refines.
Proof.
  unfold dtc_sch_same_ordered_refines.
  intros V Ty En Sym Fk Att Obj S1 S2 E1 E2 H1 H2 Hs.
  unfold dtc_eqs_order_ok, Spec.base_transform_shape.same_elems in H1, H2.
  unfold dtc_sch_same_ordered in Hs.
  destruct Hs as [Hens [Hfk [Hat [Hts HE]]]].
  subst E2.
  unfold Spec.base_transform_shape.sch_same.
  refine (conj Hens (conj Hfk (conj Hat (conj Hts _)))).
  unfold Spec.base_transform_shape.same_elems.
  intro x. exact (iff_trans (iff_sym (H1 x)) (H2 x)).
Qed.

Lemma delta_trans_check_src_only_proof : delta_trans_check_src_only.
Proof.
  unfold delta_trans_check_src_only.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XH M EM EH h h' Hsrc.
  unfold delta_trans_check.
  rewrite Hsrc. reflexivity.
Qed.

Lemma delta_trans_check_correct_proof : delta_trans_check_correct.
Proof.
  unfold delta_trans_check_correct.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XH M EM h EH.
  cbv zeta.
  pose proof (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec XH XT) as F1.
  pose proof (dtc_eqs_order_okb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst M) EM) as G2.
  pose proof (dtc_eqs_order_okb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)) EH) as G3.
  pose proof (dtc_eqs_permb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec EM EH) as G4.
  pose proof (dtc_sch_same_orderedb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    (Spec.base_mapping.map_dst M) EH EM) as Gs.
  pose proof (dtc_andb3_iff _ _ _ _ _ _ G2 G3 G4) as Fo.
  exact (dtc_glue XT XH (Spec.base_mapping.map_dst M)
    (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)) _ _ _ _ _ _ F1 Fo Gs _ eq_refl).
Qed.

Ltac dtc_solve :=
  repeat first
    [ split
    | intro
    | assumption
    | reflexivity
    | congruence
    | (match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : _ = _ |- _ => injection H; clear H; intros; subst
       end) ].

Lemma delta_trans_checked_spec_proof : delta_trans_checked_spec.
Proof.
  unfold delta_trans_checked_spec.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    XT XH M EM h EH J1 A1 J2 A2.
  cbv zeta.
  unfold delta_trans_checked.
  destruct (delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    XT XH M EM h EH) eqn:Ec.
  all: cbn.
  all: repeat (match goal with
       | |- context [match ?x with
                     | Spec.delta_trans.dtr_ok _ => _
                     | Spec.delta_trans.dtr_stop _ => _ end] => destruct x eqn:Ed
       end).
  all: cbn.
  all: dtc_solve.
Qed.

Lemma delta_trans_sat_checked_spec_proof : delta_trans_sat_checked_spec.
Proof.
  unfold delta_trans_sat_checked_spec.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    d1 fuel1 d2 fuel2 XT XH M EM h EH.
  cbv zeta.
  unfold delta_trans_sat_checked.
  destruct (delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    XT XH M EM h EH) eqn:Ec.
  all: cbn.
  all: repeat (match goal with
       | |- context [match ?x with
                     | Spec.delta_trans.dtr_ok _ => _
                     | Spec.delta_trans.dtr_stop _ => _ end] => destruct x eqn:Ed
       end).
  all: cbn.
  all: dtc_solve.
Qed.
