(* Proofs for piece delta-inst-check (statements in Spec/delta_inst_check.v). For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix dci_) are above the proofs. Reuses the bt_* lemmas
   of Proofs.base_transform_shape. No axioms. *)

From Stdlib Require Import List Bool Arith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.base_transform_shape Spec.delta_inst Spec.delta_inst_check.
From CqlCoq Require Import Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

(* A decidable equality from a boolean test that answers exactly equality. *)
Definition dci_eqd_of_iff {A : Type} (eqb : A -> A -> bool)
    (H : forall a b, eqb a b = true <-> a = b) :
  forall x y : A, {x = y} + {x <> y}.
Proof.
  intros x y. destruct (eqb x y) eqn:E.
  - left. exact (proj1 (H x y) E).
  - right. intro Hxy. subst y.
    pose proof (proj2 (H x x) eq_refl) as K. congruence.
Defined.

(* How many times x occurs in l, by the boolean test. *)
Definition dci_count_by {A : Type} (eqb : A -> A -> bool) (x : A) (l : list A) : nat :=
  length (filter (eqb x) l).

Lemma dci_count_occ_eq {A : Type} (eqd : forall x y : A, {x = y} + {x <> y})
    (eqb : A -> A -> bool) (H : forall a b, eqb a b = true <-> a = b)
    (l : list A) (x : A) :
  count_occ eqd l x = dci_count_by eqb x l.
Proof.
  induction l as [|y l IH].
  - reflexivity.
  - assert (E : dci_count_by eqb x (y :: l)
                = if eqb x y then S (dci_count_by eqb x l) else dci_count_by eqb x l).
    { unfold dci_count_by. simpl. destruct (eqb x y); reflexivity. }
    rewrite E, <- IH. cbn [count_occ].
    destruct (eqd y x) as [Hyx | Hyx]; destruct (eqb x y) eqn:Ex.
    + reflexivity.
    + exfalso. pose proof (proj2 (H x y) (eq_sym Hyx)) as K. congruence.
    + exfalso. apply Hyx. symmetry. exact (proj1 (H x y) Ex).
    + reflexivity.
Qed.

Lemma dci_perm_by_iff {A : Type} (eqb : A -> A -> bool)
    (H : forall a b, eqb a b = true <-> a = b) (l1 l2 : list A) :
  forallb (fun x => Nat.eqb (dci_count_by eqb x l1) (dci_count_by eqb x l2)) (l1 ++ l2)
  = true <-> Permutation l1 l2.
Proof.
  pose proof (dci_eqd_of_iff eqb H) as eqd.
  split.
  - intro Hb. rewrite forallb_forall in Hb.
    apply (proj2 (Permutation_count_occ eqd l1 l2)). intro x.
    destruct (in_dec eqd x (l1 ++ l2)) as [Hin | Hout].
    + rewrite (dci_count_occ_eq eqd eqb H l1 x), (dci_count_occ_eq eqd eqb H l2 x).
      apply Nat.eqb_eq. exact (Hb x Hin).
    + assert (N1 : ~ In x l1).
      { intro Hi. apply Hout. apply in_or_app. left. exact Hi. }
      assert (N2 : ~ In x l2).
      { intro Hi. apply Hout. apply in_or_app. right. exact Hi. }
      rewrite (proj1 (count_occ_not_In eqd l1 x) N1), (proj1 (count_occ_not_In eqd l2 x) N2).
      reflexivity.
  - intro Hp. rewrite forallb_forall. intros x Hx.
    apply Nat.eqb_eq.
    rewrite <- (dci_count_occ_eq eqd eqb H l1 x), <- (dci_count_occ_eq eqd eqb H l2 x).
    exact (proj1 (Permutation_count_occ eqd l1 l2) Hp x).
Qed.

(* The computed list-set test of sch_eqs_sameb says exactly same_elems. *)
Lemma dci_sch_eqs_sameb_iff {A : Type} (f : A -> A -> bool)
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

Lemma dci_pair_iff {A B : Type} (dA : forall x y : A, {x = y} + {x <> y})
    (dB : forall x y : B, {x = y} + {x <> y}) (p q : A * B) :
  pair_eqb (dec_eqb dA) (dec_eqb dB) p q = true <-> p = q.
Proof.
  exact (bt_pair_eqb_iff _ _ p q (bt_dec_eqb_iff dA) (bt_dec_eqb_iff dB)).
Qed.

(* A proposition that a boolean carries: True for true, False for false. *)
Definition dci_T (b : bool) : Prop := match b with true => True | false => False end.

Lemma dci_T_iff (b : bool) (P : Prop) (H : b = true <-> P) : dci_T b <-> P.
Proof.
  destruct b; unfold dci_T; simpl.
  - split; [intros _; exact (proj1 H eq_refl) | intros _; exact I].
  - split; [intro F; contradiction | intro p; exfalso; pose proof (proj2 H p) as E; discriminate E].
Qed.

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)
(* ------------------------------------------------------------------ *)

Lemma dci_sch_eval_sameb_correct_proof : sch_eval_sameb_correct.
Proof.
  unfold sch_eval_sameb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S1 S2 E1 E2.
  unfold sch_eval_sameb, sch_eval_same.
  rewrite !andb_true_iff.
  rewrite (bt_same_elemsb_iff En_eq_dec).
  rewrite (bt_same_mapb_gen Fk_eq_dec _ (dci_pair_iff En_eq_dec En_eq_dec)).
  rewrite (bt_same_mapb_gen Att_eq_dec _ (dci_pair_iff En_eq_dec Ty_eq_dec)).
  rewrite (bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  rewrite (bt_list_eqb_iff _ (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)).
  tauto.
Qed.

Lemma dci_eqs_order_okb_correct_proof : eqs_order_okb_correct.
Proof.
  unfold eqs_order_okb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S E.
  unfold eqs_order_okb, eqs_order_ok, Spec.base_transform_shape.sch_eqs_sameb.
  exact (dci_sch_eqs_sameb_iff _
    (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
    E (Spec.base_schema.sch_eqs S)).
Qed.

Lemma dci_eqs_permb_correct_proof : eqs_permb_correct.
Proof.
  unfold eqs_permb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec E1 E2.
  unfold eqs_permb, eqs_perm, eqs_count.
  exact (dci_perm_by_iff _
    (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
    E1 E2).
Qed.

Lemma dci_delta_check_correct_proof : delta_check_correct.
Proof.
  unfold delta_check_correct.
  intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    XS XT XI.
  cbv zeta.
  unfold delta_check.
  pose proof (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec XT XI) as F.
  destruct (Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec XT XI) eqn:E.
  - cbn.
    assert (P : Spec.base_transform_shape.sch_xp_same XT XI)
      by (first [exact (proj1 F E) | exact (proj1 F eq_refl)]).
    split.
    + split; [intros _; exact P | intros _; reflexivity].
    + intros s h. split.
      * intro H. discriminate H.
      * intros [N _]. exfalso. apply N. exact P.
  - cbn.
    assert (N : ~ Spec.base_transform_shape.sch_xp_same XT XI).
    { intro H. apply (proj2 F) in H. congruence. }
    split.
    + split; [intro H; discriminate H | intro H; exfalso; exact (N H)].
    + intros s h. split.
      * intro H. injection H as Hs Hh.
        split; [exact N | split; [symmetry; exact Hs | symmetry; exact Hh]].
      * intros [_ [Hs Hh]]. subst s h. reflexivity.
Qed.

(* Finisher for the case-split goals of delta_checked_spec: the goals left
   are propositional (True, False, /\, \/, ~, <->) with constructor
   equalities of delta_checked_result and dl_result. *)
(* Turn a hypothesis "b = true <-> P" into P, or into ~P when b = false. *)
Lemma dci_tt (P : Prop) : (true = true <-> P) -> P.
Proof. intro H. exact (proj1 H eq_refl). Qed.

Lemma dci_ff (P : Prop) : (false = true <-> P) -> ~ P.
Proof.
  intros H p. pose proof (proj2 H p) as E. discriminate E.
Qed.

Ltac dci_fin :=
  repeat match goal with
  | |- forall _, _ => intro
  | |- ~ _ => intro
  | |- _ -> _ => intro
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  | H : _ <-> _ |- _ => destruct H
  | H : False |- _ => destruct H
  | H : True |- _ => clear H
  end.


Lemma dic_bool_cases (b : bool) (P : Prop) (H : b = true <-> P) :
  (b = true /\ P) \/ (b = false /\ ~ P).
Proof.
  destruct b.
  - left. split; [reflexivity | exact (proj1 H eq_refl)].
  - right. split; [reflexivity |]. intro p. pose proof (proj2 H p) as K. discriminate K.
Qed.

Ltac dic_solve :=
  repeat first
    [ split
    | intro
    | assumption
    | reflexivity
    | congruence
    | tauto
    | (match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : _ = _ |- _ => injection H; clear H; intros; subst
       end) ].

Lemma dic_delta_checked_spec_proof : delta_checked_spec.
Proof.
  unfold delta_checked_spec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    XS XT XI M EM SJ EJ J A.
  cbv zeta.
  pose proof (dci_eqs_order_okb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    (Spec.base_mapping.map_dst M) EM) as F1.
  pose proof (dci_eqs_order_okb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec SJ EJ) as F2.
  pose proof (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec XT XI) as F3.
  pose proof (dci_eqs_permb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec EM EJ) as F4.
  pose proof (dci_sch_eval_sameb_correct_proof _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    (Spec.base_mapping.map_dst M) SJ EM EJ) as F5.
  set (P1 := eqs_order_ok (Spec.base_mapping.map_dst M) EM) in *.
  set (P2 := eqs_order_ok SJ EJ) in *.
  set (P3 := Spec.base_transform_shape.sch_xp_same XT XI) in *.
  set (P4 := eqs_perm EM EJ) in *.
  set (P5 := sch_eval_same (Spec.base_mapping.map_dst M) EM SJ EJ) in *.
  clearbody P1 P2 P3 P4 P5.
  unfold delta_checked, delta_check.
  destruct (dic_bool_cases _ _ F1) as [[E1 p1] | [E1 n1]]; rewrite E1.
  all: destruct (dic_bool_cases _ _ F2) as [[E2 p2] | [E2 n2]]; rewrite E2.
  all: destruct (dic_bool_cases _ _ F3) as [[E3 p3] | [E3 n3]]; rewrite E3.
  all: destruct (dic_bool_cases _ _ F4) as [[E4 p4] | [E4 n4]]; try rewrite E4.
  all: destruct (dic_bool_cases _ _ F5) as [[E5 p5] | [E5 n5]]; try rewrite E5.
  all: destruct (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A) as [D0 | w0].
  all: cbn.
  all: dic_solve.
Qed.

(* ------------------------------------------------------------------ *)
(* The five proofs, under the names of the statements' _proof form.   *)
(* ------------------------------------------------------------------ *)

Definition sch_eval_sameb_correct_proof : sch_eval_sameb_correct :=
  dci_sch_eval_sameb_correct_proof.

Definition eqs_order_okb_correct_proof : eqs_order_okb_correct :=
  dci_eqs_order_okb_correct_proof.

Definition eqs_permb_correct_proof : eqs_permb_correct :=
  dci_eqs_permb_correct_proof.

Definition delta_check_correct_proof : delta_check_correct :=
  dci_delta_check_correct_proof.


Definition delta_checked_spec_proof : delta_checked_spec :=
  dic_delta_checked_spec_proof.
