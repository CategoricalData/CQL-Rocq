(* Proofs for piece eval-coeval. Statements: Spec/eval_coeval.v.
   For each proposition <thm> of the spec, a proof <thm>_proof: <thm>.
   Method: cbv zeta (the lets of each statement), intros, unfold
   coeval_tables, then case analysis on the checked result (remember
   of the coeval_checked term, as CK) and on each later stage. No axioms. *)

(* All 12 propositions have
   a closed proof (Print Assumptions at the end of the file: all "Closed
   under the global context").
   Method: tactic `pro` (intros, cbv zeta, unfold coeval_tables, remember the
   coeval_checked term as CK); case split on CK; `allc` destructs each later
   stage in order (collage, diverge_guard, saturate, talg_of, talg_simplify,
   consistency_check_sized) with named equations; `cc` turns the consistency
   result into facts (ccs_refused / ccs_accepted); `fin` closes both
   directions of each iff (norm merges equal-left-hand-side hypotheses). *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.rel_query Spec.eval_coeval_pres
  Spec.eval_coeval_check Spec.sigma_check Spec.sigma_tables
  Spec.base_talg_simplify Spec.base_consistency.
From CqlCoq Require Import Spec.eval_coeval.
From CqlCoq Require Import Proofs.base_saturate Proofs.base_diverge_guard.

Lemma coeval_tables_checked_stop_proof : coeval_tables_checked_stop.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA Q.
  cbv zeta. unfold coeval_tables.
  remember (Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    XJ XQ JS JT JA Q) as CK eqn:HCK.
  split; [|split].
  - intros h t H. rewrite H. reflexivity.
  - intros t h H. rewrite H. reflexivity.
  - intros e H. rewrite H. reflexivity.
Qed.

Ltac dm := repeat (match goal with
  | |- context [match ?x with _ => _ end] => destruct x eqn:? end; cbn).

Lemma coeval_tables_bad_order_iff_proof : coeval_tables_bad_order_iff.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA Q.
  cbv zeta. unfold coeval_tables.
  remember (Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    XJ XQ JS JT JA Q) as CK eqn:HCK.
  intro order'.
  destruct CK as [h t | t h | [P | e]]; cbn.
  - split; [intro H; inversion H | intros [_ [P [H _]]]; inversion H].
  - split; [intro H; inversion H | intros [_ [P [H _]]]; inversion H].
  - destruct (coeval_collage order P) as [C | ] eqn:HC; cbn.
    + split.
      * intro H. exfalso. revert H. all: dm. all: intro H; inversion H.
      * intros [_ [P0 [HP0 HN]]]. inversion HP0; subst P0.
        rewrite HC in HN. discriminate.
    + split.
      * intro H. inversion H; subst.
        split; [reflexivity | exists P; split; [reflexivity | exact HC]].
      * intros [Hd [P0 [HP0 HN]]]. inversion HP0; subst P0.
        subst order'. reflexivity.
  - split; [intro H; inversion H | intros [_ [P [H _]]]; inversion H].
Qed.

Ltac pro :=
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA Q;
  cbv zeta; unfold coeval_tables;
  remember (Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    XJ XQ JS JT JA Q) as CK eqn:HCK.

Ltac nochk := split; [intro H; inversion H | intros [P [C [T [A [R [H _]]]]]]; inversion H].

Ltac dvsplit HD :=
  lazymatch goal with |- context [diverge_guard ?a ?b ?c ?o0 ?s ?C0] =>
    destruct (diverge_guard a b c o0 s C0) as [[|?fk0] | ?w] eqn:HD end.

Ltac rest := 
  repeat (match goal with
  | |- context [match ?x with _ => _ end] => destruct x eqn:?; cbn end).

Lemma coeval_tables_diverge_iff_proof : coeval_tables_diverge_iff.
Proof.
  pro. intro fk.
  destruct CK as [h t | t h | [P | e]]; cbn.
  - split; [intro H; inversion H | intros [P [C [H _]]]; inversion H].
  - split; [intro H; inversion H | intros [P [C [H _]]]; inversion H].
  - destruct (coeval_collage order P) as [C | ] eqn:HC; cbn.
    + unfold saturate_guarded. dvsplit HD.
      * rest; (split; [intro H; inversion H | intros [P0 [C0 [HP [HC0 HD0]]]]; inversion HP; subst P0; rewrite HC in HC0; inversion HC0; subst C0; rewrite HD in HD0; inversion HD0]).
      * split.
        -- intro H. inversion H; subst fk0. exists P, C. split; [reflexivity | split; [exact HC | exact HD]].
        -- intros [P0 [C0 [HP [HC0 HD0]]]]. inversion HP; subst P0. rewrite HC in HC0. inversion HC0; subst C0. rewrite HD in HD0. inversion HD0; subst. reflexivity.
      * split; [intro H; inversion H | intros [P0 [C0 [HP [HC0 HD0]]]]; inversion HP; subst P0; rewrite HC in HC0; inversion HC0; subst C0; rewrite HD in HD0; inversion HD0].
    + split; [intro H; inversion H | intros [P0 [C0 [HP [HC0 _]]]]; inversion HP; subst P0; rewrite HC in HC0; discriminate].
  - split; [intro H; inversion H | intros [P [C [H _]]]; inversion H].
Qed.

Ltac closer :=
  first
  [ (split; [ let H := fresh "H" in intro H; first [ discriminate H
        | (inversion H; subst; repeat eexists; repeat split; first [eassumption | reflexivity]) ]
      | let H := fresh "H" in intro H; decompose [ex and or] H; clear H; subst; congruence ])
  | (let H := fresh "H" in intro H; first [discriminate H | congruence]) ].

Ltac step :=
  lazymatch goal with
  | |- context [coeval_collage ?o0 ?p0] => destruct (coeval_collage o0 p0) as [?|] eqn:?
  | |- context [diverge_guard ?a ?b ?c ?o0 ?s ?C0] =>
       destruct (diverge_guard a b c o0 s C0) as [[|?]|?] eqn:?
  | |- context [saturate ?a ?b ?c ?d0 ?f ?s ?C0] =>
       destruct (saturate a b c d0 f s C0) as [?|?] eqn:?
  | |- context [talg_of ?a ?b ?c ?d0 ?e ?f ?g ?h ?i ?s ?C0 ?T0] =>
       destruct (talg_of a b c d0 e f g h i s C0 T0) as [?|?] eqn:?
  | |- context [Spec.base_talg_simplify.talg_simplify ?a ?b ?c ?d0 ?e ?f ?A0 ?r0] =>
       destruct (Spec.base_talg_simplify.talg_simplify a b c d0 e f A0 r0) as [?|?] eqn:?
  | |- context [Spec.base_consistency.consistency_check_sized ?a ?b ?c ?d0 ?e ?f ?g ?h ?i ?j ?k] =>
       destruct (Spec.base_consistency.consistency_check_sized a b c d0 e f g h i j k) as [|?] eqn:?
  end.

Ltac allc := cbv iota beta; unfold saturate_guarded; cbv iota beta; repeat (step; cbv iota beta).

Ltac norm := repeat match goal with
  | H : Spec.eval_coeval_check.cec_ran _ = Spec.eval_coeval_check.cec_ran _ |- _ =>
      inversion H; subst; try clear H
  | H1 : ?f = ?a, H2 : ?f = ?b |- _ =>
      tryif constr_eq a b then fail else (rewrite H1 in H2; inversion H2; subst; try clear H2)
  end.

Ltac fin := cbv iota beta;
  first [ (let H := fresh "H" in intro H; discriminate H)
  | (split;
    [ let H := fresh "H" in intro H; first [ discriminate H
        | (injection H; intros; subst; repeat eexists; repeat split; first [eassumption | reflexivity | (left; eassumption) | (right; split; eassumption)]) ]
    | let H := fresh "H" in intro H; decompose [ex and or] H; clear H; subst; norm;
        first [ congruence | (exfalso; match goal with Hac : ?r = true -> _ |- _ =>
          let X := fresh "X" in pose proof (Hac ltac:(first [assumption | reflexivity]) ltac:(assumption)) as X; congruence end) ] ]) ].

Ltac chk := first
  [ (split; [ let H := fresh "H" in intro H; inversion H
            | let H := fresh "H" in intro H; decompose [ex and] H; congruence ]) ].

Lemma coeval_tables_sat_stop_iff_proof : coeval_tables_sat_stop_iff.
Proof.
  pro. intro w. destruct CK as [h t | t h | [P | e]]. 1,2,4: chk. allc. all: fin.
Qed.

Lemma coeval_tables_talg_stop_iff_proof : coeval_tables_talg_stop_iff.
Proof.
  pro. intro w. destruct CK as [h t | t h | [P | e]]. 1,2,4: chk. allc. all: fin.
Qed.

Lemma coeval_tables_simp_stop_iff_proof : coeval_tables_simp_stop_iff.
Proof.
  pro. intro w. destruct CK as [h t | t h | [P | e]]. 1,2,4: chk. allc. all: fin.
Qed.

Lemma dg_nowarn {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (o : diverge_opts) sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) v :
  dv_warn o = false ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o sc C = run_ok v -> v = dv_ok.
Proof.
  intros Hw H. unfold diverge_guard in H.
  destruct (sat_en_collage sc C) as [z | w]; [|discriminate H].
  inversion H; subst. unfold check_termination. rewrite Hw. reflexivity.
Qed.

Lemma coeval_tables_no_warn_proof : coeval_tables_no_warn.
Proof.
  pro. intros Hw fk. destruct CK as [h t | t h | [P | e]]. 1,2,4: (intro H; discriminate H). allc. all: try (intro H; discriminate H).
  all: intro H; injection H as H; subst;
    apply (dg_nowarn _ _ _ _ _ _ _ Hw) in Heqs; discriminate Heqs.
Qed.

Section Cons.
Context {V Ty Sym Sk Att Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Lemma ccs_refused size require fast ts A A' :
  Spec.base_consistency.consistency_check_sized V_eq_dec Ty_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec size require fast ts A
    = Spec.base_consistency.cons_refused A' <->
  A' = A /\ require = true /\
  size < Spec.base_consistency.consistency_size_limit /\
  Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec fast ts A = false.
Proof.
  unfold Spec.base_consistency.consistency_check_sized,
    Spec.base_consistency.consistency_check.
  destruct (Nat.ltb size Spec.base_consistency.consistency_size_limit) eqn:HL;
    [apply Nat.ltb_lt in HL | apply Nat.ltb_nlt in HL].
  - destruct require; cbn.
    + destruct (Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec fast ts A) eqn:HT; cbn.
      * split; [intro H; discriminate H | intros [_ [_ [_ H]]]; discriminate H].
      * split; [intro H; inversion H; subst; auto | intros [-> _]; reflexivity].
    + split; [intro H; discriminate H | intros [_ [H _]]; discriminate H].
  - split; [intro H; discriminate H | intros [_ [_ [H _]]]; contradiction].
Qed.

Lemma ccs_accepted size require fast ts A :
  Spec.base_consistency.consistency_check_sized V_eq_dec Ty_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec size require fast ts A
    = Spec.base_consistency.cons_accepted <->
  (require = true -> size < Spec.base_consistency.consistency_size_limit ->
   Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec fast ts A = true).
Proof.
  unfold Spec.base_consistency.consistency_check_sized,
    Spec.base_consistency.consistency_check.
  destruct (Nat.ltb size Spec.base_consistency.consistency_size_limit) eqn:HL;
    [apply Nat.ltb_lt in HL | apply Nat.ltb_nlt in HL].
  - destruct require; cbn.
    + destruct (Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec fast ts A) eqn:HT; cbn.
      * split; [intros _ _ _; reflexivity | intros; reflexivity].
      * split; [intro H; discriminate H | intro H; specialize (H eq_refl HL); discriminate H].
    + split; [intros _ H; discriminate H | intros; reflexivity].
  - split; [intros _ _ H; contradiction | intros; reflexivity].
Qed.

Lemma ccs_no_require size fast ts A A' :
  Spec.base_consistency.consistency_check_sized V_eq_dec Ty_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec size false fast ts A
    <> Spec.base_consistency.cons_refused A'.
Proof.
  intro H. apply ccs_refused in H. destruct H as [_ [H _]]. discriminate H.
Qed.
End Cons.

Lemma coeval_tables_no_require_proof : coeval_tables_no_require.
Proof.
  pro. intros Hr A'. destruct CK as [h t | t h | [P | e]]. 1,2,4: (intro H; discriminate H). allc. all: try (intro H; discriminate H).
  all: intro H; injection H as H; subst; eapply ccs_no_require; eassumption.
Qed.

Ltac cc := repeat match goal with
  | H : Spec.base_consistency.consistency_check_sized _ _ _ _ _ _ _ _ _ _ _
        = Spec.base_consistency.cons_refused _ |- _ =>
      let H' := fresh "Hrf" in
      pose proof (proj1 (ccs_refused _ _ _ _ _ _ _ _ _ _ _ _) H) as H';
      clear H; decompose [and] H'; clear H'
  | H : Spec.base_consistency.consistency_check_sized _ _ _ _ _ _ _ _ _ _ _
        = Spec.base_consistency.cons_accepted |- _ =>
      let H' := fresh "Hac" in
      pose proof (proj1 (ccs_accepted _ _ _ _ _ _ _ _ _ _ _) H) as H'; clear H end.

Lemma coeval_tables_inconsistent_iff_proof : coeval_tables_inconsistent_iff.
Proof.
  pro. intro A'. destruct CK as [h t | t h | [P | e]]. 1,2,4: chk. allc. all: cc. all: fin.
Qed.

Lemma coeval_tables_ok_iff_proof : coeval_tables_ok_iff.
Proof.
  pro. intro out. destruct CK as [h t | t h | [P | e]]. 1,2,4: chk. allc. all: cc. all: fin.
Qed.

Lemma coeval_tables_schema_proof : coeval_tables_schema.
Proof.
  pro. intro out. destruct CK as [h t | t h | [P | e]]. 1,2,4: (intro H; discriminate H). allc. all: try (intro H; discriminate H).
  intro H. injection H as <-. cbn.
  symmetry in HCK. unfold Spec.eval_coeval_check.coeval_checked in HCK.
  repeat (match type of HCK with context [match ?x with _ => _ end] =>
            destruct x eqn:?; try discriminate HCK end).
  unfold Spec.eval_coeval_pres.coeval_pres in HCK.
  repeat (match type of HCK with context [match ?x with _ => _ end] =>
            destruct x eqn:?; try discriminate HCK end).
  inversion HCK. reflexivity.
Qed.

Lemma coeval_collage_gens {V Ty En Sym Fk Att Gen Sk Obj : Type} order
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) C :
  coeval_collage order P = Some C -> col_gens C = inst_gens P.
Proof.
  unfold coeval_collage, Spec.base_talg_simplify.ts_inst_in_order.
  destruct (Spec.base_talg_simplify.ts_reorder order (inst_eqs P)); [|discriminate].
  intro H. inversion H. reflexivity.
Qed.

Lemma coeval_tables_gen_rows_proof : coeval_tables_gen_rows.
Proof.
  pro. intros out g en. destruct CK as [h t | t h | [P | e]]. 1,2,4: (intro H; discriminate H). allc. all: try (intro H; discriminate H).
  intro H. injection H as <-. cbn. intro Hin.
  eapply saturate_gens_have_rows_proof; [exact Heqs0 |].
  rewrite (coeval_collage_gens _ _ _ Heqo0). exact Hin.
Qed.

Print Assumptions coeval_tables_checked_stop_proof.
Print Assumptions coeval_tables_bad_order_iff_proof.
Print Assumptions coeval_tables_diverge_iff_proof.
Print Assumptions coeval_tables_no_warn_proof.
Print Assumptions coeval_tables_sat_stop_iff_proof.
Print Assumptions coeval_tables_talg_stop_iff_proof.
Print Assumptions coeval_tables_simp_stop_iff_proof.
Print Assumptions coeval_tables_inconsistent_iff_proof.
Print Assumptions coeval_tables_no_require_proof.
Print Assumptions coeval_tables_ok_iff_proof.
Print Assumptions coeval_tables_schema_proof.
Print Assumptions coeval_tables_gen_rows_proof.
