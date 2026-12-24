(* Proofs for piece base-decide-monoidal. Statements: Spec/base_decide_monoidal.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   All four are proved: monoidal_refuses_iff, monoidal_question_not_monoidal,
   monoidal_fuel_monotone, monoidal_decider_right.
   monoidal_decider_right uses the helper files base_decide_monoidal_srs.v (string
   rewriting, Newman), base_decide_monoidal_rw.v (completion, critical pairs) and
   base_decide_monoidal_sem.v (both soundness directions; final lemma mq_right). *)

From Stdlib Require Import List String Bool PeanoNat Lia.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_monoidal.
From CqlCoq Require Import Proofs.base_decide_monoidal_sem.
Import ListNotations.

(* A word of terms does not depend on the prefix in whether it exists:
   a head of two or more arguments makes both None, whatever the prefix. *)
Lemma mn_word_of_pre_indep {V Ty En Sym Fk Att Gen Sk Obj : Type} :
  forall (t : term V Ty Sym Fk Att Gen Sk Obj)
         (pre : list (mletter Ty En Sym Fk Att Gen Sk Obj)),
    mn_word_of pre t = None <-> mn_word_of (En := En) [] t = None.
Proof.
  fix IH 1.
  intros t pre.
  destruct t as [x | f args | a u | k u | g | s | o ty].
  - cbn. split; congruence.
  - destruct args as [| u [| u2 rest]].
    + cbn. split; congruence.
    + pose proof (IH u pre) as H.
      cbn. revert H.
      destruct (mn_word_of pre u) as [w1 |] eqn:E1;
        destruct (mn_word_of (En := En) [] u) as [w2 |] eqn:E2;
      intros H; cbn;
        first [ split; congruence
              | (destruct H as [H1 H2]; pose proof (H2 eq_refl) as H3; discriminate H3)
              | (destruct H as [H1 H2]; pose proof (H1 eq_refl) as H3; discriminate H3) ].
    + cbn. split; congruence.
  - pose proof (IH u pre) as H.
    cbn. revert H.
    destruct (mn_word_of pre u) as [w1 |] eqn:E1;
      destruct (mn_word_of (En := En) [] u) as [w2 |] eqn:E2;
    intros H; cbn;
      first [ split; congruence
            | (destruct H as [H1 H2]; pose proof (H2 eq_refl) as H3; discriminate H3)
            | (destruct H as [H1 H2]; pose proof (H1 eq_refl) as H3; discriminate H3) ].
  - pose proof (IH u pre) as H.
    cbn. revert H.
    destruct (mn_word_of pre u) as [w1 |] eqn:E1;
      destruct (mn_word_of (En := En) [] u) as [w2 |] eqn:E2;
    intros H; cbn;
      first [ split; congruence
            | (destruct H as [H1 H2]; pose proof (H2 eq_refl) as H3; discriminate H3)
            | (destruct H as [H1 H2]; pose proof (H1 eq_refl) as H3; discriminate H3) ].
  - cbn. split; congruence.
  - cbn. split; congruence.
  - cbn. split; congruence.
Qed.

Lemma mn_unary_none {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (t : term V Ty Sym Fk Att Gen Sk Obj) :
  mn_unary (En := En) t = false -> mn_word_of (En := En) [] t = None.
Proof.
  unfold mn_unary. intro H.
  destruct (mn_word_of (En := En) [] t) as [w |] eqn:E.
  - cbn in H. discriminate H.
  - reflexivity.
Qed.

Lemma monoidal_refuses_iff_proof : monoidal_refuses_iff.
Proof.
  unfold monoidal_refuses_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th.
  unfold monoidal_decider.
  cbv beta.
  destruct (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th) eqn:Hc;
  destruct (mn_theory_monoidal th) eqn:Hm; cbn.
  - split.
    + intros [why H]. discriminate H.
    + intros [H | H]; discriminate H.
  - split.
    + intros _. right. reflexivity.
    + intros _. eexists. reflexivity.
  - split.
    + intros _. left. reflexivity.
    + intros _. eexists. reflexivity.
  - split.
    + intros _. left. reflexivity.
    + intros _. eexists. reflexivity.
Qed.

Lemma monoidal_question_not_monoidal_proof : monoidal_question_not_monoidal.
Proof.
  unfold monoidal_question_not_monoidal.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th c lhs rhs Hn.
  unfold decide, ask, monoidal_decider.
  cbv beta.
  destruct (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th) eqn:Hc.
  - destruct (mn_theory_monoidal th) eqn:Hm.
    + cbn.
      unfold mn_question.
      cbv beta iota.
      destruct (Nat.ltb 1 (List.length c)) eqn:Hl.
      * eexists. reflexivity.
      * assert (Hnl : ~ 1 < List.length c).
        { intro H. apply Nat.ltb_lt in H. congruence. }
        assert (Hbad : mn_word_of (mn_prefix c) lhs = None
                       \/ mn_word_of (mn_prefix c) rhs = None).
        { destruct Hn as [H | [H | H]].
          - contradiction.
          - left. apply (proj2 (mn_word_of_pre_indep lhs (mn_prefix c))).
            apply mn_unary_none. exact H.
          - right. apply (proj2 (mn_word_of_pre_indep rhs (mn_prefix c))).
            apply mn_unary_none. exact H. }
        destruct (mn_word_of (mn_prefix c) lhs) as [u |] eqn:El;
          destruct (mn_word_of (mn_prefix c) rhs) as [w |] eqn:Er.
        -- exfalso. destruct Hbad as [H | H]; congruence.
        -- eexists. cbn. reflexivity.
        -- eexists. cbn. reflexivity.
        -- eexists. cbn. reflexivity.
    + eexists. cbn. reflexivity.
  - cbn. eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Step-limit offset lemmas (for monoidal_fuel_monotone).             *)
(* ------------------------------------------------------------------ *)

Section Offsets.
  Variables Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation NF := (mn_nf Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                              Obj_eq_dec En_eq_dec).
  Local Abbreviation REW := (mn_rewrite1 Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                                     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                                     Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma nf_zero : forall R w, NF 0 R w = match REW R w with
                                       | None => Some (w, 0)
                                       | Some _ => None end.
  Proof. intros R w. reflexivity. Qed.

  Lemma nf_step : forall f R w, NF (Datatypes.S f) R w = match REW R w with
                                       | None => Some (w, Datatypes.S f)
                                       | Some w1 => NF f R w1 end.
  Proof. intros f R w. reflexivity. Qed.

  Lemma nf_none : forall d R w, REW R w = None -> NF d R w = Some (w, d).
  Proof.
    intros d R w H. destruct d as [|d].
    - rewrite nf_zero, H. reflexivity.
    - rewrite nf_step, H. reflexivity.
  Qed.

  Lemma nf_offset : forall f R w w' g d,
    NF f R w = Some (w', g) -> NF (f + d) R w = Some (w', g + d).
  Proof.
    induction f as [|f IH]; intros R w w' g d H.
    - rewrite nf_zero in H. rewrite Nat.add_0_l.
      destruct (REW R w) as [w1|] eqn:E.
      + cbn in H. discriminate H.
      + cbn in H. injection H as <- <-.
        rewrite Nat.add_0_l. exact (nf_none d R w E).
    - rewrite nf_step in H. rewrite Nat.add_succ_l. rewrite nf_step.
      destruct (REW R w) as [w1|] eqn:E.
      + cbn in H |- *. exact (IH R w1 w' g d H).
      + cbn in H |- *. injection H as <- <-. reflexivity.
  Qed.

  Lemma aj_offset : forall cps f R d,
    mn_all_join Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec R f cps
      = Some true ->
    mn_all_join Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec R (f + d) cps
      = Some true.
  Proof.
    induction cps as [|[u v] cps IH]; intros f R d H.
    - cbn in H |- *. exact H.
    - cbn [mn_all_join] in H |- *.
      destruct (NF f R u) as [[u' f1]|] eqn:E1; try (cbn in H; discriminate H).
      rewrite (nf_offset f R u u' f1 d E1). cbn in H |- *.
      destruct (NF f1 R v) as [[v' f2]|] eqn:E2; try (cbn in H; discriminate H).
      rewrite (nf_offset f1 R v v' f2 d E2). cbn in H |- *.
      match goal with
      | |- context [if ?b then _ else _] => destruct b eqn:Eb
      end.
      + cbn in H |- *. exact (IH f2 R d H).
      + cbn in H. discriminate H.
  Qed.

  Local Abbreviation NR := (mn_new_rules Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                           Obj_eq_dec En_eq_dec).

  Lemma nr_offset : forall cps al R f acc d acc' g,
    NR al R f cps acc = Some (acc', g) -> NR al R (f + d) cps acc = Some (acc', g + d).
  Proof.
    induction cps as [|[u v] cps IH]; intros al R f acc d acc' g H.
    - cbn in H |- *. injection H as <- <-. reflexivity.
    - cbn [mn_new_rules] in H |- *.
      destruct (NF f R u) as [[u' f1]|] eqn:E1; try (cbn in H; discriminate H).
      rewrite (nf_offset f R u u' f1 d E1). cbn in H |- *.
      destruct (NF f1 R v) as [[v' f2]|] eqn:E2; try (cbn in H; discriminate H).
      rewrite (nf_offset f1 R v v' f2 d E2). cbn in H |- *.
      match goal with
      | |- context [match ?e with None => _ | Some _ => _ end] => destruct e eqn:Eo
      end.
      + cbn in H |- *. exact (IH _ _ _ _ _ _ _ H).
      + cbn in H |- *. exact (IH _ _ _ _ _ _ _ H).
  Qed.

End Offsets.

(* ------------------------------------------------------------------ *)
(* Fuel monotonicity.                                                  *)
(* ------------------------------------------------------------------ *)

Section Mono.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation NF := (mn_nf Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                              Obj_eq_dec En_eq_dec).
  Local Abbreviation NR := (mn_new_rules Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                           Obj_eq_dec En_eq_dec).
  Local Abbreviation CG := (mn_complete_go Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                           Obj_eq_dec En_eq_dec).

  Lemma cg_offset : forall n al f R d R' g,
    CG n al f R = Some (R', g) -> CG (n + d) al (f + d) R = Some (R', g + d).
  Proof.
    induction n as [|n IH]; intros al f R d R' g H.
    - cbn in H. discriminate H.
    - destruct f as [|f]; [cbn in H; discriminate H|].
      rewrite Nat.add_succ_l. rewrite Nat.add_succ_l.
      cbn [mn_complete_go] in H |- *.
      destruct (NR al R f (mn_critical_pairs Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En_eq_dec R) []) as [[N f']|] eqn:E; [|discriminate H].
      rewrite (@nr_offset Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ _ d _ _ E).
      destruct N as [|n0 N'].
      + injection H as <- <-. reflexivity.
      + exact (IH _ _ _ _ _ _ H).
  Qed.

  Local Abbreviation MQ := (mn_question V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma mq_offset : forall th fuel d c lhs rhs,
    answer_decided (MQ th fuel c lhs rhs) = true ->
    MQ th (fuel + d) c lhs rhs = MQ th fuel c lhs rhs.
  Proof.
    intros th fuel d c lhs rhs.
    unfold mn_question.
    cbv beta.
    revert d.
    intro d.
    Ltac dstep :=
      match goal with
      | |- answer_decided (if ?e then _ else _) = true -> _ => destruct e
      | |- answer_decided (match ?e with _ => _ end) = true -> _ => destruct e
      end;
      try (let H := fresh "Hx" in intro H; cbn in H; discriminate H).
    dstep. dstep. dstep. dstep. dstep. dstep. dstep. dstep.
    unfold mn_complete.
    destruct (CG fuel l1 fuel l2) as [[R f1]|] eqn:E1.
    2:{ intro Hx; cbn in Hx; discriminate Hx. }
    rewrite (cg_offset _ _ _ _ d _ _ E1).
    destruct (NF f1 R l) as [[u' f2]|] eqn:E2.
    2:{ intro Hx; cbn in Hx; discriminate Hx. }
    rewrite (@nf_offset Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ _ d E2).
    destruct (NF f2 R l0) as [[w' f3]|] eqn:E3.
    2:{ intro Hx; cbn in Hx; discriminate Hx. }
    rewrite (@nf_offset Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ _ d E3).
    destruct (mn_word_eqb Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec u' w').
    { intros _. reflexivity. }
    unfold mn_check.
    destruct (forallb _ R).
    2:{ intro Hx; cbn in Hx; discriminate Hx. }
    destruct (mn_all_join Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec R f3 (mn_critical_pairs Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec R)) as [[|]|] eqn:E4;
      try (intro Hx; cbn in Hx; discriminate Hx).
    rewrite (@aj_offset Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ d E4).
    intros _. reflexivity.
  Qed.
End Mono.

Lemma monoidal_fuel_monotone_proof : monoidal_fuel_monotone.
Proof.
  unfold monoidal_fuel_monotone.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel fuel' th c lhs rhs Hle H.
  assert (Hd : fuel' = fuel + (fuel' - fuel)) by lia.
  rewrite Hd. clear Hd.
  generalize (fuel' - fuel) as d. intro d.
  unfold decide, ask, monoidal_decider in H |- *.
  cbv beta in H |- *.
  destruct (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th);
    [|cbn in H; discriminate H].
  destruct (mn_theory_monoidal th); [|cbn in H; discriminate H].
  cbn in H |- *.
  exact (mq_offset _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th fuel d c lhs rhs H).
Qed.

Lemma monoidal_decider_right_proof : monoidal_decider_right.
Proof.
  unfold monoidal_decider_right, decider_right.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th q Hb.
  unfold monoidal_decider in Hb.
  destruct (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th) eqn:Hok;
    [|cbn in Hb; discriminate Hb].
  destruct (mn_theory_monoidal th) eqn:Hmon; [|cbn in Hb; discriminate Hb].
  cbn in Hb. injection Hb as <-.
  eapply mq_right; eassumption.
Qed.

