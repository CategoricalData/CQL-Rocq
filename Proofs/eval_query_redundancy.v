(* Proofs for piece eval-query-redundancy (statement in Spec/eval_query_redundancy.v).
   Helper lemmas: the two fuel-indexed loops of Spec are monotone in the step
   limit once the limit did not run out. *)

From Stdlib Require Import List Bool Lia.
From CqlCoq Require Import Spec.eval_query_redundancy.
Import ListNotations.

Section FuelMono.

  Context {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation LOOP_SK :=
    (qr_loop_sk V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation LOOP_GEN :=
    (qr_loop_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec).

  (* Unfolding equations, by computation on the fuel. *)
  Lemma sk_unfold_O : forall Q : QRY,
    LOOP_SK 0 Q =
    match qr_find En2_eq_dec (qr_sk_cand V_eq_dec) [] (Spec.rel_query.q_ens Q)
    with
    | None => inl Q
    | Some _ => inr qr_out_of_steps
    end.
  Proof. intros Q. cbn [qr_loop_sk]. destruct (qr_find En2_eq_dec (qr_sk_cand V_eq_dec) []
    (Spec.rel_query.q_ens Q)) as [[[v e] t]|]; reflexivity. Qed.

  Lemma sk_unfold_S : forall (n : nat) (Q : QRY),
    LOOP_SK (S n) Q =
    match qr_find En2_eq_dec (qr_sk_cand V_eq_dec) [] (Spec.rel_query.q_ens Q)
    with
    | None => inl Q
    | Some (v, e, t) =>
        match qr_elim V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec v e t Q
        with
        | inl Q' => LOOP_SK n Q'
        | inr err => inr err
        end
    end.
  Proof. intros n Q. cbn [qr_loop_sk]. destruct (qr_find En2_eq_dec (qr_sk_cand V_eq_dec) []
    (Spec.rel_query.q_ens Q)) as [[[v e] t]|]; reflexivity. Qed.

  Lemma sk_mono : forall n m (Q : QRY) (r : sum QRY (qr_error Fk2 Att2)),
    n <= m ->
    LOOP_SK n Q = r ->
    r <> inr qr_out_of_steps ->
    LOOP_SK m Q = r.
  Proof.
    induction n as [|n IH]; intros m Q r Hle Heq Hne.
    - rewrite sk_unfold_O in Heq.
      destruct (qr_find En2_eq_dec (qr_sk_cand V_eq_dec) []
                  (Spec.rel_query.q_ens Q)) as [[[v e] t]|] eqn:Hf.
      + exfalso. apply Hne. rewrite <- Heq. reflexivity.
      + destruct m; [rewrite sk_unfold_O | rewrite sk_unfold_S]; rewrite Hf;
          rewrite <- Heq; reflexivity.
    - destruct m as [|m]; [lia|].
      rewrite sk_unfold_S in Heq |- *.
      destruct (qr_find En2_eq_dec (qr_sk_cand V_eq_dec) []
                  (Spec.rel_query.q_ens Q)) as [[[v e] t]|] eqn:Hf.
      + destruct (qr_elim V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                    Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec v e t Q)
          as [Q'|err] eqn:He.
        * exact (IH m Q' r (le_S_n _ _ Hle) Heq Hne).
        * subst r. reflexivity.
      + subst r. reflexivity.
  Qed.

  Lemma gen_unfold_O : forall Q : QRY,
    LOOP_GEN 0 Q =
    match qr_find En2_eq_dec (qr_gen_cand V_eq_dec) [] (Spec.rel_query.q_ens Q)
    with
    | None => LOOP_SK 0 Q
    | Some _ => inr qr_out_of_steps
    end.
  Proof. intros Q. cbn [qr_loop_gen]. destruct (qr_find En2_eq_dec (qr_gen_cand V_eq_dec) []
    (Spec.rel_query.q_ens Q)) as [[[v e] t]|]; reflexivity. Qed.

  Lemma gen_unfold_S : forall (n : nat) (Q : QRY),
    LOOP_GEN (S n) Q =
    match qr_find En2_eq_dec (qr_gen_cand V_eq_dec) [] (Spec.rel_query.q_ens Q)
    with
    | None => LOOP_SK (S n) Q
    | Some (v, e, t) =>
        match qr_elim V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec v e t Q
        with
        | inl Q' => LOOP_GEN n Q'
        | inr err => inr err
        end
    end.
  Proof. intros n Q. cbn [qr_loop_gen]. destruct (qr_find En2_eq_dec (qr_gen_cand V_eq_dec) []
    (Spec.rel_query.q_ens Q)) as [[[v e] t]|]; reflexivity. Qed.

  (* When no entity-sorted candidate is left, the first loop is the second. *)
  Lemma gen_none : forall (m : nat) (Q : QRY),
    qr_find En2_eq_dec (qr_gen_cand V_eq_dec) [] (Spec.rel_query.q_ens Q) = None ->
    LOOP_GEN m Q = LOOP_SK m Q.
  Proof.
    intros m Q H. destruct m; [rewrite gen_unfold_O | rewrite gen_unfold_S];
      rewrite H; reflexivity.
  Qed.

  Lemma gen_mono : forall n m (Q : QRY) (r : sum QRY (qr_error Fk2 Att2)),
    n <= m ->
    LOOP_GEN n Q = r ->
    r <> inr qr_out_of_steps ->
    LOOP_GEN m Q = r.
  Proof.
    induction n as [|n IH]; intros m Q r Hle Heq Hne.
    - rewrite gen_unfold_O in Heq.
      destruct (qr_find En2_eq_dec (qr_gen_cand V_eq_dec) []
                  (Spec.rel_query.q_ens Q)) as [[[v e] t]|] eqn:Hf.
      + exfalso. apply Hne. rewrite <- Heq. reflexivity.
      + rewrite gen_none; [|exact Hf].
        exact (sk_mono 0 m Q r Hle Heq Hne).
    - destruct m as [|m]; [lia|].
      rewrite gen_unfold_S in Heq |- *.
      destruct (qr_find En2_eq_dec (qr_gen_cand V_eq_dec) []
                  (Spec.rel_query.q_ens Q)) as [[[v e] t]|] eqn:Hf.
      + destruct (qr_elim V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                    Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec v e t Q)
          as [Q'|err] eqn:He.
        * exact (IH m Q' r (le_S_n _ _ Hle) Heq Hne).
        * subst r. reflexivity.
      + exact (sk_mono (S n) (S m) Q r Hle Heq Hne).
  Qed.

End FuelMono.

Lemma q_remove_redundant_vars_fuel_mono_proof :
  q_remove_redundant_vars_fuel_mono.
Proof.
  unfold q_remove_redundant_vars_fuel_mono.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec n m Q r
    Hle Heq Hne.
  unfold q_remove_redundant_vars in Heq |- *.
  exact (gen_mono V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec n m Q r Hle Heq Hne).
Qed.
