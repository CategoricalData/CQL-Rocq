(* Proofs for piece rel-delta-query. Statements: Spec/rel_delta_query.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_saturate Spec.rel_query Spec.rel_delta_query.

(* The section variables of rdq_bind and rdq_map are implicit here. *)
Arguments Spec.rel_delta_query.rdq_bind
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A B} _ _.
Arguments Spec.rel_delta_query.rdq_map
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A B} _ _.

(* ------------------------------------------------------------------ *)
(* Helper lemmas about the error monad of rel_delta_query.             *)
(* ------------------------------------------------------------------ *)

Section Helpers.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type.

  Local Abbreviation RUN A :=
    (Spec.rel_delta_query.rdq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3
       Att3 Obj A).

  (* A bind gives an ok result only when both steps give one. *)
  Lemma bind_ok_inv {A B : Type} (r : RUN A) (f : A -> RUN B) (x : B) :
    Spec.rel_delta_query.rdq_bind r f = Spec.rel_delta_query.rdq_ok x ->
    exists a, r = Spec.rel_delta_query.rdq_ok a /\
              f a = Spec.rel_delta_query.rdq_ok x.
  Proof.
    intro H. destruct r as [a | w].
    - exists a. split; [reflexivity | exact H].
    - cbn [Spec.rel_delta_query.rdq_bind] in H. discriminate H.
  Qed.

  (* Mapping a step that pairs each input a with its result (a, p) keeps
     the keys: the ok result has exactly the inputs, in order. *)
  Lemma map_run_keys {A B : Type} (h : A -> RUN B) (l : list A)
      (bs : list (A * B)) :
    Spec.rel_delta_query.rdq_map
      (fun a => Spec.rel_delta_query.rdq_bind (h a)
                  (fun p => Spec.rel_delta_query.rdq_ok (a, p))) l
    = Spec.rel_delta_query.rdq_ok bs ->
    map fst bs = l.
  Proof.
    revert bs. induction l as [|a l IH]; intros bs H.
    - cbn [Spec.rel_delta_query.rdq_map] in H.
      injection H as <-. reflexivity.
    - cbn [Spec.rel_delta_query.rdq_map] in H.
      apply bind_ok_inv in H as [b [Hb H]].
      apply bind_ok_inv in Hb as [p [_ Hp]].
      injection Hp as <-.
      apply bind_ok_inv in H as [bs' [Hbs' H]].
      specialize (IH _ Hbs').
      cbn in H. injection H as <-.
      cbn [map fst]. f_equal. exact IH.
  Qed.

End Helpers.

(* Dropping the first component of each pair keeps the keys. *)
Lemma map_fst_snd_pair {K X Y : Type} (bs : list (K * (X * Y))) :
  map fst (map (fun p => (fst p, snd (snd p))) bs) = map fst bs.
Proof.
  induction bs as [|[k [x y]] bs IH].
  - reflexivity.
  - cbn [map fst]. f_equal. exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Proofs of the two propositions.                                     *)
(* ------------------------------------------------------------------ *)

Lemma rel_delta_query_refuses_target_fks_proof :
  Spec.rel_delta_query.rel_delta_query_refuses_target_fks.
Proof.
  unfold Spec.rel_delta_query.rel_delta_query_refuses_target_fks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y F Q R Hfk Heq.
  unfold Spec.rel_delta_query.rel_delta_query in Heq.
  apply bind_ok_inv in Heq as [bs [_ Heq]].
  cbn beta in Heq.
  apply bind_ok_inv in Heq as [atts [_ Heq]].
  cbn beta in Heq.
  destruct (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) as [|f fs] eqn:E.
  - exfalso. exact (Hfk eq_refl).
  - try rewrite E in Heq. cbn in Heq. discriminate Heq.
Qed.

Lemma rel_delta_query_shape_proof : Spec.rel_delta_query.rel_delta_query_shape.
Proof.
  unfold Spec.rel_delta_query.rel_delta_query_shape.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y F Q R Heq.
  unfold Spec.rel_delta_query.rel_delta_query in Heq.
  apply bind_ok_inv in Heq as [bs [Hbs Heq]].
  cbn beta in Heq.
  apply bind_ok_inv in Heq as [atts [_ Heq]].
  cbn beta in Heq.
  destruct (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) as [|f fs] eqn:E.
  - try rewrite E in Heq. cbn in Heq. injection Heq as HR. subst R.
    unfold Spec.rel_delta_query.rdq_entities in Hbs.
    apply map_run_keys in Hbs.
    split; [reflexivity |].
    split; [reflexivity |].
    split.
    + cbn [Spec.rel_query.q_ens]. rewrite map_fst_snd_pair. exact Hbs.
    + reflexivity.
  - try rewrite E in Heq. cbn in Heq. discriminate Heq.
Qed.
