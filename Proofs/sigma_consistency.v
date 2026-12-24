(* Proofs for piece sigma-consistency. Statements: Spec/sigma_consistency.v
  . For each proposition <thm> of the spec, a term <thm>_proof: <thm>.
   Every proof is by case analysis on the steps of sigma_consistency;
   nothing is assumed. *)

From Stdlib Require Import List Bool ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_talg Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_consistency.
From CqlCoq Require Spec.sigma_tables Spec.base_talg_simplify
  Spec.base_consistency.

Set Warnings "-register-all".

(* Split every match of the goal and the hypotheses, keeping equations. *)
Ltac sc_split :=
  repeat match goal with
  | H : context [match ?x with _ => _ end] |- _ =>
      let E := fresh "E" in destruct x eqn:E
  | |- context [match ?x with _ => _ end] =>
      let E := fresh "E" in destruct x eqn:E
  | H : context [if ?x then _ else _] |- _ =>
      let E := fresh "E" in destruct x eqn:E
  | |- context [if ?x then _ else _] =>
      let E := fresh "E" in destruct x eqn:E
  end.

Ltac sc_unfold :=
  unfold sigma_consistency_default, sigma_consistency in *.

Lemma sc_check_refused {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    require fast ts (A A' : talg V Ty Sym Sk Att Obj) :
    Spec.base_consistency.consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec require fast ts A
    = Spec.base_consistency.cons_refused A'
    <-> require = true
        /\ Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec
             Att_eq_dec Sk_eq_dec Obj_eq_dec fast ts A = false
        /\ A' = A.
Proof.
  unfold Spec.base_consistency.consistency_check.
  destruct require, (Spec.base_consistency.talg_is_cons _ _ _ _ _ _ _ _ _);
    cbn; split; intro H.
  - discriminate H.
  - destruct H as [_ [Hc _]]. discriminate Hc.
  - injection H as <-. tauto.
  - destruct H as [_ [_ ->]]. reflexivity.
  - discriminate H.
  - destruct H as [Hr _]. discriminate Hr.
  - discriminate H.
  - destruct H as [Hr _]. discriminate Hr.
Qed.

Lemma sc_check_accepted {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    require fast ts (A : talg V Ty Sym Sk Att Obj) :
    Spec.base_consistency.consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec require fast ts A
    = Spec.base_consistency.cons_accepted
    <-> require = false
        \/ Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec
             Att_eq_dec Sk_eq_dec Obj_eq_dec fast ts A = true.
Proof.
  unfold Spec.base_consistency.consistency_check.
  destruct require, (Spec.base_consistency.talg_is_cons _ _ _ _ _ _ _ _ _);
    cbn; split; intro H; try discriminate H; try tauto.
  destruct H as [H|H]; discriminate H.
Qed.

Theorem sigma_consistency_refused_iff_proof : sigma_consistency_refused_iff.
Proof.
  unfold sigma_consistency_refused_iff. intros. sc_unfold. split.
  - intro H. sc_split; try discriminate H.
    injection H as <-.
    apply sc_check_refused in E2 as [Hr [Hc ->]].
    eexists; eexists; eexists; repeat split; eassumption || reflexivity.
  - intros [I' [o [R [H1 [H2 [H3 [H4 [H5 H6]]]]]]]].
    rewrite H1, H2, H3.
    rewrite (proj2 (sc_check_refused _ _ _ _ _ _ _ _ _ _ A)
               (conj H4 (conj H5 H6))).
    reflexivity.
Qed.

Theorem sigma_consistency_accepted_iff_proof : sigma_consistency_accepted_iff.
Proof.
  unfold sigma_consistency_accepted_iff. intros. sc_unfold. split.
  - intro H. sc_split; try discriminate H.
    injection H as <- <-.
    exists i. repeat split; try assumption.
    apply sc_check_accepted in E2. exact E2.
  - intros [I' [H1 [H2 [H3 H4]]]].
    rewrite H1, H2, H3.
    rewrite (proj2 (sc_check_accepted _ _ _ _ _ _ _ _ _ _) H4).
    reflexivity.
Qed.

Theorem sigma_consistency_not_required_proof : sigma_consistency_not_required.
Proof.
  unfold sigma_consistency_not_required. intros. sc_unfold.
  intro H. sc_split; try discriminate H.
  apply sc_check_refused in E2 as [Hr _]. discriminate Hr.
Qed.

Theorem sigma_consistency_stop_iff_proof : sigma_consistency_stop_iff.
Proof.
  unfold sigma_consistency_stop_iff. intros. cbv zeta. sc_unfold.
  repeat split.
  - intro H. sc_split; try discriminate H; reflexivity.
  - intro H. rewrite H. reflexivity.
  - intro H. sc_split; try discriminate H.
    injection H as <-. eexists; split; [reflexivity|assumption].
  - intros [I' [H1 H2]]. rewrite H1, H2. reflexivity.
  - intro H. sc_split; try discriminate H.
    injection H as <-. eexists; eexists; repeat split; eassumption.
  - intros [I' [o [H1 [H2 H3]]]]. rewrite H1, H2, H3. reflexivity.
Qed.

Theorem sigma_consistency_default_refuses_proof :
  sigma_consistency_default_refuses.
Proof.
  unfold sigma_consistency_default_refuses. intros until r.
  intros H1 H2 H3 Hin Hno. sc_unfold.
  rewrite H1, H2, H3.
  unfold Spec.base_consistency.consistency_check,
         Spec.base_consistency.require_consistency_default,
         Spec.base_consistency.fast_consistency_check_default,
         Spec.base_consistency.talg_is_cons.
  assert (Hf : Spec.base_consistency.has_free_type_algebra V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                 (sch_ts (map_dst M)) (Spec.base_talg_simplify.ts_talg R)
               = false).
  { destruct (Spec.base_consistency.has_free_type_algebra _ _ _ _ _ _ _ _)
      eqn:Ef; [|reflexivity].
    unfold Spec.base_consistency.has_free_type_algebra in Ef.
    rewrite forallb_forall in Ef.
    rewrite (Ef _ Hin) in Hno. discriminate Hno. }
  destruct (talg_eqs (Spec.base_talg_simplify.ts_talg R));
    destruct (Spec.base_typeside.ts_eqs (sch_ts (map_dst M)));
    rewrite Hf; reflexivity.
Qed.

Theorem sigma_consistency_stop_any_options_proof :
  sigma_consistency_stop_any_options.
Proof.
  unfold sigma_consistency_stop_any_options. intros. sc_unfold.
  destruct (Spec.base_talg_simplify.ts_inst_in_order order I); [|tauto].
  destruct (Spec.sigma_tables.sigma_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
    [|tauto].
  destruct (Spec.base_talg_simplify.talg_simplify _ _ _ _ _ _ _ _); [|tauto].
  split; intro H; sc_split; discriminate H.
Qed.

