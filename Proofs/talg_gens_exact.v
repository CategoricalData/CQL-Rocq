From Stdlib Require Import List.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_collage
  Spec.base_saturate Spec.base_term_type Spec.base_talg Spec.talg_gens_exact.
Import ListNotations.
Set Warnings "-register-all".

Lemma tge_fk_lookup {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (first_keys K_eq_dec l) -> key_lookup K_eq_dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [intros []|].
  intros [H|H].
  - inversion H; subst. destruct (K_eq_dec k k) as [_|n]; [reflexivity|contradiction].
  - apply filter_In in H as [H1 H2].
    destruct (K_eq_dec (fst (k, v)) k0) as [|n]; simpl in *; [discriminate|].
    destruct (K_eq_dec k k0) as [|n']; [contradiction|]. apply IH, H1.
Qed.

Lemma tge_assoc {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) :
  In k (map fst l) -> exists v, assoc_lookup K_eq_dec k l = Some v /\ In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [intros []|].
  intros [H|H].
  - subst. destruct (K_eq_dec k k) as [_|n]; [|contradiction].
    eexists; split; [reflexivity|left; reflexivity].
  - destruct (K_eq_dec k k0) as [e|n].
    + subst. eexists; split; [reflexivity|left; reflexivity].
    + destruct (IH H) as [v [E I]]. exists v; split; [exact E|right; exact I].
Qed.

Lemma tge_gens_declared {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) g ty :
  In (g, ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  talg_gen_declared En_eq_dec Att_eq_dec Sk_eq_dec sc C T g ty.
Proof.
  unfold talg_gens. intro H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as [[s t] [E I]]. simpl in E. inversion E; subst.
    simpl. split; [exact I|]. eapply tge_fk_lookup, I.
  - apply in_flat_map in H as [en [Hen H]].
    apply in_flat_map in H as [x [Hx H]].
    apply in_map_iff in H as [[a t] [E I]]. simpl in E. inversion E; subst.
    unfold atts_from in I. apply in_map_iff in I as [[a' [en' t']] [E2 I2]].
    simpl in E2. inversion E2; subst.
    apply filter_In in I2 as [I3 I4]. simpl in I4.
    destruct (En_eq_dec en' en) as [->|]; [|discriminate].
    simpl. exists en. repeat split; try assumption. eapply tge_fk_lookup, I3.
Qed.

Theorem talg_of_gens_exact_proof : talg_of_gens_exact.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T A H.
  assert (HA : talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T).
  { unfold talg_of in H.
    destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)); [|discriminate].
    destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs sc)); [|discriminate].
    inversion H; subst. reflexivity. }
  rewrite HA. split.
  - intros g ty I. apply tge_gens_declared, I.
  - intros g I. destruct (tge_assoc (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) (talg_sks A) g) as [ty [E I2]].
    + rewrite HA; exact I.
    + exists ty. rewrite HA in E, I2. split; [exact E|]. apply tge_gens_declared, I2.
Qed.

Print Assumptions talg_of_gens_exact_proof.
