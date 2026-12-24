(* Helpers for piece sigma-types-commute (partial; see the hand-back note).
   Proved, closed under the global context:
     nf_subst_eq     substituting two terms with the same talg_nf into a
                     term whose only variable is y gives the same talg_nf;
     trans_x_subst_ok  ta_ok results transfer, on type-shaped terms.
   NOT done: sigma_types_commute_proof (see the hand-back for the two
   missing facts). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Proofs.base_term Proofs.sigma_types_iff_base.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Helpers.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma nf_subst_eq (y : V) (q1 q2 : tm) :
    talg_nf Fk_eq_dec Gen_eq_dec T q1 = talg_nf Fk_eq_dec Gen_eq_dec T q2 ->
    forall t, only_var y t ->
      talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q1 t)
      = talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q2 t).
  Proof.
    intros Hq t Hov. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty];
      inversion Hov; subst; simpl.
    - destruct (V_eq_dec x x) as [_|n]; [exact Hq | contradiction].
    - reflexivity.
    - reflexivity.
    - rewrite (IH ltac:(assumption)). reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (* Type-shaped: no bare variable, foreign key or generator at a type
     position. *)
  Inductive tyshape : tm -> Prop :=
  | ts_sym f args : Forall tyshape args -> tyshape (t_sym f args)
  | ts_att a arg : tyshape (t_att a arg)
  | ts_sk s : tyshape (t_sk s)
  | ts_obj o ty : tyshape (t_obj o ty).

  Lemma trans_xs_ok (q1 q2 : tm) (y : V) :
    talg_nf Fk_eq_dec Gen_eq_dec T q1 = talg_nf Fk_eq_dec Gen_eq_dec T q2 ->
    forall l, Forall (fun t => only_var y t -> tyshape t -> forall w,
        trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q1 t) = ta_ok w ->
        trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q2 t) = ta_ok w) l ->
      Forall (only_var y) l -> Forall tyshape l -> forall ws,
      trans_xs Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec y q1) l) = ta_ok ws ->
      trans_xs Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec y q2) l) = ta_ok ws.
  Proof.
    intros Hq l HF. induction HF as [|a l Ha HF IH]; intros Ho Hs ws Hr;
      [exact Hr|].
    inversion Ho; subst. inversion Hs; subst. cbn [map trans_xs] in *.
    revert Hr.
    case_eq (trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q1 a));
      [intros a' E1|intros w E1]; [|discriminate].
    rewrite (Ha ltac:(assumption) ltac:(assumption) _ E1).
    case_eq (trans_xs Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec y q1) l));
      [intros l' E2|intros w E2]; [|discriminate].
    rewrite (IH ltac:(assumption) ltac:(assumption) _ E2). exact (fun h => h).
  Qed.

  Lemma trans_x_subst_ok (y : V) (q1 q2 : tm) :
    talg_nf Fk_eq_dec Gen_eq_dec T q1 = talg_nf Fk_eq_dec Gen_eq_dec T q2 ->
    forall t, only_var y t -> tyshape t -> forall w,
      trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q1 t) = ta_ok w ->
      trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q2 t) = ta_ok w.
  Proof.
    intro Hq.
    apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => only_var y t -> tyshape t -> forall w,
        trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q1 t) = ta_ok w ->
        trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q2 t) = ta_ok w)).
    - intros x _ H. inversion H.
    - intros f args IH Ho Hs w. inversion Ho; subst. inversion Hs; subst.
      cbn [subst1]. rewrite !trans_x_sym.
      destruct (trans_xs Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec y q1) args)) as [l|w0] eqn:E;
        [|discriminate].
      rewrite (trans_xs_ok q1 q2 y Hq args IH ltac:(assumption)
        ltac:(assumption) _ E). exact (fun h => h).
    - intros a arg IH Ho _ w. inversion Ho; subst. cbn [subst1 trans_x].
      rewrite (nf_subst_eq y q1 q2 Hq arg ltac:(assumption)).
      destruct (talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec y q2 arg));
        [exact (fun h => h)|discriminate].
    - intros k arg IH _ H. inversion H.
    - intros g0 _ H. inversion H.
    - intros s _ _ w. exact (fun h => h).
    - intros o ty _ _ w. exact (fun h => h).
  Qed.
End Helpers.

Print Assumptions trans_x_subst_ok.
