(* Piece sigma-types-commute: term-level glue (substitution and lifts). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_collage Spec.base_talg
  Spec.base_translate Proofs.base_term Proofs.sigma_types_iff_base.
Set Warnings "-register-all".

Section Glue.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

  Lemma map_ext_Forall' {A B : Type} (f h : A -> B) (l : list A) :
    Forall (fun x => f x = h x) l -> map f l = map h l.
  Proof.
    intro H. induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn [map]. rewrite Ha, IH. reflexivity.
  Qed.

  (* Lifting a lifted schema term again is lifting it once. *)
  Lemma col_sch_lift_sch_term_lift :
    forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
      col_sch_lift (Gen := Gen) (Sk := Sk)
        (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t)
      = sch_term_lift (Gen := Gen) (Sk := Sk) t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj).
    - reflexivity.
    - intros f args IH. cbn [sch_term_lift col_sch_lift]. f_equal.
      rewrite map_map. apply map_ext_Forall'. exact IH.
    - intros a arg IH. cbn [sch_term_lift col_sch_lift]. rewrite IH. reflexivity.
    - intros k arg IH. cbn [sch_term_lift col_sch_lift]. rewrite IH. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - reflexivity.
  Qed.

  (* col_sch_lift commutes with term_subst1. *)
  Lemma col_sch_lift_subst (x : V) (r : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
    forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
      col_sch_lift (Gen := Gen) (Sk := Sk) (term_subst1 V_eq_dec x r t)
      = term_subst1 V_eq_dec x (col_sch_lift (Gen := Gen) (Sk := Sk) r)
          (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj).
    - intros y. cbn [term_subst1 col_sch_lift].
      destruct (V_eq_dec x y); reflexivity.
    - intros f args IH. cbn [term_subst1 col_sch_lift]. f_equal.
      rewrite !map_map. apply map_ext_Forall'. exact IH.
    - intros a arg IH. cbn [term_subst1 col_sch_lift]. rewrite IH. reflexivity.
    - intros k arg IH. cbn [term_subst1 col_sch_lift]. rewrite IH. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - reflexivity.
  Qed.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* term_subst1 and subst1 are the same substitution. *)
  Lemma term_subst1_subst1 (x : V) (r : tm) :
    forall t, term_subst1 V_eq_dec x r t = subst1 V_eq_dec x r t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
             (fun t => term_subst1 V_eq_dec x r t = subst1 V_eq_dec x r t)).
    - intros y. cbn [term_subst1 subst1].
      destruct (V_eq_dec x y) as [E1|n1]; destruct (V_eq_dec y x) as [E2|n2];
        try reflexivity; subst; contradiction.
    - intros f args IH. cbn [term_subst1 subst1]. f_equal.
      apply map_ext_Forall'. exact IH.
    - intros a arg IH. cbn [term_subst1 subst1]. rewrite IH. reflexivity.
    - intros k arg IH. cbn [term_subst1 subst1]. rewrite IH. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (* Substituting into a term whose only variable is x: an outer
     substitution goes into the substituted term. *)
  Lemma subst1_term_subst1 (v x : V) (q r : tm) :
    forall t, only_var x t ->
      subst1 V_eq_dec v q (term_subst1 V_eq_dec x r t)
      = term_subst1 V_eq_dec x (subst1 V_eq_dec v q r) t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => only_var x t ->
        subst1 V_eq_dec v q (term_subst1 V_eq_dec x r t)
        = term_subst1 V_eq_dec x (subst1 V_eq_dec v q r) t)).
    - intros y Ho. inversion Ho; subst. cbn [term_subst1].
      destruct (V_eq_dec _ _) as [_|n]; [reflexivity|contradiction].
    - intros f args IH Ho. inversion Ho; subst. cbn [term_subst1 subst1]. f_equal.
      rewrite map_map. clear Ho.
      match goal with H : Forall (only_var _) args |- _ => revert H end.
      induction IH as [|a l Ha _ IHl]; intros Hl; [reflexivity|].
      inversion Hl; subst. cbn [map]. rewrite (Ha ltac:(assumption)), IHl
        by assumption. reflexivity.
    - intros a arg IH Ho. inversion Ho; subst. cbn [term_subst1 subst1].
      rewrite IH by assumption. reflexivity.
    - intros k arg IH Ho. inversion Ho; subst. cbn [term_subst1 subst1].
      rewrite IH by assumption. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.
End Glue.
