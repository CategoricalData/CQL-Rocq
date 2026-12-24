(* Piece sigma-types-commute: the shape of attribute image terms
   (att_shape of sigma_types_commute_reduce), from map_wf. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_translate Spec.base_mapping_check
  Proofs.base_term Proofs.sigma_types_iff_base Proofs.sigma_types_commute_helpers.
Set Warnings "-register-all".

(* A term of a type sort, in a context with no type-sorted variable, is
   type-shaped. *)
Lemma tyshape_of_has_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
      (obj_test : Cls -> Obj -> obj_verdict)
      (D : term_decls Ty En Sym Fk Att Gen Sk Cls) (ce : list (V * En)) :
  forall (t : term V Ty Sym Fk Att Gen Sk Obj) ty,
    has_sort obj_test D [] ce t (s_ty ty) -> tyshape t.
Proof.
  intro t.
  apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
           (fun t => forall ty, has_sort obj_test D [] ce t (s_ty ty) -> tyshape t)).
  - intros x ty H. inversion H; subst.
    exfalso. eapply maps_to_nil. eassumption.
  - intros f args IH ty H. inversion H; subst. constructor.
    match goal with H2 : Forall2 _ args ?d |- _ => clear -IH H2; revert d H2 end.
    induction IH as [|a l Ha Hl IHl]; intros dom H2; constructor.
    + inversion H2; subst. eapply Ha. eassumption.
    + inversion H2; subst. eapply IHl. eassumption.
  - intros a arg _ ty H. constructor.
  - intros k arg _ ty H. inversion H.
  - intros g0 ty H. inversion H.
  - intros s ty H. constructor.
  - intros o ty0 ty H. constructor.
Qed.

Section Lift.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.

  Lemma only_var_lift (y : V) :
    forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
      only_var y t -> only_var y (sch_term_lift (Gen := Gen) (Sk := Sk) t).
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => only_var y t -> only_var y (sch_term_lift (Gen := Gen) (Sk := Sk) t))).
    - intros x H. inversion H; subst. constructor.
    - intros f args IH H. inversion H; subst. cbn [sch_term_lift]. constructor.
      match goal with H2 : Forall (only_var y) args |- _ => clear H; revert H2 end.
      induction IH as [|a l Ha _ IHl]; intros H2; constructor.
      + inversion H2; subst. apply Ha. assumption.
      + inversion H2; subst. apply IHl. assumption.
    - intros a arg IH H. inversion H; subst. cbn [sch_term_lift]. constructor.
      apply IH. assumption.
    - intros k arg IH H. inversion H; subst. cbn [sch_term_lift]. constructor.
      apply IH. assumption.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o ty H. constructor.
  Qed.

  Lemma tyshape_lift :
    forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
      tyshape t -> tyshape (sch_term_lift (Gen := Gen) (Sk := Sk) t).
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => tyshape t -> tyshape (sch_term_lift (Gen := Gen) (Sk := Sk) t))).
    - intros x H. inversion H.
    - intros f args IH H. inversion H; subst. cbn [sch_term_lift]. constructor.
      match goal with H2 : Forall tyshape args |- _ => clear H; revert H2 end.
      induction IH as [|a l Ha _ IHl]; intros H2; constructor.
      + inversion H2; subst. apply Ha. assumption.
      + inversion H2; subst. apply IHl. assumption.
    - intros a arg _ H. cbn [sch_term_lift]. constructor.
    - intros k arg _ H. inversion H.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o ty H. constructor.
  Qed.
End Lift.

Lemma att_shape_of_wf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls Gen Sk : Type}
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
      (fk_var : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  map_wf java_tys obj_test fk_var M ->
  forall a img, map_att_img Att1_eq_dec M a = Some img ->
    only_var (ai_var img) (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))
    /\ tyshape (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img)).
Proof.
  intros Hwf a img Ha.
  destruct Hwf as [_ [_ [_ [_ [_ [Hatts _]]]]]].
  destruct (Hatts a img (assoc_lookup_in _ _ _ _ Ha)) as [en [ty [_ [_ Hhs]]]].
  unfold att_img_has_sort in Hhs. split.
  - apply only_var_lift. eapply only_var_of_has_sort. exact Hhs.
  - apply tyshape_lift. eapply tyshape_of_has_sort. exact Hhs.
Qed.
