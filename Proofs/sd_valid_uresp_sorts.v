(* Piece sd-valid: proofs of the steps
   sdvur_step_en_sort and sdvur_step_ty_sort of
   Proofs.sd_valid_uresp_iface. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_saturate_correct
  Spec.pi_inst Spec.pi_universal Spec.base_sig Spec.base_decide_sound
  Spec.base_typeside Spec.base_schema.
From CqlCoq Require Proofs.sd_valid_uresp_iface Proofs.pi_values_complete_lemmas
  Proofs.base_term Proofs.base_term_type Proofs.base_instance_check.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Sorts.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).

  (* Every external value of a term with a sort is accepted. *)
  Lemma sdvurs_accepted (t : tm) :
    forall s, Spec.base_term_type.has_sort obj_test
        (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
      forall p, In p (Spec.base_collage.term_objs t) ->
        Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
             (Spec.base_collage.inst_collage P))) p = true.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, Spec.base_term_type.has_sort obj_test
        (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
        forall p, In p (Spec.base_collage.term_objs t) ->
        Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
             (Spec.base_collage.inst_collage P))) p = true) _ _ _ _ _ _ _ t);
      clear t.
    - intros x s _ p [].
    - intros f args IH s H p Hp.
      inversion H as [| | |f' args' dom cod Hm Hf Hd| | | |]; subst.
      change (In p (flat_map Spec.base_collage.term_objs args)) in Hp.
      apply in_flat_map in Hp. destruct Hp as (u & Hu & Hp).
      clear Hm Hd H. revert u Hp Hu dom Hf.
      induction IH as [|a args Ha _ IH']; intros u Hp Hu dom Hf; [destruct Hu|].
      inversion Hf as [|d dom' args' dom'' Had Hrest]; subst.
      destruct Hu as [<-|Hu]; [exact (Ha _ Had p Hp)|exact (IH' _ Hp Hu _ Hrest)].
    - intros a arg IH s H p Hp.
      inversion H as [| | | |a' arg' en ty Hm Ha Hd| | |]; subst.
      exact (IH _ Ha p Hp).
    - intros k arg IH s H p Hp.
      inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      exact (IH _ Ha p Hp).
    - intros g s _ p [].
    - intros k s _ p [].
    - intros o ty s H p Hp.
      inversion H as [| |o' ty' c Hm Ht Hd| | | | |]; subst.
      destruct Hp as [<-|[]].
      unfold Spec.pi_universal.pu_obj_accepted. cbn [fst snd].
      apply Bool.andb_true_iff. split.
      + apply (proj2 (Proofs.base_instance_check.ic_mem_dec_in Ty_eq_dec _ _)).
        exact Hd.
      + cbn in Hm, Ht.
        rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hm). rewrite Ht. reflexivity.
  Qed.
End Sorts.

Lemma sdvur_step_en_sort_proof : Proofs.sd_valid_uresp_iface.sdvur_step_en_sort.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    P t en H.
  pose proof (Proofs.pi_values_complete_lemmas.pvc_hs_so java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec P [] t (Spec.base_term_type.s_en en) H) as H1.
  assert (Hno : Spec.base_collage.term_objs t = []).
  { exact (Proofs.pi_values_complete_lemmas.pvc_en_no_objs obj_test _ t en H). }
  unfold Spec.base_saturate_correct.pres_en_term.
  refine (H1 _). intros p Hp. rewrite Hno in Hp. destruct Hp.
Qed.

Lemma sdvur_step_ty_sort_proof : Proofs.sd_valid_uresp_iface.sdvur_step_ty_sort.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    P t ty _ H.
  unfold Spec.pi_universal.pu_sort_with, Spec.pi_universal.pu_th_with.
  cbn [app].
  set (J := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
       (Spec.base_collage.inst_collage P))) [t]).
  pose proof (Proofs.pi_values_complete_lemmas.pvc_hs_so java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec P J t (Spec.base_term_type.s_ty ty) H) as H1.
  refine (H1 _).
  intros p Hp. apply Proofs.pi_values_complete_lemmas.pvc_pdc_objs.
  subst J. unfold Spec.pi_universal.pu_term_values. apply filter_In.
  split.
  - apply in_flat_map. exists t. split; [left; reflexivity|exact Hp].
  - exact (sdvurs_accepted java_tys obj_test Ty_eq_dec P t _ H p Hp).
Qed.

Print Assumptions sdvur_step_en_sort_proof.
Print Assumptions sdvur_step_ty_sort_proof.
