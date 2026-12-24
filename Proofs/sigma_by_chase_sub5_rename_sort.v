(* sbc5_rename_sort (piece sigma-by-chase):
   ch_rename into a presentation on the same schema that holds the
   renamed generators and nulls keeps ic_has_sort. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.rel_chase.
From CqlCoq Require Spec.base_instance_check Proofs.base_term
  Proofs.base_term_type Proofs.sigma_by_chase_iface5.

Lemma s5r_maps_in {K X : Type} (l : list (K * X)) k v :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & E & _). rewrite E. apply in_or_app. right. left. reflexivity.
Qed.

Theorem sbc5_rename_sort_proof : Proofs.sigma_by_chase_iface5.sbc5_rename_sort.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_rename_sort.
  intros V Ty En Sym Fk Att G1 S1 G2 S2 Obj Cls java_tys obj_test
    G2_eq_dec S2_eq_dec fg fs Q1 Q2 Hsch Hg Hs Kg Ks w.
  unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls.
  rewrite Hsch.
  revert w.
  match goal with |- forall w, @?P w =>
    apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj P) end;
    [intros x | intros f args IH | intros a arg IH | intros k arg IH
    | intros g | intros s | intros o ty]; intros srt H.
  - inversion H; subst; cbn in *;
      match goal with Hm : maps_to [] _ _ |- _ =>
        apply s5r_maps_in in Hm; destruct Hm end.
  - inversion H; subst.
    cbn [ch_rename term_fold].
    eapply hs_sym; [eassumption | | eassumption].
    match goal with HF : Forall2 _ args ?d |- _ => clear H; revert HF; generalize d end.
    induction IH as [|u us Hu Hus IHus]; intros d0 HF;
      inversion HF; subst; cbn [map]; constructor.
    + apply Hu. assumption.
    + apply IHus. assumption.
  - inversion H; subst. cbn [ch_rename term_fold].
    eapply hs_att; [eassumption | apply IH; eassumption | eassumption].
  - inversion H; subst. cbn [ch_rename term_fold].
    eapply hs_fk; [eassumption | apply IH; eassumption | eassumption].
  - inversion H; subst. cbn [ch_rename term_fold].
    apply hs_gen; [| assumption].
    apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ G2_eq_dec _ _ _ Kg)).
    apply Hg. apply s5r_maps_in. assumption.
  - inversion H; subst. cbn [ch_rename term_fold].
    apply hs_sk; [| assumption].
    apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ S2_eq_dec _ _ _ Ks)).
    apply Hs. apply s5r_maps_in. assumption.
  - inversion H; subst. cbn [ch_rename term_fold].
    eapply hs_obj; eassumption.
Qed.
Print Assumptions sbc5_rename_sort_proof.
