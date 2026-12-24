(* sbc5_en_sort (piece sigma-by-chase):
   an entity-sorted ground term of a checked presentation has that
   entity as ic_has_sort. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_collage.
From CqlCoq Require Spec.base_instance_check Spec.base_schema_check
  Spec.base_saturate_correct Proofs.base_term Proofs.base_term_type
  Proofs.base_saturate_correct Proofs.base_instance_check
  Proofs.base_schema_check Proofs.sigma_by_chase_iface5.

Theorem sbc5_en_sort_proof : Proofs.sigma_by_chase_iface5.sbc5_en_sort.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_en_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    Q en w Hs Hi.
  apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof _ _ _ _ _ _ _ _
    java_tys obj_test _ _ _ _ _ _ _)) in Hs.
  apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof _ _ _ _ _ _ _ _ _ _
    java_tys obj_test _ _ _ _ _ _ _ _ Q)) in Hi.
  destruct Hs as (_ & Kfk & _ & _ & Hfk & _).
  destruct Hi as (Kg & _ & Hg0 & _).
  unfold Spec.base_saturate_correct.pres_en_term.
  revert en; revert w.
  match goal with |- forall w, @?P w =>
    apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
    [intros x | intros f args IH | intros a arg IH | intros k arg IH
    | intros g | intros s | intros o ty]; intros e H;
    pose proof (Proofs.base_saturate_correct.ks_inr_shape V Ty En Sym Fk Att Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec (inst_collage Q) [] _ e H) as Sh;
    destruct Sh as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
    try discriminate Ht.
  - cbn in Hx. discriminate Hx.
  - injection Ht as -> ->.
    eapply Proofs.base_saturate_correct.sl_in in Hk.
    unfold kb_fk_entries in Hk. apply in_map_iff in Hk.
    destruct Hk as ([k0 [a0 b0]] & E & Hin). cbn [fst snd] in E.
    inversion E; subst.
    cbn in Hin.
    unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls.
    eapply hs_fk.
    + apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Fk_eq_dec _ _ _ Kfk)).
      exact Hin.
    + exact (IH e1 Hu).
    + cbn. exact (proj1 (Hfk _ _ _ Hin)).
  - injection Ht as ->.
    eapply Proofs.base_saturate_correct.sl_in in Hg.
    unfold kb_gen_entries in Hg. apply in_map_iff in Hg.
    destruct Hg as ([g0 b0] & E & Hin). cbn [fst snd] in E.
    inversion E; subst.
    cbn in Hin.
    unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls.
    apply hs_gen.
    + apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Gen_eq_dec _ _ _ Kg)).
      exact Hin.
    + cbn. exact (Hg0 _ _ Hin).
Qed.
Print Assumptions sbc5_en_sort_proof.
