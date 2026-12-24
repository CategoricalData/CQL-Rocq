(* sbc3_isks (piece sigma-by-chase).  I's labelled nulls through
   t': the old null s0 becomes (chn_C, inj_s s0) (compose_img), declared
   with the same type (c_node), and sbc3_isb' reads it back to isb s0. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check.
From CqlCoq Require Proofs.sigma_by_chase_iface3.

Lemma sbc3_lookup_in {G X E R : Type} (X_eq_dec : forall x y : X, {x = y} + {x <> y})
    (inj : G -> X) (Hinj : forall a b, inj a = inj b -> a = b)
    (gs : list (G * E)) (f : G -> option R) (g : G) (e : E) :
  In (g, e) gs ->
  Proofs.sigma_by_chase_iface3.sbc3_lookup X_eq_dec inj gs f (inj g) = f g.
Proof.
  intros Hin. unfold Proofs.sigma_by_chase_iface3.sbc3_lookup.
  destruct (find (fun p => if X_eq_dec (inj (fst p)) (inj g) then true else false) gs)
    as [p|] eqn:Ef.
  - apply find_some in Ef. destruct Ef as [_ Hp].
    destruct (X_eq_dec (inj (fst p)) (inj g)) as [Eq|]; [|discriminate].
    apply Hinj in Eq. rewrite Eq. reflexivity.
  - exfalso. apply find_none with (x := (g, e)) in Ef; [|exact Hin].
    cbn in Ef. destruct (X_eq_dec (inj g) (inj g)); [discriminate|contradiction].
Qed.

Theorem sbc3_isks_proof : Proofs.sigma_by_chase_iface3.sbc3_isks.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_isks.
  intros _ Hci Hcn _.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H s ty Hs.
  pose proof (Hci V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H) as Hc.
  pose proof (Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H) as Hn.
  unfold Proofs.sigma_by_chase_iface3.sbc3_ctx in H.
  destruct H as [_ [Hinj [Hstage _]]].
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hstage.
  cbv zeta in Hstage.
  destruct Hstage as [_ [_ [_ [Hshape _]]]].
  unfold Proofs.sigma_by_chase_iface2.sbc2_shape in Hshape.
  cbv zeta in Hshape.
  destruct Hshape as [_ [_ [Hsks [_ [_ [_ [_ [[_ Hsrc0] _]]]]]]]].
  destruct (Hsks s ty Hs) as [s0 [Hsn [Hin [p [Hisb Hlit]]]]].
  destruct Hc as [_ [_ [Hsk _]]].
  destruct Hn as [_ [Hnsk _]].
  unfold sbc_ch_sn in Hsn.
  destruct (tf_sk_img Sk_eq_dec t s) as [w|] eqn:Ei; [|discriminate].
  destruct w as [| | | | |s1|]; try discriminate. injection Hsn as H1. subst s1.
  assert (Hsin : In s (map fst (inst_sks (tf_src t)))).
  { rewrite Hsrc0. apply in_map_iff. exists (s, ty). split; [reflexivity|exact Hs]. }
  pose proof (Hsk s Hsin) as Ht'. rewrite Ei in Ht'. cbn in Ht'.
  exists (chn_C, inj_s s0). split.
  - unfold sbc_ch_sn. rewrite Ht'. reflexivity.
  - split.
    + exact (Hnsk s0 ty Hin).
    + exists p. split; [|exact Hlit].
      unfold Proofs.sigma_by_chase_iface3.sbc3_isb'. cbn [fst snd].
      unfold Proofs.sigma_by_chase_iface3.sbc3_isbC.
      erewrite sbc3_lookup_in; [exact Hisb| exact Hinj | exact Hin].
Qed.

Print Assumptions sbc3_isks_proof.
