(* Proofs for pi-universal-nodup, step pun_step_nat_Trow.
   Route: induction on a J-term of entity sort (kb_sort in the collage of
   JP with declared values): a generator goes to its row by pun_hom_valid's
   first clause; a foreign key is followed along Pi's table, whose entry and
   target row exist by pfc_step_exists and pi_fk_target_sound_proof. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_natural
  Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_target_sound Proofs.base_term_type
  Proofs.base_saturate Proofs.base_inst_model_sound_lookup Proofs.base_saturate_correct
  Proofs.declare_monotone
  Spec.pi_universal Spec.pi_inst Spec.base_saturate Spec.pi_universal_nodup.
Set Warnings "-register-all,-notation-for-abbreviation".

(* A row (t, j) of Pi_M(I) has its part and its element. *)
Lemma pnr_row_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) t j alpha :
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  exists P, Spec.base_saturate.key_lookup En2_eq_dec t
              (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)) = Some P
    /\ nth_error (Spec.pi_inst.pp_elems P) j = Some alpha.
Proof.
  unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part. cbn [fst snd].
  destruct (Spec.base_saturate.key_lookup En2_eq_dec t
              (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)))
    as [P|]; [|discriminate].
  intro H. exists P. split; [reflexivity|exact H].
Qed.

Lemma pnr_row_mk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) t j P alpha :
  Spec.base_saturate.key_lookup En2_eq_dec t
              (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)) = Some P ->
  nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha.
Proof.
  intros H1 H2. unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part. cbn [fst snd].
  rewrite H1. exact H2.
Qed.

(* One foreign key step from an existing row reaches an existing row. *)
Lemma pnr_step {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
  (t : En2) (j : nat) alpha (fk : Fk2) (t1 : En2) :
  @Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  Spec.base_saturate.key_lookup Fk2_eq_dec fk
    (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)) = Some (t, t1) ->
  exists l j1 beta,
    Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
      (t, j) (Spec.pi_inst.po_fks o) = Some l
    /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some (t1, j1)
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t1, j1) = Some beta.
Proof.
  intros Hpi Hrow Hfk.
  destruct (pnr_row_inv En2_eq_dec o t j alpha Hrow) as (P & HP & Ha).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_step_exists java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
              o t j P alpha fk t1 Hpi HP Ha Hfk) as (l & j1 & Hl & Hk1).
  assert (Hsat : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                   Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { unfold Spec.pi_inst.pi_inst in Hpi.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
      as [IT|w]; [exists IT; reflexivity | discriminate Hpi]. }
  destruct Hsat as (IT & HIT).
  destruct (Proofs.pi_fk_target_sound.pi_fk_target_sound_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o t j P alpha l fk t1 j1
              HIT Hpi HP Ha Hl Hk1) as (_ & P' & beta & HP' & Hb & _).
  exists l, j1, beta. split; [exact Hl|]. split; [exact Hk1|].
  exact (pnr_row_mk En2_eq_dec o t1 j1 P' beta HP' Hb).
Qed.

(* Terms of entity sort in a collage X evaluate to existing rows, given
   that X's generators go to rows and X's foreign keys step along. *)
Lemma pnr_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
  (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
  (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
         (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
  (X : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj) :
  (forall g en, Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.base_collage.col_gens X) = Some en ->
     exists j alpha, Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) = Some (en, j)
       /\ Spec.pi_universal.pu_row En2_eq_dec o (en, j) = Some alpha) ->
  (forall k e e' j alpha,
     Spec.base_saturate.key_lookup Fk2_eq_dec k (Spec.base_collage.col_fks X) = Some (e, e') ->
     Spec.pi_universal.pu_row En2_eq_dec o (e, j) = Some alpha ->
     exists l j1 beta,
       Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
         (e, j) (Spec.pi_inst.po_fks o) = Some l
       /\ Spec.base_saturate.key_lookup Fk2_eq_dec k l = Some (e', j1)
       /\ Spec.pi_universal.pu_row En2_eq_dec o (e', j1) = Some beta) ->
  forall (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) en,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec (Spec.base_collage.kb_syms_of X) [] u
      = Some (inr en) ->
    exists j alpha,
      Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h u
        = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (en, j))
      /\ Spec.pi_universal.pu_row En2_eq_dec o (en, j) = Some alpha.
Proof.
  intros HG HF u.
  induction u as [x|f args|a u IH|k u IH|g|s|ob ty]; intros en H.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht. cbn in Hx. discriminate Hx.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - destruct (Proofs.base_inst_model_sound_lookup.ks_fk_inv V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec _ [] k u _ H) as (s0 & H1 & H2).
    rewrite (Proofs.base_inst_model_sound_lookup.fk_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H1.
    destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k (Spec.base_collage.col_fks X))
      as [[e e']|] eqn:Hk; [|discriminate H1].
    cbn in H1. inversion H1; subst.
    destruct (IH e H2) as (j & alpha & Ev & Hr).
    destruct (HF k e en j alpha Hk Hr) as (l & j1 & beta & Hl & Hk1 & Hr1).
    exists j1, beta. split; [|exact Hr1].
    cbn [Spec.pi_universal.pu_eval]. rewrite Ev. rewrite Hl, Hk1. reflexivity.
  - apply (Proofs.base_inst_model_sound_lookup.ks_gen_iff V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec) in H.
    rewrite (Proofs.base_inst_model_sound_lookup.gen_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H.
    destruct (Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.base_collage.col_gens X))
      as [en0|] eqn:Hg; [|discriminate H].
    cbn in H. inversion H; subst.
    destruct (HG g en Hg) as (j & alpha & Hl & Hr).
    exists j, alpha. split; [|exact Hr].
    cbn [Spec.pi_universal.pu_eval]. rewrite Hl. reflexivity.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
Qed.

(* The generators and foreign keys of the collage of a presentation, with
   or without declared values. *)
Lemma pnr_dec_collage {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) L :
  Spec.base_collage.col_gens (Spec.pi_inst.pi_dec_collage P L) = Spec.base_instance.inst_gens P
  /\ Spec.base_collage.col_fks (Spec.pi_inst.pi_dec_collage P L)
     = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch P).
Proof. destruct L; split; reflexivity. Qed.

Lemma pun_step_nat_Trow_proof : Proofs.pi_universal_nodup_iface.pun_step_nat_Trow.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h u en _ Hset _ _ HsJ Hhom Hsort.
  assert (Hpi := Hset). destruct Hpi as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct HsJ as (Hsch&_).
  destruct Hhom as (Hgen&_).
  unfold Spec.pi_universal.pu_sort_with, Spec.base_decide_sound.sort_of,
    Spec.pi_universal.pu_th_with in Hsort.
  match type of Hsort with
  | context [Spec.pi_inst.pi_dec_collage JP ?L] =>
      destruct (pnr_dec_collage JP L) as (Hcg & Hcf);
      eapply (pnr_term V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec o h (Spec.pi_inst.pi_dec_collage JP L)) in Hsort
  end.
  - exact Hsort.
  - intros g en0 Hg. rewrite Hcg in Hg.
    rewrite Proofs.pi_universal_nodup_natural.pnn_kl_assoc in Hg.
    apply (Proofs.base_term_type.lk_some GenJ_eq_dec) in Hg.
    destruct (Hgen g en0 Hg) as (j & alpha & Hl & Hr).
    exists j, alpha. split; assumption.
  - intros k e e' j alpha Hk Hr. rewrite Hcf, Hsch in Hk.
    exact (pnr_step java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dI dY fuel size M IP o e j alpha k e' Hpi Hr Hk).
Qed.

Print Assumptions pun_step_nat_Trow_proof.
