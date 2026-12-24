(* Step s03talg (pi-universal-nodup): the talg case
   of part E of step pun_step_flat_valid, i.e. the third hypothesis of
   Proofs.pi_universal_nodup_s03_cls.s03_resp_of_cases, once s03_E
   (Proofs/pi_universal_nodup_s03.v) is opened, with Gen:= GenJ,
   Sk:= SkJ, Gen2 Sk2:= Gen Sk, M JT JA DJ, R:= pic_eq... IP.

   Proof. An equation (a, b) of talg_eqs JA is trans_x of two provably
   equal terms lhs, rhs of JP (sdvcrt_E), both sorted (pv_sorted). The
   labelled nulls of a and b are generators of JA, i.e. labelled nulls
   of Delta_M(J) (s03n_tx_nulls), so h^b sends the embedded a, b to some
   l, r (s03n_emb_ok); these are pu_eval of the readbacks w1, w2
   (s03e_emb_eval), which are provably lhs, rhs (sdvcrt_R). So w1 = w2 in
   JP, and pun_eval_sound_wide gives pic_eq IP l r. All Qed. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete
  Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Spec.base_saturate Spec.base_mapping Spec.base_schema Spec.base_schema_check
  Spec.base_instance Spec.base_talg Spec.base_term_type Spec.base_collage
  Spec.base_saturate_correct Spec.base_decide_sound Spec.pi_inst
  Spec.pi_types Spec.base_decide_cong Spec.base_decide
  Proofs.pi_universal Proofs.delta_functor Proofs.base_decide_sound
  Proofs.sd_valid_cresp_talg Proofs.sd_nat_lits_bridge
  Proofs.pi_universal_nodup_s04 Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_universal_nodup_s03_E1 Proofs.pi_universal_nodup_s03_Enull.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

(* Copy of s03.v's s03_talg_of_sks (not imported, to keep this file
   independent of the assembly file). *)
Lemma s03t_talg_of_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
    Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj) :
  @Spec.base_talg.talg_of V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = Spec.base_talg.ta_ok A ->
  Spec.base_talg.talg_sks A = Spec.base_talg.talg_gens End Attd Skd sc C T.
Proof.
  intro H. unfold Spec.base_talg.talg_of in H.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  injection H as <-. reflexivity.
Qed.

Lemma s03_E_talg :
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    forall a b ea eb,
      In (a, b) (Spec.base_talg.talg_eqs JA) ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj a
        = Spec.delta_inst.dl_ok ea ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj b
        = Spec.delta_inst.dl_ok eb ->
      exists l r0,
        Spec.base_transform_check.tfc_images
          (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
          (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
          (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
             ea eb) l r0
        /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l r0.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf a b ea eb Hab Ea Eb.
  pose proof HJ as HJ0.
  destruct HJ as (HJsch & Hiwf & HdR & HSat & HTA & HDJ).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents
                V Ty Sym En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdR HSat) as Hsat0.
  pose proof Hset as (_ & HWdst & _).
  assert (HWd : Spec.base_schema_check.sch_wf java_tys obj_test
                  (Spec.base_instance.inst_sch JP)).
  { rewrite HJsch. exact HWdst. }
  assert (Hens : forall a0 en ty,
            In (a0, (en, ty)) (Spec.base_schema.sch_atts (Spec.base_instance.inst_sch JP)) ->
            In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch JP))).
  { intros a0 en ty Hin.
    destruct HWd as (_ & _ & _ & Hatts & _).
    exact (proj2 (Hatts a0 en ty Hin)). }
  pose proof HTA as HTA'. rewrite <- HJsch in HTA'.
  destruct (Proofs.sd_valid_cresp_talg.sdvcrt_E V_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              JP JT java_tys obj_test HWd Hiwf Hsat0 JA HTA' a b Hab)
    as (lhs & rhs & Hpv & Tl & Tr).
  destruct (Proofs.base_decide_sound.pv_sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP))
              [] lhs rhs Hpv) as (s & Sl & Sr).
  (* the labelled nulls of a and b are labelled nulls of Delta_M(J) *)
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  pose proof (s03t_talg_of_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HTA) as Hgens.
  assert (Hnl : forall t y s0,
            Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              (Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage JP)) [] t
              = Some s0 ->
            Spec.base_talg.trans_x Fk2_eq_dec GenJ_eq_dec JT t = Spec.base_talg.ta_ok y ->
            forall g, In g (Spec.pi_types.pi_types_nulls y) ->
              In g (map fst (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)))).
  { intros t y s0 Hs0 Ht g Hg.
    pose proof (Proofs.pi_universal_nodup_s03_Enull.s03n_tx_nulls
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                  SkJ_eq_dec Obj_eq_dec En2_eq_dec JP JT Hsat0 Hens t s0 y Hs0 Ht g Hg)
      as Hin.
    rewrite HJsch in Hin. rewrite Hs, Hgens. exact Hin. }
  destruct (Proofs.pi_universal_nodup_s03_Enull.s03n_emb_ok En1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec f IP o JT
              (Spec.delta_inst.dlo_pres DJ) h Hf a ea Ea (Hnl lhs a s Sl Tl))
    as [l El].
  destruct (Proofs.pi_universal_nodup_s03_Enull.s03n_emb_ok En1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec f IP o JT
              (Spec.delta_inst.dlo_pres DJ) h Hf b eb Eb (Hnl rhs b s Sr Tr))
    as [r El'].
  (* h^b on them is pu_eval of the readbacks *)
  destruct (Proofs.pi_universal_nodup_s03_E1.s03e_emb_eval En1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT
              (Spec.delta_inst.dlo_pres DJ) h f Hf a ea l Ea El) as (w1 & Rw1 & Ev1).
  destruct (Proofs.pi_universal_nodup_s03_E1.s03e_emb_eval En1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT
              (Spec.delta_inst.dlo_pres DJ) h f Hf b eb r Eb El') as (w2 & Rw2 & Ev2).
  (* the readbacks are provably lhs, rhs, so provably equal *)
  pose proof (Proofs.sd_valid_cresp_talg.sdvcrt_R (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)
                V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT Hsat0) as HRb.
  pose proof (HRb lhs s a w1 Sl Tl Rw1) as P1.
  pose proof (HRb rhs s b w2 Sr Tr Rw2) as P2.
  assert (Heq : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec JP [] w1 w2).
  { apply (Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain java_tys obj_test
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
             SkJ_eq_dec Obj_eq_dec En2_eq_dec JP w1 w2).
    unfold Spec.base_saturate_correct.pres_provable.
    apply Spec.base_decide_sound.pv_trans with (t' := lhs);
      [apply Spec.base_decide_sound.pv_symm; exact P1|].
    apply Spec.base_decide_sound.pv_trans with (t' := rhs); [exact Hpv|exact P2]. }
  (* soundness of pu_eval for provable equality in J *)
  assert (HW : exists a0 b0,
            Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec o h w1 = Spec.pi_universal.pu_ok a0
            /\ Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec o h w2 = Spec.pi_universal.pu_ok b0
            /\ Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec IP a0 b0).
  { eapply Proofs.pi_universal_nodup_wide_bridge.pun_eval_sound_wide;
      [exact Hset|exact Hn1|exact Hn2|exact HJ0|exact Hh|reflexivity|exact Heq]. }
  destruct HW as (a0 & b0 & Ea0 & Eb0 & Hsame).
  rewrite Ev1 in Ea0. injection Ea0 as <-.
  rewrite Ev2 in Eb0. injection Eb0 as <-.
  exists l, r. split.
  - unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
    cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
    split; [exact El|exact El'].
  - exact Hsame.
Qed.

Print Assumptions s03t_talg_of_sks.
Print Assumptions s03_E_talg.
