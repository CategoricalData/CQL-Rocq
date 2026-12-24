(* Proofs for pi-universal-nodup, step pun_step_nat_sks.
   STATE: proved.  pun_step_nat_sks_proof: pun_step_nat_sks, closed under
   the global context.  Pieces: pns_extract (unpack dk at y),
   pns_reduce_proof (the step, given f(dk y) = fk y on the nose; then
   u1 = u2 and pic_eq is reflexivity from a sort), pns_fw_inr_proof
   (y = inr (x, att): both sides read Pi's attribute at the same row),
   pns_att_ok / pns_att_ok_of_sort (a sorted J-term applies attributes
   only to entity terms), pns_core_proof (f o convert o intoY agrees with
   evaluation under h on such terms; used for y = inl s with k(s)). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.sd_natural
  Proofs.pi_universal_nodup_natural Proofs.pi_universal_nodup_base
  Spec.pi_inst_complete Spec.pi_universal_nodup Proofs.pi_universal_nodup_s14
  Proofs.pi_universal_nodup_s01 Proofs.sd_tri_gap_dt_gens Proofs.sigma_pointwise
  Proofs.base_talg Proofs.base_saturate Spec.base_saturate_correct
  Spec.base_collage Spec.base_decide_free Spec.base_decide_cong Proofs.base_inst_model_sound_lookup
  Proofs.sd_univ_lits_entity Spec.base_decide_sound
  Proofs.delta_functor Proofs.pi_universal Proofs.base_term_type
  Spec.pi_universal Spec.delta_trans Spec.delta_inst Spec.base_transform
  Spec.base_talg Spec.base_instance Spec.base_saturate.
Set Warnings "-register-all,-notation-for-abbreviation".

Section S15.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ GenK SkK Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* Unpacking one labelled null y of Delta_M(K) from a finished delta_trans. *)
  Lemma pns_extract (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      KT KA JT JA
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj) y ty :
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      M KT KA = Spec.delta_inst.dl_ok DK ->
    Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK)) y ty ->
    exists a bt v w,
      Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK Obj KT
        (t_sk y) = Spec.delta_inst.dl_ok a /\
      Spec.base_transform.tf_apply GenK_eq_dec SkK_eq_dec k a = inl bt /\
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT bt = Spec.delta_inst.dl_ok v /\
      w = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v /\
      Spec.base_transform.tf_sk_img
        (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec)
        (Spec.delta_trans.dto_trans dk) y = Some w.
  Proof.
    intros Hdi Hdt Hm.
    destruct (Proofs.sd_natural.sdn_dt_ends M k KT KA JT JA dk Hdt)
      as (E1 & _ & Hs1 & _).
    assert (Hdk : Spec.delta_trans.dto_src dk = DK).
    { rewrite E1 in Hdi. injection Hdi as <-. reflexivity. }
    assert (Hin : In (y, ty) (Spec.base_instance.inst_sks
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dk)))).
    { rewrite Hs1, Hdk. exact (Proofs.base_term_type.maps_to_in _ _ _ Hm). }
    destruct (Proofs.sd_natural.sdn_dt_sk_img M k KT KA JT JA dk Hdt (y, ty) Hin)
      as (b & Hb & Hi).
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as (a & bt & v & Ha & Hbt & Hv & Eb).
    exists a, bt, v, (snd b). cbn [fst] in Ha.
    repeat split; try assumption.
    rewrite Eb. reflexivity.
  Qed.
End S15.

(* The step, given that f maps dk(y) to fk(y) on the nose. *)
Definition pns_reduced : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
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
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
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
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj)
      (hk : Spec.pi_universal.pu_hom En2 GenK SkK
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkK Att2)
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
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    (Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) KP JP) k ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M) k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT (Spec.delta_inst.dlo_pres DK)) hk = Spec.pi_universal.pu_ok fk ->
    forall y ty,
      Spec.base_term_type.maps_to
        (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK)) y ty ->
      (forall w u1,
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) (Spec.delta_trans.dto_trans dk) y = Some w ->
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) fk y = Some u1 ->
        Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f w = inl u1) ->
      exists w u1 u2,
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) (Spec.delta_trans.dto_trans dk) y = Some w
        /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) fk y = Some u1
        /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f w = inl u2
        /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2.


Lemma pns_reduce_proof : pns_reduced.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk y ty Hy Hfw.
  pose proof HsK as HsK0.
  destruct HsK as (KSch & _ & KDr & KSat & _ & KDl).
  destruct (pns_extract V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
              M k KT KA JT JA DK dk y ty KDl Hdk Hy)
    as (a & bt & v & w & _ & _ & _ & _ & Hw).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT _ hk fk y ty Hfk Hy)
    as (u1 & Hu1 & Hi1).
  exists w, u1, u1.
  split; [exact Hw|]. split; [exact Hi1|]. split; [exact (Hfw w u1 Hw Hi1)|].
  destruct y as [s|[x att]].
  - assert (Hin : In (s, ty) (Spec.base_instance.inst_sks KP)).
    { eapply Proofs.pi_universal_nodup_base.pun_D_inl_key;
        [exact HsK0|exact (Proofs.base_term_type.maps_to_in _ _ _ Hy)]. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps SkK_eq_dec _ s ty Hin)
      as (ty' & Hm).
    destruct Hhk as (_ & Hhks & _).
    destruct (Hhks s ty' Hm) as (u & Hl & Hsort).
    cbn [Spec.pi_universal.pu_flat_sk] in Hu1. rewrite Hl in Hu1.
    injection Hu1 as <-.
    exists []. split; [intros p []|].
    eapply Proofs.pi_universal_nodup_base.pun_refl_of_sort. exact Hsort.
  - destruct (Proofs.pi_universal_nodup_base.pun_flat_sk_att_sorted V Ty Sym
                En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenK SkK Obj Cls java_tys
                obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
                dI dY fuel size M IP o hk KT x att u1 Hset Hu1) as (ty1 & He1).
    apply (Proofs.pi_universal_nodup_base.pun_eqI_pic V Ty Sym En1 Fk1 Att1
             En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
             Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI
             dY fuel size M IP o u1 u1 Hset).
    unfold Spec.pi_universal.pu_eqI. unfold Spec.pi_universal.pu_sortI in He1.
    eapply Proofs.pi_universal_nodup_base.pun_refl_of_sort. exact He1.
Qed.

Print Assumptions pns_reduce_proof.

Definition pns_fw_inr : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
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
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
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
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj)
      (hk : Spec.pi_universal.pu_hom En2 GenK SkK
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkK Att2)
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
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    (Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) KP JP) k ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M) k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT (Spec.delta_inst.dlo_pres DK)) hk = Spec.pi_universal.pu_ok fk ->
    forall x att ty,
      Spec.base_term_type.maps_to
        (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK)) (inr (x, att)) ty ->
      forall w u1,
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) (Spec.delta_trans.dto_trans dk) (inr (x, att)) = Some w ->
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) fk (inr (x, att)) = Some u1 ->
        Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f w = inl u1.

Lemma pns_fw_inr_proof : pns_fw_inr.
Proof.
  unfold pns_fw_inr.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk x att ty Hy
    w u1 Hw Hi1.
  assert (HsJ0 := HsJ).
  destruct HsJ as (JSch & _ & JDr & JSat & _ & JDl).
  destruct HsK as (KSch & _ & KDr & KSat & _ & KDl).
  destruct (Proofs.pi_universal_nodup_s14.s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              dJ fuelJ JP JT JDr JSat) as (JNd & JRow & JNf & _).
  destruct (Proofs.pi_universal_nodup_s14.s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec En2_eq_dec
              dK fuelK KP KT KDr KSat) as (KNd & KRow & _).
  destruct (pns_extract V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
              M k KT KA JT JA DK dk _ ty KDl Hdk Hy)
    as (a & bt & v & w' & Ha & Hbt & Hv & Ew & Hw').
  rewrite Hw in Hw'. injection Hw' as Ew'. subst w'.
  cbn [Spec.delta_inst.delta_reprT] in Ha.
  unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Ha.
  destruct (Spec.base_saturate.sat_repr KT x) as [rK|] eqn:Hrk; [|discriminate Ha].
  injection Ha as Ea0. subst a.
  cbn [Spec.base_transform.tf_apply] in Hbt.
  destruct (Spec.base_transform.tf_apply GenK_eq_dec SkK_eq_dec k rK) as [b'|e] eqn:Hb';
    [|discriminate Hbt].
  injection Hbt as Ebt. subst bt.
  cbn [Spec.delta_inst.delta_intoY] in Hv.
  unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Hv.
  destruct (Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b') as [x'|] eqn:Hx';
    [|discriminate Hv].
  destruct (Spec.base_talg.talg_att_value Att2_eq_dec SkJ_eq_dec JA x' att) as [v'|] eqn:Hav;
    [|discriminate Hv].
  injection Hv as Ev. subst v'.
  apply Proofs.base_talg.talg_att_value_spec_proof in Hav.
  destruct Hav as (Ev & tyJ & HinA). subst v w.
  cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
  (* f's image at inr (x', att). *)
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ JDl)
    as [_ EJs].
  assert (HinD : In (inr (x', att), tyJ)
                   (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ))).
  { rewrite EJs. exact HinA. }
  destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
              (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinD)
    as (tyJ' & HmJ).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f _ _ Hf HmJ)
    as (u2 & Hu2 & Hf2).
  rewrite Hf2. f_equal.
  (* fk's image at inr (x, att). *)
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT _ hk fk _ _ Hfk Hy)
    as (u1' & Hu1 & Hi1').
  rewrite Hi1 in Hi1'. injection Hi1' as Eu. subst u1'.
  (* x is a row of KT, of some entity en. *)
  assert (Hrk0 := Hrk). unfold Spec.base_saturate.sat_repr in Hrk0.
  destruct (Spec.base_saturate.key_lookup Nat.eq_dec x (Spec.base_saturate.sat_rows KT))
    as [[en rK']|] eqn:Hkl; [|discriminate Hrk0].
  injection Hrk0 as ErK. subst rK'.
  pose proof (Proofs.base_saturate.key_lookup_in _ _ Nat.eq_dec x _ _ Hkl) as Hrow.
  assert (Hfks : Spec.base_collage.col_fks (Spec.base_collage.inst_collage KP)
                 = Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP)).
  { cbn [Spec.base_collage.inst_collage Spec.base_collage.col_fks
         Spec.base_collage.sch_collage].
    rewrite KSch, JSch. reflexivity. }
  destruct Hk as (_ & _ & Hkg & _).
  assert (Hgen : forall g e,
      Spec.base_term_type.assoc_lookup GenK_eq_dec g
        (Spec.base_collage.col_gens (Spec.base_collage.inst_collage KP)) = Some e ->
      exists u, Spec.base_transform.tf_gen_img GenK_eq_dec k g = Some u /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
          Obj_eq_dec En2_eq_dec JP e u).
  { intros g e Hge.
    cbn [Spec.base_collage.inst_collage Spec.base_collage.col_gens
         Spec.base_collage.sch_collage app] in Hge.
    pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                         _ _ GenK_eq_dec _ _ _) Hge) as Hm.
    destruct (Hkg g e Hm) as (u & Hu & Hsu).
    exists u. split; [exact Hu|].
    exact (Proofs.pi_universal_nodup_s14.s14_sort_en java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
             JP u e Hsu). }
  destruct (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
              Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
              SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              KP JP k Hfks Hgen rK en (KRow _ _ _ Hrow))
    as (b0 & Hb0 & Hpb).
  assert (Hb0' : Spec.base_transform.tf_apply GenK_eq_dec SkK_eq_dec k rK = inl b0)
    by (eapply Proofs.delta_functor.df_t0_apply; exact Hb0).
  rewrite Hb' in Hb0'. injection Hb0' as Eb. subst b0.
  destruct (JNf en b' Hpb) as (x'' & rJ & Hnf & HrowJ & Hprov).
  rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hnf in Hx'.
  injection Hx' as Hx'. subst x''.
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd HrowJ) as HreJ.
  destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ
              h b' rJ Henum Hset Hsrc Hdst HsJ0 Hh
              (Proofs.pi_universal_nodup_s14.s14_prov_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                 En2_eq_dec JP b' rJ Hprov))
    as (a & a' & Ea & Ea' & Hsame).
  destruct (Proofs.pi_universal_nodup_s14.s14_precomp_rels En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP h k hk Hpre) as [HG HS].
  assert (Hon : Proofs.pi_universal.pu_tm_on
      (fun g => exists en0,
         Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en0)
      (fun s0 => exists ty,
         Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s0 ty) rK).
  { refine (Proofs.pi_universal_nodup_s14.s14_tm_on_mono _ _ _ _ _ _ rK
              (Proofs.pi_universal_nodup_base.pun_repr_on java_tys obj_test
                 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                 GenK_eq_dec SkK_eq_dec Obj_eq_dec En2_eq_dec dK fuelK KP KT
                 KDr KSat x rK Hrk)).
    - intros g (e0 & He0).
      exact (Proofs.pi_universal_nodup_natural.pnn_in_maps GenK_eq_dec _ g e0 He0).
    - intros s0 [].
  }
  pose proof (Proofs.pi_universal_nodup_natural.pnn_transport En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec
                SkK_eq_dec o KP h k hk HG HS rK Hon b' a Hb' Ea) as Ea1.
  cbn [Spec.pi_universal.pu_flat_sk] in Hu1, Hu2.
  unfold Spec.pi_universal.pu_eval_row in Hu1, Hu2.
  rewrite HreJ, Ea' in Hu2. rewrite Hrk, Ea1 in Hu1.
  cbn [Spec.pi_universal.pu_bind] in Hu1, Hu2.
  destruct a' as [ra'|ta'].
  2: { exfalso. discriminate Hu2. }
  destruct a as [ra|ta];
    unfold Spec.pi_universal_nodup.pun_val_same in Hsame; [|contradiction Hsame].
  subst ra'.
  revert Hu1 Hu2. cbn [Spec.pi_universal.pu_bind].
  repeat (match goal with |- context [match ?X with _ => _ end] => destruct X end);
    intros H1 H2; try discriminate H1; try discriminate H2.
  injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

Print Assumptions pns_fw_inr_proof.

(* Every attribute in t is applied to an entity term of JP. *)
Fixpoint pns_att_ok {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_att _ u =>
      (exists en, Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
                    Gend Skd Objd End P en u)
      /\ pns_att_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P u
  | t_fk _ u => pns_att_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P u
  | t_sym _ args =>
      (fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Prop :=
         match l with
         | [] => True
         | u :: l' => pns_att_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P u /\ go l'
         end) args
  | _ => True
  end.

(* A sorted term has every attribute applied to an entity term. *)
Lemma pns_att_ok_of_sort {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (X : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) :
  (forall arg en,
     Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
       (Spec.base_collage.kb_syms_of X) [] arg = Some (inr en) ->
     exists en', Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
                   Gend Skd Objd End P en' arg) ->
  forall t s0,
    Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (Spec.base_collage.kb_syms_of X) [] t = Some s0 ->
    pns_att_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P t.
Proof.
  intros Hent t.
  induction t as [x|g args IH|att arg IH|fk0 arg IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind; intros s0 Hs; cbn [pns_att_ok]; trivial.
  - apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ Vd Tyd
      Symd Fkd Attd Gend Skd Objd End) in Hs.
    destruct Hs as [ss [_ H2]].
    induction IH as [|u l Hu Hl IHl] in ss, H2 |- *; [exact I|].
    inversion H2 as [|u' s1 l' ss' Hu1 Hl1]; subst.
    split; [exact (Hu _ Hu1)|exact (IHl _ Hl1)].
  - destruct (Proofs.base_inst_model_sound_lookup.ks_att_inv _ _ _ _ _ _ _ _ _ Vd Tyd
      Symd Fkd Attd Gend Skd Objd End _ [] att arg s0 Hs) as [s1 [H1 H2]].
    rewrite (Proofs.base_inst_model_sound_lookup.att_lk _ _ _ _ _ _ _ _ _ Tyd
      Symd Fkd Attd Gend Skd Objd) in H1.
    destruct (Spec.base_saturate.key_lookup Attd att _) as [[en ty]|]; [|discriminate H1].
    injection H1 as <- _.
    split; [exact (Hent arg en H2)|exact (IH _ H2)].
  - destruct (Proofs.base_inst_model_sound_lookup.ks_fk_inv _ _ _ _ _ _ _ _ _ Vd Tyd
      Symd Fkd Attd Gend Skd Objd End _ [] fk0 arg s0 Hs) as [s1 [_ H2]].
    exact (IH _ H2).
Qed.

Print Assumptions pns_att_ok_of_sort.

Definition pns_core : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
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
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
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
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj)
      (hk : Spec.pi_universal.pu_hom En2 GenK SkK
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkK Att2)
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
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    (Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) KP JP) k ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M) k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT (Spec.delta_inst.dlo_pres DK)) hk = Spec.pi_universal.pu_ok fk ->
    forall t w0 v,
      pns_att_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP t ->
      Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h t = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w0) ->
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT t = Spec.delta_inst.dl_ok v ->
      Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v) = inl w0.

Lemma pns_core_proof : pns_core.
Proof.
  unfold pns_core.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk t.
  assert (HsJ0 := HsJ).
  destruct HsJ as (JSch & _ & JDr & JSat & _ & JDl).
  destruct (Proofs.pi_universal_nodup_s14.s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              dJ fuelJ JP JT JDr JSat) as (JNd & JRow & JNf & _).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ JDl)
    as [_ EJs].
  induction t as [x|g args IH|att arg IH|fk0 arg IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind;
    intros w0 v Hok He Hv;
    cbn [Spec.delta_inst.delta_intoY] in Hv;
    cbn [Spec.pi_universal.pu_eval] in He.
  - discriminate He.
  - (* typeside symbol *)
    unfold Spec.delta_inst.dl_bind in Hv.
    match type of Hv with
    | match ?G with _ => _ end = _ => destruct G as [vs|e] eqn:EV; [|discriminate Hv]
    end.
    injection Hv as <-.
    match type of He with
    | match ?G with _ => _ end = _ => destruct G as [ws|e] eqn:EY; [|discriminate He]
    end.
    injection He as <-.
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    match goal with
    | |- match ?G with _ => _ end = _ =>
        enough (EK : G = inl ws) by (rewrite EK; reflexivity)
    end.
    cbn [pns_att_ok] in Hok.
    induction IH as [|u l Hu Hl IHl] in vs, ws, EV, EY, Hok |- *.
    + cbn in EV. injection EV as <-. cbn in EY. injection EY as <-. reflexivity.
    + destruct Hok as [Hok0 Hok1].
      cbn in EV. unfold Spec.delta_inst.dl_bind in EV.
      destruct (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  GenJ SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT u)
        as [u'|e] eqn:Eu; [|discriminate EV].
      match type of EV with
      | match ?G with _ => _ end = _ => destruct G as [vs'|e] eqn:EV'; [|discriminate EV]
      end.
      injection EV as <-. cbn in EY.
      destruct (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec o h u) as [[r|w]|w] eqn:Ev; try discriminate EY.
      match type of EY with
      | match ?G with _ => _ end = _ => destruct G as [ws'|w'] eqn:EY'; [|discriminate EY]
      end.
      injection EY as <-. cbn.
      rewrite (Hu w u' Hok0 ltac:(first [exact Ev|reflexivity]) ltac:(first [exact Eu|reflexivity])).
      erewrite IHl; [reflexivity|try reflexivity; eassumption ..].
  - (* attribute *)
    destruct Hok as ((en & Hen) & _).
    unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Hv.
    destruct (Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT arg) as [x'|] eqn:Hx';
      [|discriminate Hv].
    destruct (Spec.base_talg.talg_att_value Att2_eq_dec SkJ_eq_dec JA x' att) as [v'|] eqn:Hav;
      [|discriminate Hv].
    injection Hv as Ev. subst v'.
    apply Proofs.base_talg.talg_att_value_spec_proof in Hav.
    destruct Hav as (Ev & tyJ & HinA). subst v.
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    assert (HinD : In (inr (x', att), tyJ)
                     (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ))).
    { rewrite EJs. exact HinA. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinD)
      as (tyJ' & HmJ).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f _ _ Hf HmJ)
      as (u2 & Hu2 & Hf2).
    rewrite Hf2. f_equal.
    destruct (JNf en arg Hen) as (x'' & rJ & Hnf & HrowJ & Hprov).
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hnf in Hx'.
    injection Hx' as Hx'. subst x''.
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd HrowJ) as HreJ.
    destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ
                h arg rJ Henum Hset Hsrc Hdst HsJ0 Hh
                (Proofs.pi_universal_nodup_s14.s14_prov_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                   En2_eq_dec JP arg rJ Hprov))
      as (a & a' & Ea & Ea' & Hsame).
    rewrite Ea in He.
    cbn [Spec.pi_universal.pu_flat_sk] in Hu2.
    unfold Spec.pi_universal.pu_eval_row in Hu2.
    rewrite HreJ, Ea' in Hu2.
    cbn [Spec.pi_universal.pu_bind] in Hu2.
    destruct a' as [ra'|ta'].
    2: { exfalso. discriminate Hu2. }
    destruct a as [ra|ta];
      unfold Spec.pi_universal_nodup.pun_val_same in Hsame; [|contradiction Hsame].
    subst ra'.
    revert He Hu2. cbn [Spec.pi_universal.pu_bind].
    repeat (match goal with |- context [match ?X with _ => _ end] => destruct X end);
      intros H1 H2; try discriminate H1; try discriminate H2.
    injection H1 as <-. injection H2 as <-. reflexivity.
  - discriminate Hv.
  - discriminate Hv.
  - (* labelled null *)
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h))
      as [u|] eqn:Hl; [|discriminate He].
    injection He as Eu. subst u.
    unfold Spec.delta_inst.dl_of_option, Spec.base_talg.talg_sk_value in Hv.
    destruct (Spec.base_talg.talg_gen_mem Att2_eq_dec SkJ_eq_dec (inl s)
                (Spec.base_talg.talg_sks JA)) eqn:Hm; [|discriminate Hv].
    injection Hv as <-.
    destruct (proj1 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec SkJ_eq_dec _ _) Hm)
      as (tyJ & HinA).
    assert (HinD : In (inl s, tyJ)
                     (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ))).
    { rewrite EJs. exact HinA. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinD)
      as (tyJ' & HmJ).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f _ _ Hf HmJ)
      as (u2 & Hu2 & Hf2).
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    rewrite Hf2. f_equal.
    cbn [Spec.pi_universal.pu_flat_sk] in Hu2. rewrite Hl in Hu2.
    injection Hu2 as E. exact (eq_sym E).
  - injection He as <-. injection Hv as <-. reflexivity.
Qed.

Print Assumptions pns_core_proof.

(* The step itself. *)
Lemma pun_step_nat_sks_proof : Proofs.pi_universal_nodup_iface.pun_step_nat_sks.
Proof.
  unfold Proofs.pi_universal_nodup_iface.pun_step_nat_sks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk y ty Hy.
  refine (pns_reduce_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk y ty Hy _).
  intros w u1 Hw Hi1.
  destruct y as [s|[x att]].
  2: exact (pns_fw_inr_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk x att ty Hy w u1 Hw Hi1).
  pose proof HsK as HsK0.
  destruct HsK0 as (KSch & _ & KDr & KSat & _ & KDl).
  destruct (pns_extract V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
              M k KT KA JT JA DK dk _ ty KDl Hdk Hy)
    as (a & bt & v & w' & Ha & Hbt & Hv & Ew & Hw').
  rewrite Hw in Hw'. injection Hw' as Ew'. subst w'. subst w.
  cbn [Spec.delta_inst.delta_reprT] in Ha. injection Ha as Ea. subst a.
  cbn [Spec.base_transform.tf_apply] in Hbt.
  destruct (Spec.base_transform.tf_sk_img SkK_eq_dec k s) as [b|] eqn:Hks;
    [|discriminate Hbt].
  injection Hbt as Eb. subst b.
  assert (Hin : In (s, ty) (Spec.base_instance.inst_sks KP)).
  { eapply Proofs.pi_universal_nodup_base.pun_D_inl_key;
      [exact HsK|exact (Proofs.base_term_type.maps_to_in _ _ _ Hy)]. }
  destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps SkK_eq_dec _ s ty Hin)
    as (ty' & Hm).
  destruct (Proofs.pi_universal_nodup_s14.s14_precomp_rels En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP h k hk Hpre) as [HG HS].
  destruct (Proofs.pi_universal_nodup_natural.pnn_precomp_sk En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
              SkK_eq_dec o KP h k hk s ty' HS Hm)
    as (w0 & u & Hl & Hku & Heval).
  rewrite Hks in Hku. injection Hku as Eu. subst u.
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT _ hk fk _ _ Hfk Hy)
    as (u1' & Hu1 & Hi1').
  rewrite Hi1 in Hi1'. injection Hi1' as Eu. subst u1'.
  cbn [Spec.pi_universal.pu_flat_sk] in Hu1. rewrite Hl in Hu1.
  injection Hu1 as Ew0. subst w0.
  pose proof Hk as Hk1. destruct Hk1 as (_ & _ & _ & Hksort & _).
  destruct (Hksort s ty' Hm) as (u & Hku & Hsort).
  rewrite Hks in Hku. injection Hku as Eu. subst u.
  assert (Hok : pns_att_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP bt).
  { refine (pns_att_ok_of_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP
              (Spec.pi_inst.pi_dec_collage JP
                 ([] ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                    (Spec.base_sig.sig_sorts
                       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage JP)))
                    [bt])) _ bt _ Hsort).
    intros arg en H. exists en.
    exact (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
             Cls java_tys obj_test JP [] [bt] [] arg en H). }
  exact (pns_core_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk bt u1 v Hok Heval Hv).
Qed.

Print Assumptions pun_step_nat_sks_proof.
