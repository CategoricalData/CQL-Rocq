(* sbc5_sks_cls (piece sigma-by-chase):
   every labelled null of the pushout is a null of J renamed into the C
   node (the parts' fronts and backs have none).  Reuses sqs_round_sks
   of Proofs.sigma_by_chase_sub3_qsks. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_instance Spec.rel_chase.
From CqlCoq Require Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_qsks.

Theorem sbc5_sks_cls_proof : Proofs.sigma_by_chase_iface5.sbc5_sks_cls.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_sks_cls.
  intros Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx k ty Hin.
  destruct (Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps & Hap & _ & Hall).
  destruct Hctx as (_ & _ & _ & _ & Hr & _).
  assert (Hsk : forall p, In p ps ->
            inst_sks (chp_front p) = [] /\ inst_sks (chp_back p) = []).
  { intros p Hp.
    destruct (Hall p Hp) as (s0 & r & e0 & _ & _ & _ & _ & _ & _ & _ & _ & Hf & _ & _ & Hbk & _).
    rewrite Hf, Hbk. cbn [inst_sks]. split; reflexivity. }
  destruct (Proofs.sigma_by_chase_sub3_qsks.sqs_round_sks _ _ _ _ _ _ _ _ _ _ _
              inj_g inj_s _ _ _ _ _ _ _ _ _ _ Hr Hap Hsk k ty Hin) as (c & -> & Hc0).
  cbn [ch_rename_pres inst_sks] in Hc0.
  apply in_map_iff in Hc0 as ([s0 ty0] & Eg & Hs0). cbn in Eg.
  injection Eg as E1 E2. subst c ty0.
  exists s0. split; [reflexivity | exact Hs0].
Qed.
Print Assumptions sbc5_sks_cls_proof.
