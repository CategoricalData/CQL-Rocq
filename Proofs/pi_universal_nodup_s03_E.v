(* pi_universal_nodup_s03_E: part E of step s03 (s03_E), assembled from
   its three cases via Proofs.pi_universal_nodup_s03_cls.s03_resp_of_cases:
   fk (s03_Efk.s03_E_fk), att (s03_Eatt.s03_E_att), talg
   (s03_Etalg.s03_E_talg); then pun_step_flat_valid_proof. *)
From Stdlib Require Import List.
From CqlCoq Require Spec.pi_universal Spec.delta_inst.
From CqlCoq Require Proofs.pi_universal Proofs.pi_universal_nodup_iface
  Proofs.pi_universal_nodup_s03 Proofs.pi_universal_nodup_s03_cls
  Proofs.pi_universal_nodup_s03_Efk Proofs.pi_universal_nodup_s03_Eatt
  Proofs.pi_universal_nodup_s03_Etalg.

Lemma s03_E_proof : Proofs.pi_universal_nodup_s03.s03_E.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf.
  pose proof HJ as HJ'. destruct HJ' as (_ & _ & _ & _ & _ & HD).
  destruct (Proofs.pi_universal.pu_flat_ok_inv _ _ _ _ _ _ _ _ _ _ _ _ Hf)
    as (Hsrc & _).
  eapply (Proofs.pi_universal_nodup_s03_cls.s03_resp_of_cases
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
            M JT JA DJ); [exact HD|exact Hsrc| | |].
  - exact (Proofs.pi_universal_nodup_s03_Efk.s03_E_fk V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f
      Henum Hset Hn1 Hn2 HJ Hh Hf).
  - exact (Proofs.pi_universal_nodup_s03_Eatt.s03_E_att V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f
      Henum Hset Hn1 Hn2 HJ Hh Hf).
  - exact (Proofs.pi_universal_nodup_s03_Etalg.s03_E_talg V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f
      Henum Hset Hn1 Hn2 HJ Hh Hf).
Qed.

Definition pun_step_flat_valid_proof :
  Proofs.pi_universal_nodup_iface.pun_step_flat_valid :=
  Proofs.pi_universal_nodup_s03.pun_step_flat_valid_of_E s03_E_proof.

Print Assumptions s03_E_proof.
Print Assumptions pun_step_flat_valid_proof.
