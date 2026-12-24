From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_wide_bridge.
Set Warnings "-register-all".

Lemma pun_eval_sound_wide_step : Proofs.pi_universal_nodup_iface.pun_eval_sound_wide.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h u v _ Hset Hsrc Hdst HsJ Hhom H.
  eapply Proofs.pi_universal_nodup_wide_bridge.pun_eval_sound_wide;
    [exact Hset | exact Hsrc | exact Hdst | exact HsJ | exact Hhom | reflexivity | exact H].
Qed.

Print Assumptions pun_eval_sound_wide_step.
