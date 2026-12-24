(* pun_step_flat_ok: PROVED.
   The helpers are in Proofs/pi_universal_nodup_s02_lemmas.v:
   - s02_repr: a row x of entity en of J has a representative u of
     sort en (from saturate_correct_proof);
   - s02_eval_row: h sends a closed J-term of entity sort en to a row of
     Pi_M(I) at en (from evalsound's part1 with no declared values, and
     ev_closed);
   - s02_part_gen: a part P has y(pp_en P)'s generator row xg, and
     (s, xg) is a generator of Delta_M(y(pp_en P)) over pp_en P;
   - s02_flat_ok: the statement in Section form; generators via
     pun_tf_keys, nulls via pun_D_inl_key / hom-valid (inl) and
     delta_null_types_gen + atts_of_setting (inr). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal
  Proofs.pi_universal_nodup_s02_lemmas.
Set Warnings "-register-all".

Lemma pun_step_flat_ok_proof : Proofs.pi_universal_nodup_iface.pun_step_flat_ok.
Proof.
  unfold Proofs.pi_universal_nodup_iface.pun_step_flat_ok.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h _ Hset _ Hdst HSJ Hhom.
  pose proof HSJ as (HJ & HwfJ & _).
  eapply Proofs.pi_universal_nodup_s02_lemmas.s02_flat_ok; eassumption.
Qed.

Print Assumptions pun_step_flat_ok_proof.
