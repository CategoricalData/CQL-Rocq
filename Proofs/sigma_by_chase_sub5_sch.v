(* sbc5_sch (piece sigma-by-chase):
   the pushout's presentation is on C. *)
From CqlCoq Require Import Spec.rel_chase Spec.rel_colimit.
From CqlCoq Require Proofs.rel_colimit Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_iface5 Proofs.sigma_by_chase_sub3_qgens.

Theorem sbc5_sch_proof : Proofs.sigma_by_chase_iface5.sbc5_sch.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_sch.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx.
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  destruct (Proofs.sigma_by_chase_sub3_qgens.sq_round_out _ _ _ _ _ _ _ _ _ _ _
              inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (A & B & j & k & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  rewrite HJ'.
  exact (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
           _ _ _ _ _ _ _ Hp).
Qed.
Print Assumptions sbc5_sch_proof.
