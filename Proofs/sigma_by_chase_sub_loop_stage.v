(* sbc2_loop_stage from sbc2_round_stage (piece sigma-by-chase). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.

Lemma slp_g_up_inj {Gen V : Type} (a b : ch_g Gen V) :
  ch_g_up a = ch_g_up b -> a = b.
Proof.
  destruct a as [n x], b as [n' x']. unfold ch_g_up; cbn.
  intros E; injection E as -> ->; reflexivity.
Qed.

Lemma slp_s_up_inj {Sk V : Type} (a b : ch_s Sk V) :
  ch_s_up a = ch_s_up b -> a = b.
Proof.
  destruct a as [n x], b as [n' x']. unfold ch_s_up; cbn.
  intros E; injection E as -> ->; reflexivity.
Qed.

Theorem sbc2_loop_stage_proof :
  Proofs.sigma_by_chase_iface2.sbc2_round_stage ->
  Proofs.sigma_by_chase_iface2.sbc2_loop_stage.
Proof.
  intros HR.
  unfold sbc2_loop_stage.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co
    d_po d_s fuel rfuel n fuel_s M I out C eds0.
  cbv zeta.
  induction n as [|n IH]; intros igb isb r r' J t J' t' Hst H;
    cbn [ch_loop] in H; cbv zeta in H.
  - destruct (ch_triggers _ _ _ _ _ _ _ _ _ _ _ _ J) as [[|tr ts]|w] eqn:Et;
      try discriminate H.
    injection H as _ <- <-. eauto.
  - destruct (ch_triggers _ _ _ _ _ _ _ _ _ _ _ _ J) as [[|tr ts]|w] eqn:Et;
      try discriminate H.
    + injection H as _ <- <-. eauto.
    + cbn iota in H.
      destruct (ch_round _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J (tr :: ts)) as [[J1 u]|w]
        eqn:Er; [|discriminate H].
      destruct (ch_compose _ _ _ _ t u) as [t1|e] eqn:Ec; [|discriminate H].
      destruct (HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk (ch_g Gen V)
        (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) x o o_s d_in d_co d_po d_s fuel rfuel
        n fuel_s M I out C eds0 igb isb J t ch_g_up ch_s_up (tr :: ts) J1 u t1
        slp_g_up_inj slp_s_up_inj Hst Et Er Ec) as (igb' & isb' & Hst').
      exact (IH igb' isb' _ _ _ _ _ _ Hst' H).
Qed.

Print Assumptions sbc2_loop_stage_proof.
