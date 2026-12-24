(* Assembly of the R4 sub-step of the sigma_by_chase proof:
   the three pieces of Proofs.sigma_by_chase_iface4 give
   Proofs.sigma_by_chase_iface2.sbc2_read_r4.
   (->)  q ~J q'  gives  back q ~P back q'  (back_hom); q ~J q by
         symmetry and transitivity, so back q ~P p and back q' ~P p'
         (back_theta); then p ~P p' by symmetry and transitivity in P.
   (<-)  theta_hom. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_iface4.
From CqlCoq Require Proofs.lit_bridge.

Theorem sbc4_assembly :
  sbc4_back_hom -> sbc4_back_theta -> sbc4_theta_hom ->
  Proofs.sigma_by_chase_iface2.sbc2_read_r4.
Proof.
  intros Hbh Hbt Hth.
  unfold sbc2_read_r4.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n
    fuel_s M I out C eds0 igb isb J t.
  cbv zeta. intros Hok.
  specialize (Hbh V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n
    fuel_s M I out C eds0 igb isb J t).
  specialize (Hbt V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n
    fuel_s M I out C eds0 igb isb J t).
  specialize (Hth V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n
    fuel_s M I out C eds0 igb isb J t).
  cbv zeta in Hbh, Hbt, Hth.
  specialize (Hbh Hok). specialize (Hbt Hok). specialize (Hth Hok).
  unfold sbc2_r4.
  intros p p' q q' Hp Hp'. split.
  - intros HQ.
    destruct (Hbh q q' HQ) as (l & r & Hl & Hr & HLP).
    unfold sbc2_litp in *.
    assert (HQs := Proofs.lit_bridge.lit_provable_sym_proof _ _ _ _ _ _ _ _ _
                     _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ).
    assert (HQq := Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
                     _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ HQs).
    assert (HQq' := Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
                     _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQs HQ).
    destruct (Hbt p q Hp HQq) as (l1 & Hl1 & Hl1p).
    destruct (Hbt p' q' Hp' HQq') as (r1 & Hr1 & Hr1p).
    rewrite Hl in Hl1. injection Hl1 as <-.
    rewrite Hr in Hr1. injection Hr1 as <-.
    (* p ~ l ~ r ~ p' *)
    assert (Hpl := Proofs.lit_bridge.lit_provable_sym_proof _ _ _ _ _ _ _ _ _
                     _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl1p).
    exact (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpl
             (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HLP Hr1p)).
  - intros HP. exact (Hth p p' q q' Hp Hp' HP).
Qed.

Print Assumptions sbc4_assembly.
