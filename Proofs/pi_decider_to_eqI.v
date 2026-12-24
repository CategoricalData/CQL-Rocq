(* Proofs for piece pi-decider-to-eqI. Statement: Spec/pi_decider_to_eqI.v
  . Proves pi_decider_to_eq_with_proof: pi_decider_to_eq_with and
   pi_decider_to_eqI_proof: pi_decider_to_eqI. No axioms.
   Route (Examples/pi_decider_to_eqI_sanity.v):
   pu_decider_right on the built theory with no declared values gives
   soundness of d_equal; Proofs.declare_monotone rewrites the declared
   collage and lifts provability to the larger theory pu_th_with reads. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.pi_inst Spec.pi_universal
  Spec.pi_decider_to_eqI.
From CqlCoq Require Proofs.declare_monotone.
Set Warnings "-register-all".

Lemma pi_decider_to_eq_with_proof : pi_decider_to_eq_with.
Proof.
  unfold pi_decider_to_eq_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel IP js w v R Q A.
  destruct (d fuel (pi_dec_collage IP js)) as [q|why] eqn:Eb; [|discriminate A].
  simpl in A.
  assert (H := R fuel _ q [] Eb (fun p (H : In p []) => match H with end)).
  rewrite (Proofs.declare_monotone.declare_monotone_nil_proof) in H.
  destruct (H [] w v Q) as [Heq _]. specialize (Heq A).
  unfold pu_eq_with, pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof).
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof) in Heq.
  eapply Proofs.declare_monotone.declare_monotone_provable_proof; [|exact Heq].
  apply incl_appl. apply incl_refl.
Qed.

Lemma pi_decider_to_eqI_proof : pi_decider_to_eqI.
Proof.
  unfold pi_decider_to_eqI.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd dI fuel IP o w v R Q A.
  exact (pi_decider_to_eq_with_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls
           java_tys obj_test Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d dI fuel
           IP (po_declared o) w v R Q A).
Qed.

Print Assumptions pi_decider_to_eq_with_proof.
Print Assumptions pi_decider_to_eqI_proof.
