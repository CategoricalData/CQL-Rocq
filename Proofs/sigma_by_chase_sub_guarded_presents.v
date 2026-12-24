(* Proof of sbc2_guarded_presents (leaf of sigma-by-chase):
   unfold the guarded run to saturation's own run, then apply
   saturate_correct_proof with the decider's right answers. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_collage Spec.base_instance
  Spec.base_saturate Spec.base_diverge_guard Spec.sigma_by_chase
  Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Proofs.base_saturate_correct.

Theorem sbc2_guarded_presents_proof : Proofs.sigma_by_chase_iface2.sbc2_guarded_presents.
Proof.
  unfold Proofs.sigma_by_chase_iface2.sbc2_guarded_presents.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test Vd Tyd Symd Fkd Attd
    Gend Skd Objd End o d fuel Q T _ _ Hr Hg.
  unfold saturate_inst_guarded, saturate_guarded in Hg.
  destruct (diverge_guard End Fkd Gend o (inst_sch Q) (inst_collage Q))
    as [r|w] eqn:Edg.
  - destruct r as [|fk]; [|discriminate].
    unfold Spec.base_saturate.saturate_inst.
    injection Hg as Hg.
    unfold saturate in Hg.
    destruct (sat_en_collage (inst_sch Q) (inst_collage Q)) as [Z|w] eqn:EZ;
      [|discriminate].
    destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate].
    refine (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
      Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel Q Z q T
      EZ Eq (Hr fuel Z q Eq) _).
    unfold saturate_inst, saturate. rewrite EZ, Eq. exact Hg.
  - discriminate.
Qed.

Print Assumptions sbc2_guarded_presents_proof.
