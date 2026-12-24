(* Proofs for piece base-inst-model-sound.
   Statements: Spec/base_inst_model_sound.v.

   Helpers:
     Proofs/base_inst_model_sound_lookup.v  symbol-table lookups of a collage
     Proofs/base_inst_model_sound_core.v    ims_same is a PER; eval vs subst;
                                            sound_of_model (soundness from (1),(2))
     Proofs/base_inst_model_sound_part1.v   part1_gen (part (1)) and
                                            part2_gen (part (2)) under
                                            sat_presents, talg_of, sch_wf's
                                            attribute clause, ims_declares_enough. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_inst_model_sound.
From CqlCoq Require Spec.base_schema_check Spec.base_schema.
From CqlCoq Require Proofs.base_saturate_correct.
From CqlCoq Require Import Proofs.base_inst_model_sound_core
  Proofs.base_inst_model_sound_part1.

Theorem inst_model_is_model_proof : inst_model_is_model.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls jt ot Vd Tyd Syd Fkd Atd Gnd Skd Obd End
    d fuel I Z q T A js ms Hwf Hiwf HZ Hq Har HT Hta Hms th.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk Att
    Gen Sk Obj Vd Tyd Syd Fkd Atd Gnd Skd Obd End d fuel I Z q T HZ Hq Har HT) as Hsat.
  assert (Hae : forall a en ty,
    In (a, (en, ty)) (Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I)) ->
    In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch I))).
  { intros a en ty H. destruct Hwf as [_ [_ [_ [Hat _]]]]. exact (proj2 (Hat a en ty H)). }
  split.
  - intros c t s rho rho' _ Hs Hv. eapply part1_gen; eassumption.
  - intros c l r s rho rho' Hin Hcd Hl Hr Hv. eapply part2_gen; eassumption.
Qed.

Theorem inst_model_sound_proof : inst_model_sound.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls jt ot Vd Tyd Syd Fkd Atd Gnd Skd Obd End
    d fuel I Z q T A js ms c l r s rho rho' Hwf Hiwf HZ Hq Har HT Hta Hms Hpv Hs Hv.
  destruct (inst_model_is_model_proof V Ty En Sym Fk Att Gen Sk Obj Cls jt ot Vd Tyd
    Syd Fkd Atd Gnd Skd Obd End d fuel I Z q T A js ms Hwf Hiwf HZ Hq Har HT Hta Hms)
    as [P1 P2].
  eapply sound_of_model; [exact P1|exact P2|exact Hpv|exact Hs|exact Hv].
Qed.

Print Assumptions inst_model_is_model_proof.
Print Assumptions inst_model_sound_proof.
