(* pi-universal-nodup: top file.
   Proved via the wide reading of literals (which reading is meant is an
   open question):
   Proofs/pi_universal_nodup_assembly.v proves
     pun_assembly: (15 steps of Proofs/pi_universal_nodup_iface.v) ->
                    Spec.pi_universal_nodup.pi_universal_nodup,
   and each step is proved in its own file, listed in the imports below. *)
From CqlCoq Require Spec.pi_universal_nodup.
From CqlCoq Require Proofs.pi_universal_nodup_assembly
  Proofs.pi_universal_nodup_s01 Proofs.pi_universal_nodup_s02
  Proofs.pi_universal_nodup_s03_E Proofs.pi_universal_nodup_s04
  Proofs.pi_universal_nodup_s05 Proofs.pi_universal_nodup_s06_HB
  Proofs.pi_universal_nodup_s07 Proofs.pi_universal_nodup_s08
  Proofs.pi_universal_nodup_s09 Proofs.pi_universal_nodup_s10_core
  Proofs.pi_universal_nodup_s11 Proofs.pi_universal_nodup_s12
  Proofs.pi_universal_nodup_s13 Proofs.pi_universal_nodup_s14
  Proofs.pi_universal_nodup_s15.

Definition pi_universal_nodup_proof : Spec.pi_universal_nodup.pi_universal_nodup :=
  Proofs.pi_universal_nodup_assembly.pun_assembly
    Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step
    Proofs.pi_universal_nodup_s02.pun_step_flat_ok_proof
    Proofs.pi_universal_nodup_s03_E.pun_step_flat_valid_proof
    Proofs.pi_universal_nodup_s04.pun_step_rows_unique_pic_proof
    Proofs.pi_universal_nodup_s05.pun_step_claim3_rows_proof
    Proofs.pi_universal_nodup_s06_HB.pun_step_onto_HB_proof
    Proofs.pi_universal_nodup_s07.pun_step_onto_HS_proof
    Proofs.pi_universal_nodup_s08.pun_step_onto_HRG_proof
    Proofs.pi_universal_nodup_s09.pun_step_onto_HRA_proof
    Proofs.pi_universal_nodup_s10_core.pun_step_onto_HE_proof
    Proofs.pi_universal_nodup_s11.pun_step_nat_Trow_proof
    Proofs.pi_universal_nodup_s12.pun_step_nat_Ttm_proof
    Proofs.pi_universal_nodup_s13.pun_step_nat_on_proof
    Proofs.pi_universal_nodup_s14.pun_step_nat_gens_proof
    Proofs.pi_universal_nodup_s15.pun_step_nat_sks_proof.

Print Assumptions pi_universal_nodup_proof.
