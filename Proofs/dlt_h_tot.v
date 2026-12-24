(* dlt-h-tot, proof file.
   dlt_h_TOT_all_proof: tot_gen (Proofs/dlt_h_tot_core.v) instantiated at
   the run's model in Proofs/dlt_h_tot_inst.v (ti_main), with the object
   case discharged by Proofs/dlt_h_tot_obj.v (tho_obj). No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.dlt_model Spec.dlt_h_tot Spec.dpf_l_transfer.
From CqlCoq Require Proofs.dlt_h_tot_inst Proofs.dlt_h_tot_obj.
Set Warnings "-register-all".

Theorem dlt_h_TOT_all_proof : Spec.dlt_h_tot.dlt_h_TOT_all.
Proof.
  unfold Spec.dlt_h_tot.dlt_h_TOT_all, Spec.dlt_model.dlt_all,
    Spec.dlt_h_tot.dlt_h_TOT.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
    g s g' s' Hrun c u srt E HG HY.
  destruct Hrun as ((HS & HT & Hts & HM & HR & HA & HD) & _ & Hq & Hg & Hs).
  exact (Proofs.dlt_h_tot_inst.ti_main java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO HT Hts HR HA HD g s g' s'
    (Proofs.dlt_h_tot_obj.tho_obj java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HS HT Hts HM HR HA HD
       g s g' s' Hq Hg Hs)
    c E u srt HG HY).
Qed.

Print Assumptions dlt_h_TOT_all_proof.
