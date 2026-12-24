(* Proof for piece sigma-types-commute. Statement: Spec/sigma_types_commute.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_mapping Spec.base_collage Spec.base_decide
  Spec.base_saturate Spec.base_talg Spec.base_translate Spec.base_diverge_guard
  Spec.base_saturate_correct Spec.sigma_tables Spec.base_mapping_check
  Spec.sigma_types_iff.
From CqlCoq Require Spec.sigma_types_commute.
From CqlCoq Require Import Proofs.sigma_types_commute_presents
  Proofs.sigma_types_commute_assemble Proofs.sigma_types_commute_fsort
  Proofs.sigma_types_commute_facts.
Set Warnings "-register-all".

Theorem sigma_types_commute_proof : Spec.sigma_types_commute.sigma_types_commute.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
         Hset _ Hrun.
  pose proof Hset as [_ [_ [Hwf [Hre [_ [_ HdJ]]]]]].
  pose proof Hrun as [_ [_ Hsg]].
  pose proof (sigma_pres_of_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsg) as Hsp.
  pose proof (presents_of_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv dJ fuelJ M _ o HdJ Hsg) as PJ.
  eapply (br_commute_of_tr_tot V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
            Obj_eq_dec M c g TI o); [exact Hset | exact Hrun | |].
  - eapply fact_tr_of; eassumption.
  - eapply fact_tot_of; eassumption.
Qed.

Print Assumptions sigma_types_commute_proof.
