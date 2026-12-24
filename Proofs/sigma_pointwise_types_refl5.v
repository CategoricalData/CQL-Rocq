(* Helper for piece sigma-pointwise:
   closes refl4_objJ of Proofs/sigma_pointwise_types_refl4.v and states
   the remaining parts (refl4_den, refl4_eqsT) as the open gaps, with the
   conditional theorem for pw_ty_gap_reflect. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise
  Spec.base_saturate Spec.base_saturate_correct Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_tables.
From CqlCoq Require Import Proofs.sigma_pres.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_onto
  Proofs.sigma_pointwise_types_refl4.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma refl4_objJ_proof : Proofs.sigma_pointwise_types_refl4.refl4_objJ.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset.
  destruct Hset as (Hws & Hws2 & Hts & Hwf & Hresp & Hdopf & Hiwf & Hsch & HPI & Hd & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  cbv zeta.
  exact (Proofs.sigma_pointwise_types_onto.lok1_J (Vd := Vd) (Fk1d := F1d) (Att1d := A1d)
           java_tys obj_test fk_var M I (sgt_out_pres o) Hws2 Hts Hwf Hiwf Hsch HJ Heqs).
Qed.

(* The gap now reduces to the two remaining refl4 parts. *)
Theorem pw_ty_gap_reflect_of_refl5 :
  Proofs.sigma_pointwise_types_refl4.refl4_den ->
  Proofs.sigma_pointwise_types_refl4.refl4_eqsT ->
  Proofs.sigma_pointwise_types.pw_ty_gap_reflect.
Proof.
  intros Hden HeqsT.
  exact (Proofs.sigma_pointwise_types_refl4.pw_ty_gap_reflect_of_refl4_parts
           refl4_objJ_proof Hden HeqsT).
Qed.

Print Assumptions refl4_objJ_proof.
Print Assumptions pw_ty_gap_reflect_of_refl5.
