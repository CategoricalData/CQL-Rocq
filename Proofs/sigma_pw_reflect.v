(* Proof of piece sigma-pw-reflect: reflection of provable equality along a
   discrete opfibration. Assembly of the helpers in
   Proofs/sigma_pw_reflect_*.v: reflect_core (sigma_pw_reflect_k.v) with
   K1_proof (sigma_pw_reflect_pl.v) and EQ, built by EQ_of_sch
   (sigma_pw_reflect_hs.v) from EQsch (sigma_pw_reflect_eq.v). No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise
  Spec.sigma_pw_reflect Spec.sigma_pres Spec.sigma_tables
  Spec.base_saturate_correct.
From CqlCoq Require Import Proofs.sigma_pres Proofs.sigma_pw_reflect_k
  Proofs.sigma_pw_reflect_pl Proofs.sigma_pw_reflect_hs Proofs.sigma_pw_reflect_eq.
From CqlCoq Require Proofs.sigma_pw_onto.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma sigma_pw_reflect_proof : Spec.sigma_pw_reflect.sigma_pw_reflect.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset t s s' u u' w w' Hs Hs' Hu Hu' Hw Hw' Hp.
  destruct Hset as (HsS & _ & _ & Hwf & _ & Hdopf & Hiwf & Hsch & _ & _ & Hsgt).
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
    as (HJ & _ & Hg & Heqs).
  apply (Proofs.sigma_pw_onto.fib_in (En1d := E1d) (En2d := E2d) M) in Hs, Hs'.
  destruct Hs as [_ Hs]. destruct Hs' as [_ Hs'].
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory, sort_of in *.
  pose proof (K1_proof (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
            (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
            (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I Hwf HsS Hdopf Hiwf Hsch)
    as HK1.
  pose proof (EQ_of_sch (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
            (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
            (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I _ Hwf Hiwf HK1 Heqs
            (EQsch (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
              (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
              (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I _ HsS Hdopf Hiwf
              Hsch HJ)) as HEQ.
  eapply (reflect_core (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
            (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
            (Skd := Skd) (Objd := Od) java_tys obj_test fk_var M I _ Hwf HsS Hdopf Hiwf
            Hsch HJ Hg HK1 HEQ); eassumption.
Qed.

Print Assumptions sigma_pw_reflect_proof.
