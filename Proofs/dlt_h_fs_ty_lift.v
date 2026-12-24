(* dlt-h-fs-ty helper: from the core readback
   induction (Proofs.dlt_h_fs_ty_core.core_main, in D's own collage theory)
   to the statements: transfer of provable to dlt_DT g s by
   declare_monotone, then the type part (dlt_h_FS_ty_all) and the entity
   part (dlt_h_FS_en_all, for the sibling piece dlt-h-fs-en). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.dlt_model Spec.dlt_h_fs_ty Spec.dlt_h_fs_en Spec.dpf_l_transfer
  Spec.pi_universal Spec.pi_inst Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Proofs.declare_monotone Proofs.dlt_h_fs_ty_core Proofs.dlt_h_fs_ty_en.
Set Warnings "-register-all".

(* provable in an instance's own collage theory gives provable in the
   theory with any list of values declared. *)
Lemma fsty_lift {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (u v : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)) [] u v ->
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I js)) [] u v.
Proof.
  intro H.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
             V Ty En Sym Fk Att Gen Sk Obj I js).
  pose proof (Proofs.declare_monotone.declare_monotone_provable_proof
      V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.inst_collage I) [] js [] u v (incl_nil_l js)) as DP.
  rewrite (Proofs.declare_monotone.declare_monotone_nil_proof
             V Ty En Sym Fk Att Gen Sk Obj (Spec.base_collage.inst_collage I)) in DP.
  exact (DP H).
Qed.

Theorem fsty_ty_all : Spec.dlt_h_fs_ty.dlt_h_FS_ty_all.
Proof.
  unfold Spec.dlt_h_fs_ty.dlt_h_FS_ty_all, Spec.dlt_model.dlt_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  unfold Spec.dlt_h_fs_ty.dlt_h_FS_ty.
  intros g s g' s' Hrun u u' ty E Hor Hso.
  destruct Hrun as (Hset & _ & _ & Hg & Hs).
  destruct Hset as (HS & HT & Hts & HM & HR & HA & HD).
  assert (Ht : Spec.delta_inst.delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
                 Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT u = Spec.delta_inst.dl_ok u')
    by (destruct Hor as [[-> ->]|[-> ->]]; assumption).
  destruct (Proofs.dlt_h_fs_ty_core.core_main java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HS HT Hts HM HR HA HD
              E u (inl ty) u' Hso Ht) as (R & HR' & Hpv).
  exists R. split; [exact HR'|].
  unfold Spec.dlt_model.dlt_eqD, Spec.dlt_model.dlt_DT, Spec.pi_universal.pu_th_with.
  apply fsty_lift. exact Hpv.
Qed.

(* The entity readback, in the exact shape of the sibling row's statement (Spec.dlt_h_fs_en.dlt_h_FS_en_all). *)
Theorem fsty_en_all : Spec.dlt_h_fs_en.dlt_h_FS_en_all.
Proof.
  unfold Spec.dlt_h_fs_en.dlt_h_FS_en_all, Spec.dlt_model.dlt_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  unfold Spec.dlt_h_fs_en.dlt_h_FS_en.
  intros g s g' s' Hrun u u' en1 E Hor Hso.
  destruct Hrun as (Hset & _ & _ & Hg & Hs).
  destruct Hset as (HS & HT & Hts & HM & HR & HA & HD).
  assert (Ht : Spec.delta_inst.delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
                 Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT u = Spec.delta_inst.dl_ok u')
    by (destruct Hor as [[-> ->]|[-> ->]]; assumption).
  destruct (Proofs.dlt_h_fs_ty_core.core_main java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HS HT Hts HM HR HA HD
              E u (inr en1) u' Hso Ht) as (x & Hx & Hpv).
  exists x. split.
  - exact (Proofs.dlt_h_fs_ty_en.nf_read Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT _ _ E u' x Hx).
  - unfold Spec.dlt_model.dlt_eqD, Spec.dlt_model.dlt_DT, Spec.pi_universal.pu_th_with.
    apply fsty_lift. exact Hpv.
Qed.
