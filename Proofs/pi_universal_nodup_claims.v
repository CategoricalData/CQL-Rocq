(* pi_universal_nodup_claims.v -- helpers toward claims (1) and (3)
   of Spec.pi_universal_nodup.pun_bijection (piece pi-universal-nodup).

   Claims (1) and (3) are not proved in this file; it holds only
   Qed-closed helpers. Proofs/pi_universal_nodup_assembly.v derives the
   claims from the step Props of Proofs/pi_universal_nodup_iface.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_inst_complete Spec.pi_universal_nodup
  Spec.pi_fk_sound Proofs.pi_inst_complete.
Set Warnings "-register-all".

Section PicEq.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

Local Notation PIC IP u v :=
  (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u v).

Lemma pun_pic_symm IP u v : PIC IP u v -> PIC IP v u.
Proof.
  intro H.
  apply Proofs.pi_inst_complete.picR_pic_eq.
  apply Proofs.pi_inst_complete.picR_symm.
  apply Proofs.pi_inst_complete.pic_eq_picR. exact H.
Qed.

Lemma pun_pic_trans IP u v w : PIC IP u v -> PIC IP v w -> PIC IP u w.
Proof.
  intros H1 H2.
  apply Proofs.pi_inst_complete.picR_pic_eq.
  eapply Proofs.pi_inst_complete.picR_trans.
  - apply Proofs.pi_inst_complete.pic_eq_picR. exact H1.
  - apply Proofs.pi_inst_complete.pic_eq_picR. exact H2.
Qed.

End PicEq.

Print Assumptions pun_pic_symm.
Print Assumptions pun_pic_trans.
