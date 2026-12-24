(* Proofs for piece pi-fk-path-comp. Statement: Spec/pi_fk_path_comp.v.

   pi_fk_path_comp_proof, at the end of this file, proves the statement
   (see the note below). Everything here is Qed and closed (Print
   Assumptions at the end).

   File layout (all helper files are Required here, none Requires this
   file):
     Proofs/pi_fk_path_comp_reduce.v  the old content of this file,
         unchanged: lengths reduced to pfc_want_long_all
         (pfc_main_of_long_all: pfc_want_long_all -> pi_fk_path_comp).
     Proofs/pi_fk_path_comp_want.v, _short.v  R2, lengths 0 and 1.
     Proofs/pi_fk_path_comp_long.v  length >= 2, conditional:
         pfl_want_long_all_given_proof (faithful -> inhab_D -> inhab_I
         -> pfc_want_long, per setting).

   Also here:
     - The faithfulness premise is discharged: it is
       Proofs.dpf_to_ppf_bridge.dpf_to_ppf_bridge_proof applied to
       Proofs.delta_pres_decider_faithful.delta_pres_decider_faithful_proof
       (pfc_faithful_all below).
     - pfc_main_of_inhab: pfc_inhab_all -> pi_fk_path_comp, where
       pfc_inhab_all says: at every setting, pfl_inhab_D and pfl_inhab_I
       (the two inhabitation premises of _long, unchanged).

   pfc_inhab_all is not proved, and the final proof does not use it. As
   stated the two premises quantify over every accepted value of every
   Java type and every term list ts, so they need not hold at a setting
   (a Java type with no closed term in I). *)
(* The statement has the premise pu_enum_complete. It is
   proved, closed, as Proofs.pi_fk_path_comp_enum_iface.pfce_main (from
   the wide sibling piece plus lit_bridge). pi_fk_path_comp_proof is at
   the end of this file. The term pfc_faithful_all is in
   Proofs/pi_fk_path_comp_faith.v, so that wide_long.v can Require it
   without a Require cycle. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_mapping Spec.base_instance Spec.pi_inst
  Spec.delta_pres_decider_faithful Spec.dpf_to_ppf_bridge
  Spec.pi_plan_fixed_given_faithful.
From CqlCoq Require Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_path_comp_long
  Proofs.delta_pres_decider_faithful Proofs.dpf_to_ppf_bridge
  Proofs.pi_fk_path_comp_faith.
Set Warnings "-register-all".

(* ppf_delta_faithful holds at every argument. *)
Definition pfc_faithful_all :=
  Proofs.pi_fk_path_comp_faith.pfc_faithful_all.

(* The inhabitation premises of Proofs/pi_fk_path_comp_long.v, at every
   setting. *)
Definition pfc_inhab_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Proofs.pi_fk_path_comp_long.pfl_inhab_D V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Att2_eq_dec Obj_eq_dec o
    /\ Proofs.pi_fk_path_comp_long.pfl_inhab_I V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
      Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o.

(* The statement from the inhabitation premises alone. *)
Theorem pfc_main_of_inhab : pfc_inhab_all -> pi_fk_path_comp.
Proof.
  intros H. apply Proofs.pi_fk_path_comp_reduce.pfc_main_of_long_all.
  unfold Proofs.pi_fk_path_comp_reduce.pfc_want_long_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  destruct (H V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    as [HiD HiI].
  exact (Proofs.pi_fk_path_comp_long.pfl_want_long_all_given_proof
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
           Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
           (fun fk_var => pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
           HiD HiI).
Qed.

Print Assumptions pfc_main_of_inhab.

(* The statement, closed through the enum interface (23 Dec 2026): pfce_main in Proofs/pi_fk_path_comp_enum_iface.v. *)
From CqlCoq Require Proofs.pi_fk_path_comp_enum_iface.

Theorem pi_fk_path_comp_proof : pi_fk_path_comp.
Proof. exact Proofs.pi_fk_path_comp_enum_iface.pfce_main. Qed.

Print Assumptions pi_fk_path_comp_proof.
