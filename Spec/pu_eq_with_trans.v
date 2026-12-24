(* Piece pu-eq-with-trans: chaining pu_eq_with facts whose judgment
   theories differ.

   Spec.pi_universal.pu_eq_with P js u v is provability of u = v (empty
   context) in pu_th_with P js [u; v]: P's collage with js declared and
   the accepted external values of u and v declared. So
   pu_eq_with P js u v and pu_eq_with P js v w are read in two theories,
   and the theory of [u; w] need not declare v's values. This file
   states:
     - pu_eq_with_trans: the two facts give u = w provable in the common
       theory pu_th_with P js [u; v; w], which declares the values of
       all three terms;
     - pu_eq_with_trans_in: the same in any judgment theory
       pu_th_with P js' ts that declares at least what
       pu_th_with P js [u; v; w] declares (so that chains of more than
       two links can be built in one theory);
     - pu_eq_with_symm: pu_eq_with is symmetric (the theories of [u; v]
       and [v; u] declare the same values, in another order).
   The conclusion is NOT pu_eq_with P js u w: that would drop v's
   values, which can lose equations (Examples/
   pi_decider_to_eqI_declare.v); dropping them is another piece.

   Named propositions only, no proofs (Proofs/pu_eq_with_trans.v).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_instance Spec.pi_universal
  Spec.declare_monotone.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Transitivity, in the common theory of the three terms.             *)
(* ------------------------------------------------------------------ *)

(* u = v provable with js and the values of u, v declared, and v = w
   provable with js and the values of v, w declared, give u = w
   provable (empty context) with js and the values of u, v and w
   declared. *)
Definition pu_eq_with_trans : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (u v w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js v w ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js
         [u; v; w])
      [] u w.

(* The same, read in any judgment theory pu_th_with P js' ts whose
   declared list (Spec.declare_monotone.dm_declared: js' then the
   accepted values of ts) contains every entry of the declared list of
   pu_th_with P js [u; v; w]. *)
Definition pu_eq_with_trans_in : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js js' : list (Obj * Ty))
         (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
         (u v w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    incl (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec P
            js [u; v; w])
         (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec P
            js' ts) ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js v w ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js' ts)
      [] u w.

(* ------------------------------------------------------------------ *)
(* Symmetry.                                                           *)
(* ------------------------------------------------------------------ *)

(* u = v provable with js and the values of u, v declared gives v = u
   provable with js and the values of v, u declared. *)
Definition pu_eq_with_symm : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js v u.
