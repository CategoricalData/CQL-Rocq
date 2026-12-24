(* Piece declare-monotone: declaring more external values keeps
   provability and sorts.

   pi_inst.v's pi_declare C js adds, for each (o, ty) of js, the
   equation o = o with empty context after C's equations. This file
   states that a larger list keeps every sort and every provable
   equation a smaller list gave, at three levels:
     - pi_declare on any collage Z (the form pu_decider_right reads);
     - pu_th_with (the theory a judgment about terms of an instance is
       read in), with its two lists js and ts;
     - pu_sort_with and pu_eq_with with a larger js.
   And how declaring composes:
     - pi_declare Z [] is Z; declaring l1 then l2 is declaring l1 ++ l2;
     - pi_dec_collage IP js is pi_declare (inst_collage IP) js, also at
       js = [];
     - pi_declare (pi_dec_collage IP js0) js is
       pi_dec_collage IP (js0 ++ js).

   "Larger" is list inclusion (Stdlib's incl: every entry of the
   smaller list is an entry of the larger), so order and repetition do
   not matter and an appended list is larger. No condition is put on
   the added values: pi_declare does not read the class test.

   Definitions only and named propositions, no proofs (they go in
   Proofs/declare_monotone.v).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_sound Spec.base_collage
  Spec.base_saturate_correct Spec.base_instance Spec.base_sig
  Spec.pi_inst Spec.pi_universal.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The list pu_th_with declares.                                       *)
(* ------------------------------------------------------------------ *)

(* The external values pu_th_with java_tys obj_test Ty_eq_dec P js ts
   declares: js, then the accepted external values of the terms ts at
   the types of P's collage (pi_universal.v 203-208). By definition,
   pu_th_with... P js ts is the theory of
   pi_dec_collage P (dm_declared... P js ts). Computes. *)
Definition dm_declared {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
    : list (Obj * Ty) :=
  js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts
             (Spec.base_collage.col_sig
                (Spec.base_collage.inst_collage P)))
          ts.

(* ------------------------------------------------------------------ *)
(* How declaring composes.                                             *)
(* ------------------------------------------------------------------ *)

(* Declaring nothing gives the collage back. *)
Definition declare_monotone_nil : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj),
    Spec.pi_inst.pi_declare Z [] = Z.

(* Declaring l1 and then l2 is declaring l1 ++ l2. *)
Definition declare_monotone_app : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (l1 l2 : list (Obj * Ty)),
    Spec.pi_inst.pi_declare (Spec.pi_inst.pi_declare Z l1) l2
    = Spec.pi_inst.pi_declare Z (l1 ++ l2).

(* pi_dec_collage is pi_declare on I's collage, for every list,
   the empty one included. *)
Definition declare_monotone_dec_collage : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty)),
    Spec.pi_inst.pi_dec_collage IP js
    = Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage IP) js.

(* Declaring js on the collage pi_dec_collage gives for js0 is the
   collage pi_dec_collage gives for js0 ++ js. *)
Definition declare_monotone_compose : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js0 js : list (Obj * Ty)),
    Spec.pi_inst.pi_declare (Spec.pi_inst.pi_dec_collage IP js0) js
    = Spec.pi_inst.pi_dec_collage IP (js0 ++ js).

(* ------------------------------------------------------------------ *)
(* Declaring keeps the sorts of the theory.                            *)
(* ------------------------------------------------------------------ *)

(* The sorts (kb_tys) of Z's theory with l declared are those of Z's
   theory: declaring adds no type and no entity, so a context declared
   over one is declared over the other. *)
Definition declare_monotone_tys : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (l : list (Obj * Ty)),
    Spec.base_decide_free.kb_tys
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l))
    = Spec.base_decide_free.kb_tys (Spec.base_saturate_correct.col_theory Z).

(* ------------------------------------------------------------------ *)
(* A larger list keeps sorts and provability: pi_declare.              *)
(* ------------------------------------------------------------------ *)

(* A sort the theory of Z with l1 declared gives a term, in any
   context, the theory of Z with a larger l2 declared gives it too. *)
Definition declare_monotone_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (l1 l2 : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    incl l1 l2 ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l1))
      c t = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l2))
      c t = Some s.

(* An equation provable, in any context, in the theory of Z with l1
   declared is provable in the theory of Z with a larger l2 declared. *)
Definition declare_monotone_provable : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (l1 l2 : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    incl l1 l2 ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l1))
      c u v ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l2))
      c u v.

(* ------------------------------------------------------------------ *)
(* A larger list keeps sorts and provability: pu_th_with.              *)
(* ------------------------------------------------------------------ *)

(* The judgment theories pu_th_with P js1 ts1 and pu_th_with P js2 ts2,
   when the second declares every value the first declares: a sort the
   first gives, in any context, the second gives too. *)
Definition declare_monotone_th_with_sort : Prop :=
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
         (js1 js2 : list (Obj * Ty))
         (ts1 ts2 : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    incl (dm_declared java_tys obj_test Ty_eq_dec P js1 ts1)
         (dm_declared java_tys obj_test Ty_eq_dec P js2 ts2) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js1 ts1)
      c t = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js2 ts2)
      c t = Some s.

(* Same lists: an equation provable, in any context, in the first
   theory is provable in the second. *)
Definition declare_monotone_th_with_provable : Prop :=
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
         (js1 js2 : list (Obj * Ty))
         (ts1 ts2 : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    incl (dm_declared java_tys obj_test Ty_eq_dec P js1 ts1)
         (dm_declared java_tys obj_test Ty_eq_dec P js2 ts2) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js1 ts1)
      c u v ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js2 ts2)
      c u v.

(* ------------------------------------------------------------------ *)
(* A larger js keeps pu_sort_with and pu_eq_with.                      *)
(* ------------------------------------------------------------------ *)

(* A sort pu_sort_with gives u with js1 declared, it gives u with a
   larger js2 declared. *)
Definition declare_monotone_sort_with : Prop :=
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
         (js1 js2 : list (Obj * Ty))
         (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    incl js1 js2 ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js1 u = Some s ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js2 u = Some s.

(* u = v provable with js1 declared is provable with a larger js2
   declared. *)
Definition declare_monotone_eq_with : Prop :=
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
         (js1 js2 : list (Obj * Ty))
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    incl js1 js2 ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js1 u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js2 u v.
