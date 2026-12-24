(* Piece declare-conservative-inhabited: declaring extra external values
   whose types already have a closed term proves no new equation between
   terms the smaller theory sorts.

   pi_inst.v's pi_declare C js adds, for each (o, ty) of js, the
   equation o = o with empty context after C's equations; so (o, ty)
   becomes a symbol of the theory with no arguments and result sort ty.
   Declaring a value whose type had no closed term can make new
   equations provable (Examples/pi_inst_complete_declare.v: c = d).
   This file states the converse that is true: when every type of an
   extra value already has a closed term in the smaller theory, an
   equation between two terms the smaller theory sorts that is provable
   in the larger theory is provable in the smaller one. At three levels:
     - pi_declare on any collage Z, any context;
     - pu_th_with, both of its lists free, any context;
     - pu_eq_with, js against js ++ extra.

   "Has a closed term in theory th": some term w with
   sort_of th [] w = Some (inl ty). The empty context rules out
   variables; w may hold generators, labelled nulls and external values,
   as long as th sorts it.

   No condition on whether the extra values are accepted by the class
   test: pi_declare does not read it and declares every entry of its
   list, so every extra value is covered by the hypothesis.

   Definitions only and named propositions, no proofs (they go in
   Proofs/declare_conservative_inhabited.v).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_sound Spec.base_collage
  Spec.base_saturate_correct Spec.base_instance Spec.base_sig
  Spec.pi_inst Spec.pi_universal Spec.declare_monotone.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Closed terms.                                                       *)
(* ------------------------------------------------------------------ *)

(* The type ty has a closed term in the theory th: some term that th
   sorts in the empty context, with sort ty. *)
Definition dci_inhabited {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (ty : Ty) : Prop :=
  exists w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th [] w = Some (@inl Ty En ty).

(* Every entry (o, ty) of l has a type ty with a closed term in th. *)
Definition dci_all_inhabited {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (l : list (Obj * Ty)) : Prop :=
  forall p : Obj * Ty, In p l ->
    dci_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th (snd p).

(* ------------------------------------------------------------------ *)
(* pi_declare on any collage.                                          *)
(* ------------------------------------------------------------------ *)

(* Z's theory is the smaller one, Z with extra declared the larger.
   If every type of an extra value has a closed term in Z's theory, and
   u and v each have a sort in Z's theory in the context c, then u = v
   provable in c in the larger theory is provable in c in Z's theory. *)
Definition declare_conservative_inhabited : Prop :=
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
         (extra : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    dci_all_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) extra ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) c u = Some s) ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) c v = Some s) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_declare Z extra))
      c u v ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z)
      c u v.

(* ------------------------------------------------------------------ *)
(* pu_th_with, both lists free.                                        *)
(* ------------------------------------------------------------------ *)

(* pu_th_with P js1 ts1 is the smaller theory, pu_th_with P js2 ts2 the
   larger. If every value the larger declares (dm_declared P js2 ts2)
   has a type with a closed term in the smaller theory, and u and v
   each have a sort in the smaller theory in c, then u = v provable in
   c in the larger theory is provable in c in the smaller one. The two
   declared lists need not be related by inclusion. *)
Definition declare_conservative_inhabited_th_with : Prop :=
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
    dci_all_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js1 ts1)
      (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
         P js2 ts2) ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
            P js1 ts1)
         c u = Some s) ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
            P js1 ts1)
         c v = Some s) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js2 ts2)
      c u v ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js1 ts1)
      c u v.

(* ------------------------------------------------------------------ *)
(* pu_eq_with: js ++ extra down to js.                                 *)
(* ------------------------------------------------------------------ *)

(* The smaller theory is the one pu_eq_with P js u v reads,
   pu_th_with P js [u; v]. If every type of an extra value has a closed
   term there, and u and v each have a sort there (empty context), then
   pu_eq_with P (js ++ extra) u v gives pu_eq_with P js u v. *)
Definition declare_conservative_inhabited_eq_with : Prop :=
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
         (js extra : list (Obj * Ty))
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    dci_all_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
         P js [u; v])
      extra ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
            P js [u; v])
         [] u = Some s) ->
    (exists s : Ty + En,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
         (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
            P js [u; v])
         [] v = Some s) ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P (js ++ extra) u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u v.
