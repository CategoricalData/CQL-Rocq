(* Piece pi-values-sorted: the values pi_inst.v lists for a type have
   that type as their sort in the collage I's decider is built on.
   When pi_inst.v finished (answer o) and listed values (po_values o =
   Some vs), every term u in the list that key_lookup finds for a type
   ty in vs (the list pi_inst.v's pi_vals_get reads) has, in the empty
   context, the sort inl ty against the theory of pi_dec_collage IP
   (po_declared o): I's collage with the external values pi_inst.v
   declared. Hence two listed values of one type form a question
   base_decide_sound.v's question_ok is about, in that theory and the
   empty context.

   Assumptions:
     - pu_decider_right on dI (pi_universal.v): I's decider, once
       built, answers rightly for any collage with accepted external
       values declared;
     - pi_inst... = pi_ok o, and po_values o = Some vs.
   None on the well-formedness of I or its schema, none on M, dY, the
   step limit or the size bound, none on NoDup of any list.
*)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound
  Spec.pi_inst Spec.pi_universal.

(* Every value pi_inst.v lists at the type ty has the sort ty (a type,
   inl) in the empty context, against the theory of I's collage with
   the values pi_inst.v declared to I's decider (po_declared o). *)
Definition pi_values_sorted : Prop :=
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
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty)
         (us : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some us ->
    In u us ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      nil u
    = Some (inl ty).

(* The same setting: any two values pi_inst.v lists at one type ty make
   a question that question_ok accepts, in the empty context, against
   the theory of I's collage with po_declared o declared. *)
Definition pi_values_question_ok : Prop :=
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
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty)
         (us : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (u u' : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some us ->
    In u us ->
    In u' us ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      nil u u'.
