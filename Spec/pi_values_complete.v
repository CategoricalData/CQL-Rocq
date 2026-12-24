(* Piece pi-values-complete: the values pi_inst.v lists at a type cover
   every value of that type in I.
   When pi_inst.v finished (answer o) and listed values (po_values o =
   Some vs), every term u of I with no variables whose sort in I is the
   type ty (pi_universal.v's pu_sortI: the theory of I's collage with
   the external values pi_inst.v declared, po_declared o, and the
   accepted external values of u declared) is provably equal in I
   (pi_universal.v's pu_eqI, the same reading, with the accepted
   external values of both terms declared) to some value v that the
   listing holds at ty: v is in the list that key_lookup finds for ty in
   vs, the list pi_inst.v's pi_vals_get reads when it chooses values for
   a free null.

   Hypotheses, each needed (without any one of them, some input breaks
   the fact):
     - pu_enum_complete: a class that can be listed lists every value
       the class test accepts;
     - pu_decider_right on dI: I's decider, once built, answers rightly
       for any collage with accepted external values declared;
     - sch_wf on I's schema and inst_wf on I (base_schema_check.v,
       base_instance_check.v);
     - pi_inst... = pi_ok o, and po_values o = Some vs.
   No hypothesis on the step limit or the size bound beyond pi_ok, none
   on M, on dY, or on NoDup of any list.
*)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_instance_check Spec.base_saturate
  Spec.pi_inst Spec.pi_universal.

(* Every value of a type ty in I (a term with no variables that has sort
   ty in I, read as pi-universal reads it) is provably equal in I to a
   value pi_inst.v listed at ty, when values were listed. *)
Definition pi_values_complete : Prop :=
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
         (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_instance.inst_sch IP) ->
    Spec.base_instance_check.inst_wf java_tys obj_test IP ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP o u
      = Some (inl ty) ->
    exists (us : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
           (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
      Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some us
      /\ In v us
      /\ Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP o u v.
