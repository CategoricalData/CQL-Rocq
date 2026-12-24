(* Piece pi-inst-sat-finish: when pi_inst answers, it answers from I's
   finished saturation.
   pi_inst.v computes Pi_M(I) in two steps: it saturates I
   (base_saturate.v's saturate_inst, with I's decider dI and the step
   limit fuel); when that finishes with tables IT, the answer is
   pi_of_tables on I's presentation IP and on IT. So the rows of I
   (sat_en), their representatives (sat_repr) and the generators of I's
   type algebra (pi_talg_gens IP IT) that an answer of pi_inst is built
   from are those of the tables IT of that one saturation. Two
   statements:
     pi_inst_sat_finish_eq  when saturating I finishes with IT, pi_inst
                            is pi_of_tables on IP and IT, whatever it
                            answers (the form to rewrite with);
     pi_inst_sat_finish     pi_inst answers pi_ok o if and only if
                            saturating I finishes with some tables IT
                            and pi_of_tables on IP and IT answers
                            pi_ok o.
   pi_of_tables reads IP as well as IT (I's typeside, I's collage for
   the decider, I's labelled nulls and attributes); nothing here says
   the answer depends on IT alone.
   No well-formedness is assumed, and no NoDup on any entity list: both
   facts hold of every input the types allow, since they say only how
   pi_inst is put together.
   Not here: the definitions (pi-inst, base-saturate); the case where
   saturation stops (pi_inst.v's pi_inst_sat_stop_passed); I's type
   algebra as talg_of builds it (base-talg); the parts side (what
   pi_prep fixes, pi-parts-by-prep).*)

From CqlCoq Require Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.pi_inst.

(* When saturating I (decider dI, step limit fuel) finishes with tables
   IT, Pi_M(I) is pi_of_tables on I's presentation IP and on IT, with
   the same deciders, step limit, size bound and mapping. *)
Definition pi_inst_sat_finish_eq : Prop :=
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
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
        java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT.

(* Pi_M(I) answers pi_ok o if and only if saturating I (decider dI,
   step limit fuel) finishes with some tables IT and pi_of_tables on
   IP and IT answers pi_ok o. *)
Definition pi_inst_sat_finish : Prop :=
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
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o
    <->
    exists IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj,
      Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
        = Spec.base_saturate.run_ok IT
      /\ Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT
         = Spec.pi_inst.pi_ok o.
