(* dpf_to_ppf_bridge: the proposition delta_pres_decider_faithful
   (Spec/delta_pres_decider_faithful.v) implies
   ppf_delta_faithful (Spec/pi_plan_fixed_given_faithful.v) for
   every choice of ppf_delta_faithful's arguments: the types V, Ty,
   Sym, En1, Fk1, Att1, En2, Fk2, Att2, Obj, Cls, the type table
   java_tys, the class test obj_test, the ten equality deciders, the
   variable fk_var, the decider dY, the step limit fuel and the
   mapping M.

   The arguments are quantified after the implication, so a caller who
   has delta_pres_decider_faithful gets ppf_delta_faithful at its own
   arguments, in particular "forall fk_var, ppf_delta_faithful...
   fk_var dY fuel M" for fixed java_tys, obj_test, deciders, dY, fuel,
   M, the form pi_plan_fixed_given_faithful and its users take.

   Statement only; the proof is in Proofs/dpf_to_ppf_bridge.v. *)

From CqlCoq Require Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_mapping
  Spec.delta_pres_decider_faithful Spec.pi_plan_fixed_given_faithful.

Definition dpf_to_ppf_bridge : Prop :=
  Spec.delta_pres_decider_faithful.delta_pres_decider_faithful ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set
                 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Obj),
    @Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY
      fuel M.
