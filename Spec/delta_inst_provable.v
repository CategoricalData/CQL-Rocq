(* Piece delta-inst-provable: provable equality in a schema's theory
   carries into the theory of an instance presentation on that schema,
   after closed instance terms of the right sorts are put for the
   context's variables.

   The schema's theory is the theory of its collage,
   col_to_kb (sch_collage T), at generators and labelled nulls Empty_set
   (a schema term has neither). The instance's theory is the theory of
   its collage, col_theory (inst_collage I), at the instance's Gen, Sk;
   provable there in the empty context is base_saturate_correct's
   pres_provable (paper: ~=_{E u E'}, Def. 4.32, Def. 6.13; the
   generators are constants).

   A schema term is read as an instance term with base_collage's
   col_sch_lift, the lift inst_collage's schema equations are built with
   (CQL: convert()).

   Two propositions, no proofs:
     delta_inst_provable_incl  the schema theory's provable equalities
                               hold in the instance theory, same context
                               (paper Def. 4.32 with E inside E u E';
                               Lean Provable.inclC);
     delta_inst_provable       the same, then substituted along a context
                               morphism from the empty context into the
                               equation's context (paper Def. 4.16 rule
                               3; Coq pv_subst), concluded as
                               pres_provable.
   Not here: Delta, tables, rows, mappings, saturation, deciders.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_mapping_eqs.

(* ------------------------------------------------------------------ *)
(* (a) Inclusion: provable over the schema's collage, at Empty_set     *)
(* generators and labelled nulls, gives provable over the instance's   *)
(* collage, in the same context, for the lifted terms.                 *)
(* ------------------------------------------------------------------ *)

Definition delta_inst_provable_incl : Prop :=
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
         (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (l r : Spec.base_schema.sch_term V Ty Sym Fk Att Obj),
    Spec.base_instance.inst_sch I = T ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.base_collage.sch_collage T))
      c l r ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage I))
      c
      (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) l)
      (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) r).

(* ------------------------------------------------------------------ *)
(* (b) The bridge: provable over the schema's collage in context c,    *)
(* and sigma gives each variable of c a closed term of its sort over   *)
(* the instance's collage (a context morphism [] -> c). Then the       *)
(* lifted, substituted terms are provably equal from all of the        *)
(* instance's collage equations, in the empty context.                 *)
(* ------------------------------------------------------------------ *)

Definition delta_inst_provable : Prop :=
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
         (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (l r : Spec.base_schema.sch_term V Ty Sym Fk Att Obj)
         (sigma : V -> Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_instance.inst_sch I = T ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.base_collage.sch_collage T))
      c l r ->
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage I))
      [] c sigma ->
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I
      (Spec.base_decide_sound.tm_subst sigma
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) l))
      (Spec.base_decide_sound.tm_subst sigma
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) r)).
