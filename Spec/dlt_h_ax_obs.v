(* dlt-h-ax-obs: obligation AX_obs of the reduction of dpf-l-transfer.
   T's schema equations whose two sides have a type sort (observation
   equations) are read, by the model of Spec.dlt_model, as provably
   equal terms of D.

   In words: take the run's data, terms g, s of D and their
   translations g', s' into y(t), with the run's premises
   (Spec.dlt_model.dlt_run g s g' s'). Take any equation e of T's
   schema (Spec.base_schema.sch_eqs of the target schema
   Spec.base_mapping.map_dst M), as it enters a collage
   (Spec.base_collage.sch_eq_to_col), and any type ty. Then
   Spec.dlt_model.dlt_ax_ok holds at sort inl ty for e's context and
   sides: if the context is declared in y(t)'s theory and both sides
   have sort inl ty there, every good environment E reads the two
   sides as values that are provably equal in the goal's theory
   (Spec.dlt_model.dlt_relT).

   The type sort is not a filter on e: an equation whose sides are of
   an entity sort makes the premises on dlt_sortY false for every ty.

   dlt_h_AX_obs is stated inside a section with the same section data,
   in the same order, as Spec.dlt_model's DLTM, so it takes the same
   arguments. dlt_h_AX_obs_all closes it over every choice of that
   data with Spec.dlt_model.dlt_all, as Spec.dpf_l_transfer.dpf_l_transfer
   is closed. Both are propositions, not proved here. *)
From Stdlib Require Import List.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_schema Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.delta_inst Spec.dlt_model.

Section DLTM.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable fk_var : V.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj.
  Variable YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  (* Terms of D (tm1) and terms of y(t) (tm2). *)
  Local Abbreviation tm1 :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 :=
    (Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).

  (* The run's premises, at this section's data. *)
  Local Abbreviation run :=
    (Spec.dlt_model.dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Obj_eq_dec fk_var dY fuel M t YT YA DO).

  (* dlt_ax_ok, at this section's data. *)
  Local Abbreviation ax_ok :=
    (Spec.dlt_model.dlt_ax_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Obj_eq_dec M t YT DO).

  (* Obligation AX_obs: T's schema equations of a type sort. *)
  Definition dlt_h_AX_obs : Prop :=
    forall (g s : tm1) (g' s' : tm2), run g s g' s' ->
    forall (e : Spec.base_collage.col_eq V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           (ty : Ty),
      In e (map Spec.base_collage.sch_eq_to_col
              (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M))) ->
      ax_ok g s g' s' (inl ty) (Spec.base_collage.ceq_ctx e)
        (Spec.base_collage.ceq_lhs e) (Spec.base_collage.ceq_rhs e).
End DLTM.

(* The obligation closed over every choice of the run's data. *)
Definition dlt_h_AX_obs_all : Prop := Spec.dlt_model.dlt_all (@dlt_h_AX_obs).
