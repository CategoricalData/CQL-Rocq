(* dlt-h-ax-ts: the typeside part of obligation AX, one of the premises
   of the reduction of Spec.dpf_l_transfer.dpf_l_transfer.

   In words: take any run of dpf_l_transfer (dlt_run g s g' s': the
   setting holds, the decider of y(t) is right, g and s are accepted in
   D, and g, s translate into y(t) as g', s'). Take any equation e of
   T's typeside (an element of ts_eqs (sch_ts (map_dst M))), cast to an
   equation of a collage over T's entities by ts_eq_to_col, and any sort
   srt. If the context of e is declared in y(t)'s theory dlt_Yth g' s',
   and both sides of e have sort srt in that context, then under every
   environment E that gives each variable of the context a valid value
   (a row of YT for an entity, a term of D of that type in the goal's
   theory for a type), the two sides read as related values: D-terms
   that the goal's theory dlt_DT g s proves equal in the empty context,
   or the same row. That last part is Spec.dlt_model.dlt_ax_ok.

   dlt_h_AX_ts_all is the same statement for every choice of the run's
   data (types, java_tys, obj_test, deciders of equality, fk_var, dY,
   fuel, M, t, YT, YA, DO), closed with Spec.dlt_model.dlt_all.

   Only the typeside equations are covered here; T's schema equations
   are other obligations. Statements only; no proofs. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_collage Spec.base_schema Spec.base_typeside
  Spec.base_mapping Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.delta_inst Spec.dlt_model.
Set Warnings "-register-all".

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

  Local Abbreviation tm1 :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 :=
    (Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).

  (* ---------------------------------------------------------------- *)
  (* Obligation AX_ts: the typeside equations of T.                    *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_AX_ts : Prop :=
    forall (g s : tm1) (g' s' : tm2),
      Spec.dlt_model.dlt_run java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s' ->
    forall (e : Spec.base_collage.col_eq V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           srt,
      In e (map Spec.base_collage.ts_eq_to_col
              (Spec.base_typeside.ts_eqs
                 (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)))) ->
      Spec.dlt_model.dlt_ax_ok java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Obj_eq_dec M t YT DO g s g' s' srt
        (Spec.base_collage.ceq_ctx e)
        (Spec.base_collage.ceq_lhs e) (Spec.base_collage.ceq_rhs e).
End DLTM.

(* The obligation closed over every choice of the run's data, as
   Spec.dpf_l_transfer.dpf_l_transfer is. *)
Definition dlt_h_AX_ts_all : Prop := Spec.dlt_model.dlt_all (@dlt_h_AX_ts).
