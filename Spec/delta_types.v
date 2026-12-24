(* Piece delta-types: Delta keeps the data values unchanged.
   Paper, Remark `PiDeltapreservetypes` (7-migration.tex lines 177-183):
   the type algebra of Delta_F J is that of J,
   (Delta_F J)_t = J_t (Def. `Deltadef`, line 49) / iso (line 180).
   Lean: `delta_restrict_iso`, proved by `Iso.refl _`.
   CQL: DeltaAlgebra.talg0 returns J.algebra().talg(); the Delta
   instance's nulls sks() are that algebra's sks.

   Here: whenever Delta along M of J (its tables J and its type algebra
   A) gives a result, the result's type algebra is A itself (same
   labelled nulls with the same types, same equations, same order), and
   the labelled nulls of the result's presentation are A's.

   Two forms:
     delta_types          for any tables and any type algebra passed to
                          delta_inst;
     delta_types_of_inst  for J a presentation whose saturation finished
                          within the given step count and whose type
                          algebra was then built (base-talg's talg_of).
   Not here: the definition of Delta (delta-inst); Delta on transforms
   and naturality in J (delta-trans); Example 7.2 (delta-empty-schema).*)

From CqlCoq Require Import Spec.base_decide Spec.base_collage
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.delta_inst.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/delta_types.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* The law. When Delta along M of the tables J with type algebra A
   finishes with a result out (no lookup failed), then
     - the type algebra of out is A: the same labelled nulls with their
       types and the same equations (paper: (Delta_F J)_t = J_t;
       CQL: talg0() = J.algebra().talg());
     - the labelled nulls of out's presentation over S are A's nulls
       with their types (CQL: DeltaInstance.sks() = alg.talg().sks).
   No condition on M, J or A beyond the run finishing. *)
Definition delta_types : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj),
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    Spec.delta_inst.dlo_talg out = A /\
    Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres out)
      = Spec.base_talg.talg_sks A.

(* The same law, with J an instance presentation over T (the target of
   M): saturating J with the decider d and the step count fuel finished
   with the tables JT (it did not run out of steps or stop), and J's type
   algebra built from those tables is A (base-talg: talg_of on J's
   schema and collage; talg_inst is exactly these two steps). Then, when
   Delta along M of (JT, A) finishes with out, the type algebra of out
   is J's type algebra A, and the labelled nulls of out's presentation
   are A's. Runs that do not finish (saturation out of steps, or any
   stop) are not covered. *)
Definition delta_types_of_inst : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj),
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel I
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) JT
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT A
    = Spec.delta_inst.dl_ok out ->
    Spec.delta_inst.dlo_talg out = A /\
    Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres out)
      = Spec.base_talg.talg_sks A.
