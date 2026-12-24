(* Piece delta-empty-schema: Delta to the empty schema gives the data
   values alone.
   Paper, Example `ex:underlying_typealg` (7-migration.tex lines 57-64):
   for the unique map !: (empty schema) -> S, Delta_! I is the
   underlying Type-algebra of I, Delta_{!_S}(I) ~= I_t. The empty
   (initial) schema is the one with an empty entity category (Example
   `initial_schema`, 6-instances.tex lines 165-171).
   Lean: `delta_bang_iso`, for any mapping bang out of `emptySchema`.
   CQL: `empty: Ty` is Schema.terminal (no entities, attributes,
   foreign keys or equations); DeltaAlgebra.en reads rows per source
   entity, and talg0 returns J.algebra().talg().

   Here: whenever Delta along a mapping M whose source schema has no
   entities, of J (its tables J and its type algebra A), gives a result
   out, then out is exactly A's data and nothing else:
     - no rows, no foreign key values, no attribute values;
     - its type algebra is A;
     - its presentation over M's source has no generators, A's labelled
       nulls with their types, and as equations A's equations (as terms
       over the source schema), those whose two sides are the same term
       left out.

   Two forms, as in delta-types:
     delta_empty_schema          any tables and type algebra passed to
                                 delta_inst;
     delta_empty_schema_of_inst  J a presentation whose saturation
                                 finished within the given step count and
                                 whose type algebra was then built
                                 (base-talg's talg_of).
   Only finished runs are covered.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Definitions.                                                        *)
(* ------------------------------------------------------------------ *)

(* The empty schema on the typeside ts: no entities, no foreign keys,
   no attributes, no equations.  CQL: `empty: ts`, evaluated by
   Schema.terminal(ts).  The paper's initial schema (empty entity
   category). *)
Definition empty_schema {V Ty En Sym Fk Att Obj : Type}
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    : Spec.base_schema.schema V Ty En Sym Fk Att Obj :=
  Spec.base_schema.Build_schema ts [] [] [] [].

(* A term of a type algebra (no foreign keys, attributes or instance
   generators; its labelled nulls are the type algebra's generators) read
   as a term over any schema whose labelled nulls are those same
   generators: every constructor kept as it is. *)
Definition talg_term_as_term {V Ty Sym Fk Att Gen Sk Att2 Obj : Type}
    (t : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
    : Spec.base_term.term V Ty Sym Fk Att Gen (Spec.base_talg.talg_gen Sk Att2) Obj :=
  Spec.base_term.term_fold
    (fun x => Spec.base_term.t_var V Ty Sym Fk Att Gen _ Obj x)
    (fun o ty => Spec.base_term.t_obj V Ty Sym Fk Att Gen _ Obj o ty)
    (fun f args => Spec.base_term.t_sym V Ty Sym Fk Att Gen _ Obj f args)
    (fun (k : Empty_set) _ => match k with end)
    (fun (a : Empty_set) _ => match a with end)
    (fun (g : Empty_set) => match g with end)
    (fun s => Spec.base_term.t_sk V Ty Sym Fk Att Gen _ Obj s)
    t.

(* A type algebra's equations as equations of an instance on a schema
   with entities En1, foreign keys Fk1, attributes Att1, generators
   rows of Delta: each (a, b) becomes a = b with both sides read by
   talg_term_as_term, in A's order; an equation whose two sides are then
   the same term (base-term's term_eqb) is left out. *)
Definition talg_eqs_as_inst_eqs {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    : list (Spec.base_instance.inst_eq V Ty Sym Fk1 Att1
              (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj) :=
  flat_map
    (fun e =>
       let a := @talg_term_as_term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                  Sk Att2 Obj (fst e) in
       let b := @talg_term_as_term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                  Sk Att2 Obj (snd e) in
       if Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec a b
       then []
       else [Spec.base_instance.Build_inst_eq a b])
    (Spec.base_talg.talg_eqs A).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/delta_empty_schema.v). Statements only.    *)
(* ------------------------------------------------------------------ *)

(* The law. M is a mapping whose source schema has no entities (the
   paper's initial schema; CQL's `empty: Ty` is one such). When Delta
   along M of the tables J with type algebra A finishes with out, out
   is A's data alone: no rows, no foreign key or attribute values, type
   algebra A, and the presentation over M's source with no generators,
   A's labelled nulls, and A's equations. No other condition on M, J or
   A. *)
Definition delta_empty_schema : Prop :=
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
    Spec.base_schema.sch_ens (Spec.base_mapping.map_src M) = [] ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    out = Spec.delta_inst.mk_delta_out [] [] [] A
            (Spec.base_instance.Build_inst_pres
               (Spec.base_mapping.map_src M) []
               (Spec.base_talg.talg_sks A)
               (talg_eqs_as_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec A)).

(* The same law, with J an instance presentation I over M's target:
   saturating I with the decider d and the step count fuel finished
   with the tables JT, and I's type algebra built from those tables is
   A (base-talg: talg_of on I's schema and collage). Then, when Delta
   along M of (JT, A) finishes with out, out is A's data alone, as
   above. Runs that do not finish (saturation out of steps, or any
   stop) are not covered. *)
Definition delta_empty_schema_of_inst : Prop :=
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
    Spec.base_schema.sch_ens (Spec.base_mapping.map_src M) = [] ->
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
    out = Spec.delta_inst.mk_delta_out [] [] [] A
            (Spec.base_instance.Build_inst_pres
               (Spec.base_mapping.map_src M) []
               (Spec.base_talg.talg_sks A)
               (talg_eqs_as_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec A)).
