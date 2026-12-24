(* Piece eval-types: Eval keeps the data values unchanged.
   Paper, eq:Gamma_preserves_types (8-double_cat.tex lines 103-116):
   (Gamma_M J)(tau) = J(tau) for every type tau, so U o Gamma_M = U;
   Example queryviaGamma (9-queries.tex lines 255-263): the type algebra
   of Gamma_Q J is that of J, and each attribute value of the result is
   an element of J_t(tau) for the attribute's type tau.
   Lean: gamma_preserves_types (S8_5.lean line 114), up to iso.
   CQL: EvalAlgebra.talg0 returns I.algebra().talg(); EvalAlgebra.att
   returns I.algebra().intoY(...), a term of I's type algebra.

   Here, for runs of eval_inst (Spec.eval_inst) that finish with a result
   o, on the tables T and the type algebra A passed to it:
     eval_types_talg    the type algebra of o is A itself (true by the
                        construction of eval_inst; kept as a named fact);
     eval_types_nulls   every labelled null occurring in any attribute
                        value of o is a generator of A (no condition);
     eval_types_values  every attribute value of o, at a row of entity e
                        and a target attribute a: e -> ty, is a term of
                        A of type ty over the typeside of Q's source
                        schema: built only from A's generators, the
                        typeside's symbols and external values, with no
                        variable (when A is I's type algebra built from
                        T, I on Q's source schema, and every return term
                        has its target attribute's type).
   Equality, not isomorphism (paper and CQL).
   Not here: eval itself (eval-inst); validity of the result and its rows
   as transforms (eval-inst-valid); type-sorted FROM variables
   (eval-tydom); the same law for co-eval (eval-coeval-types);
   aggregation (eval-aggregate); js.reduce.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_decide Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_query_check Spec.eval_inst.

Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Reading a value.                                                    *)
(* ------------------------------------------------------------------ *)

(* The labelled nulls (generators of the type algebra) occurring in a
   term of the type algebra, left to right, with repeats. A term of the
   type algebra has no attribute, foreign key or generator of an
   instance (their types are Empty_set). It goes down the term once. *)
Fixpoint et_nulls {V Ty Sym Sk Att Obj : Type}
    (t : Spec.base_talg.talg_term V Ty Sym Sk Att Obj) {struct t}
    : list (Spec.base_talg.talg_gen Sk Att) :=
  match t with
  | t_sk g => [g]
  | t_sym _ args =>
      let fix go (ts : list (Spec.base_talg.talg_term V Ty Sym Sk Att Obj))
          : list (Spec.base_talg.talg_gen Sk Att) :=
        match ts with
        | [] => []
        | u :: us => et_nulls u ++ go us
        end in
      go args
  | t_var _ => []
  | t_obj _ _ => []
  | t_att a _ => match a with end
  | t_fk k _ => match k with end
  | t_gen g => match g with end
  end.

(* The declarations a value of the type algebra A is sort-checked
   against: the typeside signature of the schema S (the input instance's
   schema), the classes java_tys of its external types, and as labelled
   nulls A's generators with their types. A value holds no entity,
   attribute, foreign key or generator of an instance, so those lists
   are empty. *)
Definition et_value_decls {V Ty En Sym Fk Att Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
    : Spec.base_term_type.term_decls Ty En Sym Empty_set Empty_set Empty_set
        (Spec.base_talg.talg_gen Sk Att) Cls :=
  Spec.base_term_type.Build_term_decls
    (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))
    java_tys [] [] [] [] (Spec.base_talg.talg_sks A).

(* Every return term has the type of the target attribute it fills: for
   every entry a: e -> ty of the target schema's attributes, the return
   term of a, read in the frozen instance of the block of e on the source
   schema (eval_query_check.q_frozen_type), has sort ty. *)
Definition et_returns_typed {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (src_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  forall a e ty t b,
    In (a, (e, ty)) (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) ->
    Spec.rel_query.q_att_of Att2_eq_dec Q a = Some t ->
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    Spec.eval_query_check.q_frozen_type V Ty En1 Sym Fk1 Att1 Obj Cls
      src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.rel_query.q_src Q) b t
    = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_types.v). Statements only.            *)
(* ------------------------------------------------------------------ *)

(* (1) When eval of Q on the tables T, type algebra A and decider q
   finishes with o, the type algebra of o is A: the same generators with
   the same types and the same equations, in the same order (paper:
   (Gamma_Q J)_t = J_t; CQL: talg0() = I.algebra().talg()). No condition
   beyond the run finishing. *)
Definition eval_types_talg : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o ->
    Spec.eval_inst.evo_talg o = A.

(* (2a) When eval finishes with o, every labelled null occurring in any
   attribute value of any row of o is a generator of A, with some type:
   no labelled null that A lacks appears in the result. No condition
   beyond the run finishing. *)
Definition eval_types_nulls : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
         (al : list (Att2 * Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj))
         (a : Att2) (v : Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj)
         (g : Spec.base_talg.talg_gen Sk Att1),
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o ->
    In (r, al) (Spec.eval_inst.evo_atts o) ->
    In (a, v) al ->
    In g (et_nulls v) ->
    exists ty, In (g, ty) (Spec.base_talg.talg_sks A).

(* (2b) The values of the result are values of I's type algebra of the
   right type. Let I be an instance presentation on Q's source schema,
   T tables of I, and A the type algebra of I built from T
   (base_talg.talg_of on I's schema and collage). Let every return term
   of Q have the type of its target attribute (et_returns_typed). When
   eval of Q on T, A and q finishes with o, then for every row r of o
   and every entry (a, v) of r's attribute values:
     - a is an attribute of Q's target schema leaving r's entity, with
       some type ty, and
     - v has sort ty in the empty context, against the typeside of Q's
       source schema with the external types src_java_tys and A's
       generators as the labelled nulls (et_value_decls): v is built
       only from A's generators, the typeside's symbols and external
       values, has no variable, and has type ty. *)
Definition eval_types_values : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (src_java_tys : list (Ty * Cls))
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
         (al : list (Att2 * Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj))
         (a : Att2) (v : Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj),
    Spec.base_instance.inst_sch I = Spec.rel_query.q_src Q ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) T
    = Spec.base_talg.ta_ok A ->
    et_returns_typed src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Q ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o ->
    In (r, al) (Spec.eval_inst.evo_atts o) ->
    In (a, v) al ->
    exists ty,
      In (a, (Spec.eval_inst.er_en r, ty))
         (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q))
      /\ Spec.base_term_type.has_sort obj_test
           (et_value_decls src_java_tys (Spec.rel_query.q_src Q) A) [] [] v
           (Spec.base_term_type.s_ty ty).
