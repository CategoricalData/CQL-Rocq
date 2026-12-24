(* Piece eval-coeval-types-trans: co-eval "preserves types", the half on
   morphisms.
   Paper, eq:Lambda_preserves_types (8-double_cat.tex lines 94-103):
   the triangle Lambda_M o y = y out of Type^op commutes, as functors,
   so also on morphisms. Lean: lambda_preserves_types (S8_5.lean lines
   59-63), a natural isomorphism of functors out of Type^op. The object
   half is eval-coeval-types (eval_coeval_types.v).

   The represented instances are those of eval_coeval_types.v: y(t) is
   the presentation ty_repr_pres JS k t (no generator, one labelled
   null k of type t, no equation), with tables that have no row and the
   type algebra ty_repr_talg k t.

   A transform h between two of them, y(t1) with null s1 and y(t2) with
   null s2, is given by the term u that h sends s1 to. u is a term over
   s2 alone: built from typeside symbols, external values, variables and
   the one null s2. Here u is written as u0, a term whose only labelled
   null is tt (its type of nulls is unit) and which has no foreign key,
   attribute or generator (those types are Empty_set); h's image of s1
   is u0 with tt read as s2 (ty_term_at u0 s2).

   Stated: whenever coeval_trans_checked (eval_coeval_trans.v) finishes
   with an answer res on such an h (any options, deciders, step limit,
   equation orders), res has no generator image, and its one null
   image is that of ce_ty_null s1 (= inr (inl s1), the name co-eval
   gives J1's null s1), namely u0 with tt read as ce_ty_null s2: the
   same term, with s2 renamed as co-eval renames it. "The same term" is
   syntactic equality after that renaming. The renaming of the one null
   on each side is the isomorphism; nothing else is changed.

   Direction: from h's source to h's target, as the transform gives it
   (the paper's y out of Type^op sends a morphism t -> t' of Type to a
   transform y(t') -> y(t); here only h's own direction is used).

   Not here: the object half (eval-coeval-types); equality up to the
   typeside's equations and the paper's classes of context morphisms;
   runs that stop or refuse.
   eval_coeval.v, eval_coeval_types.v and eval_coeval_trans.v are used
   as drafted.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_typeside Spec.base_term_type
  Spec.rel_query Spec.eval_coeval_pres Spec.eval_coeval
  Spec.eval_coeval_types Spec.eval_coeval_trans.

(* ------------------------------------------------------------------ *)
(* A term over one labelled null.                                      *)
(* ------------------------------------------------------------------ *)

(* A typeside term over a single labelled null: typeside symbols,
   external values, variables, and the one null tt. No foreign key,
   attribute or generator. *)
Definition ty_term (V Ty Sym Obj : Type) : Type :=
  term V Ty Sym Empty_set Empty_set Empty_set unit Obj.

(* u0 with its null tt read as the labelled null k, as a term of any
   instance's terms (foreign keys, attributes, generators of the
   instance do not occur). *)
Definition ty_term_at {V Ty Sym Fk Att Gen Sk Obj : Type}
    (u0 : ty_term V Ty Sym Obj) (k : Sk) : term V Ty Sym Fk Att Gen Sk Obj :=
  Spec.eval_coeval_pres.ce_term_map
    (fun e : Empty_set => match e with end)
    (fun e : Empty_set => match e with end)
    (fun e : Empty_set => match e with end)
    (fun _ : unit => k) u0.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_coeval_types_trans.v). Statement only. *)
(* ------------------------------------------------------------------ *)

(* Co-eval of y(u) is y(u). Let h be a transform from y(t1) (null s1)
   to y(t2) (null s2) over one schema JS, t1 and t2 types of JS's
   typeside, J1's and J2's tables with no row and type algebras
   ty_repr_talg s1 t1 and ty_repr_talg s2 t2, and h's image of s1 the
   term u0 read at s2. When coeval_trans_checked on them finishes with
   ecta_ok res (any options, both sides' deciders and equation orders,
   step limit, Cls, java_tys, obj_test), then
     - res has no generator image;
     - its null images are exactly one: ce_ty_null s1 goes to u0 read
       at ce_ty_null s2. *)
Definition coeval_types_trans_repr : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type) (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (o : diverge_opts) (fuel : nat) (reduction : Z) (fast : bool)
         (c1 : Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2
                 Att2 Sk1 Obj)
         (c2 : Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2
                 Att2 Sk2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (h : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (s1 : Sk1) (s2 : Sk2) (t1 t2 : Ty)
         (u0 : ty_term V Ty Sym Obj)
         (res : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1
                  Att1 En2 Att2 Sk1 Sk2 Obj),
    In t1 (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts JS))) ->
    In t2 (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts JS))) ->
    tf_src h = Spec.eval_coeval_types.ty_repr_pres JS s1 t1 ->
    tf_dst h = Spec.eval_coeval_types.ty_repr_pres JS s2 t2 ->
    sat_rows T1 = [] ->
    sat_rows T2 = [] ->
    tf_sk_img Sk1_eq_dec h s1 = Some (ty_term_at u0 s2) ->
    Spec.eval_coeval_trans.coeval_trans_checked
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
      o fuel reduction fast c1 c2 Q h
      T1 (Spec.eval_coeval_types.ty_repr_talg s1 t1)
      T2 (Spec.eval_coeval_types.ty_repr_talg s2 t2)
    = Spec.eval_coeval_trans.ecta_ok res ->
    Spec.eval_coeval_trans.ecto_gens res = []
    /\ Spec.eval_coeval_trans.ecto_sks res
       = [(Spec.eval_coeval_types.ce_ty_null s1,
           ty_term_at u0 (Spec.eval_coeval_types.ce_ty_null s2))].
