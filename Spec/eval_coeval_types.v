(* Piece eval-coeval-types: co-eval "preserves types", in the form the
   sources state it.
   Paper, eq:Lambda_preserves_types (8-double_cat.tex lines 90-99):
   Lambda_M o y = y on Type^op, i.e. Lambda_M sends the instance
   represented by a type tau, y(tau), to the instance represented by
   tau. Lean: lambda_preserves_types (S8_5.lean lines 59-63), up to
   isomorphism (weak bimodules, paper 12-Errata.tex lines 62-104).

   The instance represented by a type t, y(t), over a schema S: no row
   in any entity (the collage has no arrow from a type to an entity),
   and as type algebra the free one on a single generator of type t
   (Type(t, -)): one labelled null k of type t, no generator, no
   equation. Here it is written as the presentation ty_repr_pres S k t
   and its type algebra ty_repr_talg k t (base_talg.v's talg).

   Stated: for runs of coeval_tables (eval_coeval.v) that finish, on
   an input J that is y(t) over Q's target (its tables have no row, its
   type algebra is ty_repr_talg s t, t a type of J's typeside), the
   answer is y(t) over Q's source, its one labelled null named
   ce_ty_null s = inr (inl s) (eval_coeval_pres.v's tag for J's
   type-algebra generator s): the presentation, the tables, the type
   algebra and its simplification are those of y(t). The isomorphism is
   the renaming s |-> inr (inl s) of the one null; everything else is
   equal.

   Not here: the triangle on morphisms of Type (co-eval of a transform
   between represented instances; co-eval on transforms is
   eval-coeval-trans); the claim that coeval Q J has J's data values for
   every J, which no source states for co-eval; runs that stop.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_typeside Spec.rel_query
  Spec.eval_coeval_pres Spec.eval_coeval_check Spec.sigma_check
  Spec.base_talg_simplify Spec.eval_coeval.

(* ------------------------------------------------------------------ *)
(* The instance represented by a type.                                 *)
(* ------------------------------------------------------------------ *)

(* y(t) over S as a presentation: no generator, one labelled null k of
   type t, no equation. *)
Definition ty_repr_pres {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (k : Sk) (t : Ty)
    : inst_pres V Ty En Sym Fk Att Gen Sk Obj :=
  Build_inst_pres S [] [(k, t)] [].

(* The type algebra of y(t): one generator, the null k (inl k), of type
   t, and no equation. *)
Definition ty_repr_talg {V Ty Sym Sk Att Obj : Type} (k : Sk) (t : Ty)
    : talg V Ty Sym Sk Att Obj :=
  mk_talg [(inl k, t)] [].

(* The name co-eval gives to J's type-algebra generator inl s (J's
   labelled null s): inr (inl s) (eval_coeval_pres.v, ce_talg_sks). *)
Definition ce_ty_null {V En2 Sk Att2 : Type} (s : Sk)
    : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 :=
  inr (inl s).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_coeval_types.v). Statement only.      *)
(* ------------------------------------------------------------------ *)

(* Co-eval of y(t) is y(t). Let JT be tables with no row, JA the type
   algebra of y(t) with null s (ty_repr_talg s t), t one of the types
   of the typeside of J's schema JS. When coeval_tables on them
   finishes with out (any options, decider, step limit and equation
   order), then, with S = Q's source schema and k = ce_ty_null s:
     - the presentation of the answer is y(t) over S with null k;
     - its tables have no row;
     - its type algebra is that of y(t) with null k;
     - its simplification is that type algebra with no definitions. *)
Definition coeval_types_repr : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (s : Sk) (t : Ty)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.rel_query.q_src Q in
    let k : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 := ce_ty_null s in
    In t (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts JS))) ->
    sat_rows JT = [] ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ JS JT (ty_repr_talg s t) Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval.cv_out_pres out = ty_repr_pres S k t
    /\ sat_rows (Spec.eval_coeval.cv_out_tables out) = []
    /\ Spec.eval_coeval.cv_out_talg out = ty_repr_talg k t
    /\ Spec.eval_coeval.cv_out_simp out
       = Spec.base_talg_simplify.mk_ts_result (ty_repr_talg k t) [].
