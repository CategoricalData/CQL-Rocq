(* Piece eval-agg-noagg: with no aggregate clauses, aggregating eval
   equals eval-inst.
   An aggregating query A (eval_agg_query.v) with no aggregate return
   clause (aq_aggs A = [], which is CQL's hasAgg() = false by the aq_has_agg_iff_prop) is evaluated by agg_eval_ord (eval_agg_inst.v)
   exactly as the eval_inst (eval_inst.v) evaluates its base query
   aq_base A:
     - when eval_inst on aq_base A stops with reason w, the aggregating
       run stops with ags_eval w (the same reason, carried over);
     - when eval_inst finishes with o, the aggregating run finishes with
       base part o, an empty aggregate table, and the attribute values
       of o (evo_atts o).
   This is claimed for every plan order po and every row order ro, with
   no contract on them.
   CQL: the EvalAlgebra constructor's aggregate loop skips every entry
   of Q.atts that is a term (`if (entry.getValue().left) continue;`),
   so `aggs` stays empty, and att reads a term clause as eval does.
   The one further hypothesis: the full target and the base target give
   the same attributes out of every entity (eval_agg_noagg_prop). With
   no aggregate clause it follows from the split proposition
   aq_split; eval_agg_noagg_split_prop states the law with aq_split
   itself as the hypothesis.
   Contents: one definition (eval_agg_noagg_run, the predicted run; it
   computes, being a match on the eval_inst) and two
   propositions, each also in closed form. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.rel_query Spec.eval_inst Spec.eval_agg_query Spec.eval_agg_inst.

Section EvalAggNoAgg.

  (* The type parameters and deciders of eval_inst.v and
     eval_agg_inst.v, in the same order. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation aqry :=
    (agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables :=
    (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfn :=
    (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation aout :=
    (agg_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* The aggregating run the law predicts: eval_inst on the base query,
     read as an aggregating run. A stop is carried over unchanged
     (ags_eval w, as ag_of_ev does); a finished run o gives base part o,
     an empty aggregate table, and o's attribute values. *)
  Definition eval_agg_noagg_run (A : aqry) (T : tables) (Ta : ta) (q : qfn)
      : agg_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj aout :=
    match eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec (aq_base A) T Ta q
    with
    | ev_ok o =>
        ag_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj aout
          (mk_agg_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             o [] (evo_atts o))
    | ev_stop w =>
        ag_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj aout
          (ags_eval V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w)
    end.

  (* The law. For every plan order and row order (no contract), every
     aggregating query A with no aggregate clause whose full target and
     base target give the same attributes out of every entity, and every
     instance (tables T, type algebra Ta, decider q): the aggregating
     run is eval_agg_noagg_run. *)
  Definition eval_agg_noagg_prop : Prop :=
    forall (po : list (V * En1) -> list (V * En1))
           (ro : row -> list row -> list row)
           (A : aqry) (T : tables) (Ta : ta) (q : qfn),
      aq_aggs A = [] ->
      (forall e : En2,
         ag_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec A e =
         ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec
           (aq_base A) e) ->
      agg_eval_ord V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        po ro A T Ta q
      = eval_agg_noagg_run A T Ta q.

  (* The same law with the split proposition (the base target is
     the full target with the aggregate attributes removed) as the
     hypothesis in place of the attribute lists. *)
  Definition eval_agg_noagg_split_prop : Prop :=
    forall (po : list (V * En1) -> list (V * En1))
           (ro : row -> list row -> list row)
           (A : aqry) (T : tables) (Ta : ta) (q : qfn),
      aq_aggs A = [] ->
      aq_split Att2_eq_dec A ->
      agg_eval_ord V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        po ro A T Ta q
      = eval_agg_noagg_run A T Ta q.

End EvalAggNoAgg.

(* ------------------------------------------------------------------ *)
(* The propositions, closed.                                           *)
(* ------------------------------------------------------------------ *)

(* With no aggregate clause and the same attributes out of every entity
   in both targets, aggregating eval is eval_inst on the base query,
   stops included, for any orders. *)
Definition eval_agg_noagg : Prop :=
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
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}),
  eval_agg_noagg_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.

(* The same with aq_split as the hypothesis. *)
Definition eval_agg_noagg_split : Prop :=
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
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}),
  eval_agg_noagg_split_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.
