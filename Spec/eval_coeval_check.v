(* Piece eval-coeval-check: co-eval refuses an instance on the wrong
   schema.  `coeval Q J` (CQL: InstExpCoEval) makes two tests, in this
   order.
   1. At typing, before anything is computed (InstExpCoEval.type):
        if (!J.type(G).equals(Q.type(G).second)) throw "Schema of
        instance is " + J.type(G) + " but target of query is " +
        Q.type(G).second
      J.type(G) is the schema expression the instance is written over,
      Q.type(G).second the query's target schema expression. CQL calls
.equals directly, not CqlTyping.eq: NOTHING IS RESOLVED, so a
      schema name is compared by its name (SchExpVar.equals). Both are
      given as written, of the type Spec.sigma_check.sch_rx:
      a schema literal is rx_lit (holding the sch_xp record of
      base_transform_shape.v; CQL: SchExpRaw); every other form, a
      schema name (SchExpVar) included, is rx_other, of the caller's
      type OX with the caller's decider (that class's equals). They are
      compared with the Spec.sigma_check.sch_rx_same /
      sch_rx_sameb: two literals by SchExpRaw.equals, two other forms
      by OX's equality, a literal and another form never (each equals
      first checks getClass() != obj.getClass()). sigma_check.v's
      comments speak of resolved expressions; here the same type holds
      unresolved ones, which only changes what the caller puts in.
   2. At evaluation, when test 1 passed (the CoEvalInstance
      constructor):
        if (!Q.dst.equals(J.schema())) throw "In co-eval instance,
        target of query is " + Q.dst + ", but instance has type " +
        J.schema()
      comparing schema values with Schema.equals, which is the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), on q_dst Q and J's schema JS.
      ASSUMPTION ON THE CALLER: sch_eqs of JS and of q_dst Q must be
      CQL's Schema.eqs collections exactly: the same equations, each as
      often, in CQL's iteration order. That is not necessarily the order
      or the repeats as written in the program. A caller who builds the
      two values in written order can get a test-2 refusal where CQL
      accepts.
   Nothing here ties XJ, XQ (test 1) to JS, q_dst Q (test 2): test 1
   passing does not imply test 2 passes. The caller must build all four
   from the same J and Q.
   When both pass, the answer is coeval_pres (eval_coeval_pres.v) on
   the same J (JS, JT, JA) and Q, unchanged.
   Each refusal carries the two things CQL's message prints, in the
   order it prints them.
   Not here: building the presentation (eval-coeval-pres); saturating
   it (eval-coeval); checks on the query itself (eval-query-check);
   co-eval on transforms, the unit and the counit (their own check
   rows); resolving schema names; how expressions and schemas are
   printed.
   Sources: CQL InstExpCoEval.type,
   the sch_rx of sigma_check.v,
   SchExp equals methods, CoEvalInstance constructor, Schema.equals and
   collectionEq; paper Lambda_M; Lean Lambda.*)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_schema Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_coeval_pres Spec.base_transform_shape
  Spec.base_map_comp Spec.sigma_check.

(* ------------------------------------------------------------------ *)
(* The answer.                                                          *)
(* ------------------------------------------------------------------ *)

(* cec_type_refused has target
       test 1 refused: the instance's schema expression `has` is not
       equal to the query's target expression `target`, both as
       written, nothing resolved.  CQL:
       "Schema of instance is " + J.type(G) + " but target of query is
       " + Q.type(G).second.
   cec_eval_refused target has
       test 2 refused: the query's target schema value `target` (q_dst
       Q) is not Schema.equals to the instance's schema value `has`
       (JS).  CQL: "In co-eval instance, target of query is " + Q.dst +
       ", but instance has type " + J.schema().
   cec_ran r
       both tests passed; r is coeval_pres's answer (a presentation, or
       coeval_pres's own error value). *)
Inductive coeval_checked_result
    (TE IM OK OV NM RT OX V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type)
  : Type :=
| cec_type_refused
    (has    : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| cec_eval_refused
    (target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (has    : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| cec_ran
    (r : Spec.eval_coeval_pres.coeval_result
           V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj).

Arguments cec_type_refused
  {TE IM OK OV NM RT OX V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj} has target.
Arguments cec_eval_refused
  {TE IM OK OV NM RT OX V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj} target has.
Arguments cec_ran
  {TE IM OK OV NM RT OX V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj} r.

(* ------------------------------------------------------------------ *)
(* The two tests, then coeval_pres.                                     *)
(* ------------------------------------------------------------------ *)

Section CoEvalCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. OX: schema expressions of every other form, as
     written and not resolved (a schema name, a schema value, schemaOf
     I,...), the class being part of the value. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_coeval_pres.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1
     those of Q's source schema; En2, Fk2, Att2 those of Q's target
     schema and of J's schema; Gen, Sk the generators and labelled
     nulls of J. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* CQL compares each with equals. *)
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation SCH2 := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation RES :=
    (coeval_checked_result TE IM OK OV NM RT OX V Ty En1 Sym Fk1 Att1 En2 Fk2
       Att2 Sk Obj).

  (* coeval Q J.
       XJ  the schema expression J is written over, as written, not
           resolved (CQL: J.type(G));
       XQ  Q's target schema expression, as written, not resolved
           (CQL: Q.type(G).second);
       JS, JT, JA  J's schema value, saturated tables and type algebra,
           as coeval_pres takes them (JS is CQL's J.schema());
       Q   the query value (q_dst Q is CQL's Q.dst).
     Test 1, then test 2, then coeval_pres; the first refusal is
     returned. *)
  Definition coeval_checked (XJ XQ : SRX) (JS : SCH2) (JT : tables)
      (JA : ta) (Q : QRY) : RES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           (Spec.rel_query.q_dst Q) JS
      then
        cec_ran
          (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2
             Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
             Obj_eq_dec JS JT JA Q)
      else cec_eval_refused (Spec.rel_query.q_dst Q) JS
    else cec_type_refused XJ XQ.

End CoEvalCheck.

Arguments coeval_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q.

(* ------------------------------------------------------------------ *)
(* What coeval_checked answers.                                         *)
(* ------------------------------------------------------------------ *)

(* coeval_checked refuses at typing exactly when the two schema
   expressions as written, not resolved, differ (sch_rx_same); otherwise it refuses at
   evaluation exactly when q_dst Q and JS are not Schema.equals
   (sch_equals); otherwise its answer is coeval_pres on the same
   inputs. *)
Definition coeval_checked_spec : Prop :=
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
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let r := coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
               RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
               XJ XQ JS JT JA Q in
    (~ Spec.sigma_check.sch_rx_same XJ XQ
     -> r = cec_type_refused XJ XQ)
    /\ (Spec.sigma_check.sch_rx_same XJ XQ
        -> ~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_dst Q) JS
        -> r = cec_eval_refused (Spec.rel_query.q_dst Q) JS)
    /\ (Spec.sigma_check.sch_rx_same XJ XQ
        -> Spec.base_map_comp.sch_equals (Spec.rel_query.q_dst Q) JS
        -> r = cec_ran
                 (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2
                    Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Sk_eq_dec Obj_eq_dec JS JT JA Q)).
