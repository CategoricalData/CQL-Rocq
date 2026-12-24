(* Piece eval-inst-check: eval refuses an instance on the wrong schema.
   `eval Q I` (CQL: InstExpEval) makes two tests, in this order.
   1. At typing, before anything is computed (InstExpEval.type, lines
      92-99):
        if (!G.eq(I.type(G), Q.type(G).first)) throw "In evaluating a
        query, schema of instance is " + I.type(G) + " but source of
        query is " + Q.type(G).first + "\nThe query is " + this
      I.type(G) is the schema expression the instance is typed by,
      Q.type(G).first the query's source schema expression. G.eq
      (CqlTyping.eq) RESOLVES both before comparing them with equals:
      a schema name (SchExpVar) is followed to the expression it is
      bound to; a literal (SchExpRaw) and a schema value (SchExpLit)
      resolve to themselves; other forms resolve as their own resolve
      says. The two resolved expressions are given here, of the type Spec.sigma_check.sch_rx: a schema literal is rx_lit (the
      sch_xp record of base_transform_shape.v; CQL: SchExpRaw), every
      other form is rx_other, of the caller's type OX with the caller's
      decider (that class's equals). They are compared with the Spec.sigma_check.sch_rx_same / sch_rx_sameb: two literals by
      SchExpRaw.equals, two other forms by OX's equality, a literal and
      another form never (getClass() != obj.getClass()). Resolving is
      the caller's, as in sigma_check.v.
   2. At evaluation, when test 1 passed (the EvalInstance constructor,
      lines 55-61):
        if (!q.src.equals(i.schema())) throw "In eval instance, source
        of query is " + q.src + ", but instance has type " +
        i.schema()
      comparing schema values with Schema.equals, which is the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), on q_src Q and I's schema IS.
      The eval_inst takes no schema of I, so IS is an input.
      ASSUMPTION ON THE CALLER: sch_eqs of IS and of q_src Q must be
      CQL's Schema.eqs collections exactly: the same equations, each as
      often, in CQL's iteration order. A caller who builds the two
      values in another order can get a test-2 refusal where CQL
      accepts.
   Nothing here ties XI, XQ (test 1) to IS, q_src Q (test 2), nor IS to
   the tables T, type algebra A and decider q: test 1 passing does not
   imply test 2 passes. The caller must build all of them from the same
   I and Q.
   When both pass, the answer is Spec.eval_inst.eval_inst on the same
   Q, T, A, q, unchanged.
   Each refusal carries the two things CQL's message prints, in the
   order it prints them (the two messages use opposite orders).
   Not here: computing eval (eval-inst); checks on the query itself
   (eval-query-check); eval on transforms, the unit and the counit
   (their own check rows); resolving schema names; how expressions and
   schemas are printed; the trailing "The query is..." of message 1.
   Sources: CQL InstExpEval.type,
   CqlTyping.eq, SchExp resolve and equals, EvalInstance constructor,
   Schema.equals and collectionEq; paper Gamma_Q; Lean eval.*)

From CqlCoq Require Spec.base_schema Spec.base_saturate Spec.base_talg
  Spec.base_decide Spec.rel_query Spec.eval_inst Spec.base_map_comp
  Spec.sigma_check.

(* ------------------------------------------------------------------ *)
(* The answer.                                                          *)
(* ------------------------------------------------------------------ *)

(* eic_type_refused has src
       test 1 refused: the instance's schema expression `has` is not
       equal to the query's source expression `src`, both after
       resolve.  CQL: "In evaluating a query, schema of instance is " +
       I.type(G) + " but source of query is " + Q.type(G).first +...
   eic_eval_refused src has
       test 2 refused: the query's source schema value `src` (q_src Q)
       is not Schema.equals to the instance's schema value `has` (IS).
       CQL: "In eval instance, source of query is " + q.src + ", but
       instance has type " + i.schema().
   eic_ran r
       both tests passed; r is eval_inst's answer (an eval_out, or
       eval_inst's own stop value). *)
Inductive eval_checked_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| eic_type_refused
    (has : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (src : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| eic_eval_refused
    (src : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (has : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| eic_ran
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
              Sk Obj)).

Arguments eic_type_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} has src.
Arguments eic_eval_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} src has.
Arguments eic_ran
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.

(* ------------------------------------------------------------------ *)
(* The two tests, then eval_inst.                                       *)
(* ------------------------------------------------------------------ *)

Section EvalCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. OX: resolved schema expressions of every other form
     (a schema value, cod_q of a query,...), the class being part of
     the value. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_inst.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     Q's source schema and of I's schema; En2, Fk2, Att2 those of Q's
     target schema; Gen, Sk the generators and labelled nulls of I. *)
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
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation SCH1 := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfn :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation RES :=
    (eval_checked_result TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj).

  (* eval Q I.
       XI  the schema expression I is typed by, after resolve (CQL:
           I.type(G), resolved by CqlTyping.eq);
       XQ  Q's source schema expression, after resolve (CQL:
           Q.type(G).first, resolved by CqlTyping.eq);
       IS  I's schema value (CQL: i.schema());
       Q   the query value (q_src Q is CQL's q.src);
       T, A, q  I's saturated tables, type algebra and decider, as
           eval_inst takes them.
     Test 1, then test 2, then eval_inst; the first refusal is
     returned. *)
  Definition eval_checked (XI XQ : SRX) (IS : SCH1) (Q : QRY) (T : tables)
      (A : ta) (q : qfn) : RES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XI XQ
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
           (Spec.rel_query.q_src Q) IS
      then
        eic_ran
          (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
             Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q)
      else eic_eval_refused (Spec.rel_query.q_src Q) IS
    else eic_type_refused XI XQ.

End EvalCheck.

Arguments eval_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  XI XQ IS Q T A q.

(* ------------------------------------------------------------------ *)
(* What eval_checked answers.                                           *)
(* ------------------------------------------------------------------ *)

(* eval_checked refuses at typing exactly when the two resolved schema
   expressions differ (sch_rx_same); otherwise it refuses at
   evaluation exactly when q_src Q and IS are not Schema.equals
   (sch_equals); otherwise its answer is eval_inst on the same Q, T,
   A, q. *)
Definition eval_checked_spec : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XI XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (IS : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    let r := eval_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
               RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec XI XQ IS Q T A q in
    (~ Spec.sigma_check.sch_rx_same XI XQ
     -> r = eic_type_refused XI XQ)
    /\ (Spec.sigma_check.sch_rx_same XI XQ
        -> ~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) IS
        -> r = eic_eval_refused (Spec.rel_query.q_src Q) IS)
    /\ (Spec.sigma_check.sch_rx_same XI XQ
        -> Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) IS
        -> r = eic_ran
                 (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                    Sk_eq_dec Q T A q)).
