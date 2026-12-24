(* Piece eval-counit-check: the counit refuses an instance on the wrong
   schema.  `counit_query Q I` (CQL: TransExpCoEvalEvalCoUnit) makes two
   tests, in this order, before the counit is computed.
   1. At typing (TransExpCoEvalEvalCoUnit.type):
        if (!Q.type(G).first.equals(I.type(G))) throw "Q has src schema "
        + Q.type(G).first + " but instance has schema " + I.type(G)
      Q.type(G).first is the query's source schema expression, I.type(G)
      the schema expression the instance is typed by. CQL calls.equals
      directly, not CqlTyping.eq: NOTHING IS RESOLVED, so a schema name
      is compared by its name (SchExpVar.equals). Both are given as
      written, of the type Spec.sigma_check.sch_rx: a schema
      literal is rx_lit (holding the sch_xp record of
      base_transform_shape.v; CQL: SchExpRaw); every other form, a
      schema name (SchExpVar) and a schema value (SchExpLit) included,
      is rx_other, of the caller's type OX with the caller's decider
      (that class's equals). They are compared with the Spec.sigma_check.sch_rx_same / sch_rx_sameb, the query's side
      first, as CQL's receiver is: two literals by SchExpRaw.equals,
      two other forms by OX's equality, a literal and another form
      never.
   2. At evaluation, when test 1 passed (the CoEvalEvalCoUnitTransform
      constructor, before J and K are built):
        if (!q.src.equals(i.schema())) throw "Q has src schema " + q.src
        + " but instance has schema " + i.schema()
      comparing schema values with Schema.equals, the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), on q_src Q and I's schema
      value IS (CQL: i.schema()), given by the caller.
      ASSUMPTION ON THE CALLER: sch_eqs of IS and of q_src Q
      must be CQL's Schema.eqs collections exactly: the same equations,
      each as often, in CQL's iteration order. A caller who builds the
      two values in written order can get a test-2 refusal where CQL
      accepts.
   Nothing here ties XQ, XI (test 1) to q_src Q, IS (test 2): test 1
   passing does not imply test 2 passes. Nor is IS tied to I's
   presentation IP. The caller must build all of them from the same Q
   and I.
   When both pass, the answer is eval_counit (eval_counit.v) on the same
   arguments, unchanged; its own stops are passed through as they are.
   Each refusal carries the two things CQL's message prints, in the
   order it prints them (the query's side first). The message text is
   not modelled.
   Not here: the same test repeated inside the constructor by
   EvalInstance, CoEvalInstance and validate (those pieces); the
   counit's own stops (eval-counit); checks on the query itself
   (eval-query-check); resolving schema names; how expressions and
   schemas are printed.
   eval_counit.v is used as drafted. Only its top-level
   function eval_counit and its answer type (eval_counit_run of
   eval_counit_out) are used.
   Sources: CQL
   TransExpCoEvalEvalCoUnit.type and eval0, CoEvalEvalCoUnitTransform
   constructor, SchExp equals methods, Schema.equals and collectionEq;
   paper Lambda_M -| Gamma_M; Lean adjunction.*)

From Stdlib Require Import List ZArith.
From CqlCoq Require Spec.base_schema Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.base_decide Spec.base_collage Spec.base_diverge_guard
  Spec.rel_query Spec.base_map_comp Spec.sigma_check Spec.eval_coeval_pres
  Spec.eval_counit.

(* ------------------------------------------------------------------ *)
(* The answer.                                                          *)
(* ------------------------------------------------------------------ *)

(* ecc_type_refused src has
       test 1 refused: the query's source schema expression `src` is not
       equal to the instance's schema expression `has`, both as written,
       nothing resolved.  CQL: "Q has src schema " + Q.type(G).first +
       " but instance has schema " + I.type(G).
   ecc_eval_refused src has
       test 2 refused: the query's source schema value `src` (q_src Q)
       is not Schema.equals to the instance's schema value `has`
       (IS).  CQL: "Q has src schema " + q.src + " but instance
       has schema " + i.schema().
   ecc_ran r
       both tests passed; r is eval_counit's answer (a finished counit,
       or eval_counit's own stop). *)
Inductive counit_checked_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| ecc_type_refused
    (src : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (has : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| ecc_eval_refused
    (src : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (has : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| ecc_ran
    (r : Spec.eval_counit.eval_counit_run
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           (Spec.eval_counit.eval_counit_out
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)).

Arguments ecc_type_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} src has.
Arguments ecc_eval_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} src has.
Arguments ecc_ran
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.

(* ------------------------------------------------------------------ *)
(* The two tests, then eval_counit.                                     *)
(* ------------------------------------------------------------------ *)

Section CounitCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. OX: schema expressions of every other form, as
     written and not resolved (a schema name, a schema value, schemaOf
     I,...), the class being part of the value. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_counit.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those
     of Q's source schema and of I's schema; En2, Fk2, Att2 those of
     Q's target schema; Gen, Sk the generators and labelled nulls of
     I. *)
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
  Local Abbreviation SCH1 :=
    (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tablesI :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation taI := (Spec.base_talg.talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfnI :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  (* K's generators and labelled nulls, and the entity-side decider
     over them that eval_counit takes for co-eval. *)
  Local Abbreviation GK := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation SK :=
    (Spec.eval_coeval_pres.ce_sk V En2 (Spec.base_talg.talg_gen Sk Att1) Att2).
  Local Abbreviation decK :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 GK SK Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 GK SK Obj)).
  Local Abbreviation RES :=
    (counit_checked_result TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
       Fk2 Att2 Gen Sk Obj).

  (* counit_query Q I.
       XQ  Q's source schema expression, as written, not resolved
           (CQL: Q.type(G).first);
       XI  the schema expression I is typed by, as written, not
           resolved (CQL: I.type(G));
       IS  I's schema value (CQL: i.schema());
       o, d, fuel, order, reduction, require, fast, Q, IP, IT, IA, iq
           eval_counit's arguments, unchanged (Q the query value, q_src
           Q being CQL's q.src; IP I's presentation; IT, IA, iq I's
           tables, type algebra and decider).
     Test 1, then test 2, then eval_counit; the first refusal is
     returned. *)
  Definition counit_checked (XQ XI : SRX) (IS : SCH1)
      (o : Spec.base_diverge_guard.diverge_opts) (d : decK) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (Q : QRY) (IP : presI) (IT : tablesI) (IA : taI) (iq : qfnI) : RES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XQ XI
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
           (Spec.rel_query.q_src Q) IS
      then
        ecc_ran
          (Spec.eval_counit.eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
             Q IP IT IA iq)
      else
        ecc_eval_refused (Spec.rel_query.q_src Q) IS
    else ecc_type_refused XQ XI.

End CounitCheck.

Arguments counit_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  XQ XI IS o d fuel order reduction require fast Q IP IT IA iq.

(* ------------------------------------------------------------------ *)
(* What counit_checked answers.                                         *)
(* ------------------------------------------------------------------ *)

(* counit_checked refuses at typing exactly when the two schema
   expressions as written, not resolved, differ (sch_rx_same, query
   side first); otherwise it refuses at evaluation exactly when q_src Q
   and IS are not Schema.equals (sch_equals); otherwise its
   answer is eval_counit on the same arguments. *)
Definition counit_checked_spec : Prop :=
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
         (XQ XI : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (IS : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.base_talg.talg_gen Sk Att1) Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    let r := counit_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
               RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec XQ XI IS o d fuel order
               reduction require fast Q IP IT IA iq in
    (~ Spec.sigma_check.sch_rx_same XQ XI
     -> r = ecc_type_refused XQ XI)
    /\ (Spec.sigma_check.sch_rx_same XQ XI
        -> ~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) IS
        -> r = ecc_eval_refused (Spec.rel_query.q_src Q) IS)
    /\ (Spec.sigma_check.sch_rx_same XQ XI
        -> Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) IS
        -> r = ecc_ran
                 (Spec.eval_counit.eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec o d fuel order reduction
                    require fast Q IP IT IA iq)).
