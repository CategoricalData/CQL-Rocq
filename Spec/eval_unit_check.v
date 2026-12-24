(* Piece eval-unit-check: the unit refuses an instance on the wrong
   schema.  `unit_query Q J` (CQL: TransExpCoEvalEvalUnit, then the
   CoEvalEvalUnitTransform constructor) makes two tests, in this order,
   before anything of the unit is computed.
   1. At typing (TransExpCoEvalEvalUnit.type, lines 140-143):
        if (!Q.type(G).second.equals(I.type(G))) throw "Q has dst
        schema " + Q.type(G).second + " but instance has schema " +
        I.type(G)
      Q.type(G).second is the query's target schema expression, I.type(G)
      the schema expression the instance is written over. CQL calls
.equals directly, not CqlTyping.eq: NOTHING IS RESOLVED, so a
      schema name is compared by its name (SchExpVar.equals). Both are
      given as written, of the type Spec.sigma_check.sch_rx: a
      schema literal is rx_lit (the sch_xp record of
      base_transform_shape.v; CQL: SchExpRaw); every other form, a
      schema name (SchExpVar) included, is rx_other, of the caller's
      type OX with the caller's decider (that class's equals). They are
      compared with the Spec.sigma_check.sch_rx_same /
      sch_rx_sameb, the query's expression first as in CQL (receiver of
      equals): two literals by SchExpRaw.equals, two other forms by
      OX's equality, a literal and another form never (each equals
      first checks getClass() != obj.getClass()).
   2. At evaluation, when test 1 passed (the CoEvalEvalUnitTransform
      constructor, lines 129-132):
        if (!q.dst.equals(i.schema())) throw "Q has dst schema " +
        q.src + " but instance has schema " + i.schema()
      comparing schema values with Schema.equals, which is the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), on q_dst Q and J's schema
      value, the schema of J's presentation JP (inst_sch JP), the value
      eval_unit itself reads as J's schema. Terms inside the equations
      are compared structurally (the term_eqb), not by CQL's
      object identity.
      ASSUMPTION ON THE CALLER: sch_eqs of inst_sch JP and of q_dst Q
      must be CQL's Schema.eqs collections exactly: the same equations,
      each as often, in CQL's iteration order. A caller who builds the
      two values in another order can get a test-2 refusal where CQL
      accepts.
   Nothing here ties XQ, XJ (test 1) to q_dst Q, inst_sch JP (test 2):
   test 1 passing does not imply test 2 passes. The caller must build
   all of them from the same J and Q.
   When both pass, the answer is Spec.eval_unit.eval_unit on the same
   inputs, unchanged (its own later stops, J's own simplification
   eus_input_simp and the repeats of the schema test inside co-eval
   included, are its own). J's talg_reduction jreduction is an input of
   eval_unit only; the two tests do not read it.
   Each refusal says which test refused and carries the two values the
   test compared, in CQL's order: the query's side first. The message
   texts are not modelled (test 2's message prints q.src, not the q.dst
   it tests).
   Not here: the unit itself (eval-unit); the co-eval and eval checks
   (eval-coeval-check, eval-inst-check); validity of the unit as a
   transform (eval-adjoint); resolving schema names; how expressions
   and schemas are printed.
   Sources: CQL
   TransExpCoEvalEvalUnit.type, SchExp equals methods,
   CoEvalEvalUnitTransform constructor, Schema.equals and
   collectionEq; the sch_rx of sigma_check.v and sch_equals of
   base_map_comp.v; paper Prop. LambdaGammaadj; Lean lambda_adj_gamma.*)

From Stdlib Require Import ZArith.
From CqlCoq Require Spec.base_schema Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.base_collage Spec.base_decide Spec.base_diverge_guard
  Spec.rel_query Spec.eval_coeval_pres Spec.base_map_comp Spec.sigma_check
  Spec.eval_unit.

(* ------------------------------------------------------------------ *)
(* The answer.                                                          *)
(* ------------------------------------------------------------------ *)

(* euc_type_refused target has
       test 1 refused: the query's target schema expression `target`
       (CQL: Q.type(G).second) is not equal to the instance's schema
       expression `has` (CQL: I.type(G)), both as written, nothing
       resolved.
   euc_eval_refused target has
       test 2 refused: the query's target schema value `target` (q_dst
       Q; CQL: q.dst) is not Schema.equals to the instance's schema
       value `has` (inst_sch JP; CQL: i.schema()).
   euc_ran r
       both tests passed; r is eval_unit's answer (the unit, or
       eval_unit's own stop value). *)
Inductive eval_unit_checked_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| euc_type_refused
    (target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (has    : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| euc_eval_refused
    (target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (has    : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| euc_ran
    (r : Spec.eval_unit.eval_unit_run TE IM OK OV NM RT OX V Ty Sym En1 Fk1
           Att1 En2 Fk2 Att2 Gen Sk Obj
           (Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj)).

Arguments euc_type_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} target has.
Arguments euc_eval_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} target has.
Arguments euc_ran
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.

(* ------------------------------------------------------------------ *)
(* The two tests, then eval_unit.                                       *)
(* ------------------------------------------------------------------ *)

Section EvalUnitCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. OX: schema expressions of every other form, as
     written and not resolved (a schema name, a schema value, schemaOf
     I,...), the class being part of the value. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_unit.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     Q's source schema; En2, Fk2, Att2 those of Q's target schema and
     of J's schema; Gen, Sk the generators and labelled nulls of J. *)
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
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres2 :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation col1 :=
    (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation dec1 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 G K Obj col1).
  Local Abbreviation qfn1 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation RES :=
    (eval_unit_checked_result TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
       Fk2 Att2 Gen Sk Obj).

  (* unit_query Q J.
       o d fuel order reduction require fast
               what eval_unit takes besides J and Q, passed on unchanged;
       XJ  the schema expression J is written over, as written, not
           resolved (CQL: I.type(G));
       XQ  Q's target schema expression, as written, not resolved
           (CQL: Q.type(G).second);
       JP JT JA  J: its presentation, tables and type algebra, as
           eval_unit takes them; inst_sch JP is CQL's i.schema();
       jreduction  J's talg_reduction, which eval_unit uses for J's own
           simplification; passed on unchanged, not used by the tests;
       Q   the query value (q_dst Q is CQL's q.dst);
       q   the decider eval_unit takes.
     Test 1, then test 2, then eval_unit; the first refusal is
     returned. *)
  Definition eval_unit_checked (o : Spec.base_diverge_guard.diverge_opts)
      (d : dec1) (fuel : nat) (order : list nat) (reduction : Z)
      (require fast : bool) (XJ XQ : SRX) (JP : pres2) (JT : tables2)
      (JA : ta2) (jreduction : Z) (Q : QRY) (q : qfn1) : RES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XQ XJ
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           (Spec.rel_query.q_dst Q) (Spec.base_instance.inst_sch JP)
      then
        euc_ran
          (@Spec.eval_unit.eval_unit TE IM OK OV NM RT OX V Ty Sym En1 Fk1
             Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
             OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec
             Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             o d fuel order reduction require fast XJ XQ JP JT JA jreduction
             Q q)
      else euc_eval_refused (Spec.rel_query.q_dst Q)
             (Spec.base_instance.inst_sch JP)
    else euc_type_refused XQ XJ.

End EvalUnitCheck.

Arguments eval_unit_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel order reduction require fast XJ XQ JP JT JA jreduction Q q.

(* ------------------------------------------------------------------ *)
(* What eval_unit_checked answers.                                      *)
(* ------------------------------------------------------------------ *)

(* eval_unit_checked refuses at typing exactly when the query's target
   schema expression and the instance's schema expression, as written,
   not resolved, differ (sch_rx_same XQ XJ); otherwise it refuses at
   evaluation exactly when q_dst Q and inst_sch JP are not
   Schema.equals (sch_equals); otherwise its answer is eval_unit on the
   same inputs, unchanged. *)
Definition eval_unit_checked_spec : Prop :=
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
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z)
         (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (jreduction : Z)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
    let r := eval_unit_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
               o d fuel order reduction require fast XJ XQ JP JT JA
               jreduction Q q in
    (~ Spec.sigma_check.sch_rx_same XQ XJ
     -> r = euc_type_refused XQ XJ)
    /\ (Spec.sigma_check.sch_rx_same XQ XJ
        -> ~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_dst Q)
               (Spec.base_instance.inst_sch JP)
        -> r = euc_eval_refused (Spec.rel_query.q_dst Q)
                 (Spec.base_instance.inst_sch JP))
    /\ (Spec.sigma_check.sch_rx_same XQ XJ
        -> Spec.base_map_comp.sch_equals (Spec.rel_query.q_dst Q)
             (Spec.base_instance.inst_sch JP)
        -> r = euc_ran
                 (@Spec.eval_unit.eval_unit TE IM OK OV NM RT OX V Ty Sym En1
                    Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec
                    OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                    Sk_eq_dec Obj_eq_dec o d fuel order reduction require
                    fast XJ XQ JP JT JA jreduction Q q)).
