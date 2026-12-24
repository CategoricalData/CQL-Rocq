(* Piece eval-coeval-trans-check: co-eval on transforms refuses the
   wrong schema.  `coeval Q t` (CQL: TransExpCoEval), for a query
   Q: S -> T and a transform h: J1 -> J2 (the value of t), makes two
   schema tests, in this order.
   1. At typing, before anything is computed (TransExpCoEval.type,
      lines 79-85):
        if (!t.type(G).first.type(G).equals(Q.type(G).second)) throw...
      t.type(G).first is the instance expression of h's source;
      t.type(G).first.type(G) the schema expression that instance is
      typed by (XH here); Q.type(G).second the query's TARGET schema
      expression (XQ). The two are compared with plain SchExp.equals,
      NOT with CqlTyping.eq: they are not resolved first, so a schema
      name (SchExpVar) is compared by its name and is never equal to a
      literal or to a form of another class (getClass() !=
      obj.getClass()). Both are given as written, of the type
      Spec.sigma_check.sch_rx, as the eval_coeval_check.v does:
      a schema literal is rx_lit (the sch_xp of
      base_transform_shape.v; CQL: SchExpRaw); every other form, a
      schema name included, is rx_other, of the caller's type OX with
      the caller's decider (that class's equals). They are compared
      with the Spec.sigma_check.sch_rx_sameb, receiver XH,
      argument XQ.
   2. At evaluation, when test 1 passed (the CoEvalTransform
      constructor, its first statement, lines 81-84):
        if (!h.src().schema().equals(q.dst)) throw...
      comparing schema values with Schema.equals, the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), receiver the schema of h's
      source instance (inst_sch (tf_src h)), argument q_dst Q.
      ASSUMPTION ON THE CALLER: sch_eqs of both schema values must be
      CQL's Schema.eqs collections exactly (the same equations, each as
      often, in CQL's iteration order). Built in another order, they
      can give a test-2 refusal where CQL accepts.
   Only h's source is looked at, in both tests; h's target and images
   are not read. (The test on h's target schema, new
   CoEvalInstance<>(Q, h.dst(), options2), is eval-coeval-check's
   test, reached inside coeval_trans_checked's own coeval_tables call.)
   Nothing here ties XH, XQ (test 1) to Q and h (test 2): test 1
   passing does not imply test 2 passes. The caller must build all of
   them from the same program.
   Each refusal says which test refused and carries the two values
   compared, receiver first. CQL's message text is not modelled: test
   1's message prints h's TARGET instance's schema expression and h's
   source instance expression, which is not what test 1 compares.
   coeval_trans_with_check runs both tests and, when both pass,
   Spec.eval_coeval_trans.coeval_trans_checked (the construction and
   validate(false)) on the same Q and h, unchanged. That file is used
   as drafted.
   Nothing loops: both comparisons walk finite lists.
   Not here: the construction and its validate (eval-coeval-trans);
   the CoEvalInstance constructor's test on each side
   (eval-coeval-check); Transform.validate's own first test (src and
   dst schemas equal); the checks of h itself as a transform literal
   (base-transform-shape, base-transform-check); typing of Q and t
   themselves; resolving names; how expressions and schemas are
   printed; options.
   Sources: CQL TransExpCoEval.type, SchExp*.equals, TransExp*.type,
   InstExp*.type, QueryExp*.type, CoEvalTransform constructor,
   Schema.equals and collectionEq; paper and Lean Lambda_M as a
   functor.*)

From Stdlib Require Import List ZArith.
From CqlCoq Require Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_shape Spec.base_saturate Spec.base_talg
  Spec.base_term_type Spec.base_diverge_guard Spec.rel_query
  Spec.base_map_comp Spec.sigma_check Spec.eval_coeval_trans.

(* ------------------------------------------------------------------ *)
(* The answers.                                                         *)
(* ------------------------------------------------------------------ *)

(* Type arguments: TE IM OK OV NM RT OX those of the Spec.sigma_check.sch_rx; V Ty En2 Sym Fk2 Att2 Obj those of Q's
   target schema, which is the kind of schema h's instances are given
   over.

   ectc_ok                      both tests passed
   ectc_type_refused has target test 1 refused: the schema expression
                                `has` of h's source instance is not
                                SchExp.equals to the query's target
                                expression `target`
   ectc_eval_refused has target test 2 refused: the schema value `has`
                                of h's source instance is not
                                Schema.equals to the query's target
                                schema value `target` *)
Inductive coeval_trans_check_result
    (TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj : Type) : Type :=
| ectc_ok
| ectc_type_refused
    (has target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| ectc_eval_refused
    (has target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).

Arguments ectc_ok {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj}.
Arguments ectc_type_refused {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj}
  has target.
Arguments ectc_eval_refused {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj}
  has target.

(* What `coeval Q t` answers, the two tests included.
   ectw_type_refused has target  as ectc_type_refused
   ectw_eval_refused has target  as ectc_eval_refused
   ectw_ran a                    both tests passed; a is
                                 coeval_trans_checked's answer
                                 (coeval_Q(h), or its own stop or
                                 refusal value). *)
Inductive coeval_trans_with_check_answer
    (TE IM OK OV NM RT OX : Type)
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  : Type :=
| ectw_type_refused
    (has target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| ectw_eval_refused
    (has target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| ectw_ran
    (a : Spec.eval_coeval_trans.coeval_trans_answer V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

Arguments ectw_type_refused {TE IM OK OV NM RT OX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} has target.
Arguments ectw_eval_refused {TE IM OK OV NM RT OX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} has target.
Arguments ectw_ran {TE IM OK OV NM RT OX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} a.

(* ------------------------------------------------------------------ *)
(* The two tests, then coeval_trans_checked.                            *)
(* ------------------------------------------------------------------ *)

Section CoEvalTransCheck.

  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_coeval_trans.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1
     those of S (Q's source); En2, Fk2, Att2 those of T (Q's target,
     the schema of h's instances); Gen1, Sk1 the generators and
     labelled nulls of h's source; Gen2, Sk2 those of h's target. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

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
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* As coeval_trans_checked takes them (base_term_type.v): what an
     external type is given as its class of values, and the test of a
     value against a class. *)
  Variable Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: J1 -> J2, a transform of T-instances. *)
  Local Abbreviation TR :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation RES :=
    (coeval_trans_check_result TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj).
  Local Abbreviation side1 :=
    (Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Obj).
  Local Abbreviation side2 :=
    (Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2 Att2 Sk2 Obj).
  Local Abbreviation ANS :=
    (coeval_trans_with_check_answer TE IM OK OV NM RT OX
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

  (* Test 2 alone: the CoEvalTransform constructor's first statement,
       if (!h.src().schema().equals(q.dst)) throw...
     Receiver: the schema of h's source instance; argument: q_dst Q. *)
  Definition coeval_trans_value_check (Q : QRY) (h : TR) : RES :=
    if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
         (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
         (Spec.rel_query.q_dst Q)
    then ectc_ok
    else ectc_eval_refused
           (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
           (Spec.rel_query.q_dst Q).

  (* The two tests of `coeval Q t`.
       XH  the schema expression h's source instance is typed by, not
           resolved (CQL: t.type(G).first.type(G));
       XQ  Q's target schema expression, not resolved (CQL:
           Q.type(G).second);
       Q   the query value (q_dst Q is CQL's q.dst);
       h   the transform value (inst_sch (tf_src h) is CQL's
           h.src().schema()).
     Test 1 (receiver XH, argument XQ), then test 2; the first refusal
     is returned. *)
  Definition coeval_trans_check (XH XQ : SRX) (Q : QRY) (h : TR) : RES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
         NM_eq_dec RT_eq_dec OX_eq_dec XH XQ
    then coeval_trans_value_check Q h
    else ectc_type_refused XH XQ.

  (* `coeval Q t` with both tests: the two tests, then
     coeval_trans_checked on the same Q and h with the same o, fuel,
     reduction, fast, c1, c2 and the tables and type algebras of h's
     source (T1, A1) and target (T2, A2), as coeval_trans_checked
     takes them. CQL: typing (CqlTyping) runs before evaluation; the
     CoEvalTransform constructor throws before it builds anything. *)
  Definition coeval_trans_with_check (XH XQ : SRX) (Q : QRY) (h : TR)
      (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat) (reduction : Z)
      (fast : bool) (c1 : side1) (c2 : side2)
      (T1 : tables1) (A1 : ta1) (T2 : tables2) (A2 : ta2) : ANS :=
    match coeval_trans_check XH XQ Q h with
    | ectc_type_refused x y => ectw_type_refused x y
    | ectc_eval_refused s t => ectw_eval_refused s t
    | ectc_ok =>
        ectw_ran
          (Spec.eval_coeval_trans.coeval_trans_checked
             V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
             Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
             o fuel reduction fast c1 c2 Q h T1 A1 T2 A2)
    end.

End CoEvalTransCheck.

Arguments coeval_trans_value_check
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
  Q h.

Arguments coeval_trans_check
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
  XH XQ Q h.

Arguments coeval_trans_with_check
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
  XH XQ Q h o fuel reduction fast c1 c2 T1 A1 T2 A2.

(* ------------------------------------------------------------------ *)
(* What the definitions answer. To be proved in                         *)
(* Proofs/eval_coeval_trans_check.v. Statements only.               *)
(* ------------------------------------------------------------------ *)

(* coeval_trans_value_check accepts exactly when the schema of h's
   source instance is Schema.equals to q_dst Q (sch_equals), and
   otherwise refuses with the two schemas. coeval_trans_check refuses
   at typing exactly when the two schema expressions, not resolved,
   differ (sch_rx_same); otherwise it answers as
   coeval_trans_value_check. *)
Definition coeval_trans_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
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
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XH XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    let hs := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    let v : coeval_trans_check_result TE IM OK OV NM RT OX
              V Ty En2 Sym Fk2 Att2 Obj :=
      coeval_trans_value_check (TE := TE) (IM := IM) (OK := OK) (OV := OV)
        (NM := NM) (RT := RT) (OX := OX) (En1 := En1) (Fk1 := Fk1)
        (Att1 := Att1) (Gen1 := Gen1) (Sk1 := Sk1) (Gen2 := Gen2) (Sk2 := Sk2)
        V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Obj_eq_dec Q h in
    let r := coeval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec XH XQ Q h in
    (Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
     -> v = ectc_ok)
    /\ (~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
        -> v = ectc_eval_refused hs (Spec.rel_query.q_dst Q))
    /\ (~ Spec.sigma_check.sch_rx_same XH XQ
        -> r = ectc_type_refused XH XQ)
    /\ (Spec.sigma_check.sch_rx_same XH XQ
        -> ~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
        -> r = ectc_eval_refused hs (Spec.rel_query.q_dst Q))
    /\ (Spec.sigma_check.sch_rx_same XH XQ
        -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
        -> r = ectc_ok).

(* Expressions are not resolved: a schema expression of any form other
   than a literal (a schema name among them) passes test 1 only
   against the very same value of OX; in particular never against a
   literal, whatever a name is bound to. *)
Definition coeval_trans_check_names_not_resolved : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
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
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (n : OX) (XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    XQ <> Spec.sigma_check.rx_other n ->
    coeval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.sigma_check.rx_other n) XQ Q h
    = ectc_type_refused (Spec.sigma_check.rx_other n) XQ.

(* Only h's source is looked at: two transforms with the same source
   instance get the same answer from the check, whatever their targets
   and images. *)
Definition coeval_trans_check_src_only : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen2' Sk2' Obj
            : Type)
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
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XH XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (h' : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 Gen1 Sk1 Gen2' Sk2' Obj),
    Spec.base_transform.tf_src h = Spec.base_transform.tf_src h' ->
    coeval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec XH XQ Q h
    = coeval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec XH XQ Q h'.

(* coeval_trans_with_check refuses as coeval_trans_check does, and
   when the check accepts, its answer is coeval_trans_checked on the
   same arguments, unchanged. *)
Definition coeval_trans_with_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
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
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type) (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (XH XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (c1 : Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2
                 Att2 Sk1 Obj)
         (c2 : Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1 En2
                 Att2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj),
    let hs := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    let w := coeval_trans_with_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec Cls java_tys obj_test
               XH XQ Q h o fuel reduction fast c1 c2 T1 A1 T2 A2 in
    (~ Spec.sigma_check.sch_rx_same XH XQ
     -> w = ectw_type_refused XH XQ)
    /\ (Spec.sigma_check.sch_rx_same XH XQ
        -> ~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
        -> w = ectw_eval_refused hs (Spec.rel_query.q_dst Q))
    /\ (Spec.sigma_check.sch_rx_same XH XQ
        -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_dst Q)
        -> w = ectw_ran
                 (Spec.eval_coeval_trans.coeval_trans_checked
                    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                    Cls java_tys obj_test
                    o fuel reduction fast c1 c2 Q h T1 A1 T2 A2)).
