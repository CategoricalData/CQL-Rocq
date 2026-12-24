(* Piece eval-trans-check: eval on a transform refuses the wrong schema.
   `eval Q h` (CQL: TransExpEval), for a query Q: S -> T and a transform
   h: I1 -> I2, makes two schema tests, in this order.
   1. At typing, before anything is computed (TransExpEval.type, lines
      80-86):
        if (!t.type(G).first.type(G).equals(Q.type(G).first)) throw
        "Source of query is " + t.type(G).first.type(G)
        + " but transform is on " + t.type(G).first
      t.type(G).first is the instance expression of h's source (IH
      here); t.type(G).first.type(G) the schema expression that
      instance is typed by (XH); Q.type(G).first the query's source
      schema expression (XQ). The two schema expressions are compared
      with plain SchExp.equals, NOT with CqlTyping.eq: they are not
      resolved first. So a schema name (SchExpVar) is compared by its
      name (var.equals(other.var)), and a name is never equal to a
      literal or to any other form (getClass() != obj.getClass()).
      This is sch_wx / sch_wx_same below: wx_var a name, wx_lit a
      literal as written (the sch_xp of base_transform_shape.v,
      compared by the sch_xp_same: SchExpRaw.equals), wx_other
      every other form, of the caller's type OX with the caller's
      decider (that class's equals). A consequence (seen in a CQL run):
      an instance written on `schema S2 = S` is
      refused by `eval` on a transform with a query on S, although
      `eval` on the instance itself is accepted.
   2. At evaluation, when test 1 passed (the EvalTransform constructor,
      its first statement, lines 66-69):
        if (!h.src().schema().equals(q.src)) throw
        "Source of query is " + q.src + " but transform is on "
        + h.src().schema()
      comparing schema values with Schema.equals, the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared
      as lists, in order: collectionEq), receiver the schema of h's
      source instance (inst_sch (tf_src h)), argument q_src Q.
      ASSUMPTION ON THE CALLER: sch_eqs of both schema values must be
      CQL's Schema.eqs collections exactly (the same equations, each as
      often, in CQL's iteration order). Built in another order, they
      can give a test-2 refusal where CQL accepts.
   Only h's source is looked at, in both tests; h's target and images
   are not read.
   Nothing here ties XH, XQ, IH (test 1) to Q and h (test 2): test 1
   passing does not imply test 2 passes. The caller must build all of
   them from the same program.
   eval_trans_value_check is test 2 alone (CQL also reaches the
   EvalTransform constructor from `pi F t`, TransExpPi.eval0, after a
   typing check of its own).
   eval_trans_with_check runs both tests and, when both pass, the
   Spec.eval_trans.eval_trans_checked (the construction and
   validate(false)) on the same Q and h, unchanged.
   Each refusal carries the two things CQL's message prints, in the
   order it prints them (the two messages print different things).
   Nothing loops: both comparisons walk finite lists.
   Not here: the construction and its validate (eval-trans); the
   EvalInstance constructor's own check on h's source and target
   instances (eval-inst-check); the checks of h itself as a transform
   literal (base-transform-shape, base-transform-check); typing of Q
   and h themselves; resolving names; how expressions and schemas are
   printed; options.
   Sources: CQL TransExpEval.type,
   SchExp*.equals, TransExp*.type, InstExp*.type, QueryExp*.type,
   EvalTransform constructor, Schema.equals and collectionEq; a
   CQL run; paper Gamma_M; Lean Gamma.*)

From CqlCoq Require Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_shape Spec.base_saturate Spec.base_talg
  Spec.base_decide Spec.base_term_type Spec.rel_query Spec.base_map_comp
  Spec.eval_trans.

(* ------------------------------------------------------------------ *)
(* A schema expression as CQL's typing hands it, not resolved.          *)
(* ------------------------------------------------------------------ *)

(* TE IM OK OV NM RT are the types of sch_xp (base_transform_shape.v):
   typeside expressions, imported schema expressions, option names,
   option values, names, raw terms. OX is the type of schema
   expressions of every other form (CQL: SchExpLit, SchExpEmpty,
   SchExpSrc, SchExpDst, SchExpInst,...), the class being part of the
   value.
     wx_var n    a schema name.  CQL: SchExpVar, field var (a String)
     wx_lit x    a schema literal as written.  CQL: SchExpRaw
     wx_other o  any other form.  CQL: another subclass of SchExp *)
Inductive sch_wx (TE IM OK OV NM RT OX : Type) : Type :=
| wx_var (n : NM)
| wx_lit (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| wx_other (o : OX).

Arguments wx_var {TE IM OK OV NM RT OX} n.
Arguments wx_lit {TE IM OK OV NM RT OX} x.
Arguments wx_other {TE IM OK OV NM RT OX} o.

(* SchExp.equals on two expressions that were not resolved: two names
   by their names (SchExpVar.equals: var.equals(other.var)); two
   literals by SchExpRaw.equals (the sch_xp_same); two other
   forms by their own equals (equality in OX); two forms of different
   classes never (getClass() != obj.getClass()). *)
Definition sch_wx_same {TE IM OK OV NM RT OX : Type}
    (a b : sch_wx TE IM OK OV NM RT OX) : Prop :=
  match a, b with
  | wx_var n1, wx_var n2 => n1 = n2
  | wx_lit x1, wx_lit x2 => Spec.base_transform_shape.sch_xp_same x1 x2
  | wx_other o1, wx_other o2 => o1 = o2
  | _, _ => False
  end.

(* The computed comparison. The deciders stand for Java equals on each
   type (TyExp.equals, SchExp.equals, String.equals for option names,
   option values and names, RawTerm.equals, and the equals of the other
   forms). *)
Definition sch_wx_sameb {TE IM OK OV NM RT OX : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
    (a b : sch_wx TE IM OK OV NM RT OX) : bool :=
  match a, b with
  | wx_var n1, wx_var n2 => Spec.base_transform_shape.dec_eqb NM_eq_dec n1 n2
  | wx_lit x1, wx_lit x2 =>
      Spec.base_transform_shape.sch_xp_sameb
        TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2
  | wx_other o1, wx_other o2 =>
      Spec.base_transform_shape.dec_eqb OX_eq_dec o1 o2
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* The answers.                                                         *)
(* ------------------------------------------------------------------ *)

(* Type arguments: TE IM OK OV NM RT OX those of sch_wx; IX the type of
   instance expressions (CQL: InstExp; only carried, never compared);
   V Ty En1 Sym Fk1 Att1 Obj those of Q's source schema, which is the
   kind of schema h's instances are given over.

   etc_ok                    both tests passed
   etc_type_refused has on   test 1 refused: the schema expression
                             `has` of h's source instance is not
                             SchExp.equals to the query's source
                             expression; `on` is h's source instance
                             expression.  CQL: "Source of query is " +
                             t.type(G).first.type(G) + " but transform
                             is on " + t.type(G).first
   etc_eval_refused src on   test 2 refused: the schema value `on` of
                             h's source instance is not Schema.equals
                             to the query's source schema value `src`.
                             CQL: "Source of query is " + q.src + " but
                             transform is on " + h.src().schema() *)
Inductive eval_trans_check_result
    (TE IM OK OV NM RT OX IX V Ty En1 Sym Fk1 Att1 Obj : Type) : Type :=
| etc_ok
| etc_type_refused
    (has : sch_wx TE IM OK OV NM RT OX)
    (on : IX)
| etc_eval_refused
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).

Arguments etc_ok {TE IM OK OV NM RT OX IX V Ty En1 Sym Fk1 Att1 Obj}.
Arguments etc_type_refused {TE IM OK OV NM RT OX IX V Ty En1 Sym Fk1 Att1 Obj}
  has on.
Arguments etc_eval_refused {TE IM OK OV NM RT OX IX V Ty En1 Sym Fk1 Att1 Obj}
  src on.

(* What `eval Q h` answers, the tests included.
   etw_type_refused has on   as etc_type_refused
   etw_eval_refused src on   as etc_eval_refused
   etw_ran a                 both tests passed; a is the eval_trans_checked's answer (eval_Q(h), or
                             its own stop or refusal value). *)
Inductive eval_trans_with_check_answer
    (TE IM OK OV NM RT OX IX : Type)
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  : Type :=
| etw_type_refused
    (has : sch_wx TE IM OK OV NM RT OX)
    (on : IX)
| etw_eval_refused
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| etw_ran
    (a : Spec.eval_trans.eval_trans_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen1 Sk1 Gen2 Sk2 Obj Cls).

Arguments etw_type_refused {TE IM OK OV NM RT OX IX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} has on.
Arguments etw_eval_refused {TE IM OK OV NM RT OX IX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} src on.
Arguments etw_ran {TE IM OK OV NM RT OX IX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} a.

(* ------------------------------------------------------------------ *)
(* The two tests, then eval_trans_checked.                              *)
(* ------------------------------------------------------------------ *)

Section EvalTransCheck.

  Variables TE IM OK OV NM RT OX IX : Type.

  (* As in eval_trans.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     S (Q's source, the schema of h's instances); En2, Fk2, Att2 those
     of T (Q's target); Gen1, Sk1 the generators and labelled nulls of
     h's source; Gen2, Sk2 those of h's target. *)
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

  (* As eval_trans_checked takes them (base_term_type.v): what an
     external type is given as its class of values, and the test of a
     value against a class. *)
  Variable Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation SWX := (sch_wx TE IM OK OV NM RT OX).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation TR :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation RES :=
    (eval_trans_check_result TE IM OK OV NM RT OX IX V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation qfn1 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation qfn2 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ANS :=
    (eval_trans_with_check_answer TE IM OK OV NM RT OX IX
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

  (* Test 2 alone: the EvalTransform constructor's first statement,
     if (!h.src().schema().equals(q.src)) throw...
     Receiver: the schema of h's source instance; argument: q_src Q. *)
  Definition eval_trans_value_check (Q : QRY) (h : TR) : RES :=
    if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
         (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
         (Spec.rel_query.q_src Q)
    then etc_ok
    else etc_eval_refused (Spec.rel_query.q_src Q)
           (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)).

  (* The two tests of `eval Q h`.
       XH  the schema expression h's source instance is typed by, not
           resolved (CQL: t.type(G).first.type(G));
       XQ  Q's source schema expression, not resolved (CQL:
           Q.type(G).first);
       IH  h's source instance expression (CQL: t.type(G).first), only
           carried into the refusal;
       Q   the query value (q_src Q is CQL's q.src);
       h   the transform value (inst_sch (tf_src h) is CQL's
           h.src().schema()).
     Test 1 (receiver XH, argument XQ), then test 2; the first refusal
     is returned. *)
  Definition eval_trans_check (XH XQ : SWX) (IH : IX) (Q : QRY) (h : TR)
      : RES :=
    if sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec XH XQ
    then eval_trans_value_check Q h
    else etc_type_refused XH IH.

  (* `eval Q h`, all but EvalInstance's own test on h.dst() (eval-inst-check): the two tests, then the eval_trans_checked on the same Q and h, with T1, A1, q1 the
     saturated tables, type algebra and decider of h's source and T2,
     A2, q2 those of h's target (as eval_trans_checked takes them).
     CQL: typing (CqlTyping) runs before evaluation; the EvalTransform
     constructor throws before it builds anything. *)
  Definition eval_trans_with_check (XH XQ : SWX) (IH : IX) (Q : QRY)
      (h : TR) (T1 : tables1) (A1 : ta1) (q1 : qfn1)
      (T2 : tables2) (A2 : ta2) (q2 : qfn2) : ANS :=
    match eval_trans_check XH XQ IH Q h with
    | etc_type_refused x i => etw_type_refused x i
    | etc_eval_refused s o => etw_eval_refused s o
    | etc_ok =>
        etw_ran
          (Spec.eval_trans.eval_trans_checked
             V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
             Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
             Cls java_tys obj_test Q h T1 A1 q1 T2 A2 q2)
    end.

End EvalTransCheck.

Arguments eval_trans_value_check
  {TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
  Q h.

Arguments eval_trans_check
  {TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
  XH XQ IH Q h.

Arguments eval_trans_with_check
  {TE IM OK OV NM RT OX IX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
   Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
  XH XQ IH Q h T1 A1 q1 T2 A2 q2.

(* ------------------------------------------------------------------ *)
(* What the definitions answer.                                         *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of two schema expressions that were not
   resolved answers true exactly when they are the same. *)
Definition sch_wx_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (a b : sch_wx TE IM OK OV NM RT OX),
    sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec a b = true
    <-> sch_wx_same a b.

(* eval_trans_value_check accepts exactly when the schema of h's source
   instance is Schema.equals to q_src Q (sch_equals), and otherwise
   refuses with the two schemas. eval_trans_check refuses at typing
   exactly when the two schema expressions, not resolved, differ
   (sch_wx_same); otherwise it answers as eval_trans_value_check. *)
Definition eval_trans_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX IX : Type)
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
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XH XQ : sch_wx TE IM OK OV NM RT OX) (IH : IX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let hs := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    let v : eval_trans_check_result TE IM OK OV NM RT OX IX
              V Ty En1 Sym Fk1 Att1 Obj :=
      eval_trans_value_check (TE := TE) (IM := IM) (OK := OK) (OV := OV)
        (NM := NM) (RT := RT) (OX := OX) (IX := IX)
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Obj_eq_dec Q h in
    let r := eval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec XH XQ IH Q h in
    (Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
     -> v = etc_ok)
    /\ (~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> v = etc_eval_refused (Spec.rel_query.q_src Q) hs)
    /\ (~ sch_wx_same XH XQ
        -> r = etc_type_refused XH IH)
    /\ (sch_wx_same XH XQ
        -> ~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> r = etc_eval_refused (Spec.rel_query.q_src Q) hs)
    /\ (sch_wx_same XH XQ
        -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> r = etc_ok).

(* Names are not resolved: a schema expression that is a name passes
   test 1 against XQ only when XQ is the same name. In particular a
   name never passes against a literal, whatever the name is bound
   to. *)
Definition eval_trans_check_names_not_resolved : Prop :=
  forall (TE IM OK OV NM RT OX IX : Type)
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
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (n : NM) (XQ : sch_wx TE IM OK OV NM RT OX) (IH : IX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    XQ <> wx_var n ->
    eval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Obj_eq_dec (wx_var n) XQ IH Q h
    = etc_type_refused (wx_var n) IH.

(* Only h's source is looked at: two transforms with the same source
   instance get the same answer from the check, whatever their targets
   and images. *)
Definition eval_trans_check_src_only : Prop :=
  forall (TE IM OK OV NM RT OX IX : Type)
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
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XH XQ : sch_wx TE IM OK OV NM RT OX) (IH : IX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (h' : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 Gen1 Sk1 Gen2' Sk2' Obj),
    Spec.base_transform.tf_src h = Spec.base_transform.tf_src h' ->
    eval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Obj_eq_dec XH XQ IH Q h
    = eval_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Obj_eq_dec XH XQ IH Q h'.

(* eval_trans_with_check refuses as eval_trans_check does, and when the
   check accepts, its answer is the eval_trans_checked on the
   same Q, h, tables, type algebras and deciders, unchanged. *)
Definition eval_trans_with_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX IX : Type)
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
         (XH XQ : sch_wx TE IM OK OV NM RT OX) (IH : IX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj),
    let hs := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    let w := eval_trans_with_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec Cls java_tys obj_test
               XH XQ IH Q h T1 A1 q1 T2 A2 q2 in
    (~ sch_wx_same XH XQ
     -> w = etw_type_refused XH IH)
    /\ (sch_wx_same XH XQ
        -> ~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> w = etw_eval_refused (Spec.rel_query.q_src Q) hs)
    /\ (sch_wx_same XH XQ
        -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> w = etw_ran
                 (Spec.eval_trans.eval_trans_checked
                    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                    Cls java_tys obj_test Q h T1 A1 q1 T2 A2 q2)).
