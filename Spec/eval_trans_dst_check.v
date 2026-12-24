(* Piece eval-trans-dst-check: eval on a transform refuses when h's
   target instance is not on Q's source schema.
   `eval Q h` (CQL: TransExpEval, then the EvalTransform constructor),
   for a query Q: S -> T and a transform h: I1 -> I2. The constructor
   runs, in this order (EvalTransform.java lines 66-75):
     line 66   if (!h.src().schema().equals(q.src)) throw...
               (the eval-trans-check, test 2)
     line 74   src = new EvalInstance<>(Q, h.src(), options);
     line 75   dst = new EvalInstance<>(Q, h.dst(), options);
   This piece is the refusal at line 75: EvalInstance's constructor
   test (EvalInstance.java lines 55-61)
        if (!q.src.equals(i.schema())) throw "In eval instance, source
        of query is " + q.src + ", but instance has type " +
        i.schema()
   with i = h.dst(): receiver q_src Q, argument the schema of h's
   target instance (inst_sch (tf_dst h)), compared with Schema.equals,
   the Spec.base_map_comp.sch_equals / sch_equalsb (equations
   compared as lists, in order: collectionEq).
   ASSUMPTION ON THE CALLER: sch_eqs of both schema values must be
   CQL's Schema.eqs collections exactly (the same equations, each as
   often, in CQL's iteration order). This matters here more than
   anywhere: the only refusal CQL is known to give at line 75 (from a
   CQL run) comes from two schemas that differ only in
   the order of their equations.
   eval_trans_dst_value_check is the line-75 test alone.
   eval_trans_dst_checked is `eval Q h` with it in its place:
     - the two source-side tests of the eval_trans_check;
     - line 74: the eval_inst of Q on h's source (its tables
       T1, A1, q1); if it stops, that stop is the answer, as the
       eval_trans_checked reports it (eta_stop (ets_src why)).
       Line 74's own schema test, q.src.equals(h.src().schema()), is
       not computed: line 66 passed, and Schema.equals is symmetric
       (sch_equals_sym_for_line74 below);
     - line 75's test; if it refuses, etda_dst_refused;
     - otherwise the eval_trans_with_check, unchanged (which
       builds eval_Q(I1) again, then eval_Q(I2), then the images and
       validate(false)).
   In every case but the line-75 refusal, the answer is exactly the
   eval_trans_with_check's answer, wrapped in etda_with.
   The refusal carries the two things CQL's message prints, in the
   order it prints them: q.src, then the target instance's schema.
   Nothing loops: the comparison walks finite lists; eval_inst is the
   function.
   Not here: the source-side tests (eval-trans-check); EvalInstance's
   test on a single instance and at typing (eval-inst-check); the
   construction and its validate (eval-trans); the checks of h itself
   as a transform literal (base-transform-shape, base-transform-check);
   the validation of the evaluated source instance inside the
   EvalInstance constructor; how schemas are printed; options.
   Sources: CQL EvalTransform
   constructor, EvalInstance constructor, Schema.equals and
   collectionEq, TransExpEval; a CQL run; paper Gamma_M; Lean
   Gamma.*)

From CqlCoq Require Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.base_term_type
  Spec.rel_query Spec.base_map_comp Spec.eval_inst Spec.eval_trans
  Spec.eval_trans_check.

(* ------------------------------------------------------------------ *)
(* The answers.                                                         *)
(* ------------------------------------------------------------------ *)

(* The line-75 test alone. V Ty En1 Sym Fk1 Att1 Obj are those of Q's
   source schema.
   etdr_ok               q_src Q is Schema.equals to the schema of h's
                         target instance
   etdr_refused src has  it is not: `src` is q_src Q (CQL: q.src),
                         `has` the schema of h's target instance (CQL:
                         i.schema() with i = h.dst()). *)
Inductive eval_trans_dst_result (V Ty En1 Sym Fk1 Att1 Obj : Type) : Type :=
| etdr_ok
| etdr_refused
    (src has : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).

Arguments etdr_ok {V Ty En1 Sym Fk1 Att1 Obj}.
Arguments etdr_refused {V Ty En1 Sym Fk1 Att1 Obj} src has.

(* What `eval Q h` answers, all its schema tests included.
   etda_dst_refused src has  line 75 refused, as etdr_refused.
                             CQL: "In eval instance, source of query
                             is " + q.src + ", but instance has type "
                             + i.schema()
   etda_with w               anything else: w is the eval_trans_with_check's answer (a refusal
                             at typing, a refusal at line 66, or the
                             eval_trans_checked's answer). *)
Inductive eval_trans_dst_answer
    (TE IM OK OV NM RT OX IX : Type)
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  : Type :=
| etda_dst_refused
    (src has : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| etda_with
    (w : Spec.eval_trans_check.eval_trans_with_check_answer
           TE IM OK OV NM RT OX IX
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

Arguments etda_dst_refused {TE IM OK OV NM RT OX IX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} src has.
Arguments etda_with {TE IM OK OV NM RT OX IX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} w.

(* ------------------------------------------------------------------ *)
(* The test, and eval Q h with it.                                      *)
(* ------------------------------------------------------------------ *)

Section EvalTransDstCheck.

  Variables TE IM OK OV NM RT OX IX : Type.

  (* As in eval_trans.v and eval_trans_check.v: V, Ty, Sym, Obj shared;
     En1, Fk1, Att1 those of S (Q's source, the schema of h's
     instances); En2, Fk2, Att2 those of T (Q's target); Gen1, Sk1 the
     generators and labelled nulls of h's source; Gen2, Sk2 those of
     h's target. *)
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

  (* As eval_trans_checked takes them (base_term_type.v). *)
  Variable Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation SWX :=
    (Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation TR :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation DRES := (eval_trans_dst_result V Ty En1 Sym Fk1 Att1 Obj).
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
    (eval_trans_dst_answer TE IM OK OV NM RT OX IX
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

  (* Line 75's test alone: new EvalInstance<>(Q, h.dst(), options),
     whose constructor tests q.src.equals(i.schema()).
     Receiver: q_src Q; argument: the schema of h's target instance. *)
  Definition eval_trans_dst_value_check (Q : QRY) (h : TR) : DRES :=
    if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
         (Spec.rel_query.q_src Q)
         (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
    then etdr_ok
    else etdr_refused (Spec.rel_query.q_src Q)
           (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h)).

  (* `eval Q h`, with every schema test of CQL.
       XH, XQ, IH, Q, h  as the eval_trans_check takes them;
       T1, A1, q1  the saturated tables, type algebra and decider of
                   h's source; T2, A2, q2 those of h's target (as the
                   eval_trans_checked takes them).
     Order, as CQL: typing and line 66 (eval_trans_check); line 74
     (eval_inst of Q on h's source: a stop there is the answer); line
     75 (eval_trans_dst_value_check); then the rest, which is the
     eval_trans_with_check unchanged. *)
  Definition eval_trans_dst_checked (XH XQ : SWX) (IH : IX) (Q : QRY)
      (h : TR) (T1 : tables1) (A1 : ta1) (q1 : qfn1)
      (T2 : tables2) (A2 : ta2) (q2 : qfn2) : ANS :=
    match Spec.eval_trans_check.eval_trans_check TE_eq_dec IM_eq_dec
            OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            Obj_eq_dec XH XQ IH Q h with
    | Spec.eval_trans_check.etc_type_refused x i =>
        etda_with (Spec.eval_trans_check.etw_type_refused x i)
    | Spec.eval_trans_check.etc_eval_refused s o =>
        etda_with (Spec.eval_trans_check.etw_eval_refused s o)
    | Spec.eval_trans_check.etc_ok =>
        match Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                Q T1 A1 q1 with
        | Spec.eval_inst.ev_stop why =>
            etda_with
              (Spec.eval_trans_check.etw_ran
                 (Spec.eval_trans.eta_stop (Spec.eval_trans.ets_src why)))
        | Spec.eval_inst.ev_ok _ =>
            match eval_trans_dst_value_check Q h with
            | etdr_refused s has => etda_dst_refused s has
            | etdr_ok =>
                etda_with
                  (Spec.eval_trans_check.eval_trans_with_check TE_eq_dec
                     IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                     OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                     Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                     Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
                     XH XQ IH Q h T1 A1 q1 T2 A2 q2)
            end
        end
    end.

End EvalTransDstCheck.

Arguments eval_trans_dst_value_check
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
  Q h.

Arguments eval_trans_dst_checked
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

(* Line 74's schema test is q.src.equals(h.src().schema()); line 66,
   which passed before it, is h.src().schema().equals(q.src). Schema
   equality (sch_equals) is symmetric, so line 74's test cannot refuse
   once line 66 passed; that is why eval_trans_dst_checked does not
   compute it. *)
Definition sch_equals_sym_for_line74 : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj),
    Spec.base_map_comp.sch_equals S1 S2 -> Spec.base_map_comp.sch_equals S2 S1.

(* The line-75 test accepts exactly when q_src Q is Schema.equals to
   the schema of h's target instance, and otherwise refuses with the
   two schemas, q_src Q first. *)
Definition eval_trans_dst_value_check_spec : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let hd := Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) in
    let v := eval_trans_dst_value_check V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec Q h in
    (Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) hd
     -> v = etdr_ok)
    /\ (~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) hd
        -> v = etdr_refused (Spec.rel_query.q_src Q) hd).

(* eval_trans_dst_checked, case by case. hs is the schema of h's
   source instance, hd that of h's target, e1 the eval_inst of
   Q on h's source, w the eval_trans_with_check on the same
   inputs.
     1. typing refuses: the answer is w;
     2. typing passes, line 66 refuses: the answer is w;
     3. both pass, eval_Q(I1) stops with `why`: the answer is that
        stop, as eval_trans_checked reports it, before line 75;
     4. both pass, eval_Q(I1) is built, and q_src Q is not
        Schema.equals to hd: line 75 refuses, with q_src Q and hd;
     5. both pass and q_src Q is Schema.equals to hd: the answer is w. *)
Definition eval_trans_dst_checked_spec : Prop :=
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
         (XH XQ : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX) (IH : IX)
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
    let hd := Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) in
    let e1 := Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                Q T1 A1 q1 in
    let w := Spec.eval_trans_check.eval_trans_with_check TE_eq_dec IM_eq_dec
               OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
               Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               Cls java_tys obj_test
               XH XQ IH Q h T1 A1 q1 T2 A2 q2 in
    let a := eval_trans_dst_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec Cls java_tys obj_test
               XH XQ IH Q h T1 A1 q1 T2 A2 q2 in
    (~ Spec.eval_trans_check.sch_wx_same XH XQ
     -> a = etda_with w)
    /\ (Spec.eval_trans_check.sch_wx_same XH XQ
        -> ~ Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> a = etda_with w)
    /\ (forall why,
          Spec.eval_trans_check.sch_wx_same XH XQ
          -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
          -> e1 = Spec.eval_inst.ev_stop why
          -> a = etda_with
                   (Spec.eval_trans_check.etw_ran
                      (Spec.eval_trans.eta_stop
                         (Spec.eval_trans.ets_src why))))
    /\ (forall o1,
          Spec.eval_trans_check.sch_wx_same XH XQ
          -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
          -> e1 = Spec.eval_inst.ev_ok o1
          -> ~ Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) hd
          -> a = etda_dst_refused (Spec.rel_query.q_src Q) hd)
    /\ (Spec.eval_trans_check.sch_wx_same XH XQ
        -> Spec.base_map_comp.sch_equals hs (Spec.rel_query.q_src Q)
        -> Spec.base_map_comp.sch_equals (Spec.rel_query.q_src Q) hd
        -> a = etda_with w).

(* The only new answer is the line-75 refusal: whenever
   eval_trans_dst_checked does not refuse at line 75, its answer is the
   eval_trans_with_check's. *)
Definition eval_trans_dst_checked_conservative : Prop :=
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
         (XH XQ : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX) (IH : IX)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj),
    let a := eval_trans_dst_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec Cls java_tys obj_test
               XH XQ IH Q h T1 A1 q1 T2 A2 q2 in
    (forall s d, a <> etda_dst_refused s d)
    -> a = etda_with
             (Spec.eval_trans_check.eval_trans_with_check TE_eq_dec IM_eq_dec
                OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                Cls java_tys obj_test
                XH XQ IH Q h T1 A1 q1 T2 A2 q2).
