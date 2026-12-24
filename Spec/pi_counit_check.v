(* Piece pi-counit-check: the counit of Delta and Pi refuses an instance
   that is not on the source schema of the mapping.
   CQL writes this counit as  counit_query (toCoQuery F) I
   (TransExpCoEvalEvalCoUnit, Q = toCoQuery F) and makes these schema
   tests on it, in this order.
   1. At typing, before anything is computed
      (TransExpCoEvalEvalCoUnit.type):
        if (!Q.type(G).first.equals(I.type(G))) throw "Q has src schema "
          + Q.type(G).first + " but instance has schema " + I.type(G)
      Q.type(G).first is F.type(G).first (QueryExpDeltaCoEval.type), the
      schema EXPRESSION written for F's source (MapExpRaw.type: src;
      MapExp variable: what typing stored; MapExp constant: SchExpLit;
      MapExpId: sch). I.type(G) is the schema EXPRESSION the instance is
      over (InstExpRaw.type: schema; InstExp variable: what typing
      stored; InstExp constant: SchExpLit; InstExpPi: its mapping's
      target expression).
      The test is SchExp.equals on the two expressions AS THEY ARE: no
      G.eq, no resolve. So a schema NAME (SchExpVar) equals exactly the
      same name (String.equals); a schema literal (SchExpRaw) equals a
      literal by SchExpRaw.equals (the Spec.base_transform_shape.sch_xp_same); any other form equals by
      its own equals; two different forms never (getClass()). A name
      and the literal it names are different forms, so they differ
      here. The type sch_ux below holds an expression in one of these
      three forms; sch_ux_same / sch_ux_sameb is the comparison.
      The refusal carries F's source expression, then the instance's,
      in the order the message prints them.
   2. At evaluation, when typing passed (eval0 evaluates Q and I and
      builds CoEvalEvalCoUnitTransform, whose first statement is):
        if (!q.src.equals(i.schema())) throw "Q has src schema " + q.src
          + " but instance has schema " + i.schema()
      q.src is the evaluated mapping's source F0.src (the query is built
      by Query.makeQuery over F0.src and F0.dst; every path through
      makeQuery2, Blob and the Query constructor keeps it); i.schema()
      is the evaluated instance's schema. Schema.equals is the Spec.sd_counit_check.counit_sch_eval_same / counit_sch_eval_sameb:
      ens, fks, atts, the typeside (with its js), and the equations
      position by position in CQL's iteration order, which our schema
      records do not keep, so those orders and the two js are inputs.
      The refusal carries M's source schema value and the instance's
      schema value.
      After that, EvalInstance repeats the same test on the same two
      schemas (another message), which cannot fail once test 2 passed;
      CoEvalInstance tests Q.dst against J.schema(), which is Q.dst
      (EvalInstance.schema()), so it passes. Neither is modelled as a
      separate refusal.
   pi_counit_check is test 1 alone. pi_counit_checked runs test 1, then
   test 2, then the counit itself (Spec.pi_counit.pi_counit), and
   returns the first refusal, or the counit's own answer (a finished
   transform with its intermediate results, or the step where it
   stopped, running out of steps included).
   Not here: building the counit (pi-counit); refusals of pi, eval,
   coeval or delta themselves (pi-check and others; this declaration's
   typing builds InstExpEval and InstExpCoEval but does not type them);
   the general query case (eval-counit-check); the counit expression's
   options ("Option not allowed", base-options-allowed); resolving names
   ("Not a query", "Not a mapping", "Not an instance"); reading CQL's
   text into these values; how expressions, schemas and errors are
   printed; checks of the mapping or the instance themselves.*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_decide Spec.base_term_type
  Spec.base_typeside_check Spec.base_transform_shape Spec.sd_counit_check
  Spec.pi_counit.

(* ------------------------------------------------------------------ *)
(* A schema expression as typing hands it over, not resolved.          *)
(* ------------------------------------------------------------------ *)

(* TE IM OK OV NM RT: the types of the parts of a schema literal as
   written (Spec.base_transform_shape.sch_xp: typeside expressions,
   imported schema expressions, option names, option values, names, raw
   terms). SN: schema names (CQL: the String of SchExpVar). OX: schema
   expressions of every other form (CQL: any other subclass of SchExp,
   such as SchExpLit for a constant). *)
Inductive sch_ux (TE IM OK OV NM RT SN OX : Type) : Type :=
| ux_var (n : SN)
    (* a schema name; CQL: SchExpVar *)
| ux_lit (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
    (* a schema literal as written; CQL: SchExpRaw *)
| ux_other (o : OX).
    (* any other form; CQL: another subclass of SchExp *)

#[local] Arguments ux_var {TE IM OK OV NM RT SN OX} n.
#[local] Arguments ux_lit {TE IM OK OV NM RT SN OX} x.
#[local] Arguments ux_other {TE IM OK OV NM RT SN OX} o.

Section SchUx.

  Variables TE IM OK OV NM RT SN OX : Type.

  Local Abbreviation UX := (sch_ux TE IM OK OV NM RT SN OX).

  (* SchExp.equals on two expressions as they are:
       two names         SchExpVar.equals: var.equals(other.var)
       two literals      SchExpRaw.equals (the sch_xp_same)
       two other forms   their own equals (here equality in OX)
       different forms   false (getClass() != obj.getClass()) *)
  Definition sch_ux_same (a b : UX) : Prop :=
    match a, b with
    | ux_var n1, ux_var n2 => n1 = n2
    | ux_lit x1, ux_lit x2 => Spec.base_transform_shape.sch_xp_same x1 x2
    | ux_other o1, ux_other o2 => o1 = o2
    | _, _ => False
    end.

  (* Java equals on each type: TyExp.equals, SchExp.equals, String.equals
     for option names, option values, names and schema names,
     RawTerm.equals, and the equals of the other forms. *)
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable SN_eq_dec : forall x y : SN, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  (* The computed comparison. *)
  Definition sch_ux_sameb (a b : UX) : bool :=
    match a, b with
    | ux_var n1, ux_var n2 => Spec.base_transform_shape.dec_eqb SN_eq_dec n1 n2
    | ux_lit x1, ux_lit x2 =>
        Spec.base_transform_shape.sch_xp_sameb
          TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2
    | ux_other o1, ux_other o2 =>
        Spec.base_transform_shape.dec_eqb OX_eq_dec o1 o2
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Test 1: at typing, on the expressions.                           *)
  (* ---------------------------------------------------------------- *)

  (* The answer of test 1. *)
  Inductive pi_counit_check_result : Type :=
  | pkc_ok
  | pkc_wrong_schema (src : UX) (has : UX).
      (* CQL: "Q has src schema " + Q.type(G).first (src) +
              " but instance has schema " + I.type(G) (has) *)

  (* XF: the schema expression of F's source (CQL: Q.type(G).first,
     which is F.type(G).first for Q = toCoQuery F).
     XI: the schema expression the instance is over (CQL: I.type(G)).
     Accept when the two are the same expression.
     CQL: if (!Q.type(G).first.equals(I.type(G))) throw... *)
  Definition pi_counit_check (XF XI : UX) : pi_counit_check_result :=
    if sch_ux_sameb XF XI then pkc_ok else pkc_wrong_schema XF XI.

End SchUx.

#[local] Arguments sch_ux_same {TE IM OK OV NM RT SN OX} a b.
#[local] Arguments sch_ux_sameb {TE IM OK OV NM RT SN OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec
  OX_eq_dec a b.
#[local] Arguments pkc_ok {TE IM OK OV NM RT SN OX}.
#[local] Arguments pkc_wrong_schema {TE IM OK OV NM RT SN OX} src has.
#[local] Arguments pi_counit_check {TE IM OK OV NM RT SN OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec SN_eq_dec
  OX_eq_dec XF XI.

(* ------------------------------------------------------------------ *)
(* The counit with both tests in front.                                *)
(* ------------------------------------------------------------------ *)

(* The result types, at top level so that every type argument is
   explicit (section discharge would keep only those used). *)
Inductive pi_counit_checked_result
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (TE IM OK OV NM RT SN OX : Type) : Type :=
| pkr_run (r : Spec.pi_counit.pi_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk Obj Cls
                 (Spec.pi_counit.pi_counit_out V Ty Sym En1 Fk1 Att1 En2
                    Fk2 Att2 Gen Sk Obj))
    (* both tests passed; r is the counit's own answer, a finished
       transform with its intermediate results (pcr_ok) or the step
       where it stopped (pcr_stop) *)
| pkr_wrong_schema (src : sch_ux TE IM OK OV NM RT SN OX)
    (has : sch_ux TE IM OK OV NM RT SN OX)
    (* test 1, at typing: F's source expression and the instance's
       schema expression, as CQL's message prints them *)
| pkr_eval_wrong_schema
    (src : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (has : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
    (* test 2, at evaluation. CQL: "Q has src schema " + q.src (src) +
       " but instance has schema " + i.schema() (has) *)

#[local] Arguments pkr_run
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls TE IM OK OV NM RT SN OX} r.
#[local] Arguments pkr_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls TE IM OK OV NM RT SN OX}
  src has.
#[local] Arguments pkr_eval_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls TE IM OK OV NM RT SN OX}
  src has.

(* The checked counit.
   java_tys, obj_test, cls_enum, the twelve equality tests, dI, dY,
   fuel, size, M, IP: as in Spec.pi_counit.pi_counit, passed on
   unchanged (M: S -> T the mapping, IP the presentation of I).
   The instance's schema value is the schema of IP (CQL: i.schema()).
   The eight further equality tests: Java equals on the parts of schema
   expressions, as in sch_ux_sameb.
   XF, XI: as in pi_counit_check.
   EM, EI: the equations of M's source value (CQL: q.src.eqs, q.src =
   F0.src) and of I's schema value (CQL: i.schema().eqs), each in the
   order CQL's collection iterates them.
   JSM, JSI: the js of the typeside of M's source value and of I's
   schema value: None for null, else its three maps (java_fns,
   java_parsers, java_tys).
   Order: test 1, then test 2, then the counit. CQL types the whole
   program (CqlTyping, TransExpCoEvalEvalCoUnit.type) before anything is
   evaluated (CqlMultiDriver.start), and a typing error stops the run
   (LineException); evaluation (eval0) evaluates Q and I, then the
   CoEvalEvalCoUnitTransform constructor makes test 2 before it builds
   EvalInstance and CoEvalInstance. Here M and IP are given values, and
   test 2 runs before pi_counit (so before its saturation of I), where
   CQL evaluates Q and I first: the two differ only in which failure is
   named when the schemas differ and evaluation also fails (notes,
   encoding choice 14). *)
Definition pi_counit_checked
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    {TE IM OK OV NM RT SN OX : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (cls_enum : Cls -> option (list Obj))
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
    (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
    (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
    (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
    (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
    (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
    (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
    (SN_eq_dec   : forall x y : SN,   {x = y} + {x <> y})
    (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
    (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
            (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set
               Obj))
    (fuel size : nat)
    (XF XI : sch_ux TE IM OK OV NM RT SN OX)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (EM : list (Spec.base_schema.sch_eq V Ty En1 Sym Fk1 Att1 Obj))
    (JSM : option (Spec.sd_counit_check.counit_js Ty Sym))
    (EI : list (Spec.base_schema.sch_eq V Ty En1 Sym Fk1 Att1 Obj))
    (JSI : option (Spec.sd_counit_check.counit_js Ty Sym))
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : pi_counit_checked_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Cls TE IM OK OV NM RT SN OX :=
  match pi_counit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
          RT_eq_dec SN_eq_dec OX_eq_dec XF XI with
  | pkc_wrong_schema s h => pkr_wrong_schema s h
  | pkc_ok =>
      if Spec.sd_counit_check.counit_sch_eval_sameb V_eq_dec Ty_eq_dec
           En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
           (Spec.base_mapping.map_src M) EM JSM
           (Spec.base_instance.inst_sch IP) EI JSI
      then
        pkr_run (Spec.pi_counit.pi_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
                   Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                   En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                   Obj_eq_dec dI dY fuel size M IP)
      else pkr_eval_wrong_schema (Spec.base_mapping.map_src M)
             (Spec.base_instance.inst_sch IP)
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_counit_check.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of test 1 says exactly sch_ux_same. No
   typeside is involved. *)
Definition sch_ux_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT SN OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (SN_eq_dec : forall x y : SN, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (a b : sch_ux TE IM OK OV NM RT SN OX),
    sch_ux_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec SN_eq_dec OX_eq_dec a b = true
    <-> sch_ux_same a b.

(* Test 1 accepts exactly when F's source expression and the instance's
   schema expression are the same expression, and a refusal names F's
   source expression and the instance's, in that order (as CQL's message
   does). No typeside is involved. *)
Definition pi_counit_check_correct : Prop :=
  forall (TE IM OK OV NM RT SN OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (SN_eq_dec : forall x y : SN, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (XF XI : sch_ux TE IM OK OV NM RT SN OX),
    let res := pi_counit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                 NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec XF XI in
    (res = pkc_ok <-> sch_ux_same XF XI) /\
    (forall s h,
       res = pkc_wrong_schema s h
       <-> (~ sch_ux_same XF XI /\ s = XF /\ h = XI)).

(* The counit with its two tests, for well-formed typesides of M's
   source, M's target and I's schema: the counit's own answer (finished
   or stopped) comes only from an input that passes both tests, and is
   then exactly what Spec.pi_counit.pi_counit gives; a typing refusal
   comes exactly from expressions that differ; an evaluation refusal
   exactly from expressions that agree and schema values that do not, by
   Schema.equals with the equations in the given iteration orders and
   the given js maps. *)
Definition pi_counit_checked_spec : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (TE IM OK OV NM RT SN OX : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (SN_eq_dec   : forall x y : SN,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (XF XI : sch_ux TE IM OK OV NM RT SN OX)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM EI : list (Spec.base_schema.sch_eq V Ty En1 Sym Fk1 Att1 Obj))
         (JSM JSI : option (Spec.sd_counit_check.counit_js Ty Sym))
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP)) ->
    let res := pi_counit_checked java_tys obj_test cls_enum V_eq_dec
                 Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                 Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                 NM_eq_dec RT_eq_dec SN_eq_dec OX_eq_dec
                 dI dY fuel size XF XI M EM JSM EI JSI IP in
    (forall r,
       res = pkr_run r
       <-> (sch_ux_same XF XI /\
            Spec.sd_counit_check.counit_sch_eval_same
              (Spec.base_mapping.map_src M) EM JSM
              (Spec.base_instance.inst_sch IP) EI JSI /\
            r = Spec.pi_counit.pi_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
                  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec dI dY fuel size M IP)) /\
    (forall s h,
       res = pkr_wrong_schema s h
       <-> (~ sch_ux_same XF XI /\ s = XF /\ h = XI)) /\
    (forall s h,
       res = pkr_eval_wrong_schema s h
       <-> (sch_ux_same XF XI /\
            ~ Spec.sd_counit_check.counit_sch_eval_same
                (Spec.base_mapping.map_src M) EM JSM
                (Spec.base_instance.inst_sch IP) EI JSI /\
            s = Spec.base_mapping.map_src M /\
            h = Spec.base_instance.inst_sch IP)).
