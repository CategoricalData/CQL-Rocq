(* Piece eval-functor: Eval respects identity and composition of
   transforms.
   For a fixed query Q: S -> T (rel_query.v), eval on transforms
   (eval_trans.v, CQL `eval Q h`, EvalTransform) is a functor
   S-Inst -> T-Inst:
     - eval_Q of the identity transform on I is the identity transform
       on eval_Q(I)  (CQL: `eval Q (identity I)` against
       `identity (eval Q I)`);
     - eval_Q of the composite [h; g] is the composite of eval_Q h and
       eval_Q g  (CQL: `eval Q [h; g]` against
       `[eval Q h; eval Q g]`).
   Paper: Gamma_M: S-Inst -> R-Inst is "a functor" (8-double_cat.tex,
   defGamma), and Gamma_Q is Gamma of Q's bimodule (9-queries.tex).
   Lean: `Gamma: Instance S ⥤ Instance R`, used through map_id and
   map_comp (PA_4_paper.lean). Transforms are compared with
   base_transform_id_comp.v's tf_same (same source, same target, same
   image for every declared source generator and labelled null): CQL's
   own Transform.equals compares Java lambdas and classes, so it cannot
   state either law.
   How eval_Q(h) is run here (ef_eval):
     - each side of h (tf_src h, tf_dst h) is saturated, given its type
       algebra and its decider by ef_side_of, from one ef_side (a
       decider and step limit for the tables, a decider and step limit
       for the questions); the T/A/q arguments of the eval_trans_checked are those, never free choices;
     - eval_trans_checked builds eval_Q(h) and checks it as CQL's
       EvalTransform constructor does (validate(false));
     - the result is read as a transform (ef_tf): its source is
       eval_Q(I1) with the equations eval_trans_checked computes for it
       (eval_inst_eqs of eto_src), its target eval_Q(I2) with the
       equations computed the same way (eval_inst_eqs of eto_dst), so
       that the identity and the middle check of a composite compare
       like with like.
   Each law is claimed only on runs where every eval it mentions
   finishes. Every instance is run with one ef_side, the same wherever
   the instance occurs (CQL keeps one algebra per instance). The
   composite law has one hypothesis on g: ef_respects_rows (g sends
   entity terms with the same row in its source's tables to terms with
   the same row in its target's tables), which a transform of S-Inst
   has and every g that reaches CQL's eval has passed checks for.
   Not here: the definitions of eval on transforms (eval-trans), of the
   identity and the composite (base-transform-id-comp); refusing h on
   the wrong schema (eval-trans-check); the same laws for co-eval
   (eval-coeval-functor).
   Sources: paper defGamma, inst_collage,
   Gamma_Q; Lean Gamma, rightClosureFunctor; CQL EvalTransform,
   IdentityTransform, ComposeTransform, Transform.repr / trans0 / trans
   / reprT / equals; examples All_Syntax.cql t4, Query.cql k.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_id_comp Spec.rel_query
  Spec.eval_inst Spec.eval_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* One side: an instance's tables, type algebra and decider.           *)
(* ------------------------------------------------------------------ *)

(* How an instance presentation over S (entities En, foreign keys Fk,
   attributes Att, generators Gen, labelled nulls Sk) is given what
   eval needs (eval_inst.v: tables T, type algebra A, question q):
     efd_sat, efd_sat_fuel   the decider and step limit its tables are
                             saturated with (base_saturate.v
                             saturate_inst) and its type algebra built
                             from (base_talg.v talg_of);
     efd_q, efd_q_fuel       the decider and step limit its question
                             function is built with, on the instance's
                             whole collage (CQL: I.dp()). *)
Record ef_side (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
  mk_ef_side {
  efd_sat      : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                   (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj);
  efd_sat_fuel : nat;
  efd_q        : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                   (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj);
  efd_q_fuel   : nat
}.

Arguments mk_ef_side {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _.
Arguments efd_sat {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments efd_sat_fuel {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments efd_q {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments efd_q_fuel {V Ty En Sym Fk Att Gen Sk Obj} _.

(* Why a side has no tables, type algebra or decider.
     efs_sat why        saturation stopped (base_saturate.v)
     efs_talg why       building the type algebra stopped (base_talg.v)
     efs_no_question why  the question decider refused to be built
                        (base_decide.v built_refused) *)
Inductive ef_side_stop (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| efs_sat (why : Spec.base_saturate.sat_stop V Ty En Sym Fk Att Gen Sk Obj)
| efs_talg (why : Spec.base_talg.talg_stop V Ty En Sym Fk Att Gen Sk Obj)
| efs_no_question (why : Spec.base_decide.decide_reason).

Arguments efs_sat {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments efs_talg {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments efs_no_question {V Ty En Sym Fk Att Gen Sk Obj} why.

(* A side's result: tables, type algebra and question, or a stop. *)
Inductive ef_side_run (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| efr_ok (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj)
| efr_stop (why : ef_side_stop V Ty En Sym Fk Att Gen Sk Obj).

Arguments efr_ok {V Ty En Sym Fk Att Gen Sk Obj} T A q.
Arguments efr_stop {V Ty En Sym Fk Att Gen Sk Obj} why.

(* Saturate I with s's first decider, build its type algebra from those
   tables, then build its question function with s's second decider on
   I's whole collage. The first step that stops is reported. *)
Definition ef_side_of {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (s : ef_side V Ty En Sym Fk Att Gen Sk Obj)
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : ef_side_run V Ty En Sym Fk Att Gen Sk Obj :=
  match Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec
          (efd_sat s) (efd_sat_fuel s) I with
  | Spec.base_saturate.run_stop w => efr_stop (efs_sat w)
  | Spec.base_saturate.run_ok T =>
      match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch I)
              (Spec.base_collage.inst_collage I) T with
      | Spec.base_talg.ta_stop w => efr_stop (efs_talg w)
      | Spec.base_talg.ta_ok A =>
          match efd_q s (efd_q_fuel s) (Spec.base_collage.inst_collage I) with
          | Spec.base_decide.built_refused why => efr_stop (efs_no_question why)
          | Spec.base_decide.built_ok q => efr_ok T A q
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* eval_Q(h) as a transform, both sides with their equations.          *)
(* ------------------------------------------------------------------ *)

(* The eval_trans_tf, with the target's equations eqs2 listed
   too: source eval_Q(I1) with eqs1, target eval_Q(I2) with eqs2, the
   same images of rows and of labelled nulls. *)
Definition ef_tf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen1 Sk1 Gen2 Sk2 Obj)
    (eqs1 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                    (Spec.base_talg.talg_gen Sk1 Att1) Obj))
    (eqs2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                    (Spec.base_talg.talg_gen Sk2 Att1) Obj))
    : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
        (Spec.base_talg.talg_gen Sk1 Att1)
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
        (Spec.base_talg.talg_gen Sk2 Att1) Obj :=
  let F := Spec.eval_trans.eval_trans_tf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen1 Sk1 Gen2 Sk2 Obj Q o eqs1 in
  Spec.base_transform.Build_transform
    (Spec.base_transform.tf_src F)
    (Spec.eval_trans.eval_inst_pres Q (Spec.eval_trans.eto_dst o) eqs2)
    (Spec.base_transform.tf_gens F)
    (Spec.base_transform.tf_sks F).

(* ------------------------------------------------------------------ *)
(* Eval on a transform, sides supplied from h.                         *)
(* ------------------------------------------------------------------ *)

(* What ef_eval answers.
     efa_src why     h's source has no tables, type algebra or decider
     efa_dst why     the same for h's target
     efa_eval a      eval_trans_checked did not answer eta_ok: a is its
                     answer (a stop, a bad value, a shape or equation
                     refusal)
     efa_bad_dst_value y   listing the equations of eval_Q(I2) met the
                     variable y in a value of I2's type algebra (as
                     eta_bad_value does for eval_Q(I1); CQL "Please
                     report, reprT on" in Algebra.reprT)
     efa_ok o F      eval_Q(h) was built and passed the check: o as
                     eval_trans computes it, F it read as a transform
                     (ef_tf) *)
Inductive ef_answer
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type) : Type :=
| efa_src (why : ef_side_stop V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
| efa_dst (why : ef_side_stop V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
| efa_eval (a : Spec.eval_trans.eval_trans_answer V Ty Sym En1 Fk1 Att1
                  En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls)
| efa_bad_dst_value (y : Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj)
| efa_ok (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                (Spec.base_talg.talg_gen Sk1 Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                (Spec.base_talg.talg_gen Sk2 Att1) Obj).

Arguments efa_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments efa_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments efa_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} a.
Arguments efa_bad_dst_value
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} y.
Arguments efa_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} o F.

(* Eval of Q on h: I1 -> I2, with s1 the side of I1 = tf_src h and s2
   the side of I2 = tf_dst h. Order: I1's side, I2's side,
   eval_trans_checked with those tables, type algebras and questions,
   then the equations of eval_Q(I1) and of eval_Q(I2) (eval_inst_eqs),
   then the transform. The first step that fails is reported. The
   equations of eval_Q(I1) were already listed by eval_trans_checked
   on the same eval_Q(I1), so their inr case cannot follow an eta_ok;
   it is reported as eval_trans_checked reports it (eta_bad_value). *)
Definition ef_eval
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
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
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
    (s1 : ef_side V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
    (s2 : ef_side V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
    : ef_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls :=
  match ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
          Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec s1
          (Spec.base_transform.tf_src h) with
  | efr_stop w => efa_src w
  | efr_ok T1 A1 q1 =>
  match ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
          Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec s2
          (Spec.base_transform.tf_dst h) with
  | efr_stop w => efa_dst w
  | efr_ok T2 A2 q2 =>
  match Spec.eval_trans.eval_trans_checked V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          Gen1 Sk1 Gen2 Sk2 Obj
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
          Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
          Q h T1 A1 q1 T2 A2 q2 with
  | Spec.eval_trans.eta_ok o =>
      match Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen1_eq_dec Sk1_eq_dec Obj_eq_dec (Spec.eval_trans.eto_src o) with
      | inr y => efa_eval (Spec.eval_trans.eta_bad_value y)
      | inl eqs1 =>
          match Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec (Spec.eval_trans.eto_dst o) with
          | inr y => efa_bad_dst_value y
          | inl eqs2 => efa_ok o (ef_tf Q o eqs1 eqs2)
          end
      end
  | a => efa_eval a
  end end end.

(* ------------------------------------------------------------------ *)
(* What the composite law assumes of g.                                *)
(* ------------------------------------------------------------------ *)

(* g: I2 -> I3, with T2 the saturated tables of I2 and T3 those of I3.
   Two entity terms of I2 that land in the same row of T2 are sent by g
   to terms that land in the same row of T3 (rows read with
   base_talg.talg_nf, CQL Algebra.nf; g applied with
   base_transform.tf_apply, CQL Transform.trans). This is what makes
   CQL's Transform.repr, "nf(trans0(repr(x)))", a map of rows that does
   not depend on which term of a row is translated: g read on the rows
   of the two instances, as a morphism of S-Inst is. It also covers the
   values eval reads: eval_inst.v's ev_intoY (CQL Algebra.intoY) looks
   at an entity term only through its row (talg_nf). *)
Definition ef_respects_rows
    {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
    (T2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
    (T3 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen3 Sk3 Obj)
    (g : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    : Prop :=
  forall (e1 e2 : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (e1' e2' : Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)
         (x : nat),
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec T2 e1 = Some x ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec T2 e2 = Some x ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec g e1 = inl e1' ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec g e2 = inl e2' ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen3_eq_dec T3 e1'
      = Spec.base_talg.talg_nf Fk_eq_dec Gen3_eq_dec T3 e2'.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/eval_functor.v).               *)
(* ------------------------------------------------------------------ *)

(* Identity law. I is an instance presentation over S, run with the side
   s. If eval_Q of the identity transform on I, with s on both sides,
   finishes with o and F, then F is tf_same as the identity transform
   on F's source (eval_Q(I) with its equations): in particular F's
   target is F's source, and F sends every row and every labelled null
   of eval_Q(I) to itself. *)
Definition eval_functor_id : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (s : ef_side V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 Gen Sk Gen Sk Obj)
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec java_tys obj_test
      Q (Spec.base_transform_id_comp.tf_id I) s s
      = efa_ok o F ->
    Spec.base_transform_id_comp.tf_same
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
      F (Spec.base_transform_id_comp.tf_id (Spec.base_transform.tf_src F)).

(* Composite law. h: I1 -> I2 and g: I2 -> I3 are transforms over S
   whose composite [h; g] is c. Each instance Ik is run with its own
   side sk, the same wherever Ik occurs; T2 and T3 are the tables of I2
   and I3 as s2 and s3 saturate them, and g respects rows from I2 to I3
   (ef_respects_rows).
   If eval_Q h (sides s1, s2) finishes with Fh, eval_Q g (sides s2, s3)
   finishes with Fg, and eval_Q c (sides s1, s3) finishes with Fc, then
   the composite [Fh; Fg] is defined and Fc is tf_same as it. *)
Definition eval_functor_comp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
            : Type)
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
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* the middle check of [h; g]: presentations of I2 *)
         (P2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                      V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
                        {P = P'} + {P <> P'})
         (* the middle check of [Fh; Fg]: presentations of eval_Q(I2) *)
         (PE2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                       V Ty En2 Sym Fk2 Att2
                                       (Spec.eval_inst.eval_row V Ty En2 Sym
                                          Fk1 Att1 Gen2 Sk2 Obj)
                                       (Spec.base_talg.talg_gen Sk2 Att1) Obj,
                         {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (g : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen3 Sk3 Obj)
         (s1 : ef_side V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (s2 : ef_side V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (s3 : ef_side V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (T3 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj)
         (oh : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (og : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj)
         (oc : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Fk2 Att2 Gen1 Sk1 Gen3 Sk3 Obj)
         (Fh : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                 (Spec.base_talg.talg_gen Sk1 Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                 (Spec.base_talg.talg_gen Sk2 Att1) Obj)
         (Fg : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                 (Spec.base_talg.talg_gen Sk2 Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen3 Sk3 Obj)
                 (Spec.base_talg.talg_gen Sk3 Att1) Obj)
         (Fc : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                 (Spec.base_talg.talg_gen Sk1 Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen3 Sk3 Obj)
                 (Spec.base_talg.talg_gen Sk3 Att1) Obj),
    (* [h; g] = c *)
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec P2_eq_dec h g = inl c ->
    (* T2 and T3 are the tables of I2 and I3, saturated as s2 and s3
       saturate them (these two equations only name T2 and T3: they
       hold whenever eval_Q g finishes); g respects rows *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
      (efd_sat s2) (efd_sat_fuel s2) (Spec.base_transform.tf_src g)
      = Spec.base_saturate.run_ok T2 ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen3_eq_dec
      (efd_sat s3) (efd_sat_fuel s3) (Spec.base_transform.tf_dst g)
      = Spec.base_saturate.run_ok T3 ->
    ef_respects_rows Fk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec T2 T3 g ->
    (* eval_Q h, eval_Q g and eval_Q c finish *)
    ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec java_tys obj_test Q h s1 s2
      = efa_ok oh Fh ->
    ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec
      Sk3_eq_dec Obj_eq_dec java_tys obj_test Q g s2 s3
      = efa_ok og Fg ->
    ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec
      Sk3_eq_dec Obj_eq_dec java_tys obj_test Q c s1 s3
      = efa_ok oc Fc ->
    exists Fhg : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                   (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                   (Spec.base_talg.talg_gen Sk1 Att1)
                   (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen3 Sk3 Obj)
                   (Spec.base_talg.talg_gen Sk3 Att1) Obj,
      Spec.base_transform_id_comp.tf_comp
        (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec)
        (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk2_eq_dec)
        PE2_eq_dec Fh Fg = inl Fhg /\
      Spec.base_transform_id_comp.tf_same
        (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec)
        Fc Fhg.
