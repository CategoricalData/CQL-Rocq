(* Piece eval-coeval-functor: Co-eval respects identity and composition
   of transforms.
   For a fixed query Q: S -> T (rel_query.v), co-eval on transforms
   (eval_coeval_trans.v, CQL `coeval Q t`, CoEvalTransform) is a functor
   T-Inst -> S-Inst:
     - coeval_Q of the identity transform on J is the identity transform
       on coeval_Q(J)  (CQL: `coeval Q (identity J)` against
       `identity (coeval Q J)`);
     - coeval_Q of the composite [h; g] is the composite of coeval_Q h
       and coeval_Q g  (CQL: `coeval Q [h; g]` against
       `[coeval Q h; coeval Q g]`).
   Paper: Lambda_M:= Lan_Y(M): R-Inst -> S-Inst is "the functor" left
   adjoint to Gamma_M (8-double_cat.tex, lambda_gamma, LambdaGammaadj).
   Lean: `Lambda: Instance R ⥤ Instance S`, whose laws are the functor
   fields map_id and map_comp (Horizontal.lean, P8_6.lean). Transforms
   are compared with base_transform_id_comp.v's tf_same (same source,
   same target, same image for every declared source generator and
   labelled null): CQL's own Transform.equals compares classes and Java
   lambdas, so it cannot state either law.
   How coeval_Q(h) is run here (ecf_eval):
     - each side of h (tf_src h, tf_dst h) is saturated and given its raw
       type algebra by ecf_side_of, with the decider and step limit of
       its ecf_side; the T/A arguments of coeval_trans_checked are
       those, never free choices;
     - coeval_trans_checked builds coeval_Q(J1) and coeval_Q(J2) with the
       co-eval options of the two sides' ecf_side, builds the images and
       checks them as CQL's CoEvalTransform constructor does
       (validate(false));
     - the result is read as a transform (ecf_tf): its source is
       coeval_Q(J1) with the equations coeval_trans_checked computes for
       it (coeval_inst_eqs of ecto_src), its target coeval_Q(J2) with
       the equations computed the same way (coeval_inst_eqs of
       ecto_dst), so that the identity and the middle check of a
       composite compare like with like.
   Each law is claimed only on runs where every co-eval it mentions
   finishes. The options both sides share (diverge options, step limit,
   talg_reduction, fast_consistency_check) are the same in every run;
   every instance is run with one ecf_side, the same wherever the
   instance occurs. The composite law has one hypothesis on g:
   ecf_respects_rows (g sends entity terms with the same row in its
   source's tables to terms with the same row in its target's tables),
   which a transform of T-Inst, a natural transformation, has.
   Not here: the definition of co-eval on transforms
   (eval-coeval-trans), of the identity and the composite
   (base-transform-id-comp); refusing h on the wrong schema
   (eval-coeval-trans-check); co-eval of a composite query
   (eval-comp-law).*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_id_comp Spec.base_diverge_guard.
From CqlCoq Require Spec.rel_query Spec.eval_inst Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_coeval_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* One side: a T-instance's tables and type algebra, and the options   *)
(* its co-eval instance is built with.                                 *)
(* ------------------------------------------------------------------ *)

(* How an instance presentation J over T (entities En2, foreign keys
   Fk2, attributes Att2, generators Gen, labelled nulls Sk) is given
   what co-eval needs (eval_coeval_trans.v: tables, raw type algebra,
   co-eval options):
     ecfs_sat, ecfs_sat_fuel  the decider and step limit J's tables are
                              saturated with (base_saturate.v
                              saturate_inst) and its type algebra built
                              from (base_talg.v talg_of);
     ecfs_coeval              the options of coeval_Q(J): its decider,
                              equation order and require_consistency
                              (eval_coeval_trans.v coeval_side). *)
Record ecf_side (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_ecf_side {
  ecfs_sat      : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj);
  ecfs_sat_fuel : nat;
  ecfs_coeval   : Spec.eval_coeval_trans.coeval_side V Ty Sym En1 Fk1 Att1
                    En2 Att2 Sk Obj
}.

Arguments mk_ecf_side {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _.
Arguments ecfs_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments ecfs_sat_fuel {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments ecfs_coeval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

(* Why a T-instance has no tables or type algebra.
     ecfs_stop_sat why    saturation stopped (base_saturate.v)
     ecfs_stop_talg why   building the type algebra stopped
                          (base_talg.v) *)
Inductive ecf_side_stop (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| ecfs_stop_sat (why : Spec.base_saturate.sat_stop V Ty En Sym Fk Att Gen Sk Obj)
| ecfs_stop_talg (why : Spec.base_talg.talg_stop V Ty En Sym Fk Att Gen Sk Obj).

Arguments ecfs_stop_sat {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments ecfs_stop_talg {V Ty En Sym Fk Att Gen Sk Obj} why.

(* A T-instance's tables and raw type algebra, or a stop. *)
Inductive ecf_side_run (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| ecfr_ok (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
          (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
| ecfr_stop (why : ecf_side_stop V Ty En Sym Fk Att Gen Sk Obj).

Arguments ecfr_ok {V Ty En Sym Fk Att Gen Sk Obj} T A.
Arguments ecfr_stop {V Ty En Sym Fk Att Gen Sk Obj} why.

(* Saturate J with the decider d and step limit n, then build its raw
   type algebra from those tables. The first step that stops is
   reported. *)
Definition ecf_side_of {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    (n : nat)
    (J : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : ecf_side_run V Ty En Sym Fk Att Gen Sk Obj :=
  match Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d n J with
  | Spec.base_saturate.run_stop w => ecfr_stop (ecfs_stop_sat w)
  | Spec.base_saturate.run_ok T =>
      match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch J)
              (Spec.base_collage.inst_collage J) T with
      | Spec.base_talg.ta_stop w => ecfr_stop (ecfs_stop_talg w)
      | Spec.base_talg.ta_ok A => ecfr_ok T A
      end
  end.

(* ------------------------------------------------------------------ *)
(* coeval_Q(h) as a transform, both sides with their equations.        *)
(* ------------------------------------------------------------------ *)

(* coeval_trans_tf of eval_coeval_trans.v (source coeval_Q(J1)'s
   presentation with the equations eqs1; the images of generators and
   labelled nulls as built), with its target's equations replaced by
   eqs2: target coeval_Q(J2)'s presentation's schema, generators and
   labelled nulls, with the equations eqs2. *)
Definition ecf_tf {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj : Type}
    (o : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
           En2 Att2 Sk1 Sk2 Obj)
    (eqs1 : list (Spec.base_instance.inst_eq V Ty Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj))
    (eqs2 : list (Spec.base_instance.inst_eq V Ty Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj))
    : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
        (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
        (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj :=
  let F := Spec.eval_coeval_trans.coeval_trans_tf V Ty Sym En1 Fk1 Att1 En2
             Att2 Sk1 Sk2 Obj o eqs1 in
  let P2 := Spec.eval_coeval.cv_out_pres (Spec.eval_coeval_trans.ecto_dst o) in
  Spec.base_transform.Build_transform
    (Spec.base_transform.tf_src F)
    (Spec.base_instance.Build_inst_pres (Spec.base_instance.inst_sch P2)
       (Spec.base_instance.inst_gens P2) (Spec.base_instance.inst_sks P2) eqs2)
    (Spec.base_transform.tf_gens F)
    (Spec.base_transform.tf_sks F).

(* ------------------------------------------------------------------ *)
(* Co-eval on a transform, sides supplied from h.                      *)
(* ------------------------------------------------------------------ *)

(* What ecf_eval answers.
     ecfa_src why       h's source has no tables or type algebra
     ecfa_dst why       the same for h's target
     ecfa_coeval a      coeval_trans_checked did not answer ecta_ok: a is
                        its answer (a stop of either co-eval instance, an
                        image, an equation listing, a shape or equation
                        refusal)
     ecfa_dst_eqs why   listing the equations of coeval_Q(J2) stopped (as
                        ecta_src_eqs does for coeval_Q(J1))
     ecfa_ok o F        coeval_Q(h) was built and passed the check: o as
                        coeval_trans_checked computes it, F it read as a
                        transform (ecf_tf) *)
Inductive ecf_answer
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  : Type :=
| ecfa_src (why : ecf_side_stop V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
| ecfa_dst (why : ecf_side_stop V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
| ecfa_coeval (a : Spec.eval_coeval_trans.coeval_trans_answer V Ty Sym En1
                     Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls)
| ecfa_dst_eqs (why : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2
                        Att2 (Spec.eval_coeval_pres.ce_gen V En2)
                        (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
| ecfa_ok (o : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk1 Sk2 Obj)
          (F : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj).

Arguments ecfa_src
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecfa_dst
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecfa_coeval
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} a.
Arguments ecfa_dst_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecfa_ok
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} o F.

(* Co-eval of Q on h: J1 -> J2, with s1 the side of J1 = tf_src h and
   s2 the side of J2 = tf_dst h, and the options both co-eval instances
   share: dopts (diverge_warn, diverge_limit), fuel (the step limit of
   each co-eval saturation and of the target decider), reduction
   (talg_reduction), fast (fast_consistency_check).
   Order: J1's side, J2's side, coeval_trans_checked with those tables
   and type algebras and with the co-eval options of s1 and s2, then the
   equations of coeval_Q(J1) and of coeval_Q(J2) (coeval_inst_eqs), then
   the transform. The first step that fails is reported. The equations
   of coeval_Q(J1) were already listed by coeval_trans_checked on the
   same coeval_Q(J1), so their stop cannot follow an ecta_ok; it is
   reported as coeval_trans_checked reports it (ecta_src_eqs). *)
Definition ecf_eval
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
    (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
    (reduction : Z) (fast : bool)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (s1 : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj)
    (s2 : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj)
    : ecf_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls :=
  match ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
          Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
          (ecfs_sat s1) (ecfs_sat_fuel s1) (Spec.base_transform.tf_src h) with
  | ecfr_stop w => ecfa_src w
  | ecfr_ok T1 A1 =>
  match ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
          Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
          (ecfs_sat s2) (ecfs_sat_fuel s2) (Spec.base_transform.tf_dst h) with
  | ecfr_stop w => ecfa_dst w
  | ecfr_ok T2 A2 =>
  match Spec.eval_coeval_trans.coeval_trans_checked V Ty Sym En1 Fk1 Att1
          En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
          Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
          dopts fuel reduction fast (ecfs_coeval s1) (ecfs_coeval s2)
          Q h T1 A1 T2 A2 with
  | Spec.eval_coeval_trans.ecta_ok o =>
      let o1 := Spec.eval_coeval_trans.ecto_src o in
      let o2 := Spec.eval_coeval_trans.ecto_dst o in
      match Spec.eval_coeval_trans.coeval_inst_eqs (Fk2 := Fk2)
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec
              (Spec.rel_query.q_src Q) (Spec.eval_coeval.cv_out_pres o1)
              (Spec.eval_coeval.cv_out_tables o1)
              (Spec.eval_coeval.cv_out_simp o1) with
      | Spec.eval_inst.ev_stop w =>
          ecfa_coeval (Spec.eval_coeval_trans.ecta_src_eqs w)
      | Spec.eval_inst.ev_ok eqs1 =>
          match Spec.eval_coeval_trans.coeval_inst_eqs (Fk2 := Fk2)
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec
                  (Spec.rel_query.q_src Q) (Spec.eval_coeval.cv_out_pres o2)
                  (Spec.eval_coeval.cv_out_tables o2)
                  (Spec.eval_coeval.cv_out_simp o2) with
          | Spec.eval_inst.ev_stop w => ecfa_dst_eqs w
          | Spec.eval_inst.ev_ok eqs2 => ecfa_ok o (ecf_tf o eqs1 eqs2)
          end
      end
  | a => ecfa_coeval a
  end end end.

(* ------------------------------------------------------------------ *)
(* What the composite law assumes of g.                                *)
(* ------------------------------------------------------------------ *)

(* g: J2 -> J3, with T2 the saturated tables of J2 and T3 those of J3.
   Two entity terms of J2 that land in the same row of T2 are sent by g
   to terms that land in the same row of T3 (rows read with
   base_talg.talg_nf, CQL Algebra.nf; g applied with
   base_transform.tf_apply, CQL Transform.trans). This is what makes
   CQL's Transform.repr, "nf(trans0(repr(x)))", a map of rows that does
   not depend on which term of a row is translated: g read on the rows
   of the two instances, as a natural transformation of T-Inst is. *)
Definition ecf_respects_rows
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
(* Propositions (to be proved in Proofs/eval_coeval_functor.v).        *)
(* ------------------------------------------------------------------ *)

(* Identity law. J is an instance presentation over T, run with the side
   s, and dopts, fuel, reduction, fast are the shared co-eval options.
   If coeval_Q of the identity transform on J, with s on both sides,
   finishes with o and F, then F is tf_same as the identity transform on
   F's source (coeval_Q(J) with its equations): in particular F's target
   is F's source, and F sends every generator and every labelled null of
   coeval_Q(J) to itself. *)
Definition eval_coeval_functor_id : Prop :=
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
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (s : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (o : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                En2 Att2 Sk Sk Obj)
         (F : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
    ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast
      Q (Spec.base_transform_id_comp.tf_id J) s s
      = ecfa_ok o F ->
    Spec.base_transform_id_comp.tf_same
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      F (Spec.base_transform_id_comp.tf_id (Spec.base_transform.tf_src F)).

(* Composite law. h: J1 -> J2 and g: J2 -> J3 are transforms over T
   whose composite [h; g] is c. Each instance Jk is run with its own
   side sk, the same wherever Jk occurs, and every run with the same
   shared co-eval options dopts, fuel, reduction, fast; T2 and T3 are
   the tables of J2 and J3 as s2 and s3 saturate them, and g respects
   rows from J2 to J3 (ecf_respects_rows).
   If coeval_Q h (sides s1, s2) finishes with Fh, coeval_Q g (sides s2,
   s3) finishes with Fg, and coeval_Q c (sides s1, s3) finishes with Fc,
   then the composite [Fh; Fg] is defined and Fc is tf_same as it. *)
Definition eval_coeval_functor_comp : Prop :=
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
         (* the middle check of [h; g]: presentations of J2 *)
         (P2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                      V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj,
                        {P = P'} + {P <> P'})
         (* the middle check of [Fh; Fg]: presentations of coeval_Q(J2) *)
         (PC2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                       V Ty En1 Sym Fk1 Att1
                                       (Spec.eval_coeval_pres.ce_gen V En2)
                                       (Spec.eval_coeval_pres.ce_sk V En2 Sk2
                                          Att2) Obj,
                         {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (g : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen3 Sk3 Obj)
         (s1 : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj)
         (s2 : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj)
         (s3 : ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (T3 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen3 Sk3 Obj)
         (oh : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk1 Sk2 Obj)
         (og : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk2 Sk3 Obj)
         (oc : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk1 Sk3 Obj)
         (Fh : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
         (Fg : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk3 Att2) Obj)
         (Fc : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk3 Att2) Obj),
    (* [h; g] = c *)
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec P2_eq_dec h g = inl c ->
    (* T2 and T3 are the tables of J2 and J3, saturated as s2 and s3
       saturate them (these two equations only name T2 and T3: they
       hold whenever coeval_Q g finishes); g respects rows *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen2_eq_dec
      (ecfs_sat s2) (ecfs_sat_fuel s2) (Spec.base_transform.tf_src g)
      = Spec.base_saturate.run_ok T2 ->
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen3_eq_dec
      (ecfs_sat s3) (ecfs_sat_fuel s3) (Spec.base_transform.tf_dst g)
      = Spec.base_saturate.run_ok T3 ->
    ecf_respects_rows Fk2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec T2 T3 g ->
    (* coeval_Q h, coeval_Q g and coeval_Q c finish *)
    ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast
      Q h s1 s2
      = ecfa_ok oh Fh ->
    ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec
      Sk3_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast
      Q g s2 s3
      = ecfa_ok og Fg ->
    ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec
      Sk3_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast
      Q c s1 s3
      = ecfa_ok oc Fc ->
    exists Fhg : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk3 Att2) Obj,
      Spec.base_transform_id_comp.tf_comp
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk1_eq_dec
           Att2_eq_dec)
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk2_eq_dec
           Att2_eq_dec)
        PC2_eq_dec Fh Fg = inl Fhg /\
      Spec.base_transform_id_comp.tf_same
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk1_eq_dec
           Att2_eq_dec)
        Fc Fhg.
