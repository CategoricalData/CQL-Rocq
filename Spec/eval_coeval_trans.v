(* Piece eval-coeval-trans: co-eval on transforms.
   Given a query Q from a schema S to a schema T (rel_query.v) and a
   transform h: J1 -> J2 of T-instances (base_transform.v), compute the
   transform coeval_Q(h): coeval_Q(J1) -> coeval_Q(J2) of S-instances
   the way CQL's CoEvalTransform does:
     - source and target: coeval_Q(J1) and coeval_Q(J2), as eval_coeval.v
       computes them, each with its own options (CQL: src = new
       CoEvalInstance<>(Q, h.src(), options1), dst = new
       CoEvalInstance<>(Q, h.dst(), options2));
     - a generator (v, j, t) of coeval_Q(J1) goes to the generator
       (v, h.repr(t, j), t) of coeval_Q(J2) (CQL: gens =
       Term.Gen(new Triple<>(gen1.first, h.repr(gen1.third,
       gen1.second), gen1.third))), h.repr being J1's representative of
       row j, translated by h, then normalised in J2's tables (CQL:
       Transform.repr = dst().algebra().nf(trans0(src().algebra().repr(
       en, x))); eval_trans.v's et_repr);
     - a labelled null inl (v, j, t) goes to the labelled null
       inl (v, h.repr(t, j), t);
     - a labelled null inr y (y a generator of J1's type algebra) goes
       to J2's intoY of h.reprT(y), its labelled nulls retagged inr
       (CQL: h.dst().algebra().intoY(h.reprT(sk1.r)).map(..., Chc::inRight);
       Transform.reprT = trans(src().reprT(Term.Sk(y)))).
   Then the result is checked as CQL's constructor ends, validate(false)
   (CoEvalTransform.java:113; coeval_trans_checked):
     - each generator of coeval_Q(J1) in turn: its image is built, then
       must be a term of coeval_Q(J2) of the generator's entity; then
       each labelled null in turn: its image is built, then must be a
       term of coeval_Q(J2) of the null's type (CQL: validate lines
       61-108, dst().type; base_transform_shape.v);
     - every equation of coeval_Q(J1) (CQL: Instance.eqs over the
       co-eval algebra: generators, foreign keys and attributes of each
       row, the type algebra's equations, labelled nulls;
       coeval_inst_eqs here) must translate to an equation of one sort
       that the target decider answers "equal" (the tf_eqs_check of base_transform_check.v, switch off). The target
       decider is CQL's dst().dp() = init.dp(), the InitialAlgebra's
       own eq (coeval_dp): a question of entity sort compares the rows
       nf0 finds with dp_en, the entity-side decider J2's side is
       given, on the collage saturation used; a
       question of type sort goes, through intoY, to dp_ty, the base_dp_ty.v's dp_ty for J2's side's `second_prover` and
       `prover_simplify_max`, built on Q's source typeside and
       coeval_Q(J2)'s simplified type algebra (CQL: talg() =
       talg.talg.out).
     - each side's dp_ty is built as its co-eval instance is (CQL:
       the InitialAlgebra constructor), before that side's
       require_consistency test is reported; a refusal stops the run.
   Typesides: the definition is claimed for typesides with no Java
   types (java_tys empty). With Java types, CQL applies js.reduce in
   the type algebra's sk, att and reprT, which is not modelled here;
   the option allow_java_eqs_unsafe is not an argument (in the pinned
   CQL its only test on an instance, Instance.java:190-196, is
   commented out; its live tests are in TypeSide and Schema
   validation, not in this computation).
   Images of labelled nulls inr y are read in J2's raw type algebra
   (eval_inst.v ev_intoY on A2, as eval_trans.v does), where CQL reads
   them through J2's simplifier (talg.simpl): an image that CQL prints
   as a value (say 3, when J2 has s = 3) is here the labelled null s
   of coeval_Q(J2), which that instance's own equations make equal to
   the value. Sorts and equation verdicts are the same; printed images
   can differ.
   Every lookup that can fail gives an error value, never a made-up
   answer. Nothing here loops: all recursion is structural and every
   loop is over a finite list. The places a run may not finish are those
   of co-eval (saturation's step limit, cv_sat) and the questions the
   target decider does not decide (tce_undecided); the step limit
   bounds each, and the run stops and says so.
   Not here: refusing h on the wrong schema (eval-coeval-trans-check);
   how coeval_Q(J) is built (eval-coeval, eval-coeval-pres); the checks
   of h itself as a transform literal (base-transform-shape,
   base-transform-check); the functor laws (eval-coeval-functor).
   Sources: CQL CoEvalTransform,
   TransExpCoEval, Transform.validate / repr / trans0 / trans / reprT,
   Algebra.nf / reprT / intoY / intoX, Instance.eqs / type,
   CoEvalInstance; paper and Lean Lambda as a functor.*)

From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_typeside Spec.base_term_type Spec.rel_query
  Spec.base_dp_ty Spec.base_option_values
  Spec.sigma_check Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_inst
  Spec.eval_trans Spec.base_talg_simplify Spec.base_transform_shape
  Spec.base_transform_check.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Equality on unit.  CoEvalTransform builds both co-eval instances    *)
(* directly (new CoEvalInstance<>(Q, h.src(), options1)): no schema    *)
(* expression is compared (that test belongs to InstExpCoEval.type,    *)
(* which TransExpCoEval does not run), so both expressions passed to    *)
(* coeval_tables are the same unit value.                              *)
(* ------------------------------------------------------------------ *)

Definition ect_unit_eq_dec (x y : unit) : {x = y} + {x <> y} :=
  match x, y with tt, tt => left eq_refl end.

(* ------------------------------------------------------------------ *)
(* The options of one side.                                            *)
(* ------------------------------------------------------------------ *)

(* What one CoEvalInstance is given beyond the options both sides share
   (CQL: new CqlOptions(options1, env.defaults) and the same with
   options2, TransExpCoEval.java:114-115).
     ecs_dec      the entity-side decider over Q's source for this
                  side's co-eval instance (eval_coeval.v's d; CQL: the
                  option that names CQL's prover, from which
                  InitialAlgebra builds dp_en,
                  CqlProver.createInstance(ops, zzz, schema))
     ecs_second_prover
                  the value of the option `second_prover` for this side
                  (CQL default auto, CqlOptions.java:370;
                  base_dp_ty.v's dp_ty_default_prover)
     ecs_simplify_max
                  the value of the option `prover_simplify_max` for this
                  side (CQL default 64, CqlOptions.java:294;
                  base_decide_simplify.v's default_simplify_max)
                  From these two InitialAlgebra builds dp_ty,
                  CqlProver.createInstance(lll, talg().toCollage(
                  schema().typeSide, true), Schema.terminal(schema()
.typeSide)), lll being the options with CQL's prover set
                  to second_prover and completion_precedence cleared
                  (InitialAlgebra.java:240-242, 257-259): the base_dp_ty.v's dp_ty on Q's source typeside and the
                  side's simplified type algebra (talg() =
                  talg.talg.out, InitialAlgebra.java:420-423).
     ecs_order    the order of this side's presentation's equations in
                  its collage (eval_coeval.v's order)
     ecs_require  require_consistency for this side (one of the two
                  options TransExpCoEval.allowedOptions lists)
   Sk is the labelled nulls of the side's T-instance (J1 or J2). *)
Record coeval_side (V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj : Type) : Type :=
  mk_coeval_side {
  ecs_dec :
    decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
      (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
         (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj);
  ecs_second_prover : Spec.base_option_values.ov_prover;
  ecs_simplify_max : Z;
  ecs_order : list nat;
  ecs_require : bool
}.

Arguments mk_coeval_side {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _ _ _ _ _.
Arguments ecs_dec {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments ecs_second_prover {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments ecs_simplify_max {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments ecs_order {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments ecs_require {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (Q's source, the schema of both co-eval instances); En2, Att2 those
   of T (Q's target, the schema of J1 and J2); Sk1, Sk2 the labelled
   nulls of J1's and J2's presentations.
     ecto_src   coeval_Q(J1), as eval_coeval.v computes it.
                CQL: CoEvalTransform.src
     ecto_dst   coeval_Q(J2).  CQL: CoEvalTransform.dst
     ecto_gens  generator of coeval_Q(J1) |-> its image, a generator of
                coeval_Q(J2), for every generator of ecto_src's
                presentation in its order.  CQL: gens, whose value is
                Term.Gen of the triple: the triple is kept, not the
                Term.Gen around it
     ecto_sks   labelled null of coeval_Q(J1) |-> its image, a term of
                coeval_Q(J2)'s presentation, for every labelled null of
                ecto_src's presentation in its order.  CQL: sks *)
Record coeval_trans_out (V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj : Type)
  : Type := mk_coeval_trans_out {
  ecto_src : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2
               Sk1 Obj;
  ecto_dst : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2
               Sk2 Obj;
  ecto_gens : list (Spec.eval_coeval_pres.ce_gen V En2
                    * Spec.eval_coeval_pres.ce_gen V En2);
  ecto_sks : list (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2
                   * term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                       (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
}.

Arguments mk_coeval_trans_out {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj}
  _ _ _ _.
Arguments ecto_src {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj} _.
Arguments ecto_dst {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj} _.
Arguments ecto_gens {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj} _.
Arguments ecto_sks {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj} _.

(* ------------------------------------------------------------------ *)
(* What co-eval on a transform answers, checks included.               *)
(* ------------------------------------------------------------------ *)

(* Type arguments as above, with Fk2 the foreign keys of T, Gen1, Gen2
   the generators of J1's and J2's presentations, and Cls what an
   external type is given as its class of values (as in
   base_term_type.v).
     ecta_ok o         coeval_Q(h) was built and passed the check
     ecta_src why      building coeval_Q(J1) stopped, as eval_coeval.v
                       names it (CQL: new CoEvalInstance<>(Q, h.src(),
                       options1) throws)
     ecta_dst why      building coeval_Q(J2) stopped (CQL: new
                       CoEvalInstance<>(Q, h.dst(), options2) throws)
     ecta_src_dp_ty why
                       building the type-side decider of coeval_Q(J1)
                       refused (CQL: the InitialAlgebra constructor of
                       new CoEvalInstance<>(Q, h.src(), options1) throws
                       at dp_ty = CqlProver.createInstance(...))
     ecta_dst_dp_ty why
                       the same for coeval_Q(J2)
     ecta_src_dp_ty_not_in_slice p, ecta_dst_dp_ty_not_in_slice p
                       the side's second_prover p is CQL's prover p, with
                       no decider in the first slice (base_dp_ty.v's
                       dpt_not_in_slice); this says nothing about what
                       CQL would do
     ecta_image why    building the image of a generator or labelled
                       null stopped, as eval_trans.v names it with J1 as
                       its source side and J2 as its target side:
                       ets_src (J1's representative of a row, CQL
                       src().algebra().repr; J1's reprT, CQL
                       src().reprT), ets_dst (J2's row of a translated
                       representative, CQL dst().algebra().nf; J2's
                       intoY, CQL h.dst().algebra().intoY), ets_missing
                       (h has no image of a generator or null of J1),
                       ets_bad_repr (trans0 met a part of a
                       representative that is neither a generator nor a
                       foreign key: "Anomaly: please report")
     ecta_src_eqs why  listing the equations of coeval_Q(J1) stopped, as
                       eval_inst.v names the step: a generator with no
                       row (es_no_row_of, CQL algebra().gen), a row with
                       no representative (es_no_repr, CQL repr), no row
                       for a foreign key (es_no_fk_row, CQL fk), no
                       value of an attribute (es_no_att_value, CQL att),
                       no value of a labelled null (es_no_sk_value, CQL
                       sk), or a variable reached reprT (es_bad_value,
                       CQL "Please report, reprT on")
     ecta_shape err    an image is not of the right sort in
                       coeval_Q(J2) (CQL: validate lines 61-108;
                       base_transform_shape.v's error)
     ecta_eqs err      an equation of coeval_Q(J1) does not translate to
                       one the target decider answers "equal", or its
                       sides have different sorts (CQL: validate lines
                       110-173; base_transform_check.v's error) *)
Inductive coeval_trans_answer
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
  : Type :=
| ecta_ok (o : coeval_trans_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj)
| ecta_src (why : Spec.eval_coeval.coeval_tables_stop unit unit unit unit unit
                    unit unit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk1 Obj)
| ecta_dst (why : Spec.eval_coeval.coeval_tables_stop unit unit unit unit unit
                    unit unit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk2 Obj)
| ecta_src_dp_ty (why : decide_reason)
| ecta_dst_dp_ty (why : decide_reason)
| ecta_src_dp_ty_not_in_slice (p : Spec.base_option_values.ov_prover)
| ecta_dst_dp_ty_not_in_slice (p : Spec.base_option_values.ov_prover)
| ecta_image (why : Spec.eval_trans.eval_trans_stop V Ty Sym En2 Fk2 Att2
                      En1 Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
| ecta_src_eqs (why : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2
                        Att2 (Spec.eval_coeval_pres.ce_gen V En2)
                        (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
| ecta_shape (err : Spec.base_transform_shape.tf_shape_error V Ty En1 Sym Fk1
                      Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                      (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                      (Spec.eval_coeval_pres.ce_gen V En2)
                      (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj Cls)
| ecta_eqs (err : Spec.base_transform_check.tfc_error V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj Cls).

Arguments ecta_ok
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} o.
Arguments ecta_src
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_dst
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_src_dp_ty
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_dst_dp_ty
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_src_dp_ty_not_in_slice
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} p.
Arguments ecta_dst_dp_ty_not_in_slice
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} p.
Arguments ecta_image
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_src_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments ecta_shape
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments ecta_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} err.

(* ------------------------------------------------------------------ *)
(* The equations of a co-eval instance, as Transform.validate reads    *)
(* them: CQL's Instance.eqs over CoEvalInstance's algebra (the          *)
(* InitialAlgebra of its collage, with the simplified type algebra).    *)
(* ------------------------------------------------------------------ *)

Section CoEvalEqs.

  (* As in eval_coeval.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those
     of S; En2, Fk2, Att2 those of T; Sk the labelled nulls of J's
     presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation G_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec).
  Local Abbreviation sch := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation pres := (inst_pres V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation simp :=
    (Spec.base_talg_simplify.ts_result V Ty Sym K Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym K Att1 Obj).
  Local Abbreviation ieq := (inst_eq V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation stop :=
    (Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G K Obj).
  Local Abbreviation run A :=
    (Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G K Obj A).

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition ect_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | Spec.eval_inst.ev_ok a => f a
    | Spec.eval_inst.ev_stop w => Spec.eval_inst.ev_stop w
    end.

  (* A lookup that may find nothing: nothing is the stop w. *)
  Definition ect_of_option {A : Type} (o : option A) (w : stop) : run A :=
    match o with
    | Some a => Spec.eval_inst.ev_ok a
    | None => Spec.eval_inst.ev_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint ect_map {A B : Type} (f : A -> run B) (l : list A)
      : run (list B) :=
    match l with
    | [] => Spec.eval_inst.ev_ok []
    | a :: l' =>
        ect_bind (f a) (fun b =>
          ect_bind (ect_map f l') (fun bs => Spec.eval_inst.ev_ok (b :: bs)))
    end.

  (* Apply f to each element in order and join the lists; the first
     stop is passed on. *)
  Definition ect_flat_map {A B : Type} (f : A -> run (list B)) (l : list A)
      : run (list B) :=
    ect_bind (ect_map f l) (fun ls => Spec.eval_inst.ev_ok (List.concat ls)).

  (* The co-eval instance's representative of row x.  CQL:
     algebra().repr(en, x) (InitialAlgebra); the entity argument is not
     needed by base_saturate's sat_repr. *)
  Definition ect_repr (T : tables) (x : nat) : run tm :=
    ect_of_option (sat_repr T x) (Spec.eval_inst.es_no_repr x).

  (* The co-eval instance's reprT on a term of its type algebra (CQL:
     Algebra.reprT, a generator inl s being the labelled null s and a
     generator inr (x, a) the term a(repr x)): eval_inst.v's ev_reprT
     with the co-eval instance's tables. *)
  Definition ect_reprT (T : tables) (y : ttm) : run tm :=
    Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G K Obj T y.

  (* CQL: `if (!lhs.equals(rhs)) f.accept(lhs, rhs)`: the equation
     l = r is listed unless its two sides are the same term. *)
  Definition ect_keep (l r : tm) : list ieq :=
    if term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G_dec
         K_dec Obj_eq_dec l r
    then [] else [Build_inst_eq l r].

  (* Part 1: for each generator g of the presentation, in its order,
     repr(en, gen(g)) = Gen(g).  CQL: `gens().forEach((gen, en) ->...
     q = algebra().repr(en, algebra().gen(gen))... f.accept(q, g))`. *)
  Definition ect_gen_eqs (P : pres) (T : tables) : run (list ieq) :=
    ect_flat_map (fun p =>
        let g := fst p in
        ect_bind (ect_of_option (sat_gen Fk1_eq_dec G_dec T g)
                    (Spec.eval_inst.es_no_row_of (t_gen g))) (fun x =>
        ect_bind (ect_repr T x) (fun q =>
          Spec.eval_inst.ev_ok (ect_keep q (t_gen g)))))
      (inst_gens P).

  (* Part 2, one row x of entity en, with q its representative: for each
     foreign key fk out of en in S's order, Fk(fk, q) = repr(fk(fk, x));
     then for each attribute att out of en in S's order, Att(att, q) =
     reprT(att(att, x)).  CQL: the body of `for (X x:
     algebra().en(en))`; att(att, x) is the simplified type algebra's
     value of x.att (base_talg_simplify.v's ts_att_value). *)
  Definition ect_row_eqs (S : sch) (T : tables) (R : simp) (en : En1)
      (x : nat) : run (list ieq) :=
    ect_bind (ect_repr T x) (fun q =>
    ect_bind (ect_map (fun fe =>
                let fk := fst fe in
                ect_bind (ect_of_option (sat_fk Fk1_eq_dec T fk x)
                            (Spec.eval_inst.es_no_fk_row fk x)) (fun y =>
                ect_bind (ect_repr T y) (fun r =>
                  Spec.eval_inst.ev_ok (ect_keep (t_fk fk q) r))))
                (fks_from En1_eq_dec Fk1_eq_dec S en)) (fun fk_eqs =>
    ect_bind (ect_map (fun at_ =>
                let att := fst at_ in
                ect_bind (ect_of_option
                            (Spec.base_talg_simplify.ts_att_value Att1_eq_dec
                               K_dec R x att)
                            (Spec.eval_inst.es_no_att_value x att)) (fun v =>
                ect_bind (ect_reprT T v) (fun r =>
                  Spec.eval_inst.ev_ok (ect_keep (t_att att q) r))))
                (atts_from En1_eq_dec Att1_eq_dec S en)) (fun att_eqs =>
      Spec.eval_inst.ev_ok (List.concat fk_eqs ++ List.concat att_eqs)))).

  (* Part 2: for each entity en of S (each once, in the order of S's
     entity list), each row x of en in the tables' order, the
     equations of x.  CQL: `for (En en: schema().ens) for (X x:
     algebra().en(en))`. *)
  Definition ect_ens_eqs (S : sch) (T : tables) (R : simp) : run (list ieq) :=
    ect_bind (ect_map (fun en =>
                ect_bind (ect_map (ect_row_eqs S T R en)
                            (sat_en En1_eq_dec T en)) (fun l =>
                  Spec.eval_inst.ev_ok (List.concat l)))
                (nodup En1_eq_dec (Spec.base_schema.sch_ens S))) (fun l =>
      Spec.eval_inst.ev_ok (List.concat l)).

  (* Part 3: for each equation (a, b) of the simplified type algebra,
     reprT a = reprT b.  CQL: `for (eq: algebra().talg().allEqs())`. *)
  Definition ect_talg_eqs (T : tables) (R : simp) : run (list ieq) :=
    ect_flat_map (fun ab =>
        ect_bind (ect_reprT T (fst ab)) (fun a =>
        ect_bind (ect_reprT T (snd ab)) (fun b =>
          Spec.eval_inst.ev_ok (ect_keep a b))))
      (talg_eqs (Spec.base_talg_simplify.ts_talg R)).

  (* Part 4: for each labelled null k of the presentation, in its order,
     reprT(sk(k)) = Sk(k), sk(k) being the simplified type algebra's
     value of k (ts_sk_value).  CQL: `sks().entrySet((k, v) ->...)`. *)
  Definition ect_sk_eqs (P : pres) (T : tables) (R : simp) : run (list ieq) :=
    ect_flat_map (fun kt =>
        let k := fst kt in
        ect_bind (ect_of_option
                    (Spec.base_talg_simplify.ts_sk_value Att1_eq_dec K_dec R k)
                    (Spec.eval_inst.es_no_sk_value k)) (fun v =>
        ect_bind (ect_reprT T v) (fun a =>
          Spec.eval_inst.ev_ok (ect_keep a (t_sk k)))))
      (inst_sks P).

  (* The equations of a co-eval instance, in CQL's order (Instance.eqs,
     Instance.java:101-160): parts 1, 2, 3, 4. S is the instance's
     schema (CQL: CoEvalInstance.schema() = Q.src), P its presentation
     (CQL: gens() = I.gens(), sks() = I.sks(), the collage's), T its
     tables, R its simplified type algebra. The first stop is passed
     on. *)
  Definition coeval_inst_eqs (S : sch) (P : pres) (T : tables) (R : simp)
      : run (list ieq) :=
    ect_bind (ect_gen_eqs P T) (fun e1 =>
    ect_bind (ect_ens_eqs S T R) (fun e2 =>
    ect_bind (ect_talg_eqs T R) (fun e3 =>
    ect_bind (ect_sk_eqs P T R) (fun e4 =>
      Spec.eval_inst.ev_ok (e1 ++ e2 ++ e3 ++ e4))))).

  (* The co-eval instance's intoY on a term over S of type sort (CQL:
     Algebra.intoY, Algebra.java:479-497, called by InitialAlgebra.eq):
       an external value stays;
       a typeside symbol is kept, its arguments done left to right;
       a labelled null s is sk(s), the simplified type algebra's value
         of s (ts_sk_value);
       an attribute a of an entity term u is att(a, intoX(u)), the
         simplified type algebra's value of a at the row of u
         (ts_att_value); intoX of u is its row (CQL: Algebra.intoX and
         Algebra.nf, a generator its row, a foreign key the row it sends
         the row of its argument to: base_talg.v's talg_nf);
       a variable stays (CQL: "for aggregation only");
       a generator or a foreign key: CQL throws "Anomaly: please
         report" (es_bad_term).
     A value or row that is missing gives the stop that names it. *)
  Fixpoint ect_intoY (T : tables) (R : simp) (t : tm) {struct t} : run ttm :=
    match t with
    | t_obj o ty => Spec.eval_inst.ev_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list tm) : run (list ttm) :=
          match ts with
          | [] => Spec.eval_inst.ev_ok []
          | u :: us =>
              ect_bind (ect_intoY T R u) (fun u' =>
                ect_bind (go us) (fun us' => Spec.eval_inst.ev_ok (u' :: us')))
          end in
        ect_bind (go args) (fun args' => Spec.eval_inst.ev_ok (t_sym f args'))
    | t_sk s =>
        ect_of_option (Spec.base_talg_simplify.ts_sk_value Att1_eq_dec K_dec R s)
          (Spec.eval_inst.es_no_sk_value s)
    | t_att a arg =>
        ect_bind (ect_of_option (talg_nf Fk1_eq_dec G_dec T arg)
                    (Spec.eval_inst.es_no_row_of arg)) (fun x =>
          ect_of_option
            (Spec.base_talg_simplify.ts_att_value Att1_eq_dec K_dec R x a)
            (Spec.eval_inst.es_no_att_value x a))
    | t_var v => Spec.eval_inst.ev_ok (t_var v)
    | t_gen _ | t_fk _ _ => Spec.eval_inst.ev_stop (Spec.eval_inst.es_bad_term t)
    end.

End CoEvalEqs.

Arguments coeval_inst_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec S P T R.
Arguments ect_intoY {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec T R t.

(* ------------------------------------------------------------------ *)
(* The decider of a co-eval instance: InitialAlgebra.eq.               *)
(* ------------------------------------------------------------------ *)

(* CQL: a co-eval instance's dp() is I.dp() = init.dp(), and
   InitialAlgebra.dp() returns the InitialAlgebra itself ("definitely
   this - not dp bc dp may be for entity side only",
   InitialAlgebra.java:460-463). Its eq (InitialAlgebra.java:403-418)
   answers a ground question with two deciders built in its
   constructor (InitialAlgebra.java:173-263):
     dp_en  from the option naming CQL's prover, on zzz: the schema's entities and
            foreign keys, the instance's generators, the schema
            equations whose sides have entity sort, and the instance's
            ground equations whose left side does not have type type
            (base_saturate.v's sat_en_collage, the collage saturation
            builds its decider on);
     dp_ty  from the option `second_prover`, on the type algebra
            (talg().toCollage(schema().typeSide, true)); here
            base_dp_ty.v's dp_ty on the typeside of Q's source and the
            simplified type algebra, built in coeval_trans_checked.
   A question of entity sort en compares nf0(en, lhs) and nf0(en, rhs);
   one of type sort asks dp_ty about intoY(lhs) = intoY(rhs). *)

Section CoEvalDp.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj Cls : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.

  (* As tf_eqs_check takes them (base_term_type.v). *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation G_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec).
  Local Abbreviation pres := (inst_pres V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation col := (collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation simp :=
    (Spec.base_talg_simplify.ts_result V Ty Sym K Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation bltE := (built V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation decE := (decider V Ty En1 Sym Fk1 Att1 G K Obj col).
  Local Abbreviation qfnT :=
    (question_fn V Ty Empty_set Sym Empty_set Empty_set Empty_set
       (talg_gen K Att1) Obj).

  (* nf0 on the rows still to look at (CQL: the loop over
     ens.get(en)): the first row x whose representative the entity-side
     decider answers "equal" to t is t's row. inl None: no row
     (CQL: -1). A row with no representative, or a question the
     decider does not decide, stops with the reason (CQL: an exception
     from repr or dp_en.eq). *)
  Fixpoint ect_nf0_rows (qe : qfn) (T : tables) (t : tm) (xs : list nat)
      : option nat + decide_reason :=
    match xs with
    | [] => inl None
    | x :: xs' =>
        match sat_repr T x with
        | None => inr (dr_cannot "nf0: a row of the co-eval instance has no representative")
        | Some r =>
            match qe [] t r with
            | d_equal => inl (Some x)
            | d_not_equal => ect_nf0_rows qe T t xs'
            | d_undecided w => inr w
            end
        end
    end.

  (* CQL: InitialAlgebra.nf0(en, term) (InitialAlgebra.java:381-395):
     the row nfs already records for term, else the first row of en,
     in the tables' order, that dp_en proves equal to term, else -1
     (inl None). *)
  Definition ect_nf0 (qe : qfn) (T : tables) (en : En1) (t : tm)
      : option nat + decide_reason :=
    match sat_row_of Fk1_eq_dec G_dec T t with
    | Some x => inl (Some x)
    | None => ect_nf0_rows qe T t (sat_en En1_eq_dec T en)
    end.

  (* CQL: `nf0(...) == nf0(...)` on two int row ids, -1 included. *)
  Definition ect_row_eqb (a b : option nat) : bool :=
    match a, b with
    | Some x, Some y => Nat.eqb x y
    | None, None => true
    | _, _ => false
    end.

  (* The declarations col.type types a question over: the typeside
     types and symbols of the instance's schema, the external types,
     the schema's entities, attributes and foreign keys, and the
     instance's generators and labelled nulls (CQL: col after
     col.addAll(schema.collage()) and col.addAll(schema.typeSide
.collage()), InitialAlgebra.java:244-245). *)
  Definition ect_dp_decls (P : pres)
      : Spec.base_term_type.term_decls Ty En1 Sym Fk1 Att1 G K Cls :=
    Spec.base_term_type.Build_term_decls
      (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch P)))
      java_tys
      (Spec.base_schema.sch_ens (inst_sch P))
      (Spec.base_schema.sch_atts (inst_sch P))
      (Spec.base_schema.sch_fks (inst_sch P))
      (inst_gens P) (inst_sks P).

  (* InitialAlgebra.eq (InitialAlgebra.java:403-418), with qe the
     question function of dp_en and qt that of dp_ty, on the co-eval
     instance with presentation P, tables T and simplified type
     algebra R:
       a non-empty context: CQL throws "Cannot answer a non-ground
         equation";
       the sort of lhs (col.type): no sort, CQL throws;
       entity sort en: nf0(en, lhs) == nf0(en, rhs);
       type sort: dp_ty.eq(null, intoY(lhs), intoY(rhs)), intoY being
         ect_intoY; a stop there is CQL's exception from intoY.
     Every exception of CQL is the answer "did not decide", with a
     reason; the texts are ours. *)
  Definition coeval_dp_question (P : pres) (T : tables) (R : simp)
      (qe : qfn) (qt : qfnT) : qfn :=
    fun c l r =>
      match c with
      | _ :: _ => d_undecided (dr_cannot "Cannot answer a non-ground equation")
      | [] =>
          match Spec.base_term_type.term_type obj_test (ect_dp_decls P) [] []
                  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec G_dec K_dec l with
          | Spec.base_term_type.type_bad _ _ =>
              d_undecided (dr_cannot "eq: the left side has no sort in the co-eval instance")
          | Spec.base_term_type.type_ok (Spec.base_term_type.s_en en) =>
              match ect_nf0 qe T en l with
              | inr w => d_undecided w
              | inl a =>
                  match ect_nf0 qe T en r with
                  | inr w => d_undecided w
                  | inl b => if ect_row_eqb a b then d_equal else d_not_equal
                  end
              end
          | Spec.base_term_type.type_ok (Spec.base_term_type.s_ty _) =>
              match ect_intoY (Fk2 := Fk2) V_eq_dec Fk1_eq_dec Att1_eq_dec
                      En2_eq_dec Att2_eq_dec Sk_eq_dec T R l with
              | Spec.eval_inst.ev_stop _ =>
                  d_undecided (dr_cannot "intoY: the left side has no value in the co-eval instance")
              | Spec.eval_inst.ev_ok yl =>
                  match ect_intoY (Fk2 := Fk2) V_eq_dec Fk1_eq_dec Att1_eq_dec
                          En2_eq_dec Att2_eq_dec Sk_eq_dec T R r with
                  | Spec.eval_inst.ev_stop _ =>
                      d_undecided (dr_cannot "intoY: the right side has no value in the co-eval instance")
                  | Spec.eval_inst.ev_ok yr => qt [] yl yr
                  end
              end
          end
      end.

  (* The decider of a co-eval instance, built: dp_en first (dE, the
     side's entity-side decider, with the step limit, on
     sat_en_collage of S and C, as saturation builds it), then the
     question function of eq with qt, the already built dp_ty
     (InitialAlgebra.java:223-224, then 257-259).
       S  the co-eval instance's schema (CQL: schema() = Q.src)
       C  its collage (eval_coeval.v's cv_out_col)
     A refusal while dp_en is built is passed on. (It does not happen
     after a co-eval run that finished: saturation built the same
     decider on the same collage with the same step limit.) *)
  Definition coeval_dp (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
      (P : pres) (C : col) (T : tables) (R : simp) (dE : decE) (fuel : nat)
      (qt : qfnT) : bltE :=
    match sat_en_collage S C with
    | run_stop _ =>
        built_refused (dr_cannot "dp_en: the entity-side collage could not be built")
    | run_ok Z =>
        match dE fuel Z with
        | built_refused w => built_refused w
        | built_ok qe => built_ok (coeval_dp_question P T R qe qt)
        end
    end.

End CoEvalDp.

Arguments ect_nf0_rows {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} qe T t xs.
Arguments ect_nf0 {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec En2_eq_dec qe T en t.
Arguments ect_dp_decls {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj Cls}
  java_tys P.
Arguments coeval_dp_question {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj Cls}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Att2_eq_dec Sk_eq_dec java_tys obj_test P T R qe qt.
Arguments coeval_dp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj Cls}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Att2_eq_dec Sk_eq_dec java_tys obj_test S P C T R dE fuel qt.

(* ------------------------------------------------------------------ *)
(* Co-eval on a transform.                                             *)
(* ------------------------------------------------------------------ *)

Section CoEvalTrans.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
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

  (* What an external type is given as its class of values, and the
     test of a value against a class (as base_term_type.v takes them;
     CQL: Instance.type uses schema().typeSide.js.java_tys). *)
  Variable Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K1 := (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2).
  Local Abbreviation K2 := (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2).
  Local Abbreviation G_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K1_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk1_eq_dec
       Att2_eq_dec).
  Local Abbreviation K2_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk2_eq_dec
       Att2_eq_dec).

  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: J1 -> J2, a transform of T-instances. *)
  Local Abbreviation trJ :=
    (transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tables1 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation tables2 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (talg V Ty Sym Sk1 Att2 Obj).
  Local Abbreviation ta2 := (talg V Ty Sym Sk2 Att2 Obj).
  Local Abbreviation side1 :=
    (coeval_side V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Obj).
  Local Abbreviation side2 :=
    (coeval_side V Ty Sym En1 Fk1 Att1 En2 Att2 Sk2 Obj).
  Local Abbreviation cvout1 :=
    (Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Obj).
  Local Abbreviation cvout2 :=
    (Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk2 Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 G K1 Obj).
  Local Abbreviation pres2 := (inst_pres V Ty En1 Sym Fk1 Att1 G K2 Obj).
  (* A term of coeval_Q(J2)'s presentation: the images live here. *)
  Local Abbreviation tm2 := (term V Ty Sym Fk1 Att1 G K2 Obj).
  Local Abbreviation ieq1 := (inst_eq V Ty Sym Fk1 Att1 G K1 Obj).
  Local Abbreviation TF :=
    (transform V Ty En1 Sym Fk1 Att1 G K1 G K2 Obj).
  (* Building an image: eval_trans.v's run, J1 its source side and J2
     its target side. *)
  Local Abbreviation irun A :=
    (Spec.eval_trans.eval_trans_run V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
       Gen1 Sk1 Gen2 Sk2 Obj A).
  Local Abbreviation out :=
    (coeval_trans_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk1 Sk2 Obj).
  Local Abbreviation ans :=
    (coeval_trans_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2
       Obj Cls).

  (* ---------------------------------------------------------------- *)
  (* The images.  CQL: CoEvalTransform.java:92-111.                    *)
  (* ---------------------------------------------------------------- *)

  (* h.repr(t, j): the row of J2 that h sends row j of J1 to (eval_trans.v
     et_repr: J1's representative of j, translated by h with trans0,
     normalised in J2's tables). *)
  Definition ect_h_repr (h : trJ) (T1 : tables1) (T2 : tables2) (j : nat)
      : irun nat :=
    Spec.eval_trans.et_repr V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
      Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 j.

  (* The image of generator (v, j, t).  CQL: gens = (gen1, t) ->
     Term.Gen(new Triple<>(gen1.first, h.repr(gen1.third, gen1.second),
     gen1.third)). *)
  Definition coeval_trans_gen (h : trJ) (T1 : tables1) (T2 : tables2)
      (g : G) : irun G :=
    let '(v, j, t) := g in
    Spec.eval_trans.et_bind (ect_h_repr h T1 T2 j) (fun j' =>
      Spec.eval_trans.etr_ok (v, j', t)).

  (* The image of a labelled null.  CQL: sks = (sk1, t) -> sk1.left ?
     Term.Sk(Chc.inLeft(new Triple<>(sk1.l.first, h.repr(sk1.l.third,
     sk1.l.second), sk1.l.third))): h.dst().algebra().intoY(
     h.reprT(sk1.r)).map(id, id, void, void, void, Chc::inRight).
       inl (v, j, t)  the labelled null inl (v, h.repr(t, j), t);
       inr y          J1's reprT of y (eval_inst.v ev_reprT on J1's
                      tables; CQL src().reprT(Term.Sk(y))), translated by
                      h (base_transform.v tf_apply; CQL Transform.trans),
                      read in J2's algebra (eval_inst.v ev_intoY on J2's
                      tables and type algebra; CQL
                      h.dst().algebra().intoY), its labelled nulls
                      retagged inr (eval_coeval_pres.v ce_up). *)
  Definition coeval_trans_sk (h : trJ) (T1 : tables1) (T2 : tables2)
      (A2 : ta2) (s : K1) : irun tm2 :=
    match s with
    | inl (v, j, t) =>
        Spec.eval_trans.et_bind (ect_h_repr h T1 T2 j) (fun j' =>
          Spec.eval_trans.etr_ok (t_sk (inl (v, j', t) : K2)))
    | inr y =>
        Spec.eval_trans.et_bind
          (Spec.eval_trans.et_of_src
             (Spec.eval_inst.ev_reprT V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                Gen1 Sk1 Obj T1 (t_sk y)))
          (fun a =>
             match tf_apply Gen1_eq_dec Sk1_eq_dec h a with
             | inr m => Spec.eval_trans.etr_stop (Spec.eval_trans.ets_missing m)
             | inl b =>
                 Spec.eval_trans.et_bind
                   (Spec.eval_trans.et_of_dst
                      (Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1
                         Att1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                         Sk2_eq_dec T2 A2 b))
                   (fun w => Spec.eval_trans.etr_ok
                      (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2
                         Sk2 Obj w))
             end)
    end.

  (* ---------------------------------------------------------------- *)
  (* validate(false), lines 61-108: each image built, then sorted, in  *)
  (* turn.                                                             *)
  (* ---------------------------------------------------------------- *)

  (* For each generator of coeval_Q(J1) in its presentation's order:
     build its image (a stop is ecta_image), then check that Gen of the
     image has the generator's entity as a term of coeval_Q(J2)
     (base_transform_shape.v first_bad_gen_entry on that one entry; an
     error is ecta_shape). F0 has the two presentations as source and
     target; first_bad_gen_entry reads nothing else of it. inr a: the
     first refusal. *)
  Fixpoint ect_gens_loop (h : trJ) (T1 : tables1) (T2 : tables2) (F0 : TF)
      (l : list (G * En1)) : list (G * G) + ans :=
    match l with
    | [] => inl []
    | (g, _) :: l' =>
        match coeval_trans_gen h T1 T2 g with
        | Spec.eval_trans.etr_stop w => inr (ecta_image w)
        | Spec.eval_trans.etr_ok g' =>
            match Spec.base_transform_shape.first_bad_gen_entry java_tys
                    obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec G_dec G_dec K2_dec F0
                    [(g, t_gen g')] with
            | Some err => inr (ecta_shape err)
            | None =>
                match ect_gens_loop h T1 T2 F0 l' with
                | inr a => inr a
                | inl gs => inl ((g, g') :: gs)
                end
            end
        end
    end.

  (* The same for each labelled null, with the null's type
     (first_bad_sk_entry). *)
  Fixpoint ect_sks_loop (h : trJ) (T1 : tables1) (T2 : tables2) (A2 : ta2)
      (F0 : TF) (l : list (K1 * Ty)) : list (K1 * tm2) + ans :=
    match l with
    | [] => inl []
    | (s, _) :: l' =>
        match coeval_trans_sk h T1 T2 A2 s with
        | Spec.eval_trans.etr_stop w => inr (ecta_image w)
        | Spec.eval_trans.etr_ok u =>
            match Spec.base_transform_shape.first_bad_sk_entry java_tys
                    obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec K1_dec G_dec K2_dec F0
                    [(s, u)] with
            | Some err => inr (ecta_shape err)
            | None =>
                match ect_sks_loop h T1 T2 A2 F0 l' with
                | inr a => inr a
                | inl ss => inl ((s, u) :: ss)
                end
            end
        end
    end.

  (* coeval_Q(h) as a transform of presentations, the way validate reads
     it: source coeval_Q(J1)'s presentation with its equations replaced
     by eqs1 (CQL: validate walks src().eqs, Instance.eqs, not the
     presentation's equations); target coeval_Q(J2)'s presentation; the
     image of a generator g is the term Gen(g') of its image g' (CQL:
     gens maps to Term.Gen(...)); the images of nulls as built. *)
  Definition coeval_trans_tf (o : out) (eqs1 : list ieq1) : TF :=
    let P1 := Spec.eval_coeval.cv_out_pres (ecto_src o) in
    Build_transform
      (Build_inst_pres (inst_sch P1) (inst_gens P1) (inst_sks P1) eqs1)
      (Spec.eval_coeval.cv_out_pres (ecto_dst o))
      (map (fun p => (fst p, t_gen (snd p))) (ecto_gens o))
      (ecto_sks o).

  (* ---------------------------------------------------------------- *)
  (* Co-eval on a transform, checked.                                  *)
  (* ---------------------------------------------------------------- *)

  (* Co-eval of Q on h: J1 -> J2, where T1, A1 are the saturated tables
     and raw type algebra (base_talg.v) of h's source and T2, A2 those
     of h's target, as coeval_tables takes them.
       o          diverge_warn and diverge_limit (both sides; CQL:
                  env.defaults)
       fuel       the step limit passed to each side's saturation and
                  to the target decider (CQL: the `timeout` option,
                  env.defaults)
       reduction  talg_reduction (both sides; env.defaults)
       fast       fast_consistency_check (both sides; env.defaults)
       c1, c2     the options of each side (coeval_side)
     Order, as CQL's constructor:
       1. build coeval_Q(J1) (coeval_tables with J1's schema, tables and
          type algebra), then coeval_Q(J2);
       2. the generators of coeval_Q(J1), each image built then sorted
          (ect_gens_loop); then the labelled nulls (ect_sks_loop)
          (validate lines 61-108);
       3. list the equations of coeval_Q(J1) (coeval_inst_eqs; CQL
          walks them at validate lines 110-111);
       4. each equation, translated by the images, has one sort and the
          target decider answers "equal" (tf_eqs_check, switch off:
          passes 1 and 2). The target decider is coeval_dp on
          coeval_Q(J2): c2's entity-side decider (dp_en) and the dp_ty
          of c2's second_prover (base_dp_ty.v) as InitialAlgebra.eq
          combines them
          (CQL: dst().dp() = init.dp()).
     Building coeval_Q(J1) includes building its dp_ty (base_dp_ty.v's
     dp_ty for c1's second_prover and prover_simplify_max, on Q's
     source typeside and coeval_Q(J1)'s simplified type algebra), and
     the same for coeval_Q(J2): CQL builds dp_ty at the end of the
     InitialAlgebra constructor (InitialAlgebra.java:257-259) and throws
     when it refuses. That is after the type algebra is simplified and
     before the require_consistency test, which Instance.validate makes
     later (Instance.java:182, from LiteralInstance's constructor and
     CoEvalInstance.java:316). coeval_tables runs that test itself, so:
       - when it finishes (cv_ok), dp_ty is built on the simplified type
         algebra it hands back (ts_talg of cv_out_simp);
       - when the test refuses (cv_inconsistent A'), A' is that same
         simplified type algebra, and dp_ty is built on A' first: its
         refusal is reported if it refuses, else the consistency
         refusal;
       - every other stop of coeval_tables comes from a step CQL takes
         before dp_ty, and is reported as it is.
     The first complaint is returned, in CQL's order. The test of validate line 57
     (src().schema() equals dst().schema()) is not repeated: both are
     Q's source by construction (eval_coeval.v coeval_tables_schema). *)
  Definition coeval_trans_checked (o : diverge_opts) (fuel : nat)
      (reduction : Z) (fast : bool) (c1 : side1) (c2 : side2)
      (Q : qry) (h : trJ) (T1 : tables1) (A1 : ta1) (T2 : tables2) (A2 : ta2)
      : ans :=
    match Spec.eval_coeval.coeval_tables
            ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
            ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec
            o (ecs_dec c1) fuel (ecs_order c1) reduction (ecs_require c1) fast
            (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
            (inst_sch (tf_src h)) T1 A1 Q with
    | Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_inconsistent A') =>
    match Spec.base_dp_ty.dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
            K1_dec Obj_eq_dec (ecs_second_prover c1) (ecs_simplify_max c1) fuel
            (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q)) A'
    with
    | Spec.base_dp_ty.dpt_not_in_slice p => ecta_src_dp_ty_not_in_slice p
    | Spec.base_dp_ty.dpt_built (built_refused w) => ecta_src_dp_ty w
    | Spec.base_dp_ty.dpt_built (built_ok _) =>
        ecta_src (Spec.eval_coeval.cv_inconsistent A')
    end
    | Spec.eval_coeval.cv_stop w => ecta_src w
    | Spec.eval_coeval.cv_ok o1 =>
    match Spec.base_dp_ty.dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
            K1_dec Obj_eq_dec (ecs_second_prover c1) (ecs_simplify_max c1) fuel
            (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q))
            (Spec.base_talg_simplify.ts_talg (Spec.eval_coeval.cv_out_simp o1))
    with
    | Spec.base_dp_ty.dpt_not_in_slice p => ecta_src_dp_ty_not_in_slice p
    | Spec.base_dp_ty.dpt_built (built_refused w) => ecta_src_dp_ty w
    | Spec.base_dp_ty.dpt_built (built_ok _) =>
    match Spec.eval_coeval.coeval_tables
            ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
            ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec
            o (ecs_dec c2) fuel (ecs_order c2) reduction (ecs_require c2) fast
            (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
            (inst_sch (tf_dst h)) T2 A2 Q with
    | Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_inconsistent A') =>
    match Spec.base_dp_ty.dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
            K2_dec Obj_eq_dec (ecs_second_prover c2) (ecs_simplify_max c2) fuel
            (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q)) A'
    with
    | Spec.base_dp_ty.dpt_not_in_slice p => ecta_dst_dp_ty_not_in_slice p
    | Spec.base_dp_ty.dpt_built (built_refused w) => ecta_dst_dp_ty w
    | Spec.base_dp_ty.dpt_built (built_ok _) =>
        ecta_dst (Spec.eval_coeval.cv_inconsistent A')
    end
    | Spec.eval_coeval.cv_stop w => ecta_dst w
    | Spec.eval_coeval.cv_ok o2 =>
    match Spec.base_dp_ty.dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
            K2_dec Obj_eq_dec (ecs_second_prover c2) (ecs_simplify_max c2) fuel
            (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q))
            (Spec.base_talg_simplify.ts_talg (Spec.eval_coeval.cv_out_simp o2))
    with
    | Spec.base_dp_ty.dpt_not_in_slice p => ecta_dst_dp_ty_not_in_slice p
    | Spec.base_dp_ty.dpt_built (built_refused w) => ecta_dst_dp_ty w
    | Spec.base_dp_ty.dpt_built (built_ok qt2) =>
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let F0 : TF := Build_transform P1 P2 [] [] in
    match ect_gens_loop h T1 T2 F0 (inst_gens P1) with
    | inr a => a
    | inl gs =>
    match ect_sks_loop h T1 T2 A2 F0 (inst_sks P1) with
    | inr a => a
    | inl ss =>
    let res := mk_coeval_trans_out o1 o2 gs ss in
    match coeval_inst_eqs (Fk2 := Fk2) V_eq_dec Ty_eq_dec Sym_eq_dec
            En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
            Sk1_eq_dec Obj_eq_dec
            (Spec.rel_query.q_src Q) P1 (Spec.eval_coeval.cv_out_tables o1)
            (Spec.eval_coeval.cv_out_simp o1) with
    | Spec.eval_inst.ev_stop w => ecta_src_eqs w
    | Spec.eval_inst.ev_ok eqs1 =>
    match Spec.base_transform_check.tf_eqs_check java_tys obj_test
            V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            G_dec K1_dec G_dec K2_dec false
            (coeval_dp (Fk2 := Fk2) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk2_eq_dec
               java_tys obj_test (Spec.rel_query.q_src Q) P2
               (Spec.eval_coeval.cv_out_col o2)
               (Spec.eval_coeval.cv_out_tables o2)
               (Spec.eval_coeval.cv_out_simp o2) (ecs_dec c2) fuel qt2)
            (coeval_trans_tf res eqs1) with
    | Spec.base_transform_check.tfc_bad err => ecta_eqs err
    | Spec.base_transform_check.tfc_ok => ecta_ok res
    | Spec.base_transform_check.tfc_types_only => ecta_ok res
    end end end end end end end end.

End CoEvalTrans.

