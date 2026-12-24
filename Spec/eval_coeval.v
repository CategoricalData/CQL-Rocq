(* Piece eval-coeval: co-eval, the tables.
   `coeval Q J` as CQL's CoEvalInstance computes it, after the
   presentation:
     1. the two wrong-schema tests, then the presentation P of
        coeval Q J over Q's source schema (coeval_checked of
        eval_coeval_check.v, which runs coeval_pres of
        eval_coeval_pres.v);
     2. the collage passed to saturation: empty except for P's
        generators, labelled nulls and equations, each equation with
        the empty context (CQL: `col = new CCollage<>()`, then gens,
        sks, eqs; the shape of sigma_collage of sigma_tables.v), with
        P's equations taken in the order `order` (see below);
     3. InitialAlgebra on schema() = Q.src and that collage: the
        divergence pre-check, then entity-side saturation
        (saturate_guarded of base_diverge_guard.v), then the type
        algebra (talg_of of base_talg.v), then its simplification with
        talg_reduction rounds (talg_simplify of base_talg_simplify.v,
        CQL: TalgSimplifier);
     4. the require_consistency check of validate(), behind CQL's size
        guard `size() < 16 * 1024` (consistency_check_sized of
        base_consistency.v, on the simplified type algebra, Q's source
        typeside, and the number of rows of the tables).
   The answer is all of it, or the first step that stopped and why.
   When saturation runs out of steps the answer is "did not finish"
   (cv_sat ss_out_of_steps) and holds no tables. Every function
   computes; the only loop is saturation's, bounded by `fuel`.
   The order of P's equations: CQL walks the collage's equations in
   the iteration order of col.eqs(), which no source fixes; `order`
   lists positions of P's equations, each once (ts_reorder of
   base_talg_simplify.v); a list that is not such a permutation is
   reported (cv_bad_order), not repaired.
   Not here: the presentation (eval-coeval-pres) and the wrong-schema
   tests (eval-coeval-check); validateNoTalg and validateMore, which
   validate() and LiteralInstance run besides the consistency test
   (base-instance-check); the type-side decider dp_ty; display names
   (printGen, printSk); reading options from text; the claim that the
   values are unchanged (eval-coeval-types); transforms.
   Sources: CQL CoEvalInstance constructor
   lines 260-321 and accessors, InitialAlgebra five-argument
   constructor, LiteralInstance constructor, Instance.validate and
   size, Algebra.size and hasFreeTypeAlgebra, InstExpCoEval options,
   CqlOptions defaults; paper 10-impl.tex "Saturation and Query
   Evaluation"; Lean Lambda.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.rel_query Spec.eval_coeval_pres
  Spec.eval_coeval_check Spec.sigma_check Spec.sigma_tables
  Spec.base_talg_simplify Spec.base_consistency.

(* ------------------------------------------------------------------ *)
(* The answer.                                                         *)
(* ------------------------------------------------------------------ *)

(* Why there are no tables.
     cv_type_refused has target
                    the typing test refused (eval_coeval_check.v,
                    cec_type_refused)
     cv_eval_refused target has
                    the schema-value test refused (eval_coeval_check.v,
                    cec_eval_refused)
     cv_pres e      the presentation could not be built
                    (eval_coeval_pres.v gave the error e)
     cv_bad_order order
                    `order` is not a permutation of the positions of
                    the presentation's equations
     cv_diverge fk  the divergence pre-check refused (CQL throws its
                    "may diverge" message); fk is the foreign key of
                    Q's source schema whose edge closed a cycle
     cv_sat w       entity-side saturation stopped (base_saturate.v):
                    out of steps (did not finish), decider refused,
                    decider did not decide, a variable where CQL
                    throws, or no row found
     cv_talg w      the type algebra could not be built (base_talg.v)
     cv_simp w      its simplification stopped (base_talg_simplify.v:
                    a contradiction between two values)
     cv_inconsistent A
                    require_consistency refused (CQL: "Not necessarily
                    conservative over the typeside... Type algebra is"
                    followed by A, the simplified type algebra) *)
Inductive coeval_tables_stop
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type)
  : Type :=
| cv_type_refused
    (has    : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| cv_eval_refused
    (target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (has    : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| cv_pres
    (e : Spec.eval_coeval_pres.coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj)
| cv_bad_order (order : list nat)
| cv_diverge (fk : Fk1)
| cv_sat
    (w : sat_stop V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
| cv_talg
    (w : talg_stop V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
| cv_simp
    (w : Spec.base_talg_simplify.ts_stop V Ty Sym
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj)
| cv_inconsistent
    (A : talg V Ty Sym (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj).

(* What a finished run hands back.
     cv_out_pres    the presentation of coeval Q J, over Q's source
     cv_out_col     the collage saturation and the type algebra were
                    computed from
     cv_out_tables  the entity side: rows, representatives, foreign
                    keys (base_saturate.v)
     cv_out_talg    the type algebra before simplification (base_talg.v)
     cv_out_simp    the simplified type algebra and its definitions
                    (base_talg_simplify.v; CQL: talg.talg.out and the
                    cell values) *)
Record coeval_tables_out (V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj : Type)
  : Type := mk_coeval_tables_out {
  cv_out_pres :
    inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj;
  cv_out_col :
    collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj;
  cv_out_tables :
    sat_tables V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj;
  cv_out_talg :
    talg V Ty Sym (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj;
  cv_out_simp :
    Spec.base_talg_simplify.ts_result V Ty Sym
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj
}.

Inductive coeval_tables_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type)
  : Type :=
| cv_ok (o : coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj)
| cv_stop (why : coeval_tables_stop TE IM OK OV NM RT OX V Ty Sym En1 Fk1
                   Att1 En2 Fk2 Att2 Sk Obj).

Arguments cv_type_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} has target.
Arguments cv_eval_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} target has.
Arguments cv_pres
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} e.
Arguments cv_bad_order
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} order.
Arguments cv_diverge
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} fk.
Arguments cv_sat
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} w.
Arguments cv_talg
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} w.
Arguments cv_simp
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} w.
Arguments cv_inconsistent
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} A.
Arguments mk_coeval_tables_out {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _ _ _ _ _.
Arguments cv_out_pres {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments cv_out_col {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments cv_out_tables {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments cv_out_talg {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments cv_out_simp {V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj} _.
Arguments cv_ok
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} o.
Arguments cv_stop
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj} why.

(* ------------------------------------------------------------------ *)
(* The collage of CoEvalInstance, and the size CQL's guard reads.      *)
(* ------------------------------------------------------------------ *)

(* CQL (CoEvalInstance constructor, lines 78-108): `col = new
   CCollage<>()`, then the generators, the labelled nulls and the
   equations (each `new Eq<>(null,...)`, reflexive ones left out,
   which coeval_pres already did). Here P is the presentation
   coeval_pres made, its equations taken in the order `order`
   (ts_inst_in_order of base_talg_simplify.v: None when `order` is not
   a permutation of their positions). Everything else is empty: the
   collage is sigma_collage (sigma_tables.v) of the reordered P. *)
Definition coeval_collage {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (order : list nat) (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : option (collage V Ty En Sym Fk Att Gen Sk Obj) :=
  match Spec.base_talg_simplify.ts_inst_in_order order P with
  | None => None
  | Some P' => Some (Spec.sigma_tables.sigma_collage P')
  end.

(* CQL: Instance.size() = algebra().size(), the sum of size(en) over
   schema().ens (Algebra.java lines 407-413), schema() being Q.src;
   InitialAlgebra.size(en) is the number of rows of en. Q.src's
   entities are a set in CQL; here each entity of the list is counted
   once (nodup). *)
Definition coeval_size {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) : nat :=
  list_sum (map (sat_size En_eq_dec T)
                (nodup En_eq_dec (Spec.base_schema.sch_ens S))).

(* ------------------------------------------------------------------ *)
(* Co-eval as tables.                                                  *)
(* ------------------------------------------------------------------ *)

Section CoEvalTables.

  (* As in eval_coeval_check.v: the parts of schema expressions as
     written (TE IM OK OV NM RT) and every other form (OX). *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in eval_coeval_pres.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1
     those of S (Q's source, the schema of the answer); En2, Fk2, Att2
     those of T (Q's target, J's schema); Gen, Sk the generators and
     labelled nulls of J's presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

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
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation SCH2 := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables2 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta2 := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation col1 := (collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation dec1 := (decider V Ty En1 Sym Fk1 Att1 G K Obj col1).
  Local Abbreviation RES :=
    (coeval_tables_result TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Sk Obj).

  (* Equality on the generators and labelled nulls of the answer
     (eval_coeval_pres.v). *)
  Local Abbreviation G_eq_dec := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_eq_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec).

  (* coeval Q J as tables.
       o          diverge_warn and diverge_limit in force (CQL: a
                  coeval expression may not set them; they come from
                  the program's options, else diverge_opts_default)
       d          the entity-side decider over Q's source (CQL:
                  CqlProver.createInstance, CQL's prover options of the
                  coeval expression)
       fuel       the one step limit passed to saturation (CQL: the
                  `timeout` option)
       order      the order of the presentation's equations in the
                  collage (positions, each once)
       reduction  talg_reduction (default ts_reduction_default)
       require    require_consistency (default true)
       fast       fast_consistency_check (default true; CQL: a coeval
                  expression may not set it)
       XJ XQ JS JT JA Q   as coeval_checked takes them.
     Order: the two tests and the presentation, the collage, the
     pre-check, saturation, the type algebra, its simplification, the
     consistency check; the first that stops is reported. *)
  Definition coeval_tables (o : diverge_opts) (d : dec1) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (XJ XQ : SRX) (JS : SCH2) (JT : tables2) (JA : ta2) (Q : QRY) : RES :=
    match Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
            OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec Sk_eq_dec Obj_eq_dec (Gen := Gen) XJ XQ JS JT JA Q with
    | Spec.eval_coeval_check.cec_type_refused h t => cv_stop (cv_type_refused h t)
    | Spec.eval_coeval_check.cec_eval_refused t h => cv_stop (cv_eval_refused t h)
    | Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_err e) =>
        cv_stop (cv_pres e)
    | Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P) =>
        match coeval_collage order P with
        | None => cv_stop (cv_bad_order order)
        | Some C =>
            let S := Spec.rel_query.q_src Q in
            match saturate_guarded En1_eq_dec Fk1_eq_dec G_eq_dec o d fuel S C with
            | gr_may_diverge fk => cv_stop (cv_diverge fk)
            | gr_run (run_stop w) => cv_stop (cv_sat w)
            | gr_run (run_ok T) =>
                match talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                        Fk1_eq_dec Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec
                        S C T with
                | ta_stop w => cv_stop (cv_talg w)
                | ta_ok A =>
                    match Spec.base_talg_simplify.talg_simplify V_eq_dec
                            Ty_eq_dec Sym_eq_dec Att1_eq_dec K_eq_dec
                            Obj_eq_dec A reduction with
                    | Spec.base_talg_simplify.ts_fail w => cv_stop (cv_simp w)
                    | Spec.base_talg_simplify.ts_ok R =>
                        match Spec.base_consistency.consistency_check_sized
                                V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
                                K_eq_dec Obj_eq_dec
                                (coeval_size En1_eq_dec S T) require fast
                                (Spec.base_schema.sch_ts S)
                                (Spec.base_talg_simplify.ts_talg R) with
                        | Spec.base_consistency.cons_refused A' =>
                            cv_stop (cv_inconsistent A')
                        | Spec.base_consistency.cons_accepted =>
                            cv_ok (mk_coeval_tables_out P C T A R)
                        end
                    end
                end
            end
        end
    end.

End CoEvalTables.

Arguments coeval_tables
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel order reduction require fast XJ XQ JS JT JA Q.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_coeval.v). Statements only.           *)
(* In each: GD, KD the equality on the answer's generators and         *)
(* labelled nulls, S = Q's source schema, RUN the run, CHK the two      *)
(* tests and the presentation (eval_coeval_check.v).                   *)
(* ------------------------------------------------------------------ *)

(* A refusal of either test, and an error of the presentation, is the
   answer as it stands. *)
Definition coeval_tables_checked_stop : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    (forall h t, CHK = Spec.eval_coeval_check.cec_type_refused h t ->
                 RUN = cv_stop (cv_type_refused h t))
    /\ (forall t h, CHK = Spec.eval_coeval_check.cec_eval_refused t h ->
                    RUN = cv_stop (cv_eval_refused t h))
    /\ (forall e, CHK = Spec.eval_coeval_check.cec_ran
                          (Spec.eval_coeval_pres.ce_err e) ->
                  RUN = cv_stop (cv_pres e)).

(* `order` is reported exactly when the presentation was built and
   `order` is not a permutation of its equations. *)
Definition coeval_tables_bad_order_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall order' : list nat,
      RUN = cv_stop (cv_bad_order order')
      <-> order' = order
          /\ exists P, CHK = Spec.eval_coeval_check.cec_ran
                               (Spec.eval_coeval_pres.ce_ok P)
                       /\ coeval_collage order P = None.

(* The divergence pre-check refuses exactly when it is run on Q's
   source and the collage of the presentation and answers "may
   diverge". *)
Definition coeval_tables_diverge_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall fk : Fk1,
      RUN = cv_stop (cv_diverge fk)
      <-> exists P C,
            CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ diverge_guard En1_eq_dec Fk1_eq_dec GD o S C
                 = run_ok (dv_may_diverge fk).

(* With diverge_warn off the pre-check never refuses. *)
Definition coeval_tables_no_warn : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    dv_warn o = false -> forall fk : Fk1, RUN <> cv_stop (cv_diverge fk).

(* Saturation's stops, including "out of steps", are reported exactly
   when they happen: in building the collage the pre-check reads, or in
   saturation itself after the pre-check passed. *)
Definition coeval_tables_sat_stop_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall w,
      RUN = cv_stop (cv_sat w)
      <-> exists P C,
            CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ (diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_stop w
                \/ (diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_ok dv_ok
                    /\ saturate En1_eq_dec Fk1_eq_dec GD d fuel S C
                         = run_stop w)).

(* The type algebra's stops are reported exactly when saturation
   finished and building the type algebra stopped. *)
Definition coeval_tables_talg_stop_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall w,
      RUN = cv_stop (cv_talg w)
      <-> exists P C T,
            CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_ok dv_ok
            /\ saturate En1_eq_dec Fk1_eq_dec GD d fuel S C = run_ok T
            /\ talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec GD KD Obj_eq_dec S C T = ta_stop w.

(* The simplification's stops are reported exactly when the type
   algebra was built and its simplification stopped. *)
Definition coeval_tables_simp_stop_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall w,
      RUN = cv_stop (cv_simp w)
      <-> exists P C T A,
            CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_ok dv_ok
            /\ saturate En1_eq_dec Fk1_eq_dec GD d fuel S C = run_ok T
            /\ talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec GD KD Obj_eq_dec S C T = ta_ok A
            /\ Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att1_eq_dec KD Obj_eq_dec A reduction
                 = Spec.base_talg_simplify.ts_fail w.

(* require_consistency refuses exactly when every step finished, the
   option is on, the tables have fewer than 16 * 1024 rows, and the
   simplified type algebra is not shown conservative over Q's source
   typeside; the answer names that type algebra. *)
Definition coeval_tables_inconsistent_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall A',
      RUN = cv_stop (cv_inconsistent A')
      <-> exists P C T A R,
            CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_ok dv_ok
            /\ saturate En1_eq_dec Fk1_eq_dec GD d fuel S C = run_ok T
            /\ talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec GD KD Obj_eq_dec S C T = ta_ok A
            /\ Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att1_eq_dec KD Obj_eq_dec A reduction
                 = Spec.base_talg_simplify.ts_ok R
            /\ A' = Spec.base_talg_simplify.ts_talg R
            /\ require = true
            /\ coeval_size En1_eq_dec S T
                 < Spec.base_consistency.consistency_size_limit
            /\ Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att1_eq_dec KD Obj_eq_dec fast
                 (Spec.base_schema.sch_ts S) (Spec.base_talg_simplify.ts_talg R)
                 = false.

(* With require_consistency off the consistency check never refuses. *)
Definition coeval_tables_no_require : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    require = false -> forall A', RUN <> cv_stop (cv_inconsistent A').

(* The answer is exactly: the presentation, its collage, saturation's
   tables, the type algebra and its simplification, every step having
   finished and the consistency check (when it runs) having passed. *)
Definition coeval_tables_ok_iff : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall out,
      RUN = cv_ok out
      <-> exists P C T A R,
            out = mk_coeval_tables_out P C T A R
            /\ CHK = Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P)
            /\ coeval_collage order P = Some C
            /\ diverge_guard En1_eq_dec Fk1_eq_dec GD o S C = run_ok dv_ok
            /\ saturate En1_eq_dec Fk1_eq_dec GD d fuel S C = run_ok T
            /\ talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec GD KD Obj_eq_dec S C T = ta_ok A
            /\ Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att1_eq_dec KD Obj_eq_dec A reduction
                 = Spec.base_talg_simplify.ts_ok R
            /\ (require = true
                -> coeval_size En1_eq_dec S T
                     < Spec.base_consistency.consistency_size_limit
                -> Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att1_eq_dec KD Obj_eq_dec fast
                     (Spec.base_schema.sch_ts S)
                     (Spec.base_talg_simplify.ts_talg R) = true).

(* The answer is an instance of Q's source schema. *)
Definition coeval_tables_schema : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall out, RUN = cv_ok out -> inst_sch (cv_out_pres out) = S.

(* Every generator of the presentation has a row of its entity in the
   tables. *)
Definition coeval_tables_gen_rows : Prop :=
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let S := Spec.rel_query.q_src Q in
    let RUN := coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                 RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast
                 XJ XQ JS JT JA Q in
    let CHK := Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec
                 OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q in
    forall out g en,
      RUN = cv_ok out ->
      In (g, en) (first_keys GD (inst_gens (cv_out_pres out))) ->
      exists x tg,
        sat_gen Fk1_eq_dec GD (cv_out_tables out) g = Some x
        /\ In (x, (en, tg)) (sat_rows (cv_out_tables out)).
