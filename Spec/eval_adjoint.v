(* Status: NOT PROVED. No proof file. The examples run for this piece
   suggest that the naturality and triangle statements are too strong
   as written: the two sides are built over different presentations of
   the same instance, so they should be compared up to isomorphism. A
   restatement is not written yet. *)

(* Piece eval-adjoint: co-eval is left adjoint to eval.

   The unit is CQL's unit_query (Spec.eval_unit.eval_unit,
   J -> eval_Q(coeval_Q J), J on Q's target schema) and the counit is
   CQL's counit_query (Spec.eval_counit.eval_counit,
   coeval_Q(eval_Q I) -> I, I on Q's source schema). Eval and co-eval on
   transforms are Spec.eval_functor.ef_eval and
   Spec.eval_coeval_functor.ecf_eval. Composition, identity and
   sameness of transforms are those of base_transform_id_comp.v; the
   transform check is base_transform_check.v tf_check.

   CQL has one EvalInstance for eval_Q(coeval_Q J). The unit's target
   presents it through the simplified type algebra (eval_inst_simp);
   ef_eval and eval_counit present eval_Q of an instance through the raw
   type algebra (eval_inst). Where the unit's target meets a raw
   presentation, the composite goes through the explicit isomorphism
   Spec.eval_simp_raw_iso.esr_bwd (simplified -> raw, identity on rows
   and on the labelled nulls that remain), built from the unit's own
   run: the same tables and the same raw type algebra the simplified
   presentation was computed from (ea_unit_raw).

   Six propositions, all about runs that finish, with one set of
   options and one side (deciders and step limits) per instance; the
   order in which a co-eval run takes its presentation's equations is
   an argument of that run:
     eval_adjoint_unit_valid       with a decider that answers rightly,
                                   the unit passes the transform check
                                   wherever the check finishes
     eval_adjoint_counit_valid     the same for the counit
     eval_adjoint_unit_natural     unit_J; bwd; eval(coeval h)
                                     = h; unit_J'; bwd'  (h: J -> J')
     eval_adjoint_counit_natural   coeval(eval h); counit_I'
                                     = counit_I; h       (h: I -> I')
     eval_adjoint_triangle_coeval  coeval(unit_J); coeval(bwd);
                                     counit_(coeval J) = id
     eval_adjoint_triangle_eval    unit_(eval I); bwd; eval(counit_I)
                                     = id
   "=" is base_transform_id_comp.tf_same; composites are tf_comp and must
   be defined; bwd is esr_bwd from the unit's target to the raw
   presentation of the same run. No proofs here. *)

From Stdlib Require Import List ZArith.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_saturate_correct Spec.base_talg
  Spec.base_talg_simplify Spec.base_transform Spec.base_transform_id_comp
  Spec.base_transform_shape Spec.base_transform_check
  Spec.base_diverge_guard Spec.rel_query Spec.sigma_check Spec.eval_inst
  Spec.eval_inst_simp Spec.eval_trans Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_coeval_trans Spec.eval_unit Spec.eval_counit
  Spec.eval_functor Spec.eval_coeval_functor Spec.eval_simp_raw_iso.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* A unit run.                                                         *)
(* ------------------------------------------------------------------ *)

(* The unit on the T-instance J (presentation JP), run as the co-eval
   functor runs J:
     - s is J's co-eval side: JT, JA are J's tables and raw type algebra
       as s saturates J (ecf_side_of), and the unit's co-eval uses s's
       decider and require_consistency (ecs_dec, ecs_require of
       ecfs_coeval s);
     - uorder is the order in which the unit's co-eval takes the
       equations of the presentation it builds (an argument of this
       run, not of J's side);
     - dopts, fuel, reduction, fast are the shared co-eval options;
     - XJ, XQ are the schema literals the co-eval checks;
     - jreduction is J's own talg_reduction;
     - e is the eval side of coeval_Q(J): run on the co-eval's
       presentation (ef_side_of), it gives back the co-eval's own tables
       and raw type algebra (cv_out_tables, cv_out_talg) and the decider
       q the unit's eval asks (CQL keeps one algebra per instance, so
       eval_Q reads coeval_Q(J) through the algebra the co-eval built);
     - the unit finishes with u. *)
Definition ea_unit_runs
    {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
    (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
    (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
    (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
    (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
    (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
    (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
    (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
    (reduction : Z) (fast : bool)
    (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (jreduction : Z) (uorder : list nat)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (s : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj)
    (e : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
           (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
           (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    (u : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj)
    : Prop :=
  Spec.eval_coeval_functor.ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.eval_coeval_functor.ecfs_sat s)
    (Spec.eval_coeval_functor.ecfs_sat_fuel s) JP
    = Spec.eval_coeval_functor.ecfr_ok JT JA
  /\ Spec.eval_unit.eval_unit TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
       NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec dopts
       (Spec.eval_coeval_trans.ecs_dec (Spec.eval_coeval_functor.ecfs_coeval s))
       fuel uorder reduction
       (Spec.eval_coeval_trans.ecs_require
          (Spec.eval_coeval_functor.ecfs_coeval s))
       fast XJ XQ JP JT JA jreduction Q q
     = Spec.eval_unit.eur_ok u
  /\ Spec.eval_functor.ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec
       (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
       (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
          Att2_eq_dec)
       Obj_eq_dec e
       (Spec.eval_coeval.cv_out_pres (Spec.eval_unit.euo_coeval u))
     = Spec.eval_functor.efr_ok
         (Spec.eval_coeval.cv_out_tables (Spec.eval_unit.euo_coeval u))
         (Spec.eval_coeval.cv_out_talg (Spec.eval_unit.euo_coeval u)) q.

(* ------------------------------------------------------------------ *)
(* The raw presentation of the unit's target.                          *)
(* ------------------------------------------------------------------ *)

(* eval_Q of an instance with tables T, raw type algebra A and decider
   q, presented as ef_eval and eval_counit present it: eval_inst on A
   (not simplified), its equations by eval_trans.eval_inst_eqs, the
   presentation by eval_trans.eval_inst_pres. A stop of eval_inst is
   returned (inr (inl why)), and so is a value eval_inst_eqs cannot
   read back (inr (inr b)). Computable. *)
Definition ea_raw_pres
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (Spec.base_talg.talg_gen Sk Att1) Obj
      + (Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) :=
  match Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
          Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q with
  | Spec.eval_inst.ev_stop why => inr (inl why)
  | Spec.eval_inst.ev_ok o =>
      match Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec o with
      | inr b => inr (inr b)
      | inl es => inl (Spec.eval_trans.eval_inst_pres Q o es)
      end
  end.

(* P1 is the raw presentation of eval_Q of the instance with tables T,
   raw type algebra A and decider q (ea_raw_pres), and it meets the
   isomorphism's two hypotheses on P1 (eval_simp_raw_iso.v H_closed and
   H_sorted): P1 is closed (esr_closed) and each equation of P1 is
   provable in P1 (base_saturate_correct.pres_provable). *)
Definition ea_raw_ok
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P1 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
            (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
            (Spec.base_talg.talg_gen Sk Att1) Obj)
    : Prop :=
  let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                   Obj_eq_dec in
  let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
  ea_raw_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q
  = inl P1
  /\ Spec.eval_simp_raw_iso.esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1
     = true
  /\ (forall e, In e (Spec.base_instance.inst_eqs P1) ->
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
          En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
          (Spec.base_instance.ieq_rhs e)).

(* The raw presentation P1 of the unit u's target: ea_raw_ok on the
   tables, the raw type algebra and the decider of u's own run (its
   co-eval's cv_out_tables and cv_out_talg, the q its eval asks). The
   unit's target is eval_inst_simp on the same tables and on
   cv_out_simp, which the co-eval computed as talg_simplify of
   cv_out_talg with the run's `reduction`: the hypotheses H_simp, H_raw,
   H_srun, H_eqs1, H_eqs2 of eval_simp_raw_iso.v hold for this pair. *)
Definition ea_unit_raw
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
           (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    (u : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj)
    (P1 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
            (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
               (Spec.eval_coeval_pres.ce_gen V En2)
               (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
            (Spec.base_talg.talg_gen
               (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
    : Prop :=
  ea_raw_ok V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec)
    Obj_eq_dec Q
    (Spec.eval_coeval.cv_out_tables (Spec.eval_unit.euo_coeval u))
    (Spec.eval_coeval.cv_out_talg (Spec.eval_unit.euo_coeval u)) q P1.

(* ------------------------------------------------------------------ *)
(* A counit run.                                                       *)
(* ------------------------------------------------------------------ *)

(* The counit on the S-instance I (presentation IP):
     - sI is I's eval side: IT, IA, iq are I's tables, raw type algebra
       and decider as sI builds them (ef_side_of);
     - c is the co-eval side of eval_Q(I): the counit's co-eval uses
       c's decider and require_consistency;
     - korder is the order in which the counit's co-eval takes the
       equations of the presentation it builds (an argument of this
       run, not of c);
     - dopts, fuel, reduction, fast are the shared co-eval options;
     - the counit finishes with k. *)
Definition ea_counit_runs
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
    (reduction : Z) (fast : bool) (korder : list nat)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (sI : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (c : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
           (Spec.base_talg.talg_gen Sk Att1) Obj)
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (k : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj)
    : Prop :=
  Spec.eval_functor.ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sI IP
    = Spec.eval_functor.efr_ok IT IA iq
  /\ Spec.eval_counit.eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
       Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dopts
       (Spec.eval_coeval_trans.ecs_dec (Spec.eval_coeval_functor.ecfs_coeval c))
       fuel korder reduction
       (Spec.eval_coeval_trans.ecs_require
          (Spec.eval_coeval_functor.ecfs_coeval c))
       fast Q IP IT IA iq
     = Spec.eval_counit.ecr_ok k.

(* ------------------------------------------------------------------ *)
(* 1. Valid.                                                           *)
(* ------------------------------------------------------------------ *)

(* What "valid" concludes. The check result r of base_transform_check.v's
   tf_check is "ok", unless a question asked of the target's decider
   was not decided (tce_undecided). "Not decided" is CQL's throw (the
   decider's eq, or building it, throws: base_decide.v d_undecided), so
   wherever CQL's Transform.validate finishes, r is "ok". *)
Definition ea_ok_unless_undecided
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (r : Spec.base_transform_check.tf_check_result
           V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) : Prop :=
  r = Spec.base_transform_check.tfk_eqs Spec.base_transform_check.tfc_ok
  \/ (exists e l r' why,
        r = Spec.base_transform_check.tfk_eqs
              (Spec.base_transform_check.tfc_bad
                 (Spec.base_transform_check.tce_undecided e l r' why))).

(* When q answers rightly for the theory of coeval_Q(J)'s presentation
   (base_decide_sound.answers_right on base_saturate_correct.col_theory
   of its collage, the theory q was built for), the unit passes the
   full transform check (dont_validate = false) wherever the check
   finishes (ea_ok_unless_undecided): shape, sorts, and every equation
   of J translated and asked of the target's decider. X is the schema
   literal on both ends (both are on Q's target schema). The target's
   decider is the one eval_inst_simp builds for eval_Q(coeval_Q J) from
   the co-eval's tables, its simplified type algebra and q (CQL:
   EvalInstance's dp). *)
Definition eval_adjoint_unit_valid : Prop :=
  forall (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            Cls : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (jreduction : Z) (uorder : list nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (s : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                Fk2 Att2 Gen Sk Obj)
         (e : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (u : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    ea_unit_runs TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dopts fuel reduction fast XJ XQ jreduction uorder Q s e JP JT JA q u ->
    let G_eq_dec := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                      Sk_eq_dec Att2_eq_dec in
    let C := Spec.eval_unit.euo_coeval u in
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.eval_coeval.cv_out_pres C)))
      q ->
    ea_ok_unless_undecided (Cls := Cls)
    (Spec.base_transform_check.tf_check java_tys obj_test V_eq_dec Ty_eq_dec
      En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K_eq_dec)
      Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      X X false
      (Spec.base_decide.built_ok
         (Spec.eval_inst_simp.eval_simp_question V Ty Sym En1 Fk1 Att1 En2
            Fk2 Att2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec K_eq_dec
            Obj_eq_dec Q (Spec.eval_coeval.cv_out_tables C)
            (Spec.eval_coeval.cv_out_simp C) q))
      (Spec.eval_unit.euo_tf u)).

(* When iq answers rightly for the theory of I's presentation (the
   theory sI built iq for), the counit passes the full transform check
   wherever the check finishes (ea_ok_unless_undecided). X is the
   schema literal on both ends (both are on Q's source schema). The
   target is I, and its decider is I's own (iq, CQL: I.dp()). *)
Definition eval_adjoint_counit_valid : Prop :=
  forall (TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            Cls : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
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
         (reduction : Z) (fast : bool) (korder : list nat)
         (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (sI : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (k : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj),
    ea_counit_runs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dopts fuel reduction fast korder Q sI c IP IT IA iq k ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage IP))
      iq ->
    ea_ok_unless_undecided (Cls := Cls)
    (Spec.base_transform_check.tf_check java_tys obj_test V_eq_dec Ty_eq_dec
      En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
         (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Att2_eq_dec)
      Gen_eq_dec Sk_eq_dec
      Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      X X false (Spec.base_decide.built_ok iq) (Spec.eval_counit.eco_trans k)).

(* ------------------------------------------------------------------ *)
(* 2. Natural.                                                         *)
(* ------------------------------------------------------------------ *)

(* Naturality of the unit. h: J1 -> J2 is a transform over Q's target
   schema (J1 = tf_src h, J2 = tf_dst h). Each Ji is run with its own
   co-eval side si and coeval_Q(Ji) with its own eval side ei, the same
   wherever the instance occurs; ui is the unit on Ji, run with its own
   equation order uorderi; JT1, JT2 are the
   tables si saturates Ji to, and h respects rows from J1 to J2
   (ecf_respects_rows). coeval_Q h finishes with Ch and eval_Q Ch with
   Fe. P1a and P1b are the raw presentations of u1's and u2's targets
   (ea_unit_raw), and B1, B2 the isomorphisms esr_bwd from u1's and
   u2's targets to them. Then [u1; B1; Fe] and [h; u2; B2] are both
   defined and tf_same. *)
Definition eval_adjoint_unit_natural : Prop :=
  forall (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
         (* the middle checks of [u1; B1] and [_; Fe]: presentations
            of eval_Q(coeval_Q J1) *)
         (PE1_eq_dec : forall P P' : Spec.base_instance.inst_pres
                         V Ty En2 Sym Fk2 Att2
                         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                            (Spec.eval_coeval_pres.ce_gen V En2)
                            (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
                         (Spec.base_talg.talg_gen
                            (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Att1)
                         Obj,
                       {P = P'} + {P <> P'})
         (* the middle check of [h; u2]; B2: presentations of
            eval_Q(coeval_Q J2) *)
         (PE2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                         V Ty En2 Sym Fk2 Att2
                         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                            (Spec.eval_coeval_pres.ce_gen V En2)
                            (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
                         (Spec.base_talg.talg_gen
                            (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Att1)
                         Obj,
                       {P = P'} + {P <> P'})
         (* the middle check of [h; u2]: presentations of J2 *)
         (PJ2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                       V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj,
                         {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (jreduction1 jreduction2 : Z) (uorder1 uorder2 : list nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (s1 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                 Fk2 Att2 Gen1 Sk1 Obj)
         (s2 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                 Fk2 Att2 Gen2 Sk2 Obj)
         (e1 : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
         (e2 : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
         (JT1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (JA1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (JT2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (JA2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
         (u1 : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj)
         (u2 : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj)
         (P1a : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                  (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                     (Spec.eval_coeval_pres.ce_gen V En2)
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
                  (Spec.base_talg.talg_gen
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Att1) Obj)
         (P1b : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                  (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                     (Spec.eval_coeval_pres.ce_gen V En2)
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
                  (Spec.base_talg.talg_gen
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Att1) Obj)
         (oh : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk1 Sk2 Obj)
         (Ch : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
         (oe : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
         (Fe : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2) Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Att1) Obj),
    let G_eq_dec := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K1_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                       Sk1_eq_dec Att2_eq_dec in
    let K2_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                       Sk2_eq_dec Att2_eq_dec in
    ea_unit_runs TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec dopts fuel reduction fast XJ XQ jreduction1 uorder1 Q s1 e1
      (Spec.base_transform.tf_src h) JT1 JA1 q1 u1 ->
    ea_unit_runs TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec dopts fuel reduction fast XJ XQ jreduction2 uorder2 Q s2 e2
      (Spec.base_transform.tf_dst h) JT2 JA2 q2 u2 ->
    ea_unit_raw V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec
      Q q1 u1 P1a ->
    ea_unit_raw V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec
      Q q2 u2 P1b ->
    Spec.eval_coeval_functor.ecf_respects_rows Fk2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec JT1 JT2 h ->
    Spec.eval_coeval_functor.ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys
      obj_test dopts fuel reduction fast Q h s1 s2
    = Spec.eval_coeval_functor.ecfa_ok oh Ch ->
    Spec.eval_functor.ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec
      K1_eq_dec G_eq_dec K2_eq_dec Obj_eq_dec java_tys obj_test Q Ch e1 e2
    = Spec.eval_functor.efa_ok oe Fe ->
    let ER1_eq_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                        En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G_eq_dec
                        K1_eq_dec Obj_eq_dec in
    let EY1_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K1_eq_dec in
    let ER2_eq_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                        En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G_eq_dec
                        K2_eq_dec Obj_eq_dec in
    let EY2_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K2_eq_dec in
    let B1 := Spec.eval_simp_raw_iso.esr_bwd
                (Spec.base_transform.tf_dst (Spec.eval_unit.euo_tf u1)) P1a in
    let B2 := Spec.eval_simp_raw_iso.esr_bwd
                (Spec.base_transform.tf_dst (Spec.eval_unit.euo_tf u2)) P1b in
    exists L1 L R1 R,
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        ER1_eq_dec EY1_eq_dec PE1_eq_dec (Spec.eval_unit.euo_tf u1) B1
      = inl L1
      /\ Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
           ER1_eq_dec EY1_eq_dec PE1_eq_dec L1 Fe = inl L
      /\ Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
           Gen2_eq_dec Sk2_eq_dec PJ2_eq_dec h (Spec.eval_unit.euo_tf u2)
         = inl R1
      /\ Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
           ER2_eq_dec EY2_eq_dec PE2_eq_dec R1 B2 = inl R
      /\ Spec.base_transform_id_comp.tf_same Gen1_eq_dec Sk1_eq_dec L R.

(* Naturality of the counit. h: I1 -> I2 is a transform over Q's source
   schema (I1 = tf_src h, I2 = tf_dst h). Each Ii is run with its own
   eval side sIi and eval_Q(Ii) with its own co-eval side ci, the same
   wherever the instance occurs; ki is the counit on Ii, run with its
   own equation order korderi; IT1, IT2 are
   the tables sIi saturates Ii to, and h respects rows from I1 to I2
   (ef_respects_rows). eval_Q h finishes with Eh and coeval_Q Eh with
   CEh. Then [CEh; k2] and [k1; h] are both defined and tf_same. *)
Definition eval_adjoint_counit_natural : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (* the middle check of [CEh; k2]: presentations of
            coeval_Q(eval_Q I2) *)
         (PC2_eq_dec : forall P P' : Spec.base_instance.inst_pres
                         V Ty En1 Sym Fk1 Att1
                         (Spec.eval_coeval_pres.ce_gen V En2)
                         (Spec.eval_coeval_pres.ce_sk V En2
                            (Spec.base_talg.talg_gen Sk2 Att1) Att2) Obj,
                       {P = P'} + {P <> P'})
         (* the middle check of [k1; h]: presentations of I1 *)
         (PI1_eq_dec : forall P P' : Spec.base_instance.inst_pres
                                       V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj,
                         {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool) (korder1 korder2 : list nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (sI1 : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (sI2 : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (c1 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                 (Spec.base_talg.talg_gen Sk1 Att1) Obj)
         (c2 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                 (Spec.base_talg.talg_gen Sk2 Att1) Obj)
         (IT1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (IA1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (iq1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (IT2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (IA2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (iq2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (k1 : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen1 Sk1 Obj)
         (k2 : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen2 Sk2 Obj)
         (oh : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (Eh : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                 (Spec.base_talg.talg_gen Sk1 Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                 (Spec.base_talg.talg_gen Sk2 Att1) Obj)
         (oc : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 (Spec.base_talg.talg_gen Sk1 Att1)
                 (Spec.base_talg.talg_gen Sk2 Att1) Obj)
         (CEh : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                  (Spec.eval_coeval_pres.ce_gen V En2)
                  (Spec.eval_coeval_pres.ce_sk V En2
                     (Spec.base_talg.talg_gen Sk1 Att1) Att2)
                  (Spec.eval_coeval_pres.ce_gen V En2)
                  (Spec.eval_coeval_pres.ce_sk V En2
                     (Spec.base_talg.talg_gen Sk2 Att1) Att2) Obj),
    let G_eq_dec := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let Y1_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec in
    let Y2_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk2_eq_dec in
    let K1_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                       Y1_eq_dec Att2_eq_dec in
    let K2_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                       Y2_eq_dec Att2_eq_dec in
    ea_counit_runs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec dopts fuel reduction fast korder1 Q sI1 c1
      (Spec.base_transform.tf_src h) IT1 IA1 iq1 k1 ->
    ea_counit_runs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec dopts fuel reduction fast korder2 Q sI2 c2
      (Spec.base_transform.tf_dst h) IT2 IA2 iq2 k2 ->
    Spec.eval_functor.ef_respects_rows Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec IT1 IT2 h ->
    Spec.eval_functor.ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test Q h
      sI1 sI2
    = Spec.eval_functor.efa_ok oh Eh ->
    Spec.eval_coeval_functor.ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
      Y1_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec)
      Y2_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast Q Eh
      c1 c2
    = Spec.eval_coeval_functor.ecfa_ok oc CEh ->
    exists L R,
      Spec.base_transform_id_comp.tf_comp G_eq_dec K1_eq_dec G_eq_dec
        K2_eq_dec PC2_eq_dec CEh (Spec.eval_counit.eco_trans k2) = inl L
      /\ Spec.base_transform_id_comp.tf_comp G_eq_dec K1_eq_dec Gen1_eq_dec
           Sk1_eq_dec PI1_eq_dec (Spec.eval_counit.eco_trans k1) h = inl R
      /\ Spec.base_transform_id_comp.tf_same G_eq_dec K1_eq_dec L R.

(* ------------------------------------------------------------------ *)
(* 3. Triangle identities.                                             *)
(* ------------------------------------------------------------------ *)

(* coeval(unit_J); counit_(coeval J) = id_(coeval J), through the
   isomorphism. J (presentation JP) is a T-instance run with co-eval
   side s; coeval_Q(J) has eval side e; u is the unit on J (equation
   order uorder). eval_Q(coeval_Q J) as u's target has co-eval side sE,
   and coeval_Q u (sides s, sE) finishes with Cu. P1 is the raw
   presentation of u's target (ea_unit_raw); it has co-eval side sE1,
   and coeval_Q of B = esr_bwd (u's target -> P1) (sides sE, sE1)
   finishes with Cb. The counit on coeval_Q(J), read as Cu's source
   presentation, is run with eval side e and co-eval side sE1 (equation
   order korder), and finishes with k. Then [Cu; Cb; k] is defined
   and tf_same as the identity on Cu's source. *)
Definition eval_adjoint_triangle_coeval : Prop :=
  forall (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            Cls : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
         (* the middle checks of [Cu; Cb] and [_; k]: presentations
            of coeval_Q(eval_Q(coeval_Q J)) *)
         (PC_eq_dec : forall P P' : Spec.base_instance.inst_pres
                        V Ty En1 Sym Fk1 Att1
                        (Spec.eval_coeval_pres.ce_gen V En2)
                        (Spec.eval_coeval_pres.ce_sk V En2
                           (Spec.base_talg.talg_gen
                              (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
                           Att2) Obj,
                      {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (jreduction : Z) (uorder korder : list nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (s : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                Fk2 Att2 Gen Sk Obj)
         (e : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (sE : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                 Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (u : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (sE1 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2
                  Fk2 Att2
                  (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                     (Spec.eval_coeval_pres.ce_gen V En2)
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
                  (Spec.base_talg.talg_gen
                     (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
         (P1 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
         (ob : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
         (Cb : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.base_talg.talg_gen
                       (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
                    Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.base_talg.talg_gen
                       (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
                    Att2) Obj)
         (oc : Spec.eval_coeval_trans.coeval_trans_out V Ty Sym En1 Fk1 Att1
                 En2 Att2 Sk
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1) Obj)
         (Cu : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.base_talg.talg_gen
                       (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
                    Att2) Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (IA : Spec.base_talg.talg V Ty Sym
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
         (k : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
    let G_eq_dec := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                      Sk_eq_dec Att2_eq_dec in
    let ER_eq_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                       En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G_eq_dec
                       K_eq_dec Obj_eq_dec in
    let EY_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K_eq_dec in
    let KK_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                       EY_eq_dec Att2_eq_dec in
    ea_unit_runs TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dopts fuel reduction fast XJ XQ jreduction uorder Q s e JP JT JA q u ->
    Spec.eval_coeval_functor.ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec ER_eq_dec EY_eq_dec Obj_eq_dec java_tys obj_test
      dopts fuel reduction fast Q (Spec.eval_unit.euo_tf u) s sE
    = Spec.eval_coeval_functor.ecfa_ok oc Cu ->
    ea_unit_raw V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      Q q u P1 ->
    Spec.eval_coeval_functor.ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      ER_eq_dec EY_eq_dec ER_eq_dec EY_eq_dec Obj_eq_dec java_tys obj_test
      dopts fuel reduction fast Q
      (Spec.eval_simp_raw_iso.esr_bwd
         (Spec.base_transform.tf_dst (Spec.eval_unit.euo_tf u)) P1)
      sE sE1
    = Spec.eval_coeval_functor.ecfa_ok ob Cb ->
    ea_counit_runs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec K_eq_dec
      Obj_eq_dec dopts fuel reduction fast korder Q e sE1
      (Spec.base_transform.tf_src Cu) IT IA iq k ->
    exists L1 L,
      Spec.base_transform_id_comp.tf_comp G_eq_dec K_eq_dec G_eq_dec
        KK_eq_dec PC_eq_dec Cu Cb = inl L1
      /\ Spec.base_transform_id_comp.tf_comp G_eq_dec K_eq_dec G_eq_dec
           KK_eq_dec PC_eq_dec L1 (Spec.eval_counit.eco_trans k) = inl L
      /\ Spec.base_transform_id_comp.tf_same G_eq_dec K_eq_dec L
           (Spec.base_transform_id_comp.tf_id (Spec.base_transform.tf_src Cu)).

(* unit_(eval I); eval(counit_I) = id_(eval I). I (presentation IP) is
   an S-instance run with eval side sI; eval_Q(I) has co-eval side c;
   k is the counit on I (equation order korder). coeval_Q(eval_Q I)
   has eval side eC, and
   eval_Q k (sides eC, sI) finishes with Ec. The unit on eval_Q(I),
   read as Ec's target presentation, is run with co-eval side c and
   eval side eC (for coeval_Q(eval_Q I)), with equation order uorder,
   and finishes with u. P1 is the raw presentation of u's target
   (ea_unit_raw) and B = esr_bwd (u's target -> P1). Then [u; B; Ec]
   is defined and tf_same as the identity on Ec's target. *)
Definition eval_adjoint_triangle_eval : Prop :=
  forall (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            Cls : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
         (* the middle checks of [u; B] and [_; Ec]: presentations
            of eval_Q(coeval_Q(eval_Q I)) *)
         (PE_eq_dec : forall P P' : Spec.base_instance.inst_pres
                        V Ty En2 Sym Fk2 Att2
                        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                           (Spec.eval_coeval_pres.ce_gen V En2)
                           (Spec.eval_coeval_pres.ce_sk V En2
                              (Spec.base_talg.talg_gen Sk Att1) Att2) Obj)
                        (Spec.base_talg.talg_gen
                           (Spec.eval_coeval_pres.ce_sk V En2
                              (Spec.base_talg.talg_gen Sk Att1) Att2) Att1)
                        Obj,
                      {P = P'} + {P <> P'})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (jreduction : Z) (uorder korder : list nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (sI : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj)
         (eC : Spec.eval_functor.ef_side V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.base_talg.talg_gen Sk Att1) Att2) Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (k : Spec.eval_counit.eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj)
         (oe : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.base_talg.talg_gen Sk Att1) Att2) Gen Sk Obj)
         (Ec : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.base_talg.talg_gen Sk Att1) Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.base_talg.talg_gen Sk Att1) Att2) Att1)
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (Spec.base_talg.talg_gen Sk Att1) Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (Spec.base_talg.talg_gen Sk Att1) Obj)
         (JA : Spec.base_talg.talg V Ty Sym (Spec.base_talg.talg_gen Sk Att1)
                 Att2 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj)
         (u : Spec.eval_unit.eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj)
         (P1 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                 (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.base_talg.talg_gen Sk Att1) Att2) Obj)
                 (Spec.base_talg.talg_gen
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.base_talg.talg_gen Sk Att1) Att2) Att1) Obj),
    let G_eq_dec := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let ER_eq_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                       En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                       Sk_eq_dec Obj_eq_dec in
    let EY_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let K_eq_dec := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                      EY_eq_dec Att2_eq_dec in
    let ER2_eq_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                        En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G_eq_dec
                        K_eq_dec Obj_eq_dec in
    let EY2_eq_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K_eq_dec in
    ea_counit_runs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dopts fuel reduction fast korder Q sI c IP IT IA iq k ->
    Spec.eval_functor.ef_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec
      K_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test Q
      (Spec.eval_counit.eco_trans k) eC sI
    = Spec.eval_functor.efa_ok oe Ec ->
    ea_unit_runs TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec ER_eq_dec EY_eq_dec
      Obj_eq_dec dopts fuel reduction fast XJ XQ jreduction uorder Q c eC
      (Spec.base_transform.tf_dst Ec) JT JA q u ->
    ea_unit_raw V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec EY_eq_dec Obj_eq_dec
      Q q u P1 ->
    exists L1 L,
      Spec.base_transform_id_comp.tf_comp ER_eq_dec EY_eq_dec ER2_eq_dec
        EY2_eq_dec PE_eq_dec (Spec.eval_unit.euo_tf u)
        (Spec.eval_simp_raw_iso.esr_bwd
           (Spec.base_transform.tf_dst (Spec.eval_unit.euo_tf u)) P1)
      = inl L1
      /\ Spec.base_transform_id_comp.tf_comp ER_eq_dec EY_eq_dec ER2_eq_dec
           EY2_eq_dec PE_eq_dec L1 Ec = inl L
      /\ Spec.base_transform_id_comp.tf_same ER_eq_dec EY_eq_dec L
           (Spec.base_transform_id_comp.tf_id (Spec.base_transform.tf_dst Ec)).
