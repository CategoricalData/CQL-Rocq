(* Piece rel-delta-query-value-check: Delta on queries refuses at run
   time, in the DeltaInstance that CQL builds for each block of the
   query.
   CQL (QueryExpDeltaMigrate.eval0): for each entity en of Q0.dst, in
   order, fr = Q0.ens.get(en); new DeltaInstance<>(F0, fr). That
   constructor runs, in this order:
     (a) the schema test  if (!f.dst.equals(i.schema())) throw "In delta
         instance, target of mapping is " + f.src + ", but instance has
         type " + i.schema()   -- Schema.equals on VALUES; fr.schema() is
         the query's source schema Q0.src;
     (b) Delta itself (DeltaAlgebra over fr's algebra), then the
         SaturatedInstance's cell gate (below 16384 cells: validate,
         validateMore, checkSatisfaction of the equations of F's SOURCE
         schema), then DeltaInstance's row gate (below 16384 rows:
         validate).
   The first refusal stops the whole `delta F Q`.
   Here, as functions that compute:
     - rdqv_entity   one entity: the block lookup (no block: the rel_delta_query stops there), the schema test (a)
                     with the Spec.delta_inst_check.sch_eval_sameb,
                     the Spec.rel_delta_query.rdq_entity
                     (saturation of the block, Delta, numbering), then the
                     gates Spec.delta_inst_sat.delta_gates on that
                     block's Delta;
     - rdqv_walk     the entities of Q's target in order; the first
                     refusal, or none;
     - rel_delta_query_value_check   the input guard on the two
                     equation lists, then rdqv_walk; no refusal: the
                     Spec.rel_delta_query.rel_delta_query,
                     unchanged.
   Not here: the type check of `delta F Q` (rel-delta-query-check); the
   mapping's own equation check (Mapping.validate, run when F is
   evaluated); typing-time test 1 of delta-inst-check (a query block is
   not an expression of its own); the checks in the attribute loop
   (DeltaTransform, and the DeltaInstances it builds); the Query
   constructor's checks on the result (eval-query-check); what
   validate and validateMore check, and the Frozen block's decider
   (passed in, as in delta_inst_sat.v); printing.*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.delta_inst
  Spec.rel_query Spec.rel_delta_query Spec.delta_inst_check
  Spec.delta_inst_sat.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Names of the types, as in rel_delta_query.v.                        *)
(*   V, Ty, Sym, Obj   shared                                          *)
(*   En1, Fk1, Att1    S, the source of F (and of the result)          *)
(*   En2, Fk2, Att2    S', the target of F and the source of Q         *)
(*   En3, Fk3, Att3    T, the target of Q                              *)
(*   E                 the complaints of the passed-in validate /      *)
(*                     validateMore checks (as in delta_inst_sat.v)    *)
(* ------------------------------------------------------------------ *)

(* Why `delta F Q` is refused by a DeltaInstance of the entity loop.
     rv_wrong_schema e src has   the schema test (a) failed at the block
                                 of e. CQL: "In delta instance, target of
                                 mapping is " + f.src (src) + ", but
                                 instance has type " + i.schema() (has)
     rv_gate e r                 the gates (b) refused at the block of e;
                                 r is what Spec.delta_inst_sat.delta_gates
                                 gave, never dsat_ok *)
Inductive rdqv_refusal
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type) : Type :=
| rv_wrong_schema (e : En3)
    (src : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (has : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| rv_gate (e : En3)
    (r : Spec.delta_inst_sat.dsat_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           V V Obj E).

Arguments rv_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E} e src has.
Arguments rv_gate {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E} e r.

(* What one entity's DeltaInstance does.
     rs_pass        the schema test and the gates passed
     rs_refuse why  it refused
     rs_stop        the rel_delta_query stops at this entity
                    (no block, or saturation, type algebra, Delta or
                    numbering stopped); its stop is the answer *)
Inductive rdqv_step
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type) : Type :=
| rs_pass
| rs_refuse
    (why : rdqv_refusal V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E)
| rs_stop.

Arguments rs_pass {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E}.
Arguments rs_refuse {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E} why.
Arguments rs_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E}.

(* The answer of the checked `delta F Q`.
     rdqv_refused why   a DeltaInstance of the entity loop refused
     rdqv_ran a         none refused; a is the rel_delta_query's
                        answer (its result query, or its own stop)
     rdqv_eq_order_bad  not a CQL answer: EM does not hold exactly the
                        equations of F's target value, or EQ not exactly
                        those of Q's source value (as sets), so the call
                        does not describe a CQL run *)
Inductive rdqv_answer
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type) : Type :=
| rdqv_refused
    (why : rdqv_refusal V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E)
| rdqv_ran
    (a : Spec.rel_delta_query.rdq_run
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
           (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj))
| rdqv_eq_order_bad.

Arguments rdqv_refused
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E} why.
Arguments rdqv_ran {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E} a.
Arguments rdqv_eq_order_bad
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E}.

Section RelDeltaQueryValueCheck.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type.

  (* The deciders rel_delta_query takes, in its order. *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y}.
  Variable Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* rel_delta_query's other arguments before F and Q: the decider and
     step limit of the saturation of every frozen block, the names of
     the numbered variables, the name of a type block's labelled null. *)
  Variable d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj).
  Variable fuel : nat.
  Variable vname : nat -> V.
  Variable y : V.

  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation frz :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj).
  Local Abbreviation qfn :=
    (Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj).
  Local Abbreviation out_t :=
    (Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj).
  Local Abbreviation eq2 :=
    (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation step :=
    (rdqv_step V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E).
  Local Abbreviation refusal :=
    (rdqv_refusal V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E).
  Local Abbreviation answer :=
    (rdqv_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E).

  (* The decider of a frozen block (CQL: I.dp() of the Frozen block,
     which DeltaInstance.eq asks), as a function of the block's
     presentation (LEFT OPEN). *)
  Variable qf : frz -> qfn.

  (* The passed-in checks of the gates, as in delta_inst_sat.v (LEFT
     OPEN): pre is the SaturatedInstance's validate() then
     validateMore(), post DeltaInstance's own validate(). *)
  Variables pre post : out_t -> option E.

  (* The input guard: EM lists exactly the equations of F's target
     value, EQ exactly those of Q's source value, as sets (the Spec.delta_inst_check.eqs_order_okb). *)
  Definition rdqv_guard (F : mp) (Q : qry) (EM EQ : list eq2) : bool :=
    Spec.delta_inst_check.eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst F) EM
    && Spec.delta_inst_check.eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
         (Spec.rel_query.q_src Q) EQ.

  (* One entity e of Q's target: new DeltaInstance<>(F0, fr).
       fr = Q0.ens.get(en)      no block: the rel_delta_query
                                stops there (rw_no_block), so rs_stop;
       f.dst.equals(i.schema()) the schema test, on F's target value with
                                its equation list EM and the block's
                                schema, which is Q's source value, with
                                its equation list EQ;
       Delta and the gates      the rdq_entity (stop: rs_stop),
                                then the delta_gates on its
                                tables and Delta, with the block's
                                decider. *)
  Definition rdqv_entity (F : mp) (Q : qry) (EM EQ : list eq2) (e : En3)
      : step :=
    match Spec.rel_query.q_block_of En3_eq_dec Q e with
    | None => rs_stop
    | Some b =>
        if Spec.delta_inst_check.sch_eval_sameb V_eq_dec Ty_eq_dec
             En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
             (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ
        then
          match Spec.rel_delta_query.rdq_entity
                  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                  Obj_eq_dec d fuel vname F Q e with
          | Spec.rel_delta_query.rdq_stop _ => rs_stop
          | Spec.rel_delta_query.rdq_ok (rb, _) =>
              match Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec
                      Fk1_eq_dec Att1_eq_dec En2_eq_dec F
                      (Spec.rel_delta_query.rb_tables rb)
                      (qf (Spec.rel_query.qb_frozen
                             (Spec.rel_query.q_src Q) b))
                      pre post (Spec.rel_delta_query.rb_delta rb) with
              | Spec.delta_inst_sat.dsat_ok _ => rs_pass
              | r => rs_refuse (rv_gate e r)
              end
          end
        else
          rs_refuse (rv_wrong_schema e (Spec.base_mapping.map_src F)
                       (Spec.rel_query.q_src Q))
    end.

  (* The entity loop, in the order of the given entities: the first
     refusal; None when every entity passed or the run stopped first. *)
  Fixpoint rdqv_walk (F : mp) (Q : qry) (EM EQ : list eq2) (es : list En3)
      : option refusal :=
    match es with
    | [] => None
    | e :: es' =>
        match rdqv_entity F Q EM EQ e with
        | rs_pass => rdqv_walk F Q EM EQ es'
        | rs_refuse why => Some why
        | rs_stop => None
        end
    end.

  (* `delta F Q` with the DeltaInstance checks of its entity loop.
     EM: the equations of F's target value as CQL's list holds them
     (f.dst.eqs); EQ: those of Q's source value (fr.schema().eqs, the
     same Schema for every block). *)
  Definition rel_delta_query_value_check (F : mp) (Q : qry)
      (EM EQ : list eq2) : answer :=
    if negb (rdqv_guard F Q EM EQ) then rdqv_eq_order_bad
    else
      match rdqv_walk F Q EM EQ
              (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q)) with
      | Some why => rdqv_refused why
      | None =>
          rdqv_ran
            (Spec.rel_delta_query.rel_delta_query
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y F Q)
      end.

End RelDeltaQueryValueCheck.


(* ------------------------------------------------------------------ *)
(* Statements (proofs in Proofs/rel_delta_query_value_check.v).        *)
(* All share one list of arguments and the same short names:           *)
(*   ok     the input guard        ent   one entity's step             *)
(*   ent0   the rdq_entity  run   the rel_delta_query    *)
(*   ans    the checked answer     gates the delta_gates of a    *)
(*   same   the schema test (Prop)       block's Delta                 *)
(*   blk    the block lookup       ens   the entities of Q's target    *)
(* ------------------------------------------------------------------ *)

(* The guard holds exactly when EM holds the equations of F's target
   value and EQ those of Q's source value, as sets. *)
Definition rdqv_guard_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (qf : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj ->
          Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj ->
                option E)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (EM EQ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
  let ok := rdqv_guard V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec F Q EM EQ in
  let ent := rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ in
  let ent0 := Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q in
  let run := Spec.rel_delta_query.rel_delta_query
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y F Q in
  let ans := rel_delta_query_value_check
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y qf pre post F Q EM EQ in
  let gates := fun rb b =>
    Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec F (Spec.rel_delta_query.rb_tables rb)
      (qf (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
      pre post (Spec.rel_delta_query.rb_delta rb) in
  let same := Spec.delta_inst_check.sch_eval_same
                (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ in
  let blk := Spec.rel_query.q_block_of En3_eq_dec Q in
  let ens := Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q) in
  ok = true <->
    Spec.delta_inst_check.eqs_order_ok (Spec.base_mapping.map_dst F) EM
    /\ Spec.delta_inst_check.eqs_order_ok (Spec.rel_query.q_src Q) EQ.

(* One entity, in CQL's order: no block, then the schema test, then
   Delta (with saturation and numbering), then the gates. *)
Definition rdqv_entity_cases : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (qf : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj ->
          Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj ->
                option E)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (EM EQ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
  let ok := rdqv_guard V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec F Q EM EQ in
  let ent := rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ in
  let ent0 := Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q in
  let run := Spec.rel_delta_query.rel_delta_query
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y F Q in
  let ans := rel_delta_query_value_check
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y qf pre post F Q EM EQ in
  let gates := fun rb b =>
    Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec F (Spec.rel_delta_query.rb_tables rb)
      (qf (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
      pre post (Spec.rel_delta_query.rb_delta rb) in
  let same := Spec.delta_inst_check.sch_eval_same
                (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ in
  let blk := Spec.rel_query.q_block_of En3_eq_dec Q in
  let ens := Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q) in
  forall e : En3,
    (ent e = rs_stop <->
       blk e = None
       \/ (exists b w, blk e = Some b /\ same /\ ent0 e = Spec.rel_delta_query.rdq_stop w))
    /\ (forall e' s h,
          ent e = rs_refuse (rv_wrong_schema e' s h) <->
            e' = e /\ s = Spec.base_mapping.map_src F
            /\ h = Spec.rel_query.q_src Q
            /\ (exists b, blk e = Some b) /\ ~ same)
    /\ (forall e' r,
          ent e = rs_refuse (rv_gate e' r) <->
            e' = e
            /\ (exists b rb nb,
                  blk e = Some b /\ same
                  /\ ent0 e = Spec.rel_delta_query.rdq_ok (rb, nb)
                  /\ gates rb b = r)
            /\ (forall o, r <> Spec.delta_inst_sat.dsat_ok o))
    /\ (ent e = rs_pass <->
          exists b rb nb o,
            blk e = Some b /\ same
            /\ ent0 e = Spec.rel_delta_query.rdq_ok (rb, nb)
            /\ gates rb b = Spec.delta_inst_sat.dsat_ok o).

(* The checked `delta F Q`: with the guard false it gives
   rdqv_eq_order_bad. With the guard true it refuses with why exactly
   when, walking the entities of Q's target in order, every entity
   before some entity e passed and e refused with why; otherwise it is
   the rel_delta_query's answer. *)
Definition rdqv_spec : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (qf : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj ->
          Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj ->
                option E)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (EM EQ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
  let ok := rdqv_guard V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec F Q EM EQ in
  let ent := rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ in
  let ent0 := Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q in
  let run := Spec.rel_delta_query.rel_delta_query
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y F Q in
  let ans := rel_delta_query_value_check
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y qf pre post F Q EM EQ in
  let gates := fun rb b =>
    Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec F (Spec.rel_delta_query.rb_tables rb)
      (qf (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
      pre post (Spec.rel_delta_query.rb_delta rb) in
  let same := Spec.delta_inst_check.sch_eval_same
                (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ in
  let blk := Spec.rel_query.q_block_of En3_eq_dec Q in
  let ens := Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q) in
  (ok = false -> ans = rdqv_eq_order_bad)
  /\ (ok = true ->
        (forall why,
           ans = rdqv_refused why <->
             exists es1 e es2,
               ens = es1 ++ e :: es2
               /\ (forall e', In e' es1 -> ent e' = rs_pass)
               /\ ent e = rs_refuse why)
        /\ (forall a,
              ans = rdqv_ran a <->
                a = run
                /\ ~ (exists es1 e es2 why,
                        ens = es1 ++ e :: es2
                        /\ (forall e', In e' es1 -> ent e' = rs_pass)
                        /\ ent e = rs_refuse why))).

(* When an entity stops before any refusal, the answer is the rel_delta_query's own stop, which is that entity's stop. *)
Definition rdqv_stop_agrees : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (qf : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj ->
          Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj ->
                option E)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (EM EQ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
  let ok := rdqv_guard V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec F Q EM EQ in
  let ent := rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ in
  let ent0 := Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q in
  let run := Spec.rel_delta_query.rel_delta_query
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y F Q in
  let ans := rel_delta_query_value_check
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y qf pre post F Q EM EQ in
  let gates := fun rb b =>
    Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec F (Spec.rel_delta_query.rb_tables rb)
      (qf (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
      pre post (Spec.rel_delta_query.rb_delta rb) in
  let same := Spec.delta_inst_check.sch_eval_same
                (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ in
  let blk := Spec.rel_query.q_block_of En3_eq_dec Q in
  let ens := Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q) in
  forall es1 e es2,
    ens = es1 ++ e :: es2 ->
    (forall e', In e' es1 -> ent e' = rs_pass) ->
    ent e = rs_stop ->
    exists w, ent0 e = Spec.rel_delta_query.rdq_stop w
              /\ run = Spec.rel_delta_query.rdq_stop w.
