(* Piece pi-unit-check: the unit of Delta and Pi refuses an instance on
   the wrong schema.
   CQL writes the unit of Delta_F -| Pi_F at J as
   `unit_query (toCoQuery F) J` (TransExpCoEvalEvalUnit with
   Q = QueryExpDeltaCoEval F). For that Q, Q.type(G).second is
   F.type(G).second, the target schema expression of F as written
   (QueryExpDeltaCoEval.type), and the evaluated query has q.src = F's
   source schema and q.dst = F's target schema (QueryExpDeltaCoEval.eval0
   via Query.makeQuery). Two tests, in this order, before anything of the
   unit is computed:
   1. At typing (TransExpCoEvalEvalUnit.type, line 140):
        if (!Q.type(G).second.equals(I.type(G))) throw "Q has dst
        schema " + Q.type(G).second + " but instance has schema " +
        I.type(G)
      on schema EXPRESSIONS, with.equals directly, not CqlTyping.eq:
      NOTHING IS RESOLVED (a schema name is compared by its name,
      SchExpVar.equals). Here XT is F's target schema expression and XJ
      the schema expression J is written over, both as written, of the
      type Spec.sigma_check.sch_rx, compared with the Spec.sigma_check.sch_rx_same / sch_rx_sameb, F's side first (the
      receiver of equals in CQL).
   2. At evaluation, when test 1 passed (the CoEvalEvalUnitTransform
      constructor, line 129):
        if (!q.dst.equals(i.schema())) throw "Q has dst schema " +
        q.src + " but instance has schema " + i.schema()
      on schema VALUES with Schema.equals, the Spec.base_map_comp.sch_equals / sch_equalsb (equations compared as
      lists, in order: collectionEq), on map_dst M (q.dst) and the
      schema of J's presentation, inst_sch JP (i.schema()).
      ASSUMPTION ON THE CALLER: sch_eqs of map_dst M and of inst_sch JP
      are CQL's Schema.eqs collections exactly (the same equations, each
      as often, in CQL's iteration order). That is the order of the
      Schema object CQL holds: without always_reload, CQL evaluates
      schema expressions equal as expressions once and reuses the
      value, so after test 1 passes J's schema is F's target Schema
      object, and the caller must give inst_sch JP the equations of
      map_dst M, not J's written order.
   Nothing here ties XT, XJ (test 1) to M, JP (test 2); the caller
   builds all of them from the same F and J.
   When both pass, the answer is Spec.pi_unit.pi_unit on the same
   inputs, unchanged (a finished unit or pi_unit's own stop).
   Each refusal says which test refused and carries the two values the
   test compared, F's side first. Message texts are not modelled (test
   2's message prints q.src, not the q.dst it tests).
   Not here: the unit itself (pi-unit); refusals of pi and delta
   themselves (pi-check, delta rows); the general unit_query Q J for any
   query Q (eval-unit-check); resolving schema names; printing.*)

From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_typeside_check Spec.base_talg Spec.delta_inst
  Spec.base_map_comp Spec.sigma_check Spec.pi_unit.

(* ------------------------------------------------------------------ *)
(* The answers.                                                         *)
(* ------------------------------------------------------------------ *)

(* The two tests alone.
   pucr_ok                       both tests pass (CQL: accepted)
   pucr_type_refused target has  test 1 refused: F's target schema
                                 expression `target` (CQL:
                                 Q.type(G).second) is not equal to J's
                                 schema expression `has` (CQL:
                                 I.type(G)), as written
   pucr_eval_refused target has  test 2 refused: F's target schema
                                 `target` (map_dst M; CQL: q.dst) is not
                                 Schema.equals to J's schema `has`
                                 (inst_sch JP; CQL: i.schema()) *)
Inductive pi_unit_check_result
    (TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj : Type) : Type :=
| pucr_ok
| pucr_type_refused
    (target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (has    : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| pucr_eval_refused
    (target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (has    : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).

(* The unit with its two tests in front.
   puk_type_refused target has   as pucr_type_refused
   puk_eval_refused target has   as pucr_eval_refused
   puk_ran r                     both tests passed; r is pi_unit's
                                 answer (pur_ok with the unit, or pur_stop
                                 with pi_unit's reason) *)
Inductive pi_unit_checked_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
     : Type) : Type :=
| puk_type_refused
    (target : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
    (has    : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
| puk_eval_refused
    (target : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (has    : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| puk_ran
    (r : Spec.pi_unit.pi_unit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           GenJ SkJ Obj Cls
           (Spec.pi_unit.pi_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              GenJ SkJ Obj)).

#[local] Arguments pucr_ok {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj}.
#[local] Arguments pucr_type_refused
  {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj} target has.
#[local] Arguments pucr_eval_refused
  {TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj} target has.
#[local] Arguments puk_type_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  target has.
#[local] Arguments puk_eval_refused
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  target has.
#[local] Arguments puk_ran
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  r.

(* ------------------------------------------------------------------ *)
(* The two tests, then pi_unit.                                         *)
(* ------------------------------------------------------------------ *)

Section PiUnitCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. OX: schema expressions of every other form, as
     written and not resolved (a schema name, a schema value,...), the
     class being part of the value. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in pi_unit.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     S (M's source); En2, Fk2, Att2 those of T (M's target, and of J's
     schema); GenJ, SkJ the generators and labelled nulls of J; Cls the
     external classes. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type.

  (* Passed on to pi_unit.v unchanged. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).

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
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation kgen := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation decJ :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).
  Local Abbreviation decK :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 row kgen Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 row kgen Obj)).
  Local Abbreviation decY :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)).
  Local Abbreviation CRES :=
    (pi_unit_check_result TE IM OK OV NM RT OX V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation KRES :=
    (pi_unit_checked_result TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
       Fk2 Att2 GenJ SkJ Obj Cls).

  (* The two tests of unit_query (toCoQuery F) J.
       XT  F's target schema expression, as written, not resolved
           (CQL: F.type(G).second = Q.type(G).second);
       XJ  the schema expression J is written over, as written, not
           resolved (CQL: I.type(G));
       M   the mapping F (map_dst M is CQL's q.dst);
       JP  J's presentation (inst_sch JP is CQL's i.schema()).
     Test 1, then test 2; the first refusal is returned. *)
  Definition pi_unit_check (XT XJ : SRX) (M : mp) (JP : presJ) : CRES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XT XJ
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           (Spec.base_mapping.map_dst M) (Spec.base_instance.inst_sch JP)
      then pucr_ok
      else pucr_eval_refused (Spec.base_mapping.map_dst M)
             (Spec.base_instance.inst_sch JP)
    else pucr_type_refused XT XJ.

  (* The unit with its tests in front: pi_unit only when both pass,
     with dJ dK dY fuel size M JP passed to pi_unit unchanged.
     CQL: the whole program is typed (CqlTyping) before anything is
     evaluated; test 2 runs in the CoEvalEvalUnitTransform constructor
     before the unit is built. *)
  Definition pi_unit_checked (dJ : decJ) (dK : decK) (dY : decY)
      (fuel size : nat) (XT XJ : SRX) (M : mp) (JP : presJ) : KRES :=
    match pi_unit_check XT XJ M JP with
    | pucr_type_refused t h => puk_type_refused t h
    | pucr_eval_refused t h => puk_eval_refused t h
    | pucr_ok =>
        puk_ran
          (Spec.pi_unit.pi_unit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
             Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
             Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
             dJ dK dY fuel size M JP)
    end.

End PiUnitCheck.

#[local] Arguments pi_unit_check
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
  XT XJ M JP.
#[local] Arguments pi_unit_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  java_tys obj_test cls_enum
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
  dJ dK dY fuel size XT XJ M JP.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_unit_check.v). Statements only.          *)
(* Each assumes the typesides of M's source, M's target and J's schema  *)
(* well formed (base_typeside_check.v ts_wf).                           *)
(* ------------------------------------------------------------------ *)

(* pi_unit_check refuses at typing exactly when F's target schema
   expression and J's schema expression, as written, not resolved,
   differ (sch_rx_same XT XJ); otherwise it refuses at evaluation
   exactly when map_dst M and inst_sch JP are not Schema.equals
   (sch_equals); otherwise it accepts. *)
Definition pi_unit_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
         (XT XJ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch JP)) ->
    let c := @pi_unit_check TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
               Fk2 Att2 GenJ SkJ Obj
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec XT XJ M JP in
    (~ Spec.sigma_check.sch_rx_same XT XJ
     -> c = pucr_type_refused XT XJ)
    /\ (Spec.sigma_check.sch_rx_same XT XJ
        -> ~ Spec.base_map_comp.sch_equals (Spec.base_mapping.map_dst M)
               (Spec.base_instance.inst_sch JP)
        -> c = pucr_eval_refused (Spec.base_mapping.map_dst M)
                 (Spec.base_instance.inst_sch JP))
    /\ (Spec.sigma_check.sch_rx_same XT XJ
        -> Spec.base_map_comp.sch_equals (Spec.base_mapping.map_dst M)
             (Spec.base_instance.inst_sch JP)
        -> c = pucr_ok).

(* pi_unit_checked refuses exactly as pi_unit_check refuses, and when
   the check accepts its answer is pi_unit on the same inputs,
   unchanged. *)
Definition pi_unit_checked_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (XT XJ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch JP)) ->
    let c := @pi_unit_check TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
               Fk2 Att2 GenJ SkJ Obj
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec XT XJ M JP in
    let k := @pi_unit_checked TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
               Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test cls_enum
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
               SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size XT XJ M JP in
    (forall t h, c = pucr_type_refused t h -> k = puk_type_refused t h)
    /\ (forall t h, c = pucr_eval_refused t h -> k = puk_eval_refused t h)
    /\ (c = pucr_ok ->
        k = puk_ran
              (Spec.pi_unit.pi_unit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ
                 SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                 Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                 Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                 dJ dK dY fuel size M JP)).
