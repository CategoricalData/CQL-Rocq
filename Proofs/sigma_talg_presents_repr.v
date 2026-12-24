(* Proofs for piece sigma-talg-presents-repr (Spec/sigma_talg_presents_repr.v).
   sigma_talg_presents_repr_proof:
     Spec.sigma_talg_presents_repr.sigma_talg_presents_repr, at the end of
     this file; Print Assumptions: Closed under the global context.
   Nothing Admitted, no axioms. Structure:
   sigma_talg_presents_repr_of_parts: _src -> _tgt -> combined.
          Six named gap Props, one per bridge fact, each stated under exactly
          the hypotheses of its side theorem:
            gap_tot_S, gap_back_S, gap_faith_S   (source, hyps of _src)
            gap_tot_T, gap_back_T, gap_faith_T   (target, hyps of _tgt)
          sigma_talg_presents_repr_src_of_gaps: gap_*_S -> _src
          sigma_talg_presents_repr_tgt_of_gaps: gap_*_T -> _tgt
          sigma_talg_presents_repr_of_gaps: all six  -> combined.
   gap_tot_S_proof, gap_tot_T_proof,
     gap_back_S_proof, gap_back_T_proof (end of this file), from the
     generic lemmas str_tot_gen (Proofs/sigma_talg_presents_repr_tot.v)
     and str_back_gen (Proofs/sigma_talg_presents_repr_back.v).
   gap_faith_S_proof, gap_faith_T_proof,
     each as forward half (ffaith_S_proof / ffaith_T_proof,
     Proofs/sigma_talg_presents_repr_ffwd2.v) plus backward half
     (fb4_faith_S_bwd / fb4_faith_T_bwd, Proofs/sigma_talg_presents_repr_fbwd4.v,
     which discharges fb2_HEQ via fb4_HEQ under sch_wf).  Then
     sigma_talg_presents_repr_proof from sigma_talg_presents_repr_of_gaps. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.sigma_talg_presents_repr Spec.sigma_types_iff.

Set Warnings "-register-all".

Lemma sigma_talg_presents_repr_of_parts :
  sigma_talg_presents_repr_src -> sigma_talg_presents_repr_tgt ->
  sigma_talg_presents_repr.
Proof.
  intros Hs Ht.
  unfold sigma_talg_presents_repr.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dv dI dJ
    M c g fuelI fuelJ TI AI o Hset Hc Hrun.
  destruct Hset as (Hw1 & Hw2 & Hmw & _ & _ & Hdi & Hdj).
  destruct Hrun as (Hsat & Htal & Hsig).
  destruct (Hs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test dI M c g fuelI TI AI Hw1 Hdi Hc Hsat Htal)
    as (a1 & a2 & a3).
  destruct (Ht V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dv dJ
    M c g fuelJ o Hw2 Hmw Hdj Hsig) as (b1 & b2 & b3).
  tauto.
Qed.

(* OPEN sub-lemma: (tot) on the source side, under the hypotheses of
   sigma_talg_presents_repr_src. *)
Definition gap_tot_S : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj),
    (* M's source is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M) ->
    (* the source decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
    (* c is an entity of M's source *)
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    (* y(c) saturated to TI *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.base_saturate.run_ok TI ->
    (* its type algebra is AI *)
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c))
      (Spec.base_collage.inst_collage
         (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c))
      TI
      = Spec.base_talg.ta_ok AI ->
    br_tot_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI.

(* OPEN sub-lemma: (back) on the source side, under the hypotheses of
   sigma_talg_presents_repr_src. *)
Definition gap_back_S : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj),
    (* M's source is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M) ->
    (* the source decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
    (* c is an entity of M's source *)
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    (* y(c) saturated to TI *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.base_saturate.run_ok TI ->
    (* its type algebra is AI *)
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c))
      (Spec.base_collage.inst_collage
         (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c))
      TI
      = Spec.base_talg.ta_ok AI ->
    br_back_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI.

(* OPEN sub-lemma: (faith) on the source side, under the hypotheses of
   sigma_talg_presents_repr_src. *)
Definition gap_faith_S : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj),
    (* M's source is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M) ->
    (* the source decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
    (* c is an entity of M's source *)
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    (* y(c) saturated to TI *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.base_saturate.run_ok TI ->
    (* its type algebra is AI *)
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c))
      (Spec.base_collage.inst_collage
         (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c))
      TI
      = Spec.base_talg.ta_ok AI ->
    br_faith_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI.

(* OPEN sub-lemma: (tot) on the target side, under the hypotheses of
   sigma_talg_presents_repr_tgt. *)
Definition gap_tot_T : Prop :=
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
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelJ : nat)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* M's target is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* the target decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    (* Sigma along M of y(c) finished with o *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv dJ fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.sigma_tables.sgt_ok o ->
    br_tot_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.

(* OPEN sub-lemma: (back) on the target side, under the hypotheses of
   sigma_talg_presents_repr_tgt. *)
Definition gap_back_T : Prop :=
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
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelJ : nat)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* M's target is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* the target decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    (* Sigma along M of y(c) finished with o *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv dJ fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.sigma_tables.sgt_ok o ->
    br_back_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.

(* OPEN sub-lemma: (faith) on the target side, under the hypotheses of
   sigma_talg_presents_repr_tgt. *)
Definition gap_faith_T : Prop :=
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
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelJ : nat)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* M's target is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* the target decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    (* Sigma along M of y(c) finished with o *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv dJ fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.sigma_tables.sgt_ok o ->
    br_faith_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.

(* The source side from its three named gaps. *)
Lemma sigma_talg_presents_repr_src_of_gaps :
  gap_tot_S -> gap_back_S -> gap_faith_S -> sigma_talg_presents_repr_src.
Proof.
  intros G1 G2 G3. unfold sigma_talg_presents_repr_src. intros.
  split; [|split]; [eapply G1 | eapply G2 | eapply G3]; eassumption.
Qed.

(* The target side from its three named gaps. *)
Lemma sigma_talg_presents_repr_tgt_of_gaps :
  gap_tot_T -> gap_back_T -> gap_faith_T -> sigma_talg_presents_repr_tgt.
Proof.
  intros G1 G2 G3. unfold sigma_talg_presents_repr_tgt. intros.
  split; [|split]; [eapply G1 | eapply G2 | eapply G3]; eassumption.
Qed.

(* The combined statement from all six gaps. *)
Lemma sigma_talg_presents_repr_of_gaps :
  gap_tot_S -> gap_back_S -> gap_faith_S ->
  gap_tot_T -> gap_back_T -> gap_faith_T -> sigma_talg_presents_repr.
Proof.
  intros. apply sigma_talg_presents_repr_of_parts;
    [apply sigma_talg_presents_repr_src_of_gaps |
     apply sigma_talg_presents_repr_tgt_of_gaps]; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* (tot) on both sides, from the generic str_tot_gen                   *)
(* (Proofs/sigma_talg_presents_repr_tot.v).                            *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate_correct Spec.sigma_tables.
From CqlCoq Require Import Proofs.sigma_pw_trans_sort
  Proofs.sigma_talg_presents_repr_tot.
From CqlCoq Require Proofs.sigma_types_commute_presents Proofs.sigma_tables
  Proofs.sigma_pres.

Lemma gap_tot_S_proof : gap_tot_S.
Proof.
  unfold gap_tot_S.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d Gd Skd Od java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc Hsat HA.
  unfold br_tot_S. intros v tau t Ht.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (map_src M)) ->
                   In e (sch_ens (map_src M))).
  { intros a e ty H. destruct Hwf as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (Hg : pres_en_term Vd Tyd Symd F1d A1d Gd Skd Od E1d
                 (repr_inst (Sk := Sk) (map_src M) g c) c
                 (@t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)).
  { unfold pres_en_term, sort_of, col_theory. cbn [kb_sort]. rewrite ks_gen.
    simpl. destruct (Gd g g) as [_|n]; [reflexivity|contradiction n; reflexivity]. }
  exact (str_tot_gen Vd Tyd Symd F1d A1d Gd Skd Od E1d (map_src M)
           (repr_inst (map_src M) g c) eq_refl
           (inst_collage (repr_inst (map_src M) g c)) TI AI HA PT Hens
           v c g Hg t (inl tau) Ht).
Qed.

Lemma gap_tot_T_proof : gap_tot_T.
Proof.
  unfold gap_tot_T.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dJ M c g fuelJ o
    Hwf Hmw Hd Hsgt.
  unfold br_tot_T. intros c2 v tau u Himg Hu.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & _ & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & _ & Hgens & _).
  assert (EG : inst_gens (sgt_out_pres o) = [(g, c2)]).
  { cbn [inst_gens repr_inst] in Hgens.
    destruct (inst_gens (sgt_out_pres o)) as [|[g' c2'] l'];
      [inversion Hgens|].
    inversion Hgens as [|a0 b0 l0 l1 Hab Hr]; subst.
    destruct Hab as [E1 E2]. cbn in E1, E2. subst g'.
    rewrite Himg in E2. injection E2 as <-.
    inversion Hr. reflexivity. }
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (map_dst M)) ->
                   In e (sch_ens (map_dst M))).
  { intros a e ty H. destruct Hwf as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (EC : col_gens (inst_collage (sgt_out_pres o)) = [(g, c2)]).
  { unfold inst_collage. cbn zeta. cbn [col_gens sch_collage].
    rewrite EG. reflexivity. }
  assert (Hg : pres_en_term Vd Tyd Symd F2d A2d Gd Skd Od E2d
                 (sgt_out_pres o) c2 (@t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g)).
  { unfold pres_en_term, sort_of, col_theory. cbn [kb_sort]. rewrite ks_gen.
    rewrite EC. simpl.
    destruct (Gd g g) as [_|n]; [reflexivity|contradiction n; reflexivity]. }
  exact (str_tot_gen Vd Tyd Symd F2d A2d Gd Skd Od E2d (map_dst M)
           (sgt_out_pres o) HJ (sgt_out_col o) (sgt_out_tables o)
           (sgt_out_talg o) HA PT Hens v c2 g Hg u (inl tau) Hu).
Qed.

From CqlCoq Require Import Proofs.sigma_talg_presents_repr_back.

Lemma gap_back_S_proof : gap_back_S.
Proof.
  unfold gap_back_S.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d Gd Skd Od java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc Hsat HA.
  unfold br_back_S. intros v tau s Hs.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  destruct (str_back_gen Vd Tyd Symd F1d A1d Gd Skd Od E1d (map_src M)
           (repr_inst (map_src M) g c) eq_refl
           (inst_collage (repr_inst (map_src M) g c)) TI AI HA eq_refl PT
           v c g eq_refl s tau Hs) as (t & _ & Ht1 & Ht2).
  exists t. split; [exact Ht1|exact Ht2].
Qed.

Lemma gap_back_T_proof : gap_back_T.
Proof.
  unfold gap_back_T.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dJ M c g fuelJ o
    Hwf Hmw Hd Hsgt.
  unfold br_back_T. intros c2 v tau w Himg Hw.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & Hsk & Hgens & _).
  assert (EG : inst_gens (sgt_out_pres o) = [(g, c2)]).
  { cbn [inst_gens repr_inst] in Hgens.
    destruct (inst_gens (sgt_out_pres o)) as [|[g' c2'] l'];
      [inversion Hgens|].
    inversion Hgens as [|a0 b0 l0 l1 Hab Hr]; subst.
    destruct Hab as [E1 E2]. cbn in E1, E2. subst g'.
    rewrite Himg in E2. injection E2 as <-.
    inversion Hr. reflexivity. }
  assert (EC : col_gens (inst_collage (sgt_out_pres o)) = [(g, c2)]).
  { unfold inst_collage. cbn zeta. cbn [col_gens sch_collage].
    rewrite EG. reflexivity. }
  assert (ES : col_sks (sgt_out_col o) = []).
  { rewrite Hcol. unfold sigma_collage. cbn [col_sks]. rewrite Hsk. reflexivity. }
  destruct (str_back_gen Vd Tyd Symd F2d A2d Gd Skd Od E2d (map_dst M)
           (sgt_out_pres o) HJ (sgt_out_col o) (sgt_out_tables o)
           (sgt_out_talg o) HA ES PT v c2 g EC w tau Hw) as (u & _ & Hu1 & Hu2).
  exists u. split; [exact Hu1|exact Hu2].
Qed.

(* ------------------------------------------------------------------ *)
(* gap_faith_S / gap_faith_T: forward halves from                      *)
(* Proofs/sigma_talg_presents_repr_ffwd2.v, backward halves from        *)
(* Proofs/sigma_talg_presents_repr_fbwd4.v; then the main theorem.      *)
(* ------------------------------------------------------------------ *)
From CqlCoq Require Proofs.sigma_talg_presents_repr_ffwd2
  Proofs.sigma_talg_presents_repr_fbwd4.

Lemma gap_faith_S_proof : gap_faith_S.
Proof.
  unfold gap_faith_S.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d Gd Skd Od java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc Hsat HA.
  unfold br_faith_S. intros v tau t t' s s' H1 H2 H3 H4. split.
  - exact (Proofs.sigma_talg_presents_repr_ffwd2.ffaith_S_proof V Ty Sym En1 Fk1
             Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d A1d Gd Skd Od
             java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc Hsat HA
             v tau t t' s s' H1 H2 H3 H4).
  - exact (Proofs.sigma_talg_presents_repr_fbwd4.fb4_faith_S_bwd Vd Tyd Symd E1d
             F1d A1d Gd Skd Od java_tys obj_test dI M c g fuelI TI AI Hwf Hd Hc
             Hsat HA v tau t t' s s' H1 H2 H3 H4).
Qed.

Lemma gap_faith_T_proof : gap_faith_T.
Proof.
  unfold gap_faith_T.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dJ M c g fuelJ o
    Hwf Hmw Hd Hsgt.
  unfold br_faith_T. intros c2 v tau u u' w w' Himg H1 H2 H3 H4. split.
  - exact (Proofs.sigma_talg_presents_repr_ffwd2.ffaith_T_proof V Ty Sym En1 Fk1
             Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d A1d E2d F2d A2d
             Gd Skd Od java_tys obj_test fk_var dv dJ M c g fuelJ o Hwf Hmw Hd
             Hsgt c2 v tau u u' w w' Himg H1 H2 H3 H4).
  - exact (Proofs.sigma_talg_presents_repr_fbwd4.fb4_faith_T_bwd Vd Tyd Symd E1d
             F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dJ M c g
             fuelJ o Hwf Hmw Hd Hsgt c2 v Himg tau u u' w w' H1 H2 H3 H4).
Qed.

Theorem sigma_talg_presents_repr_proof :
  Spec.sigma_talg_presents_repr.sigma_talg_presents_repr.
Proof.
  exact (sigma_talg_presents_repr_of_gaps gap_tot_S_proof gap_back_S_proof
           gap_faith_S_proof gap_tot_T_proof gap_back_T_proof gap_faith_T_proof).
Qed.

Print Assumptions sigma_talg_presents_repr_proof.

Theorem sigma_talg_presents_repr_src_proof :
  Spec.sigma_talg_presents_repr.sigma_talg_presents_repr_src.
Proof.
  exact (sigma_talg_presents_repr_src_of_gaps gap_tot_S_proof gap_back_S_proof
           gap_faith_S_proof).
Qed.

Theorem sigma_talg_presents_repr_tgt_proof :
  Spec.sigma_talg_presents_repr.sigma_talg_presents_repr_tgt.
Proof.
  exact (sigma_talg_presents_repr_tgt_of_gaps gap_tot_T_proof gap_back_T_proof
           gap_faith_T_proof).
Qed.

Print Assumptions sigma_talg_presents_repr_src_proof.
Print Assumptions sigma_talg_presents_repr_tgt_proof.

