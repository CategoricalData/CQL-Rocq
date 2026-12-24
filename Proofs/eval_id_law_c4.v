(* Interface for the last open piece of eval-id-law: coeval_id_c4, the
   fourth conjunct of Spec.eval_id_law.coeval_id_iso (the type side,
   eil_talg_iso, under up = eil_up).

   This file states coeval_id_c4 (moved here from Proofs/eval_id_law.v,
   same text) and splits it into named step propositions
   (Definition c4_<step>: Prop). The steps are NOT proved here; each is
   proved in its own file. What IS proved here is the
   assembly: coeval_id_c4 from the steps (c4_assemble, with
   c4_keeps_of, c4_fwd_of and c4_back_of for the three conjuncts that
   are split further). Nothing is admitted; no axioms.

   The steps, in the order the assembly uses them:
     c4_keeps   clause 1 (up keeps the type)
       = c4_keeps_of: c4_rename_sort, c4_hyps_syms, c4_lits
     c4_fwd     clause 2, left to right (aeq -> peq)
       = c4_fwd_of: c4_rename_sort, c4_rename_pv, c4_hyps_syms,
                    c4_hyps_eqs, c4_lits
     c4_back    clause 2, right to left (peq -> aeq)
       = c4_back_of: c4_keeps, c4_model_weak, c4_eval_up, c4_vals_up,
                     c4_lits
         c4_model_weak = c4_model_weak_of: c4_ij_eqs_weak
     c4_onto    clause 3 (up is onto), one step.

   Why c4_model_weak and not part (1) of eval_coeval_id_presents: that
   part asks ms to hold every literal of IJ's collage equations
   (ims_declares_enough IJ js ms). talg_of drops trivial instance
   equations such as "s" = "s", so a literal can be in IJ's equations
   and in neither JA's nor P's; with a typeside equation
   forall x: String. zero = one, declaring "s" makes zero = one
   provable in A, so no ms with "s" in it can give c4_back. c4_model_weak
   asks ms to hold only the literals of P's collage equations, which
   every literal P's theory gives a sort to is (with jsP). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Spec.base_collage Spec.base_diverge_guard.
From Stdlib Require Import ZArith.
From CqlCoq Require Spec.eval_coeval_id_presents Spec.base_inst_model_sound
  Spec.pi_universal Spec.pi_inst Spec.declare_monotone Spec.base_decide_sound
  Spec.base_decide_cong Spec.base_decide_free Spec.eval_coeval_pres
  Spec.eval_coeval Spec.base_saturate_correct Spec.base_sig
  Spec.base_schema_check Spec.base_instance_check Spec.sigma_check
  Proofs.declare_monotone.

(* ------------------------------------------------------------------ *)
(* The statement (moved from Proofs/eval_id_law.v, same text).         *)
(* ------------------------------------------------------------------ *)

Definition coeval_id_c4 : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    eil_talg_iso java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec Fk_eq_dec Att_eq_dec GD KD En_eq_dec
      S JA P (fun u => eil_up u).

(* ------------------------------------------------------------------ *)
(* Helpers for the statements below.                                   *)
(* ------------------------------------------------------------------ *)

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* A sort of the type algebra's theory (no entities) as a sort of P's. *)
Definition c4_srt_up {Ty En : Type} (s : Ty + Empty_set) : Ty + En :=
  match s with
  | inl ty => inl ty
  | inr e => match e with end
  end.

(* A context of the type algebra's theory as a context of P's. *)
Definition c4_ctx_up {V Ty En : Type} (c : dp_ctx V Ty Empty_set)
    : dp_ctx V Ty En :=
  map (fun p => (fst p, c4_srt_up (snd p))) c.

(* ------------------------------------------------------------------ *)
(* The four clauses (same binders and hypotheses as coeval_id_c4).     *)
(* ------------------------------------------------------------------ *)

(* Clause 1: up keeps the type. *)
Definition c4_keeps : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    let asort := eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let psort := eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P js in
    let aeq := eil_talg_provable java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
                 En_eq_dec P js in
    forall u ty, asort u = Some (inl ty) -> psort (eil_up u) = Some (inl ty).

(* Clause 2, left to right: equal in A gives provably equal in P. *)
Definition c4_fwd : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    let asort := eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let psort := eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P js in
    let aeq := eil_talg_provable java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
                 En_eq_dec P js in
    forall u w ty,
      asort u = Some (inl ty) -> asort w = Some (inl ty) ->
      aeq u w -> peq (eil_up u) (eil_up w).

(* Clause 2, right to left: provably equal in P gives equal in A. *)
Definition c4_back : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    let asort := eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let psort := eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P js in
    let aeq := eil_talg_provable java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
                 En_eq_dec P js in
    forall u w ty,
      asort u = Some (inl ty) -> asort w = Some (inl ty) ->
      peq (eil_up u) (eil_up w) -> aeq u w.

(* Clause 3: every closed term of a type in P is provably the image of a
   term of that type in A. *)
Definition c4_onto : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    let asort := eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let psort := eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P js in
    let aeq := eil_talg_provable java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S JA js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
                 En_eq_dec P js in
    forall t ty,
      psort t = Some (inl ty) ->
      exists u, asort u = Some (inl ty) /\ peq t (eil_up u).

(* ------------------------------------------------------------------ *)
(* Steps for c4_back.                                                  *)
(* ------------------------------------------------------------------ *)

(* Part (1) of eval_coeval_id_presents with a weaker condition on ms:
   ms holds jsP and the literals of P's collage equations (not those of
   IJ's). Under it, every equation provable in P's theory with jsP
   declared holds in J's model (its type side declaring ms). *)
Definition c4_model_weak : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    forall (jsP ms : list (Obj * Ty)) (c : dp_ctx V Ty En)
           (l r : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                    (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj)
           (s : Ty + En)
           (rho rho' : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk
                              Att Obj),
      incl (jsP ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
        (Spec.eval_coeval_id_presents.cip_theory P jsP) c l r ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
        (Spec.eval_coeval_id_presents.cip_theory P jsP) c l = Some s ->
      Spec.eval_coeval_id_presents.cip_vals_same V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        S JT JA ms (Spec.eval_coeval_id_presents.cip_theory P jsP) c
        rho rho' ->
      Spec.eval_coeval_id_presents.cip_holds V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        S JT JA ms s rho rho' l r.

(* Part (2) of base_inst_model_sound's inst_model_is_model with a weaker
   condition on ms: ms holds js (not the literals of I's equations),
   and the equation's own literals are in ms. Every such equation of
   I's theory (js declared) holds in the model. This is what
   Proofs/eval_coeval_id_presents_one.v's hypothesis HP2 is used for
   (lifted_case: schema and typeside equations, whose literals are in
   P's collage equations). Generic in the instance. *)
Definition c4_ij_eqs_weak : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (js ms : list (Obj * Ty)),
    Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch I) ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    sat_en_collage (inst_sch I) (inst_collage I) = run_ok Z ->
    d fuel Z = built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) (inst_collage I) T
      = ta_ok A ->
    incl js ms ->
    let th := Spec.base_inst_model_sound.ims_theory I js in
    forall (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj)
           (s : Ty + En)
           (rho rho' : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk
                              Att Obj),
      In (c, l, r) (Spec.base_decide_free.kb_eqs th) ->
      (forall p, In p (term_objs l ++ term_objs r) -> In p ms) ->
      Spec.base_decide_sound.ctx_declared th c ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th c l = Some s ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th c r = Some s ->
      Spec.base_inst_model_sound.ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        I T A js ms c rho rho' ->
      Spec.base_inst_model_sound.ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        I T A ms s rho rho' l r.

(* c4_model_weak from the IJ-side fact: Proofs/eval_coeval_id_presents_one.v
   (Section IdOne) with its Hms replaced by the weak condition (objs_dcp:
   every literal of P's declared collage is in ms) and its HP2 given by
   c4_ij_eqs_weak (the lifted equation's literals are in P's collage
   equations, hence in ms). *)
Definition c4_model_weak_of : Prop := c4_ij_eqs_weak -> c4_model_weak.

(* A closed term of the type algebra A that has a type in it evaluates,
   once lifted by up, to itself (cip_eval: inr y is the generator y of
   A, which A has since y has a sort). Generic. *)
Definition c4_eval_up : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (rho : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj)
         (u : talg_term V Ty Sym Sk Att Obj) (ty : Ty),
    eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
      Sk_eq_dec Obj_eq_dec S A js u = Some (inl ty) ->
    Spec.eval_coeval_id_presents.cip_eval En_eq_dec Fk_eq_dec Att_eq_dec
      Sk_eq_dec T A rho (@eil_up V Ty Sym Fk Att En Sk Obj u)
    = Some (inr u).

(* The accepted values of lifted terms in P are those of the terms in
   eil_talg_pres S JA (up keeps literals, and both collages have S's
   typeside's sorts). *)
Definition c4_vals_up : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    forall ts : list (talg_term V Ty Sym Sk Att Obj),
      Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts (col_sig (inst_collage P)))
        (map (@eil_up V Ty Sym Fk Att En Sk Obj) ts)
      = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (col_sig (inst_collage (eil_talg_pres S JA))))
          ts.

(* Every literal of the collage equations of eil_talg_pres S JA and of P
   is a shared value (is accepted: the well-formedness checks). *)
Definition c4_lits : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    incl (Spec.base_inst_model_sound.ims_col_values (eil_talg_pres S JA)) js
    /\ incl (Spec.base_inst_model_sound.ims_col_values P) js.

(* ------------------------------------------------------------------ *)
(* Steps for c4_keeps and c4_fwd: renaming along up.                   *)
(* ------------------------------------------------------------------ *)

(* Sorts are kept by up, between any theory thA over the type algebra's
   signature and any theory thP over P's, when the first symbol-table
   entries match: typeside symbols, labelled nulls y / inr y, literals.
   Generic. *)
Definition c4_rename_sort : Prop :=
  forall (V Ty Sym Fk Att En Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (thA : Spec.base_decide_free.kb_theory V Ty Empty_set Sym Empty_set
                  Empty_set Empty_set (talg_gen Sk Att) Obj)
         (thP : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att
                  (Spec.eval_coeval_pres.ce_gen V En)
                  (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let LA := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thA) in
    let LP := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thP) in
    let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    (forall f ss r, LA (h_sym f) = Some (ss, r) ->
       LP (h_sym f) = Some (map c4_srt_up ss, c4_srt_up r)) ->
    (forall y ss r, LA (h_sk y) = Some (ss, r) ->
       LP (h_sk (inr y)) = Some (map c4_srt_up ss, c4_srt_up r)) ->
    (forall o ty ss r, LA (h_obj o ty) = Some (ss, r) ->
       LP (h_obj o ty) = Some (map c4_srt_up ss, c4_srt_up r)) ->
    forall (c : dp_ctx V Ty Empty_set) (t : talg_term V Ty Sym Sk Att Obj)
           (s : Ty + Empty_set),
      SA c t = Some s ->
      SP (c4_ctx_up c) (@eil_up V Ty Sym Fk Att En Sk Obj t)
      = Some (c4_srt_up s).

(* Provability is kept by up, when sorts are kept, declared sorts are
   kept, and every equation of thA (well sorted, in a declared context)
   is provable in thP after up. Generic. *)
Definition c4_rename_pv : Prop :=
  forall (V Ty Sym Fk Att En Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (thA : Spec.base_decide_free.kb_theory V Ty Empty_set Sym Empty_set
                  Empty_set Empty_set (talg_gen Sk Att) Obj)
         (thP : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att
                  (Spec.eval_coeval_pres.ce_gen V En)
                  (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    let PA := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let PP := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    let up := @eil_up V Ty Sym Fk Att En Sk Obj in
    (forall c t s, SA c t = Some s ->
       SP (c4_ctx_up c) (up t) = Some (c4_srt_up s)) ->
    (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
       In (c4_srt_up s) (Spec.base_decide_free.kb_tys thP)) ->
    (forall c l r s,
       In (c, l, r) (Spec.base_decide_free.kb_eqs thA) ->
       Spec.base_decide_sound.ctx_declared thA c ->
       SA c l = Some s -> SA c r = Some s ->
       PP (c4_ctx_up c) (up l) (up r)) ->
    forall c t t', PA c t t' -> PP (c4_ctx_up c) (up t) (up t').

(* The symbol-table and sort premises of c4_rename_sort / c4_rename_pv
   for the two judgment theories of the run: thA of eil_talg_pres S JA
   and thP of P, both with js and the accepted values of the judged
   terms (ts, and up of ts) declared. Assumes the literals of
   eil_talg_pres S JA's equations are shared values (first half of
   c4_lits). *)
Definition c4_hyps_syms : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    incl (Spec.base_inst_model_sound.ims_col_values (eil_talg_pres S JA)) js ->
    forall ts : list (talg_term V Ty Sym Sk Att Obj),
    let thA := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 (eil_talg_pres S JA) js ts in
    let thP := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 P js (map (fun u => eil_up u) ts) in
    let LA := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thA) in
    let LP := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thP) in
    ((forall f ss r, LA (h_sym f) = Some (ss, r) ->
        LP (h_sym f) = Some (map c4_srt_up ss, c4_srt_up r))
     /\ (forall y ss r, LA (h_sk y) = Some (ss, r) ->
           LP (h_sk (inr y)) = Some (map c4_srt_up ss, c4_srt_up r))
     /\ (forall o ty ss r, LA (h_obj o ty) = Some (ss, r) ->
           LP (h_obj o ty) = Some (map c4_srt_up ss, c4_srt_up r)))
    /\ (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
          In (c4_srt_up s) (Spec.base_decide_free.kb_tys thP)).

(* The equation premise of c4_rename_pv for the same two theories:
   every equation of thA (typeside equations, JA's equations, o = o for
   declared values), well sorted in a declared context, is provable in
   thP after up (its lift is an equation of P, or the two sides are one
   term: ce_eq_if drops it, pv_refl). Given that sorts and declared
   sorts are kept. *)
Definition c4_hyps_eqs : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    let js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P in
    forall ts : list (talg_term V Ty Sym Sk Att Obj),
    let thA := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 (eil_talg_pres S JA) js ts in
    let thP := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 P js (map (fun u => eil_up u) ts) in
    let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    let PP := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    (forall c t s, SA c t = Some s ->
       SP (c4_ctx_up c) (eil_up t) = Some (c4_srt_up s)) ->
    (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
       In (c4_srt_up s) (Spec.base_decide_free.kb_tys thP)) ->
    forall c l r s,
      In (c, l, r) (Spec.base_decide_free.kb_eqs thA) ->
      Spec.base_decide_sound.ctx_declared thA c ->
      SA c l = Some s -> SA c r = Some s ->
      PP (c4_ctx_up c) (eil_up l) (eil_up r).

(* ------------------------------------------------------------------ *)
(* The assembly (proved).                                              *)
(* ------------------------------------------------------------------ *)

Lemma c4_assemble : c4_keeps -> c4_fwd -> c4_back -> c4_onto -> coeval_id_c4.
Proof.
  intros Hk Hf Hb Ho. unfold coeval_id_c4.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd.
  pose (S := inst_sch IJ).
  pose (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  pose (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
    Att_eq_dec).
  pose (P := Spec.eval_coeval.cv_out_pres out).
  unfold eil_talg_iso. cbv zeta.
  split; [|split].
  - exact (Hk TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd).
  - intros u w ty Hu Hw. split.
    + exact (Hf TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd u w ty Hu Hw).
    + exact (Hb TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd u w ty Hu Hw).
  - exact (Ho TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd).
Qed.

Lemma c4_keeps_of :
  c4_rename_sort -> c4_hyps_syms -> c4_lits -> c4_keeps.
Proof.
  intros HR HS HL. unfold c4_keeps.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd.
  pose (S := inst_sch IJ).
  pose (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  pose (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
    Att_eq_dec).
  pose (P := Spec.eval_coeval.cv_out_pres out).
  pose (js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P).
  intros u ty Hu.
  pose proof (HS TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd
    (proj1 (HL TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd)) [u]) as HH.
  cbv zeta in HH. destruct HH as [[H1 [H2 H3]] _].
  exact (HR V Ty Sym Fk Att En Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec En_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       (eil_talg_pres S JA) js [u])
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       P js [eil_up u])
    H1 H2 H3 [] u (inl ty) Hu).
Qed.

Lemma c4_fwd_of :
  c4_rename_sort -> c4_rename_pv -> c4_hyps_syms -> c4_hyps_eqs -> c4_lits ->
  c4_fwd.
Proof.
  intros HR HPV HS HE HL. unfold c4_fwd.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd.
  pose (S := inst_sch IJ).
  pose (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  pose (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
    Att_eq_dec).
  pose (P := Spec.eval_coeval.cv_out_pres out).
  pose (js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P).
  intros u w ty Hu Hw Ha.
  pose proof (HS TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd
    (proj1 (HL TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd)) [u; w]) as HH.
  cbv zeta in HH. destruct HH as [[H1 [H2 H3]] Ht].
  pose proof (HR V Ty Sym Fk Att En Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec En_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       (eil_talg_pres S JA) js [u; w])
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       P js [eil_up u; eil_up w])
    H1 H2 H3) as HRs.
  pose proof (HE TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd [u; w]) as HE'.
  cbv zeta in HE'. specialize (HE' HRs Ht).
  exact (HPV V Ty Sym Fk Att En Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec En_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       (eil_talg_pres S JA) js [u; w])
    (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
       P js [eil_up u; eil_up w])
    HRs Ht HE' [] u w Ha).
Qed.

Lemma c4_back_of :
  c4_keeps -> c4_model_weak -> c4_eval_up -> c4_vals_up -> c4_lits ->
  c4_back.
Proof.
  intros Hk Hm Hev Hvu HL. unfold c4_back.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd.
  pose (S := inst_sch IJ).
  pose (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  pose (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
    Att_eq_dec).
  pose (P := Spec.eval_coeval.cv_out_pres out).
  pose (js := eil_shared_values java_tys obj_test Ty_eq_dec S JA P).
  intros u w ty Hu Hw Hp.
  set (AV := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (col_sig (inst_collage (eil_talg_pres S JA))))
    [u; w]).
  set (PV := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (col_sig (inst_collage P)))
    [@eil_up V Ty Sym Fk Att En Sk Obj u; @eil_up V Ty Sym Fk Att En Sk Obj w]).
  assert (EV : PV = AV) by exact (Hvu TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd [u; w]).
  (* the sort of up u in P's theory with js and both terms' values *)
  assert (Hs : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
      (Spec.eval_coeval_id_presents.cip_theory P (js ++ PV)) [] (eil_up u)
      = Some (inl ty)).
  { pose proof Proofs.declare_monotone.declare_monotone_th_with_sort_proof as D.
    unfold Spec.declare_monotone.declare_monotone_th_with_sort in D.
    refine (D _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P js js
      [eil_up u] [eil_up u; eil_up w] [] (eil_up u) (inl ty) _
      (Hk TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd u ty Hu)).
    intros p Hin. unfold Spec.declare_monotone.dm_declared in *.
    apply in_app_iff in Hin as [Hin|Hin]; apply in_app_iff; [left; exact Hin|right].
    unfold Spec.pi_universal.pu_term_values in *.
    apply filter_In in Hin as [Hin Ha]. apply filter_In. split; [|exact Ha].
    cbn [flat_map] in *. rewrite app_nil_r in Hin. apply in_app_iff. left. exact Hin. }
  assert (Hincl : incl ((js ++ PV) ++ Spec.base_inst_model_sound.ims_col_values P)
                       (js ++ AV)).
  { intros p Hin. apply in_app_iff in Hin as [Hin|Hin].
    - rewrite <- EV. exact Hin.
    - apply in_app_iff. left. exact (proj2 (HL TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd) p Hin). }
  assert (Hvs : Spec.eval_coeval_id_presents.cip_vals_same V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      S JT JA (js ++ AV) (Spec.eval_coeval_id_presents.cip_theory P (js ++ PV))
      [] (fun _ => inl 0) (fun _ => inl 0)).
  { intros x s0 H. simpl in H. discriminate H. }
  destruct (Hm TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out
      HwfS HwfI HJ HT HA Hcv Hd (js ++ PV) (js ++ AV) [] (eil_up u) (eil_up w) (inl ty)
    (fun _ => inl 0) (fun _ => inl 0) Hincl Hp Hs Hvs) as [a [b [Ea [Eb Sab]]]].
  rewrite (Hev V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    S JA JT js (fun _ => inl 0) u ty Hu) in Ea.
  rewrite (Hev V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    S JA JT js (fun _ => inl 0) w ty Hw) in Eb.
  injection Ea as <-. injection Eb as <-.
  unfold Spec.base_inst_model_sound.ims_same in Sab. cbv beta iota in Sab.
  destruct Sab as [_ [_ Hpv]].
  exact Hpv.
Qed.

Print Assumptions c4_assemble.
Print Assumptions c4_keeps_of.
Print Assumptions c4_fwd_of.
Print Assumptions c4_back_of.
