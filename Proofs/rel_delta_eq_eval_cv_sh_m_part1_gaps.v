(* Gaps of piece rdec_sh_m_part1 (piece rel-delta-eq-eval): the
   four model facts the generic core (Proofs/rel_delta_eq_eval_cv_sh_m_part1_core.v,
   p1_core) needs, each with the full hypothesis list of rdec_sh_m_part1
   (copied by script from Proofs/rel_delta_eq_eval_cv_sh_iface.v). No
   proofs here. Proofs/rel_delta_eq_eval_cv_sh_m_part1.v proves
   rdec_sh_m_part1 from them. *)

From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.


From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* rdec_m1_gen: every generator of P has a value under rsh_gv, a row of v1 at its entity. *)
Definition rdec_m1_gen : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall g e, key_lookup GD g (inst_gens P) = Some e ->
      exists x, rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT g = Some x /\ rsh_car v1 e x.

(* rdec_m1_sk: every labelled null of P has a value under rsh_kv, a closed JA term of its type. *)
Definition rdec_m1_sk : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall k ty, key_lookup KD k (inst_sks P) = Some ty ->
      exists w, rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA k = Some w /\
        Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
        Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms w = Some (inl ty).

(* rdec_m1_fk: v1's foreign keys are total on the rows of their source entity and land in the target. *)
Definition rdec_m1_fk : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall k e1 e2 x,
      key_lookup Fk1_eq_dec k (Spec.base_schema.sch_fks (inst_sch P)) = Some (e1, e2) ->
      rsh_car v1 e1 x ->
      exists y, Spec.eval_id_law.eil_fk v1 x k = Some y /\ rsh_car v1 e2 y.

(* rdec_m1_att: v1's attributes are total on rows and their values have their types in ims_talg_theory T JA ms (needs every literal of F's attribute terms to be in ms). *)
Definition rdec_m1_att : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall a e ty x,
      key_lookup Att1_eq_dec a (Spec.base_schema.sch_atts (inst_sch P)) = Some (e, ty) ->
      rsh_car v1 e x ->
      exists w, Spec.eval_id_law.eil_att v1 x a = Some w /\
        Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
        Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms w = Some (inl ty).
