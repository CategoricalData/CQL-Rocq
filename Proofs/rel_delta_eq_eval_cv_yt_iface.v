(* rdec_yt_* (piece rel-delta-eq-eval): the shared y(t)
   transfer layer for the cores rdec_sh_m_where_core, rdec_sh_m_atteq_core
   and rdec_sh_n_sk_ppr. Each piece is a closed Prop; the assemblies are in
   Proofs/rel_delta_eq_eval_cv_yt_asm.v. This file states the pieces and
   proves nothing. *)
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
From CqlCoq Require Proofs.eval_id_law_c4.
Set Warnings "-register-all".
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ================================================================== *)
(* The y(t) reading. A row x' of y(t) (tables YT) names a path p0 =   *)
(* sat_repr YT x' from y(t)'s one generator tt; the Yoneda hom        *)
(* y(t) -> J sending tt to row j sends x' to the row reached by       *)
(* walking p0 from j. These helpers read terms over Delta_F(y(t))     *)
(* (rows (e, x'), nulls inr (x', a)) in the model at row j:           *)
(* exactly what rsh_gv / rsh_kv do once the block names are undone.   *)
(* ================================================================== *)

Definition yt_hrow {V Ty En2 Sym Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (j x' : nat) : option nat :=
  match sat_repr YT x' with
  | Some p0 => rsh_walk Fk2_eq_dec JT j p0
  | None => None
  end.

Definition yt_hgen {V Ty En1 En2 Sym Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (j : nat) (r : Spec.delta_inst.delta_row En1)
    : option (Spec.delta_inst.delta_row En1) :=
  let (e, x') := r in
  match yt_hrow Fk2_eq_dec JT YT j x' with
  | Some x => Some (e, x)
  | None => None
  end.

Definition yt_hsk {V Ty En2 Sym Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : talg V Ty Sym Sk Att2 Obj)
    (YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (j : nat) (p : talg_gen Empty_set Att2)
    : option (talg_term V Ty Sym Sk Att2 Obj) :=
  match p with
  | inl e => match e with end
  | inr (x', a) =>
      match yt_hrow Fk2_eq_dec JT YT j x' with
      | Some x => talg_att_value Att2_eq_dec Sk_eq_dec JA x a
      | None => None
      end
  end.

(* A closed term over Delta_F(y(t)) read in the model at row j, fks and
   atts by the delta view v1 (variables stay variables; the terms used
   here are closed). *)
Definition yt_evd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (v1 : Spec.eval_id_law.eil_view En1 Fk1 Att1
            (Spec.delta_inst.delta_row En1) (talg_term V Ty Sym Sk Att2 Obj))
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : talg V Ty Sym Sk Att2 Obj)
    (YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (j : nat)
    (s : term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
           (talg_gen Empty_set Att2) Obj)
    : option (Spec.delta_inst.delta_row En1 + talg_term V Ty Sym Sk Att2 Obj) :=
  rsh_ev (yt_hgen Fk2_eq_dec JT YT j)
    (yt_hsk Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA YT j)
    (fun k r => Spec.eval_id_law.eil_fk v1 r k)
    (fun a r => Spec.eval_id_law.eil_att v1 r a)
    (fun x => inr (t_var x)) s.

(* Y1 rdec_yt_block_where. Block inversion: a WHERE equation w of t's
   block is either a search equation sk_m = (found term s, renamed), where
   null p numbered m was found equal to s by y(t)'s question, or one of
   Delta_F(y(t))'s equations with both sides passed through cq_block_term.
   Source: unfolding to_coquery / cq_entities / cq_entity (Hq) and
   ce_block; the found term equals cq_block_term of cq_conv s (s has no
   nulls). Uses: m_where. Estimate 150-250 lines. Mechanical. *)
Definition rdec_yt_block_where : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t b w,
      In t (Spec.base_schema.sch_ens T) ->
      Spec.eval_coeval_pres.ce_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        En2_eq_dec Q t = inl b ->
      In w (Spec.rel_query.qb_where b) ->
      exists c, Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c /\
      ((exists m p ty s qY,
          In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) /\
          Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t
          = Spec.pi_coquery.cq_ok ((Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), (Spec.pi_coquery.ce_yalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), qY) /\
          Spec.pi_coquery.cq_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Fk1_eq_dec Att1_eq_dec F
          (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) qY [] (t_sk p) (Spec.pi_coquery.cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s) = d_equal /\
          ieq_lhs w = t_sk (sk_name m) /\
          Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec gen_name
          (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) (Spec.pi_coquery.ce_surj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s) = Spec.pi_coquery.cq_ok (ieq_rhs w))
       \/
       (exists e, In e (inst_eqs (Spec.delta_inst.dlo_pres (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) /\
          Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec gen_name
          (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) (Spec.pi_coquery.ce_surj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (ieq_lhs e) = Spec.pi_coquery.cq_ok (ieq_lhs w) /\
          Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec gen_name
          (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) (Spec.pi_coquery.ce_surj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (ieq_rhs e) = Spec.pi_coquery.cq_ok (ieq_rhs w))).

(* Y2 rdec_yt_block_att. Attribute-clause inversion: q_att_of Q a = r
   comes from cq_att: intoY of a(tt) in y(t), embedded, then
   cq_block_term. Source: to_coquery's cq_map over T's attributes; sch_wf T
   for one entry per attribute name. Uses: m_atteq (and p_atteq).
   Estimate 100-200 lines. Mechanical. *)
Definition rdec_yt_block_att : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t a ty r,
      In t (Spec.base_schema.sch_ens T) ->
      In (a, ty) (atts_from En2_eq_dec Att2_eq_dec T t) ->
      Spec.rel_query.q_att_of Att2_eq_dec Q a = Some r ->
      exists c s0 s, Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c /\
        Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
          Empty_set Obj Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
          Spec.base_talg.empty_set_eq_dec (Spec.pi_coquery.ce_yalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) (t_att a (t_gen tt)) = Spec.delta_inst.dl_ok s0 /\
        Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj s0 = Spec.delta_inst.dl_ok s /\
        Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec gen_name
          (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) (Spec.pi_coquery.ce_surj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          s = Spec.pi_coquery.cq_ok r.

(* Y3 rdec_yt_read. Undoing the block names: rsh_gv on the gen of row r
   (number n) is yt_hgen of r, and rsh_kv on the copy of null p (number m)
   is yt_hsk of p. Source: rsh_gv / rsh_kv, cq_index_row positions,
   gen_name / sk_name injective; rsh_gv reruns cq_prep, which is c's own
   prep (cq_entity). No NoDup needed. Uses: m_where, and inside Y6/Y8.
   Estimate 150-250 lines. Mechanical. *)
Definition rdec_yt_read : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t j c,
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      (forall r n,
         Spec.pi_coquery.cq_row_number En1 En1_eq_dec (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) r = Some n ->
         rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name dY fuelY F JT (gen_name n, j, t)
         = yt_hgen Fk2_eq_dec JT (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j r) /\
      (forall m p ty,
         In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) ->
         rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec sk_name cs JT JA (inl (sk_name m, j, t))
         = yt_hsk Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j p).

(* Y6 rdec_yt_bterm. Reading a renamed J-term: for any term s over
   Delta_F(y(t)) whose block form u = cq_block_term s has a sort once
   copied, the model value of copy(u) and the y(t) reading of s are SAME.
   Source: induction on s with mw_ev_copy and Y3; a null p read as a found
   term needs search soundness (as in Y8); t_sym needs pv_sym congruence
   with the arguments' sorts (sort_of inversion plus m_part1-style sorts
   of the yt_evd side). Uses: m_where, m_atteq. Estimate 300 lines
   (split off Y8 first). Not mechanical (sorts of the y(t) side). *)
Definition rdec_yt_bterm : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t j c s u srt rho,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec gen_name
          (Spec.delta_inst.dlo_rows (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) (Spec.pi_coquery.ce_surj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          s = Spec.pi_coquery.cq_ok u ->
      SO [] (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj j t u) = Some srt ->
      exists v v', EV rho (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj j t u) = Some v /\
        yt_evd Fk2_eq_dec Att2_eq_dec Sk_eq_dec v1 JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j s = Some v' /\ SAME srt v v'.

(* Y7 rdec_yt_do_eqs. Transfer of Delta_F(y(t))'s equations along the
   Yoneda hom tt |-> j: both sides read at j are equal in JA (at ms).
   Source: delta_inst's presentation equations (fk/att rows of y(t) and
   y(t)'s type algebra equations); walk commutation with JT's fk tables
   (rsh_walk of sat_repr of the fk row = fk of the walk); JA provability
   from y(t)'s provability (T's equations hold in J). LITERAL CATCH:
   y(t)'s equations may use literals of T that are not in ms; the SAME
   v v hypotheses keep the two ends sorted at ms, but a JA proof may pass
   through other literals (declare_conservative_inhabited needs their
   types inhabited). Uses: m_where. Estimate 300+ lines; split further
   (rows: walk commutation; types: Yoneda transfer). Not mechanical. *)
Definition rdec_yt_do_eqs : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t j c e srt v v',
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      In e (inst_eqs (Spec.delta_inst.dlo_pres (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) ->
      yt_evd Fk2_eq_dec Att2_eq_dec Sk_eq_dec v1 JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j (ieq_lhs e) = Some v ->
      yt_evd Fk2_eq_dec Att2_eq_dec Sk_eq_dec v1 JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j (ieq_rhs e) = Some v' ->
      SAME srt v v -> SAME srt v' v' -> SAME srt v v'.

(* Y8 rdec_yt_search. Search soundness: y(t)'s question said null p
   equals the search term s (d_equal), so p read at j and s read at j are
   SAME in JA. Source: answers_right of dY (Hdy) on y(t)'s collage, then
   the same Yoneda transfer as Y7 (y(t)-provable => JA-provable at the
   walked rows). Same literal catch as Y7. Uses: m_where (and Y6).
   Estimate 200-300 lines given a Y7-style transfer lemma. Not mechanical. *)
Definition rdec_yt_search : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t j c m p ty s qY srt,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) ->
      Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t
      = Spec.pi_coquery.cq_ok ((Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), (Spec.pi_coquery.ce_yalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c), qY) ->
      Spec.pi_coquery.cq_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Fk1_eq_dec Att1_eq_dec F
          (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) qY [] (t_sk p) (Spec.pi_coquery.cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s) = d_equal ->
      SO [] (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj j t (t_sk (sk_name m))) = Some srt ->
      exists w v', yt_hsk Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j p = Some w /\
        yt_evd Fk2_eq_dec Att2_eq_dec Sk_eq_dec v1 JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j (Spec.pi_coquery.cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s) = Some v' /\ SAME srt (inr w) v'.

(* Y9 rdec_yt_att_value. The attribute clause at j: the reading at j of
   embed(intoY(a(tt))) equals JA's value of a at row j (the null
   inr (j, a)). Source: intoY returns y(t)'s normal form of a(tt); the
   Yoneda transfer (Y7's lemma) sends y(t)'s talg to JA at the walk of
   tt = j; talg_att_value_spec_proof. Literal catch as in Y7. Uses:
   m_atteq (p_atteq's step (c) is the same). Estimate 200 lines given the
   Y7 transfer. Not mechanical. *)
Definition rdec_yt_att_value : Prop :=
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
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall t j a ty c s0 s y v' srt,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      In (a, ty) (atts_from En2_eq_dec Att2_eq_dec T t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
          Empty_set Obj Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
          Spec.base_talg.empty_set_eq_dec (Spec.pi_coquery.ce_yalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) (t_att a (t_gen tt)) = Spec.delta_inst.dl_ok s0 ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj s0 = Spec.delta_inst.dl_ok s ->
      talg_att_value Att2_eq_dec Sk_eq_dec JA j a = Some y ->
      yt_evd Fk2_eq_dec Att2_eq_dec Sk_eq_dec v1 JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j s = Some v' ->
      SO [] (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj y) = Some srt ->
      SAME srt v' v' -> SAME srt v' (inr y).

(* N1 rdec_yt_sk_inv. A copied null of P with a type sort is the copy
   (sk_m, j, t) of a type-sorted FROM variable of t's block, t in T, j a
   row of J at t, m numbering a null p of Delta_F(y(t)). Source: eil_pres_sort
   = sort_of over P's collage; ce_from / ce_sks (eval_coeval_pres) and the
   FROM list of cq_entity. Uses: n_sk. Estimate 150-250 lines.
   Mechanical. *)
Definition rdec_yt_sk_inv : Prop :=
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
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall (k : Spec.eval_coeval_pres.ce_gen V En2) ty,
      psort (t_sk (inl k)) = Some (inl ty) ->
      exists m j t c p,
        k = (sk_name m, j, t) /\
        In t (Spec.base_schema.sch_ens T) /\
        In j (sat_en En2_eq_dec JT t) /\
        Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c /\
        In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))).

(* N2 rdec_yt_sk_tie. The copied null is P-provably its J value: P
   proves (sk_m, j, t) = rde_up (yt_hsk j p). LARGE; finer split
   (follow-up, see the notes): N2a base: p = inr (x', a) with x' the
   identity row of y(t): ce_att_eqs plus the search WHERE equation;
   N2b fk step: cq_fk_sk's equation links null (nf(shift0 k q), a) at
   (j, t) with null (nf q, a) at (k_J j, t2); N2c Yoneda walk:
   walk_j (repr (nf q)) = walk_j q and walk_j (shift0 k q) = walk_{k_J j} q;
   N2d the null exists (talg_att_value defined at the walked row).
   Assembly: induction on the path of x'. Uses: n_sk (and p_atteq (b)).
   Estimate 1000+ lines in all. Not mechanical. *)
Definition rdec_yt_sk_tie : Prop :=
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
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall m j t c p ty,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) ->
      psort (t_sk (inl (sk_name m, j, t))) = Some (inl ty) ->
      exists w, yt_hsk Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j p = Some w /\
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P
          (t_sk (inl (sk_name m, j, t))) (Spec.rel_delta_eq_eval.rde_up w).

(* N3 rdec_yt_sk_sort. The J value of the copied null has the null's
   type in A's sort (eil_talg_sort at js). Source: talg_att_value_spec
   (the value is a null of JA of type ty'), atts_from T t gives ty' = ty
   via the block's FROM type. Uses: n_sk. Estimate 100-150 lines.
   Mechanical. *)
Definition rdec_yt_sk_sort : Prop :=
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
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    let cs := rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                gen_name sk_name dY fuelY F in
    forall m j t c p ty w,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c ->
      In (m, (p, ty)) (Spec.pi_coquery.cq_numbered (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
          (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c))) ->
      psort (t_sk (inl (sk_name m, j, t))) = Some (inl ty) ->
      yt_hsk Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) j p = Some w ->
      asort w = Some (inl ty).
