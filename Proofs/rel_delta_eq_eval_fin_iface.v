(* Piece rel-delta-eq-eval, target rel_delta_eval_finish: the steps.
   Plan: under the hypotheses of
   rel_delta_eval_finish both runs finish, so the iff is immediate.
     - delta side: Proofs.delta_inst_valid.delta_inst_finishes_proof, with
       W1/W2/F/A1/E2 as in Proofs/sd_tri_gap_unit_delta.v and E1 from
       rdef_step_e1 (done in the assembly).
     - eval side: given a finished delta run, every eval_fk and every
       eval_att of the eval run succeeds (rdef_step_fk_row,
       rdef_step_att_row); the rows come from rde_ev_ens; the ev_map
       glue is Proofs.rel_delta_eq_eval_fin_evmap.
   Each step is a closed Prop. None is proved here. The assembly is
   Proofs/rel_delta_eq_eval_fin_asm.v (rdef_assembly). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.rel_query
  Spec.base_term_type Spec.base_schema_check Spec.base_instance_check
  Spec.base_mapping_check Spec.delta_inst Spec.delta_inst_valid
  Spec.rel_toquery Spec.eval_inst.
From CqlCoq Require Proofs.eval_id_law.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Step E1 (delta side).                                               *)
(* ------------------------------------------------------------------ *)

(* rdef_step_e1. In plain words: every equation of the collage of a
   well-formed presentation IJ on a well-formed schema T mentions only
   variables of its own context. This is side condition (E1) of
   Spec.delta_inst_valid.delta_inst_finishes.
   Where it comes from: col_eqs (inst_collage IJ) is
     map sch_eq_to_col (sch_eqs T) ++ map ts_eq_to_col (ts_eqs (sch_ts T))
     ++ map inst_eq_to_col (inst_eqs IJ)                (base_collage.v).
   - schema equations, context [(x, inr en)]: sch_wf T clause 6 gives
     sch_eq_wf, whose sides have a sort in ([], [(x, en)]);
     Proofs.sigma_types_iff_base.only_var_of_has_sort gives only_var x,
     and col_sch_lift keeps the variables (small induction);
   - typeside equations, context ts_ctx_to_col ctx (same names): ts_wf
     (sch_wf T clause 1) gives ts_eq_wf, sides typed in (ctx, []);
     needs "has_sort D ctxt ctxe t s -> every variable of t is a key of
     ctxt or ctxe" (induction on has_sort; hs_var_ty / hs_var_en give
     maps_to) and col_ts_lift keeps variables;
   - instance equations, context []: inst_wf clause 5 gives ic_eq_wf;
     Proofs.base_instance_check.ic_has_sort_ground_proof gives
     term_has_var = false, and that gives term_vars_in [] = true (cf.
     Proofs.sd_tri_gap_unit_delta.sdg1_nvt_vars_nil).
   Estimated proof: 120-180 lines. Mechanical. *)
Definition rdef_step_e1 : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj),
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    forall ce,
      In ce (col_eqs (inst_collage IJ)) ->
      Spec.delta_inst_valid.term_vars_in V_eq_dec (ceq_ctx ce) (ceq_lhs ce) = true
      /\ Spec.delta_inst_valid.term_vars_in V_eq_dec (ceq_ctx ce) (ceq_rhs ce) = true.

(* ------------------------------------------------------------------ *)
(* Step att_ok: success twin of rde_att_val.                           *)
(* ------------------------------------------------------------------ *)

(* rdef_step_att_ok. In plain words: reading an attribute image t
   (mentioning only its variable xv) in the eval row {v -> x} succeeds,
   and its intoY is the value delta computes, whenever delta's
   evaluation tables_eval of t at x gives a value w and x has a
   representative.
   Where it comes from: Proofs.rel_delta_eq_eval_iso.rde_att_val proves
   the same equalities assuming T1X already succeeded. Prove by
   Proofs.base_term.term_induction_proof the strengthened
     forall c, TEV t x = Some c -> exists u, T1X... = ok u /\
       match c with inl y => talg_nf JT u = Some y | inr w => ITY u = ok w end
   following rde_att_val case by case (var: rde_cell_v, sat_repr from Hx,
   Hrepr; sym: the goT1/goY/goE loops; att; fk; gen/sk empty; obj).
   Estimated proof: 100-150 lines. Mechanical (copy of rde_att_val). *)
Definition rdef_step_att_ok : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (v xv : V) (e : En1) (x : nat)
         (t : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (w : talg_term V Ty Sym Sk Att2 Obj),
    (forall i u, sat_repr JT i = Some u ->
       talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some i) ->
    (exists u0, sat_repr JT x = Some u0) ->
    Spec.delta_inst_valid.only_var V_eq_dec xv t = true ->
    Spec.delta_inst_valid.tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA t x
      = Some (inr w) ->
    exists u,
      Spec.eval_inst.ev_trans1x V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
        V_eq_dec JT
        (@Proofs.eval_id_law.rowof V Ty Sym En1 Fk2 Att2 Gen Sk Obj v e x)
        (Spec.rel_toquery.tq_att_term V_eq_dec xv v t)
      = Spec.eval_inst.ev_ok u
      /\ Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
           Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA u
         = Spec.eval_inst.ev_ok w.

(* ------------------------------------------------------------------ *)
(* Step fk_row: every eval_fk of eval's run succeeds.                  *)
(* ------------------------------------------------------------------ *)

(* rdef_step_fk_row. In plain words: when delta_inst F J finished, the
   eval of toQuery F computes, at every row {v -> x} of every entity e
   of S (x a row of J at F(e)), every foreign key k of S out of e.
   Where it comes from: In k (ev_fks_from Q e) gives
   In (k, (e, e')) (sch_fks S); keys_agree (sch_wf S clause 2) turns it
   into assoc_lookup k (sch_fks S) = Some (e, e') (cf.
   Proofs.base_saturate_correct.key_first, Proofs.eval_id_law
   key_lookup_assoc); e' is in sch_ens S (sch_wf S clause 5).
   Proofs.delta_inst_valid.delta_inst_rows_proof puts ((e, x), e) in
   dlo_rows d; delta_inst_fks_proof (with k in fks_from S e) gives
   map_fk_img k = Some (q, p) and tables_path p x = Some y.
   Proofs.rel_delta_eq_eval_iso.rde_tq_ens (for e and e') and rde_tq_fks
   give the blocks and the clause; rde_eval_fk then gives
   eval_fk... = ok (rowof v e' y). This is the fk branch of
   rel_delta_eval_iso_proof without the view.
   Estimated proof: 50-90 lines. Mechanical. *)
Definition rdef_step_fk_row : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (v : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (d : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         ens atts fks (e : En1) (en2 : En2) (x : nat) (k : Fk1),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.rel_toquery.tq_ens En1_eq_dec v F (Spec.base_schema.sch_ens S) = inl ens ->
    Spec.rel_toquery.tq_fks Fk1_eq_dec v F (Spec.base_schema.sch_fks S) = inl fks ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok d ->
    In e (Spec.base_schema.sch_ens S) ->
    Spec.base_mapping.map_en_img En1_eq_dec F e = Some en2 ->
    In x (sat_en En2_eq_dec JT en2) ->
    In k (Spec.eval_inst.ev_fks_from V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Obj
            En1_eq_dec (Spec.rel_query.Build_query T S ens atts fks) e) ->
    exists y,
      Spec.eval_inst.eval_fk V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
        V_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec Fk1_eq_dec Sk_eq_dec
        (Spec.rel_query.Build_query T S ens atts fks) JT JA k
        (@Proofs.eval_id_law.rowof V Ty Sym En1 Fk2 Att2 Gen Sk Obj v e x)
      = Spec.eval_inst.ev_ok y.

(* ------------------------------------------------------------------ *)
(* Step att_row: every eval_att of eval's run succeeds.                *)
(* ------------------------------------------------------------------ *)

(* rdef_step_att_row. In plain words: when delta_inst F J finished (J
   the saturation of IJ with type algebra JA), the eval of toQuery F
   computes, at every row {v -> x} of every entity e of S, every
   attribute a of S out of e. Stated assuming rdef_step_att_ok, so the
   two can be proved in parallel.
   Where it comes from: In a (ev_atts_from Q e) gives In (a, (e, ty))
   (sch_atts S) and, by keys_agree (sch_wf S clause 3), assoc_lookup a
   (sch_atts S) = Some (e, ty) (Proofs.delta_inst_valid.atts_from_of_key
   needs key_lookup form). delta_inst_rows_proof, then
   delta_inst_atts_proof (sc:= T, C:= inst_collage IJ, Hsat rewritten
   with inst_sch IJ = T as in rel_delta_eval_iso_proof) give img, w with
   map_att_img a = Some img and tables_eval (ai_term img) x = Some (inr w).
   rde_tq_atts gives the query's term tq_att_term (ai_var img) v
   (ai_term img). only_var: from map_wf clause 6 as HOV in
   rel_delta_eval_iso_proof. Representatives: Hrepr from
   Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof; sat_repr JT x from
   Proofs.sat_repr_total.sat_repr_total_proof. Then rdef_step_att_ok;
   unfold eval_att (q_att_of, the lookup of a in sch_atts S succeeds).
   Estimated proof: 60-100 lines. Mechanical. *)
Definition rdef_step_att_row : Prop :=
  rdef_step_att_ok ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (fk_var v : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (d : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         ens atts fks (e : En1) (en2 : En2) (x : nat) (a : Att1),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    inst_sch IJ = T ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    Spec.rel_toquery.tq_atts V_eq_dec Att1_eq_dec v F (Spec.base_schema.sch_atts S)
      = inl atts ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok d ->
    In e (Spec.base_schema.sch_ens S) ->
    Spec.base_mapping.map_en_img En1_eq_dec F e = Some en2 ->
    In x (sat_en En2_eq_dec JT en2) ->
    In a (Spec.eval_inst.ev_atts_from V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Obj
            En1_eq_dec (Spec.rel_query.Build_query T S ens atts fks) e) ->
    exists w,
      Spec.eval_inst.eval_att V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
        V_eq_dec Fk2_eq_dec Att2_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.rel_query.Build_query T S ens atts fks) JT JA a
        (@Proofs.eval_id_law.rowof V Ty Sym En1 Fk2 Att2 Gen Sk Obj v e x)
      = Spec.eval_inst.ev_ok w.
