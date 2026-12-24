(* Piece sd-valid: a split of the open gap
   Proofs.sd_valid_gaps.sdv_gap_unit_resp (conjunct (1) of sd_unit_valid: the
   unit I -> delta_M(sigma_M(I)) carries every equation of I to an equation
   provable in delta_M(sigma_M(I)) with pu_eq_with... [] ).

   Shape. For an equation e: lhs = rhs of I, inst_wf gives one sort s of
   both sides over ic_decls I (ic_has_sort).
   - s = s_en en (entity): G4' (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof)
     on each side gives w1 ~ t_gen (en, x1), w2 ~ t_gen (en, x2) by
     pres_provable in K; step EN_NF gives x1 = x2; pv_symm / pv_trans give
     pres_provable K w1 w2; Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain
     gives pu_eq_with K [] w1 w2. No literal is involved (pres_provable has
     none declared), so ent_conserv_lits is not needed here.
   - s = s_ty ty (type): G5L' (Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w_proof)
     on each side gives pu_eq_with K [] w1 c1 and pu_eq_with K [] w2 c2 with
     ci = dt_convert vi, vi = delta_intoY of M(side). Step TY_MID gives
     pu_eq_with K [] c1 c2. The three facts are lifted
     (Proofs.declare_monotone.declare_monotone_th_with_provable_proof) into
     the one theory pu_th_with K [] [w1; w2; c1; c2] and chained there.
     Getting back to js = [] (the theory of [w1; w2] alone): step TY_COVER
     says every value c1, c2 declare is already a value of K's own
     equations or of w1, w2; step DROP says that declaring such values again
     changes no provable equation. (Dropping values in general is false:
     Examples/pi_decider_to_eqI_declare.v; that is why TY_COVER is a
     separate, unit-specific step.)

   Here: the step Props (sdvur_step_*; no proofs), and the proved assembly
   sdvur_assembly. K = dlo_pres (sdu_out_delta o), T = sdu_out_trans o,
   J / A = the tables / type algebra of sdu_out_sigma o. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_instance Spec.base_instance_check
  Spec.base_collage Spec.base_saturate_correct Spec.base_translate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.sigma_tables Spec.delta_inst Spec.delta_trans Spec.sd_unit
  Spec.sd_valid Spec.map_respects_lits Spec.pi_universal Spec.pi_inst
  Spec.declare_monotone Spec.sd_natural Spec.base_diverge_guard
  Spec.base_mapping Spec.base_sig.
From CqlCoq Require Proofs.sd_valid_gaps Proofs.sd_valid_unit
  Proofs.sd_nat_lits_gaps Proofs.sd_nat_lits_g5 Proofs.sd_nat_lits_bridge
  Proofs.declare_monotone Proofs.pu_eq_with_trans.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Generic steps (about one instance presentation P).                  *)
(* ------------------------------------------------------------------ *)

(* EN_SORT. A ground term of entity sort en over ic_decls P has the sort
   inr en in P's plain collage theory (pres_en_term).
   Use: Proofs.pi_values_complete_lemmas.pvc_hs_so with J:= [] (then
   pi_dec_collage P [] is inst_collage P by `destruct J; reflexivity`), and
   pvc_en_no_objs (an entity term holds no external value, so the side
   condition on term_objs is vacuous); pvc_unsort (s_en en) = inr en.
   Estimate: 15-30 lines. *)
Definition sdvur_step_en_sort : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (en : En),
    Spec.base_instance_check.ic_has_sort java_tys obj_test P t
      (Spec.base_term_type.s_en en) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P en t.

(* TY_SORT. A ground term of type ty over ic_decls P has the sort inl ty
   with its own accepted values declared (pu_sort_with P [] t).
   Use: pvc_hs_so with J:= pu_term_values... [t] (the declared list of
   pu_th_with P [] [t]); the side condition: every (o, ty') in term_objs t
   is accepted (the hs_obj case of has_sort gives the java_tys class and
   obj_test ok; the type is a typeside sort, which is
   sig_sorts (col_sig (inst_collage P))), so it is in J (filter_In,
   in_flat_map), then Proofs.pi_values_complete_lemmas.pvc_pdc_objs.
   Estimate: 60-120 lines (an induction over has_sort for the
   "every value is accepted" part). *)
Definition sdvur_step_ty_sort : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (ty : Ty),
    Spec.base_instance_check.inst_wf java_tys obj_test P ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test P t
      (Spec.base_term_type.s_ty ty) ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] t = Some (inl ty).

(* DROP. Declaring again values that are already declared changes no
   provable equation: if every value the extra terms ms declare is a value
   of P's own collage equations (so col_to_kb already lists it,
   kb_obj_entries) or a value of u, v, then u = v provable in the theory of
   (u:: v:: ms) is pu_eq_with P [] u v.
   Use: the symbol tables of the two theories give the same lookups
   (Proofs.pi_values_complete_lemmas.pvc_lk_obj_found and the swc_lk_*
   lemmas of Proofs.sort_with_check_agree, as in pvc_col_le_th); then a
   copy of pvc_pv_mono (Proofs.pi_values_complete_lemmas) whose pv_ax case
   also accepts an added equation  [] |- o = o  (pi_inst.pi_declare) by
   pv_refl, o having the sort inl ty in the smaller theory. Also needed:
   pu_term_values (u:: v:: ms) = pu_term_values [u; v] ++
   pu_term_values ms (filter_app, flat_map_app).
   Estimate: 150-250 lines. *)
Definition sdvur_step_drop : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (ms : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)),
    (forall p,
       In p (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
               P [] ms) ->
       In p (flat_map (fun q => Spec.base_collage.term_objs
                                  (Spec.base_collage.ceq_lhs q)
                                ++ Spec.base_collage.term_objs
                                     (Spec.base_collage.ceq_rhs q))
               (Spec.base_collage.col_eqs
                  (Spec.base_collage.inst_collage P)))
       \/ In p (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
                  P [] [u; v])) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P []
         (u :: v :: ms))
      [] u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] u v.

(* ------------------------------------------------------------------ *)
(* Unit-specific steps (hypotheses: those of sdv_gap_unit_resp, and an  *)
(* equation e of I).                                                   *)
(* ------------------------------------------------------------------ *)

(* EN_NF. Sigma's tables agree on both sides of an entity-sorted equation
   of I: the rows talg_nf gives M(lhs) and M(rhs) are the same.
   Use: Proofs.sigma_pres (sigma_eqs_fwd: e translated along M is an
   equation of sigma's presentation), Proofs.sigma_sat_presents
   (sigma_sat_presents_proof: the saturated tables present sigma's
   collage, so provably equal entity terms get one row); the entity sort
   of M(lhs) over sigma's collage as in the setup of
   Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof (sdng4_ helpers);
   sdvu_core (Proofs.sd_valid_unit) for the run's pieces.
   Estimate: 150-300 lines. *)
Definition sdvur_step_en_nf : Prop :=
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
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (e : Spec.base_instance.inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    In e (Spec.base_instance.inst_eqs I) ->
  forall (en : En1) (t1 t2 : _)
         (x1 x2 : _),
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_lhs e) (Spec.base_term_type.s_en en) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_rhs e) (Spec.base_term_type.s_en en) ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_lhs e) = Spec.base_translate.tr_ok t1 ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_rhs e) = Spec.base_translate.tr_ok t2 ->
    Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t1
      = Some x1 ->
    Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t2
      = Some x2 ->
    x1 = x2.

(* TY_MID. For a type-sorted equation of I, the values delta_intoY gives
   M(lhs) and M(rhs) in sigma's type algebra, read as terms of K
   (dt_convert), are provably equal in K with their own values declared.
   Use: sigma_eqs_fwd (Proofs.sigma_pres): M(lhs) = M(rhs) is provable in
   sigma's presentation; the type algebra presents its type side
   (Proofs.sigma_talg_presents_repr_ lemmas, Proofs.sigma_types_iff_ lemmas); the type
   algebra's equations are equations of K (delta_inst's type-algebra
   equations, cf. sdes_cls / sdes_talg_case in
   Proofs.sd_valid_delta_eqs_sorted, Proofs.sd_valid_deqs_talg).
   Caution: literals. The proof in the type algebra may pass through
   values that c1, c2 do not hold; those must be values of K's equations
   (kb_obj_entries), else the statement may need js <> [].
   A natural split: sigma-provable -> talg-provable of intoY values;
   talg-provable -> K-provable of dt_convert.
   This step is not proved in this folder. *)
Definition sdvur_step_ty_mid : Prop :=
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
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (e : Spec.base_instance.inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    In e (Spec.base_instance.inst_eqs I) ->
  forall (ty : Ty) (t1 t2 : _)
         (v1 v2 : _),
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_lhs e) (Spec.base_term_type.s_ty ty) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_rhs e) (Spec.base_term_type.s_ty ty) ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_lhs e) = Spec.base_translate.tr_ok t1 ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_rhs e) = Spec.base_translate.tr_ok t2 ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t1
      = Spec.delta_inst.dl_ok v1 ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t2
      = Spec.delta_inst.dl_ok v2 ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
      En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) []
      (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1)
      (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2).

(* TY_COVER. Every accepted value of c1 = dt_convert v1 or c2 =
   dt_convert v2 is a value of K's own equations or of the images w1, w2
   of the two sides.
   Use: a value of vi comes from lhs/rhs (then it is in wi: tf_apply keeps
   t_obj) or from M's attribute / symbol images (then it is in K's
   attribute equations att(gen r) = dt_convert(attY value) for a row r of
   the attribute's entity; Proofs.sd_valid_deqs_att, delta_inst's
   attribute equations) or from the type algebra's equations (in K's
   type-algebra equations). Needs a lemma "term_objs (delta_intoY t) is
   inside term_objs t ++ values of the type algebra's equations and of
   M's images"; delta_intoY recurses through delta_reprT on attributes.
   RISK: this is where a literal counterexample would live (a value of M's
   attribute image at an entity with no row in K, or a value dropped by
   the type algebra's equations). If false, restate as: TY_MID with
   js = values of K and of w1, w2 (and no TY_COVER).
   Estimate: 200-350 lines. *)
Definition sdvur_step_ty_cover : Prop :=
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
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (e : Spec.base_instance.inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    In e (Spec.base_instance.inst_eqs I) ->
  forall (ty : Ty) (t1 t2 : _)
         (v1 v2 : _)
         (w1 w2 : _),
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_lhs e) (Spec.base_term_type.s_ty ty) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test I
      (Spec.base_instance.ieq_rhs e) (Spec.base_term_type.s_ty ty) ->
    Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
      (Spec.sd_unit.sdu_out_trans o) (Spec.base_instance.ieq_lhs e) = inl w1 ->
    Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
      (Spec.sd_unit.sdu_out_trans o) (Spec.base_instance.ieq_rhs e) = inl w2 ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_lhs e) = Spec.base_translate.tr_ok t1 ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (Spec.base_instance.ieq_rhs e) = Spec.base_translate.tr_ok t2 ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t1
      = Spec.delta_inst.dl_ok v1 ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o)) t2
      = Spec.delta_inst.dl_ok v2 ->
    forall p,
      In p (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
              (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) []
              [Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1;
               Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2]) ->
      In p (flat_map (fun q => Spec.base_collage.term_objs
                                 (Spec.base_collage.ceq_lhs q)
                               ++ Spec.base_collage.term_objs
                                    (Spec.base_collage.ceq_rhs q))
              (Spec.base_collage.col_eqs
                 (Spec.base_collage.inst_collage
                    (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)))))
      \/ In p (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
                 (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) []
                 [w1; w2]).

(* ------------------------------------------------------------------ *)
(* Proved here: lifting a pu_eq_with fact to a larger term list.       *)
(* ------------------------------------------------------------------ *)

Lemma sdvur_lift {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd   : forall x y : V,   {x = y} + {x <> y})
    (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd  : forall x y : Sk,  {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End  : forall x y : En,  {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
    (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] u v ->
  In u ts -> In v ts ->
  Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (Spec.pi_universal.pu_th_with java_tys obj_test Tyd P [] ts) [] u v.
Proof.
  intros H Hu Hv.
  refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd Gend
            Skd Objd End P [] [] [u; v] ts [] u v _ H).
  apply Proofs.pu_eq_with_trans.dm_declared_incl_ts.
  intros t Ht. simpl in Ht. destruct Ht as [<- | [<- | []]]; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma sdvur_assembly :
  sdvur_step_en_sort -> sdvur_step_ty_sort -> sdvur_step_drop ->
  sdvur_step_en_nf -> sdvur_step_ty_mid -> sdvur_step_ty_cover ->
  Proofs.sd_valid_gaps.sdv_gap_unit_resp.
Proof.
  intros SEN STY SDROP SNF SMID SCOV.
  unfold Proofs.sd_valid_gaps.sdv_gap_unit_resp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o Hmok Hresp HsI Hiwf Hdec Hsdu.
  destruct (Proofs.sd_valid_unit.sdvu_core V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I o Hmok HsI Hiwf Hdec Hsdu)
    as (Hsrc & _).
  unfold Spec.base_transform_check.tf_respects_eqs.
  rewrite Hsrc.
  intros e He.
  destruct (proj2 (proj2 (proj2 (proj2 Hiwf))) e He) as [s [Hls Hrs]].
  destruct s as [ty | en].
  - (* type-sorted equation *)
    pose proof (STY _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fk1d
                  Att1d Gend Skd Objd En1d I _ ty Hiwf Hls) as Hsl.
    pose proof (STY _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fk1d
                  Att1d Gend Skd Objd En1d I _ ty Hiwf Hrs) as Hsr.
    destruct (Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w_proof V Ty Sym En1
                Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o ty _
                Hmok Hresp (conj HsI Hiwf) Hdec Hsdu Hsl)
      as (w1 & t1 & v1 & Hw1 & Ht1 & Hv1 & Hq1).
    destruct (Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w_proof V Ty Sym En1
                Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o ty _
                Hmok Hresp (conj HsI Hiwf) Hdec Hsdu Hsr)
      as (w2 & t2 & v2 & Hw2 & Ht2 & Hv2 & Hq2).
    pose proof (SMID V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                  java_tys obj_test fk_var dv d fuel M I o e
                  Hmok Hresp HsI Hiwf Hdec Hsdu He
                  ty t1 t2 v1 v2 Hls Hrs Ht1 Ht2 Hv1 Hv2) as Hm.
    pose proof (SCOV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                  java_tys obj_test fk_var dv d fuel M I o e
                  Hmok Hresp HsI Hiwf Hdec Hsdu He
                  ty t1 t2 v1 v2 w1 w2 Hls Hrs Hw1 Hw2 Ht1 Ht2 Hv1 Hv2) as Hc.
    exists w1, w2. split; [split; assumption |].
    apply (SDROP _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fk1d
             Att1d (Spec.delta_inst.delta_row_eq_dec En1d)
             (Spec.base_talg.talg_gen_eq_dec Att2d Skd) Objd En1d
             (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) w1 w2
             [Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1;
              Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2]
             Hc).
    eapply Spec.base_decide_sound.pv_trans.
    { eapply sdvur_lift; [exact Hq1 | simpl; tauto | simpl; tauto]. }
    eapply Spec.base_decide_sound.pv_trans.
    { eapply sdvur_lift; [exact Hm | simpl; tauto | simpl; tauto]. }
    apply Spec.base_decide_sound.pv_symm.
    eapply sdvur_lift; [exact Hq2 | simpl; tauto | simpl; tauto].
  - (* entity-sorted equation *)
    pose proof (SEN _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fk1d
                  Att1d Gend Skd Objd En1d I _ en Hls) as Hel.
    pose proof (SEN _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fk1d
                  Att1d Gend Skd Objd En1d I _ en Hrs) as Her.
    destruct (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof V Ty Sym En1
                Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o en _
                Hmok (conj HsI Hiwf) Hdec Hsdu Hel)
      as (w1 & t1 & x1 & Hw1 & Ht1 & Hx1 & Hp1).
    destruct (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof V Ty Sym En1
                Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o en _
                Hmok (conj HsI Hiwf) Hdec Hsdu Her)
      as (w2 & t2 & x2 & Hw2 & Ht2 & Hx2 & Hp2).
    pose proof (SNF V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                  java_tys obj_test fk_var dv d fuel M I o e
                  Hmok Hresp HsI Hiwf Hdec Hsdu He
                  en t1 t2 x1 x2 Hls Hrs Ht1 Ht2 Hx1 Hx2) as Hx.
    subst x2.
    exists w1, w2. split; [split; assumption |].
    apply Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain.
    unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; [exact Hp1 |].
    apply Spec.base_decide_sound.pv_symm. exact Hp2.
Qed.

Print Assumptions sdvur_assembly.
