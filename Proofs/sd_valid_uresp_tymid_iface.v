(* Piece sd-valid: a split of
   Proofs.sd_valid_uresp_iface.sdvur_step_ty_mid.

   ty_mid: for a type-sorted equation e of I, with t1, t2 the translations
   of its sides along M and v1, v2 their values in sigma's type algebra
   (delta_intoY), c1 = dt_convert v1 and c2 = dt_convert v2 are equal in
   K = dlo_pres (sdu_out_delta o), with js = [].

   The route is shorter than a proof in sigma's theory. It needs no
   model argument and no talg_equal (whose "exists l" of declared values
   is too weak: in an empty type it proves c = d from
   forall x. g x = c and forall x. g x = d, where K need not):
     1. TALG: v1 = v2, or (v1, v2) or (v2, v1) is an equation of sigma's
        type algebra. Reason: M(e) is a ground equation of sigma's
        presentation (sigma_eqs_fwd); talg_of keeps every ground
        type-sorted equation of the collage, translated by trans_x
        (base_talg.talg_col_eqs / trans_eq); and delta_intoY agrees with
        trans_x where it succeeds.
     2. EMBED: each type-algebra equation (a, b) of sigma's talg becomes an
        equation dt_convert a = dt_convert b of K (delta_inst puts
        delta_eq_if (delta_embed a) (delta_embed b) into K's equations;
        delta_embed is dt_convert on terms with no variables), or the two
        sides are the same term.
     3. SORT: c1 and c2 have the sort inl ty in pu_th_with K [] [c1; c2].
     4. AX (proved here, sdvur_tm_ax): an equation of K is a kb equation
        of every pu_th_with K js ts.
   Then pv_refl / pv_ax / pv_symm give ty_mid.
   No literal question arises: pv_ax uses K's own equation, and SORT is
   read in the theory that declares c1's and c2's own values. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_decide_free Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_saturate_correct
  Spec.base_translate Spec.base_talg Spec.sigma_tables Spec.delta_inst
  Spec.delta_trans Spec.sd_unit Spec.sd_valid Spec.map_respects_lits
  Spec.pi_universal Spec.pi_inst Spec.base_diverge_guard Spec.base_mapping.
From CqlCoq Require Proofs.sd_valid_uresp_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* TALG (unit). The values of the two sides in sigma's type algebra are
   equal or form one of its equations (either way round).
   Use: Proofs.sigma_pres (sigma_eqs_fwd: M(e) is an equation of sigma's
   presentation, with the empty context); the equation is ground and its
   left side has a type (has_type_type = Some true, from the sort of t1:
   map_trans keeps sorts, Proofs.map_trans_respects_tables /
   sigma_pw_trans_sort); talg_col_eqs (base_talg.v) then holds trans_eq of
   it, provided sigma's talg is talg_of of sigma's presentation collage
   (Spec.sigma_tables: check how sgt_out_talg is built, and that
   talg_reduction = 0 there). A small lemma: delta_intoY A J t = dl_ok v
   -> trans_x J t = ta_ok v (both send t_att a arg to the generator
   (talg_nf arg, a) and t_sk s to inl s; delta_intoY only adds
   membership checks), about 60-100 lines by term induction.
   Estimate: 200-300 lines in all; if it runs long, split off the
   intoY/trans_x lemma as its own step.
   Worry: if sigma_eqs_fwd gives the translated equation only up to a
   rewriting (for example another variable for fk_var), or if trans_eq
   drops the pair, this step is false as written; the conclusion is
   already symmetric for a reoriented pair. *)
Definition sdvur_tm_step_talg : Prop :=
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
    v1 = v2
    \/ In (v1, v2) (Spec.base_talg.talg_eqs (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o)))
    \/ In (v2, v1) (Spec.base_talg.talg_eqs (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))).

(* EMBED (unit). Each equation (a, b) of sigma's type algebra is, after
   dt_convert, an equation of K, or its two sides become the same term.
   Use: the definition of delta_inst (Spec/delta_inst.v): K's equations
   are gen_eqs ++ row_eqs ++ concat talg_eqs1 ++ concat sk_eqs, with
   talg_eqs1 the dl_map of delta_eq_if (delta_embed a) (delta_embed b)
   over talg_eqs A; the run finished, so each delta_embed succeeded
   (dl_map ok gives ok on each member: a short induction), and
   delta_embed y = dl_ok y' -> y' = dt_convert y (term induction, about
   40 lines). Needs: sdu_out_delta o is that delta_inst run with A =
   sgt_out_talg (sdu_out_sigma o) (unfold sd_unit, as sdvu_core in
   Proofs/sd_valid_unit.v does).
   Estimate: 120-200 lines. *)
Definition sdvur_tm_step_embed : Prop :=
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
  forall (a b : _),
    In (a, b) (Spec.base_talg.talg_eqs (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))) ->
    Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj a
      = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj b
    \/ exists q, In q (Spec.base_instance.inst_eqs (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)))
         /\ Spec.base_instance.ieq_lhs q
              = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj a
         /\ Spec.base_instance.ieq_rhs q
              = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj b.

(* SORT (unit). c1 and c2 have the sort inl ty in the theory of K with
   their own accepted values declared.
   Use: v1 and v2 have the type ty in sigma's type algebra (their
   generators are in talg_sks, which delta_intoY checks; symbols are
   typed by the typeside; Proofs/talg_nf_sorts.v, Proofs/sd_valid_deqs_talg.v
   sdt_ty_of_tx); K's labelled nulls are talg_sks of the same algebra
   (delta_inst: Build_inst_pres... (talg_sks A)...); K's typeside is
   M's target typeside; dt_convert keeps the shape; a value of ci is
   declared by pu_term_values when accepted (inst_wf of I for values the
   translation keeps from I; map_respects_lits for values of M's
   attribute images).
   Alternative: take the sorts from G5L' (sdnl_gap_unit_ty_w_proof gives
   pu_eq_with K [] wi ci, so provable_well_sorted gives the sort of ci
   in pu_th_with K [] [wi; ci]) and move it to [c1; c2]; that needs
   dropping wi's values, so it is not easier.
   Worry: a value of ci that is not accepted (obj_test fails) is not
   declared, and then ci has no sort; check that inst_wf and
   map_respects_lits rule that out.
   Estimate: 150-250 lines. *)
Definition sdvur_tm_step_sort : Prop :=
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
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) []
         [(Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1);
          (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2)])
      [] (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1) = Some (inl ty)
    /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) []
         [(Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v1);
          (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2)])
      [] (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v2) = Some (inl ty).

(* ------------------------------------------------------------------ *)
(* AX, proved: an equation of P is a kb equation of pu_th_with P js ts. *)
(* ------------------------------------------------------------------ *)

Lemma sdvur_tm_ax {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
    (q : Spec.base_instance.inst_eq V Ty Sym Fk Att Gen Sk Obj) :
  In q (Spec.base_instance.inst_eqs P) ->
  In ([], Spec.base_instance.ieq_lhs q, Spec.base_instance.ieq_rhs q)
     (Spec.base_decide_free.kb_eqs
        (Spec.pi_universal.pu_th_with java_tys obj_test Tyd P js ts)).
Proof.
  intros Hq.
  assert (Hc : In (Spec.base_collage.inst_eq_to_col q)
                  (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P))).
  { unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_eqs].
    apply in_or_app. right. apply in_map. exact Hq. }
  apply (in_map Spec.base_collage.col_eq_to_kb) in Hc.
  unfold Spec.pi_universal.pu_th_with, Spec.base_saturate_correct.col_theory,
    Spec.base_collage.col_to_kb, Spec.pi_inst.pi_dec_collage.
  cbn [Spec.base_decide_free.kb_eqs].
  match goal with
  | |- context [match ?J with [] => _ | _ :: _ => _ end] => destruct J
  end.
  - exact Hc.
  - unfold Spec.pi_inst.pi_declare. cbn [Spec.base_collage.col_eqs].
    rewrite map_app. apply in_or_app. left. exact Hc.
Qed.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma sdvur_ty_mid_of_steps :
  sdvur_tm_step_talg -> sdvur_tm_step_embed -> sdvur_tm_step_sort ->
  Proofs.sd_valid_uresp_iface.sdvur_step_ty_mid.
Proof.
  intros STALG SEMB SSORT.
  unfold Proofs.sd_valid_uresp_iface.sdvur_step_ty_mid.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o e
    Hmok Hresp HsI Hiwf Hdec Hsdu He ty t1 t2 v1 v2 Hls Hrs Ht1 Ht2 Hv1 Hv2.
  destruct (SSORT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I o e
              Hmok Hresp HsI Hiwf Hdec Hsdu He ty t1 t2 v1 v2
              Hls Hrs Ht1 Ht2 Hv1 Hv2) as [Hs1 Hs2].
  unfold Spec.pi_universal.pu_eq_with.
  destruct (STALG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I o e
              Hmok Hresp HsI Hiwf Hdec Hsdu He ty t1 t2 v1 v2
              Hls Hrs Ht1 Ht2 Hv1 Hv2) as [Heq | [Hin | Hin]].
  - subst v2.
    eapply Spec.base_decide_sound.pv_refl; [intros x s0 [] | exact Hs1].
  - destruct (SEMB V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o e
                Hmok Hresp HsI Hiwf Hdec Hsdu He v1 v2 Hin)
      as [Hc | (q & Hq & Hql & Hqr)].
    + rewrite Hc in Hs2 |- *.
      eapply Spec.base_decide_sound.pv_refl; [intros x s0 [] | exact Hs2].
    + eapply Spec.base_decide_sound.pv_ax;
        [| intros x s0 [] | exact Hs1 | exact Hs2].
      rewrite <- Hql, <- Hqr. apply sdvur_tm_ax. exact Hq.
  - destruct (SEMB V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o e
                Hmok Hresp HsI Hiwf Hdec Hsdu He v2 v1 Hin)
      as [Hc | (q & Hq & Hql & Hqr)].
    + rewrite <- Hc in Hs2 |- *.
      eapply Spec.base_decide_sound.pv_refl; [intros x s0 [] | exact Hs2].
    + apply Spec.base_decide_sound.pv_symm.
      eapply Spec.base_decide_sound.pv_ax;
        [| intros x s0 [] | exact Hs2 | exact Hs1].
      rewrite <- Hql, <- Hqr. apply sdvur_tm_ax. exact Hq.
Qed.

Print Assumptions sdvur_ty_mid_of_steps.
