(* Piece sd-valid: the counit
   respects-equations gap Proofs.sd_valid_gaps.sdv_gap_counit_resp split into
   lemma-sized steps, with the assembly proved.

   The source of the counit is P = sgt_out_pres (sdo_sigma o), and
   sigma_pres M (dlo_pres D) = sp_ok P (D = sdo_delta o). By
   sigma_pres_ok_iff, the equations of P are EXACTLY the equations of D
   with both sides translated along M (no schema equations of T and no
   other equations are added to P). By sdes_cls
   (Proofs/sd_valid_delta_eqs_sorted.v) the equations of D are of three
   kinds only (the generator and labelled-null equations of delta_inst
   are always empty):
     fk    t_fk k (t_gen r) = t_gen r'      delta_fk M JT k r = dl_ok r'
     att   t_att att (t_gen r) = em         delta_att... att r = dl_ok v,
                                            delta_embed v = dl_ok em
     talg  ea = eb                          (a, b) in talg_eqs JA,
                                            ea, eb their delta_embed
   One step per kind. Each step gets: the seven hypotheses of the gap;
   the unfolded run of sd_counit_pres (J's guarded saturation JT, J's
   type algebra JA, the sd_counit run, delta's output); the case data
   of sdes_cls; the translations a, b of the two sides along M; and the
   images l, rr of a, b under the counit transform. It must give
   pu_eq_with JP [] l rr.

   The existence of the images (tfc_images) is NOT a step: it is proved
   in the assembly from the proved sorts core
   (sdvc_core_of_delta sdvc_delta_eqs_sorted_proof) and swc_subst, as in
   sdvc_reduce.

   Literals and js = []. Each step is stated with js = [] directly, so
   the assembly needs no chaining. A proof that goes through a middle
   term t (the att step: through reprT of M's attribute term evaluated
   at the row, the talg step: through J's type-algebra normal form)
   should chain INSIDE the one theory
     Th:= pu_th_with java_tys obj_test Tyd JP [] [l; rr]
   (pu_eq_with JP [] l rr is by definition provable Th [] l rr, and
   pv_trans of base_decide_sound is a constructor), not through
   lit_bridge_pu_eq: from lit_provable one only gets back some js, and
   the converse with js = [] is not available. The risk is a middle term
   carrying a literal that is in neither l nor rr: in Th that literal
   has no sort, so pv_refl / pv_trans through it fail. See the notes
   above each step.

   Nothing assumed: no Admitted, no admit, no Axiom, no Parameter. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_gaps Proofs.sd_valid_counit_sorts
  Proofs.sd_valid_deqs_final Proofs.sd_valid_delta_eqs_sorted
  Proofs.sort_with_check_agree Proofs.sd_counit Proofs.sigma_tables
  Proofs.sigma_pres Proofs.delta_inst_valid.
From CqlCoq Require Spec.base_decide_sound.
From CqlCoq Require Spec.base_transform_shape Spec.base_transform_check
  Spec.sd_valid Spec.map_respects_lits Spec.pi_universal.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Import Spec.base_transform_shape Spec.base_transform_check.

(* ------------------------------------------------------------------ *)
(* Step fk.                                                            *)
(* ------------------------------------------------------------------ *)

(* What it says: for a foreign-key equation t_fk k (t_gen r) = t_gen r'
   of delta_M(J) (r = (en, x) a row of en, (k, e2) in fks_from en,
   delta_fk M JT k r = dl_ok r'), the counit images of its translation
   along M are provably equal in JP with js = []. Concretely: a is M's
   path p for k applied to t_gen r, so l is p applied to repr x; rr is
   repr x' where r' = (e2, x') and x' is the row delta_path JT p x
   reaches. Both sides are entity-sorted (no literals at all).
   Use: Proofs.sd_counit.sd_counit_inv / sd_counit_gen_img_proof (the
   image of t_gen r is sat_repr JT (snd r)); the guarded saturation
   gives saturate_inst (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run);
   Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate (sat_presents:
   sat_fk JT k y = Some y' gives pres_provable (t_fk k (repr y)) (repr y'))
   and induction on p (delta_path), with pv_trans / pv_fk;
   map_trans_term on t_fk (base_translate: apply_path);
   Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain to go from
   pres_provable to pu_eq_with JP []. The fk landing facts (W2, F of
   Proofs.sd_valid_deqs_asm.sdes_unpack) give that the path is defined.
   Estimate: 150-250 lines. Low risk (entity sorts only). *)
Definition sdvcr_step_fk : Prop :=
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
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_diverge_guard.saturate_inst_guarded En2_eq_dec Fk2_eq_dec
      Gen_eq_dec dvJ dJ fuelJ JP
    = Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o) ->
  forall (r : Spec.delta_inst.delta_row En1) (en : En1) (k : Fk1) (e2 : En1)
         (r' : Spec.delta_inst.delta_row En1),
    In (r, en) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
    In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
    Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk1_eq_dec Fk2_eq_dec M JT k r = Spec.delta_inst.dl_ok r' ->
  forall (a b : Spec.base_term.term V Ty Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj)
         (l rr : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (t_fk k (t_gen r)) = Spec.base_translate.tr_ok a ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (t_gen r') = Spec.base_translate.tr_ok b ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) a = inl l ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) b = inl rr ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec JP [] l rr.

(* ------------------------------------------------------------------ *)
(* Step att.                                                           *)
(* ------------------------------------------------------------------ *)

(* What it says: for an attribute equation t_att att (t_gen r) = em of
   delta_M(J) (r = (en, x), (att, ty) in atts_from en,
   delta_att M JT JA att r = dl_ok v, delta_embed v = dl_ok em), the
   counit images of its translation along M are provably equal in JP
   with js = [].
   Concretely: delta_att is ret:= delta_att_y JA JT (ai_term img) x,
   t:= delta_reprT JT ret, v:= delta_intoY JA JT t. The left image l
   is M's attribute term ai_term img with its variable replaced by
   repr x; the right image rr is em translated (no fk/att in em) with
   each type-algebra generator y replaced by reprT y.
   Suggested internal split (both in the ONE theory
   Th:= pu_th_with... JP [] [l; rr], then pv_trans):
     (att-1) l = t: attY read back. Induction on ai_term img
             (delta_att_x / delta_att_y): a foreign-key chain from the
             variable is repr of the row reached (sat_presents, as in
             step fk); an attribute a at row y gives reprT of
             talg_att_value JA y a, provably a(repr y) (base_talg /
             talg_nf correctness; Proofs.sd_nat_gap_reprT_sort for the
             sorts); symbols and literals kept. 150-250 lines.
     (att-2) t = rr: the counit on a term of a type. This is G8L,
             Proofs.sd_nat_lits_g268.sdnl_gap_counit_ty_proof
             (Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits_proof)
             with b:= t, ty, v: it gives u, w with map_trans_term
             (dt_convert v) = tr_ok u, tf_apply (sdo_trans o) u = inl w,
             pu_eq_with JP [] w t. Then dt_convert v = em (relate
             delta_trans.dt_convert with delta_embed; 30-60 lines),
             so w = rr. Its hypotheses: sdn_mapping_ok /
             sdn_inst_on / sdn_decider_right from the sd_valid ones, the
             sort of t in JP's collage (sdg_reprT_sort plus att-1's
             sort). 80-150 lines.
   js: G8L's pu_eq_with JP [] w t declares the literals of w and t;
   moving it into Th needs the literals of t to be among those of
   [l; rr] (true when t's literals are M's literals, which are in l, and
   the type algebra's, which reach rr through intoY; check it) and
   Proofs.declare_monotone. If t has a literal in neither l nor rr, this
   split fails (the step itself may still hold).
   Estimate: 300-450 lines in total; medium-high risk (literals). *)
Definition sdvcr_step_att : Prop :=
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
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_diverge_guard.saturate_inst_guarded En2_eq_dec Fk2_eq_dec
      Gen_eq_dec dvJ dJ fuelJ JP
    = Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o) ->
  forall (r : Spec.delta_inst.delta_row En1) (en : En1) (att : Att1) (ty : Ty)
         (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (em : Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj),
    In (r, en) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M JT JA att r
    = Spec.delta_inst.dl_ok v ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj v
    = Spec.delta_inst.dl_ok em ->
  forall (a b : Spec.base_term.term V Ty Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj)
         (l rr : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (t_att att (t_gen r)) = Spec.base_translate.tr_ok a ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      em = Spec.base_translate.tr_ok b ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) a = inl l ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) b = inl rr ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec JP [] l rr.

(* Step att-1 (optional finer form of step att): l = t in the one
   theory Th:= pu_th_with JP [] [l; rr], where t:= delta_reprT JT ret
   and ret:= delta_att_y JA JT (ai_term img) x is M's attribute term
   evaluated at the row. See the note above step att, (att-1).
   Estimate: 150-250 lines. Risk: a literal of t (from a type-algebra
   value talg_att_value) in neither l nor rr has no sort in Th. *)
Definition sdvcr_step_att_y : Prop :=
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
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_diverge_guard.saturate_inst_guarded En2_eq_dec Fk2_eq_dec
      Gen_eq_dec dvJ dJ fuelJ JP
    = Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o) ->
  forall (r : Spec.delta_inst.delta_row En1) (en : En1) (att : Att1) (ty : Ty)
         (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (em : Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj),
    In (r, en) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M JT JA att r
    = Spec.delta_inst.dl_ok v ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj v
    = Spec.delta_inst.dl_ok em ->
  forall (img : Spec.base_mapping.att_image V Ty En2 Sym Fk2 Att2 Obj)
         (ret : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (t : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img ->
    Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec JA JT (Spec.base_mapping.ai_term img)
      (snd r) = Spec.delta_inst.dl_ok ret ->
    Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      JT ret = Spec.delta_inst.dl_ok t ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JA JT t
    = Spec.delta_inst.dl_ok v ->
  forall (a b : Spec.base_term.term V Ty Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj)
         (l rr : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (t_att att (t_gen r)) = Spec.base_translate.tr_ok a ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      em = Spec.base_translate.tr_ok b ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) a = inl l ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) b = inl rr ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec JP [] [l; rr])
      [] l t.

(* Step att-2 (optional finer form of step att): t = rr in Th. See the
   note above step att, (att-2): G8L (sdnl_gap_counit_ty_proof) on
   b:= t, then Proofs.declare_monotone to move from the theory of
   [w; t] into Th. Estimate: 80-150 lines plus 30-60 for
   dt_convert v = em. Same literal risk as att-1. *)
Definition sdvcr_step_att_c : Prop :=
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
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_diverge_guard.saturate_inst_guarded En2_eq_dec Fk2_eq_dec
      Gen_eq_dec dvJ dJ fuelJ JP
    = Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o) ->
  forall (r : Spec.delta_inst.delta_row En1) (en : En1) (att : Att1) (ty : Ty)
         (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (em : Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj),
    In (r, en) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M JT JA att r
    = Spec.delta_inst.dl_ok v ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj v
    = Spec.delta_inst.dl_ok em ->
  forall (img : Spec.base_mapping.att_image V Ty En2 Sym Fk2 Att2 Obj)
         (ret : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (t : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img ->
    Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec JA JT (Spec.base_mapping.ai_term img)
      (snd r) = Spec.delta_inst.dl_ok ret ->
    Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      JT ret = Spec.delta_inst.dl_ok t ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JA JT t
    = Spec.delta_inst.dl_ok v ->
  forall (a b : Spec.base_term.term V Ty Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj)
         (l rr : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (t_att att (t_gen r)) = Spec.base_translate.tr_ok a ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      em = Spec.base_translate.tr_ok b ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) a = inl l ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) b = inl rr ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec JP [] [l; rr])
      [] t rr.

(* ------------------------------------------------------------------ *)
(* Step talg.                                                          *)
(* ------------------------------------------------------------------ *)

(* What it says: for a type-algebra equation ea = eb of delta_M(J)
   ((a0, b0) in talg_eqs JA, ea, eb their delta_embed), the counit
   images of its translation along M (which only renames nothing: ea,
   eb have no fk/att, so the translation keeps them up to types) are
   provably equal in JP with js = []. Concretely l = reprT a0 and
   rr = reprT b0 up to the translation (generators y replaced by
   reprT y: inl s by t_sk s, inr (x, att) by t_att att (repr x)).
   Use: how talg_of builds talg_eqs (base_talg.v: the typeside
   equations and the instance's type-side equations of the collage,
   with each attribute-of-a-row replaced by its generator); for each such
   equation, J's theory proves its reprT image (pv_ax on the collage
   equation, then pv_att / pv_sym congruence and sat_presents to swap
   repr x for the original entity term). Proofs.sd_valid_deqs_talg.v
   (section Talg, sdes_talg_case) already unpacks talg_eqs JA for SORTS;
   reuse its unpacking and the Transport section. sdg_counit_ty-style
   induction for the read-back. A lemma "translation along M of a term
   with no fk/att is the identity up to the types" (30-60 lines) relates
   a, b to ea, eb.
   js: an equation of talg_eqs may come from a typeside equation whose
   sides carry literals: those literals are in a0 / b0 and so in l / rr,
   so they are declared in Th. A typeside equation with a variable
   instantiated by a term with literals: same. Risk: an equation whose
   proof in JP needs an intermediate literal not in l or rr.
   Estimate: 200-350 lines; medium risk. *)
Definition sdvcr_step_talg : Prop :=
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
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_diverge_guard.saturate_inst_guarded En2_eq_dec Fk2_eq_dec
      Gen_eq_dec dvJ dJ fuelJ JP
    = Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o) ->
  forall (a0 b0 : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)
         (ea eb : Spec.base_term.term V Ty Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj),
    In (a0, b0) (Spec.base_talg.talg_eqs JA) ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj a0
    = Spec.delta_inst.dl_ok ea ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj b0
    = Spec.delta_inst.dl_ok eb ->
  forall (a b : Spec.base_term.term V Ty Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj)
         (l rr : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      ea = Spec.base_translate.tr_ok a ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
      eb = Spec.base_translate.tr_ok b ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) a = inl l ->
    Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.sd_counit.sdo_trans o) b = inl rr ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec JP [] l rr.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma sdvcr_assembly :
  sdvcr_step_fk -> sdvcr_step_att -> sdvcr_step_talg ->
  Proofs.sd_valid_gaps.sdv_gap_counit_resp.
Proof.
  intros Sfk Satt Stalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7.
  (* The sorts core (proved): sorted equations, images of every
     generator and labelled null. *)
  destruct (Proofs.sd_valid_counit_sorts.sdvc_core_of_delta
              Proofs.sd_valid_deqs_final.sdvc_delta_eqs_sorted_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
              H1 H2 H3 H4 H5 H6 H7) as (Hsch & Heqs & Hg & Hk).
  intros e He.
  (* The images exist (as in sdvc_reduce). *)
  destruct (Heqs e He) as [s [Hls Hrs]].
  unfold tfc_src_decls in Hls, Hrs. rewrite Hsch in Hls, Hrs.
  unfold tsh_decls in Hg, Hk.
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test
              (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d Skd)
              (Spec.sd_counit.sdo_trans o)
              _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hls) as (l & El & _).
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test
              (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d Skd)
              (Spec.sd_counit.sdo_trans o)
              _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hrs) as (rr & Er & _).
  exists l, rr. split.
  { unfold tfc_images, tfc_trans. split; [exact El|exact Er]. }
  (* Unfold the run. *)
  pose proof H7 as H7c.
  unfold sd_counit_pres in H7.
  destruct (saturate_inst_guarded En2d Fk2d Gend dvJ dJ fuelJ JP)
    as [fk|[JT|w]] eqn:Hgd; try discriminate H7.
  cbv beta iota zeta in H7.
  destruct (talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd (inst_sch JP)
              (inst_collage JP) JT) as [JA|w] eqn:HJA; [|discriminate H7].
  destruct (Proofs.sd_counit.sd_counit_inv H7)
    as (HD & Hs & HFg & HFk & Hsrc & Hdst').
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ Vd En1d Fk1d Att1d M
              (dlo_pres (sdo_delta o)) (sgt_out_pres (sdo_sigma o))) Hsp)
    as (Hsch' & Hsks & HGen & Heqs2).
  rewrite Hsrc in He.
  destruct (Proofs.sd_counit.F2_in_r _ _ _ _ _ Heqs2 e He) as [q [Hq [Tl Tr]]].
  destruct (@Proofs.sd_valid_delta_eqs_sorted.sdes_cls V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend
    Skd Objd M JT JA (Spec.sd_counit.sdo_delta o) q HD Hq)
    as [(r & en & k & e2 & r' & Hr & Hk' & Hdfk & ->)
       | [(r & en & att & ty & v & em & Hr & Hatt & Hv & Hem & ->)
         | (a0 & b0 & ea & eb & Hab & Ea & Eb & ->)]];
    cbn [ieq_lhs ieq_rhs] in Tl, Tr.
  - exact (Sfk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
      H1 H2 H3 H4 H5 H6 H7c JT JA Hgd HJA H7 HD
      r en k e2 r' Hr Hk' Hdfk _ _ l rr Tl Tr El Er).
  - exact (Satt V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
      H1 H2 H3 H4 H5 H6 H7c JT JA Hgd HJA H7 HD
      r en att ty v em Hr Hatt Hv Hem _ _ l rr Tl Tr El Er).
  - exact (Stalg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
      H1 H2 H3 H4 H5 H6 H7c JT JA Hgd HJA H7 HD
      a0 b0 ea eb Hab Ea Eb _ _ l rr Tl Tr El Er).
Qed.

(* ------------------------------------------------------------------ *)
(* The finer form: step att from att-1 and att-2 (chained in Th).     *)
(* ------------------------------------------------------------------ *)

Lemma sdvcr_att_of_split :
  sdvcr_step_att_y -> sdvcr_step_att_c -> sdvcr_step_att.
Proof.
  intros Sy Sc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7 JT JA Hgd HJA Hc HD r en att ty v em Hr Hatt Hv Hem
    a b l rr Ta Tb El Er.
  pose proof Hv as Hv0.
  unfold Spec.delta_inst.delta_att in Hv0.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv0) as [img [Ei Hv1]].
  destruct (Spec.base_mapping.map_att_img Att1d M att) as [img0|] eqn:Em;
    cbn in Ei; [injection Ei as Ei; subst img0|discriminate Ei].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv1) as [ret [Eret Hv2]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv2) as [t [Et Hv3]].
  unfold Spec.pi_universal.pu_eq_with.
  eapply Spec.base_decide_sound.pv_trans.
  - exact (Sy V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
      H1 H2 H3 H4 H5 H6 H7 JT JA Hgd HJA Hc HD r en att ty v em Hr Hatt Hv Hem
      img ret t Em Eret Et Hv3 a b l rr Ta Tb El Er).
  - exact (Sc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
      H1 H2 H3 H4 H5 H6 H7 JT JA Hgd HJA Hc HD r en att ty v em Hr Hatt Hv Hem
      img ret t Em Eret Et Hv3 a b l rr Ta Tb El Er).
Qed.

Lemma sdvcr_assembly_fine :
  sdvcr_step_fk -> sdvcr_step_att_y -> sdvcr_step_att_c -> sdvcr_step_talg ->
  Proofs.sd_valid_gaps.sdv_gap_counit_resp.
Proof.
  intros Sfk Sy Sc Stalg.
  exact (sdvcr_assembly Sfk (sdvcr_att_of_split Sy Sc) Stalg).
Qed.

Print Assumptions sdvcr_assembly.
Print Assumptions sdvcr_att_of_split.
Print Assumptions sdvcr_assembly_fine.
