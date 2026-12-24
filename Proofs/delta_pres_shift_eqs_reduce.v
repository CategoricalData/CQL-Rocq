(* Gap reduction for piece delta-pres-shift-eqs. Does NOT import Proofs/delta_pres_shift_eqs.v.
   The gaps are named propositions below (dpse_gap_* ); dpse_from_gaps
   proves the statement from them. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_sig Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_decide_sound Spec.base_saturate_correct Spec.delta_inst
  Spec.pi_repr Spec.pi_inst Spec.pi_universal Spec.pi_fk_path_comp
  Spec.prov_eq_cong_declared Spec.delta_pres_shift_eqs.
From CqlCoq Require Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_row.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The setting: the hypotheses of delta_pres_shift_eqs, bundled.       *)
(* ------------------------------------------------------------------ *)

Section Setting.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables t tm : En2.
  Variable ks : list Fk2.
  Variables YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variables YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variables DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
  Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
  Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
  Local Abbreviation TS := (Spec.base_mapping.map_dst M).
  Local Abbreviation D := (Spec.delta_inst.dlo_pres DO).
  Local Abbreviation Dm := (Spec.delta_inst.dlo_pres DOm).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation tmD := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation reprP := (fun e : En2 =>
    @Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt e).

  Definition dpse_answers (e : En2) : Prop :=
    forall (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 unit Empty_set Obj),
      Spec.base_saturate.sat_en_collage
        (Spec.base_instance.inst_sch (reprP e))
        (Spec.base_collage.inst_collage (reprP e))
      = Spec.base_saturate.run_ok Z ->
      dY fuel Z = Spec.base_decide.built_ok q ->
      Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec En2_eq_dec
        (Spec.base_saturate_correct.col_theory Z) q.

  (* The eleven hypotheses of delta_pres_shift_eqs, in order. *)
  Definition dpse_hyps : Prop :=
    Spec.base_schema_check.sch_wf java_tys obj_test TS
    /\ Spec.base_schema.sch_ts (Spec.base_mapping.map_src M) = Spec.base_schema.sch_ts TS
    /\ Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt t
       = Spec.pi_repr.rr_ok YT
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec ud ed Obj_eq_dec TS
         (Spec.base_collage.inst_collage (reprP t)) YT
       = Spec.base_talg.ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec M YT YA
       = Spec.delta_inst.dl_ok DO
    /\ Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt tm
       = Spec.pi_repr.rr_ok YTm
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec ud ed Obj_eq_dec TS
         (Spec.base_collage.inst_collage (reprP tm)) YTm
       = Spec.base_talg.ta_ok YAm
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec M YTm YAm
       = Spec.delta_inst.dl_ok DOm
    /\ dpse_answers t
    /\ dpse_answers tm
    /\ Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some tm.

  (* D's theory with Dm's equation values declared, empty context. *)
  Definition dpse_dm : list (Obj * Ty) :=
    Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec Dm.

  Definition dpse_eqD (u v : tmD) : Prop :=
    Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec rd yd Obj_eq_dec En1_eq_dec
      (Spec.prov_eq_cong_declared.pcd_th_dst D dpse_dm) u v.

  (* u and v have one sort in Dm's theory with some values declared. *)
  Definition dpse_src_sorted (u v : tmD) : Prop :=
    exists (js : list (Obj * Ty)) (s : Ty + En1),
      Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec rd yd Obj_eq_dec En1_eq_dec
        (Spec.prov_eq_cong_declared.pcd_th_src Dm js) u = Some s
      /\ Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec rd yd Obj_eq_dec En1_eq_dec
           (Spec.prov_eq_cong_declared.pcd_th_src Dm js) v = Some s.

  Local Abbreviation dprow := (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks).

  (* D1. Foreign keys: delta_fk on y(tm)'s tables commutes with
     y(ks) on rows. For a row r of Dm of entity en, a foreign key k of
     S out of en, r':= the row k sends r to in Dm: if r and r' both
     have rows x, x' of y(t) under dpse_row, then k sends (fst r, x) to
     (fst r', x') in D. *)
  Definition dpse_fk_at : Prop :=
    dpse_hyps ->
    forall (r r' : row) (en e2 : En1) (k : Fk1) (x x' : nat),
      In (r, en) (Spec.delta_inst.dlo_rows DOm) ->
      In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
      Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
        Fk1_eq_dec Fk2_eq_dec M YTm k r = Spec.delta_inst.dl_ok r' ->
      dprow (snd r) = Some x ->
      dprow (snd r') = Some x' ->
      Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
        Fk1_eq_dec Fk2_eq_dec M YT k (fst r, x)
      = Spec.delta_inst.dl_ok (fst r', x').

  Local Abbreviation dtf := (Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks Dm D).
  Local Abbreviation tfa := (Spec.base_transform.tf_apply rd yd).
  Local Abbreviation datt := (Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj Att1_eq_dec Fk2_eq_dec Att2_eq_dec ud ed M).
  Local Abbreviation demb := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj).

  (* D2. Attributes: for a row r of Dm of entity en (r's row x of y(t)
     under dpse_row), an attribute att: en -> ty of S, Dm's equation
     att(r) = em (em the embedded value of att at r, normalised in
     y(tm)'s type algebra), well sorted in Dm, goes under h to
     att((fst r, x)) = em'; and D's equation for att at (fst r, x) is
     att((fst r, x)) = e (normalised in y(t)'s type algebra). Then
     em' = e is provable in D with Dm's values declared. *)
  Definition dpse_att_at : Prop :=
    dpse_hyps ->
    forall h, dtf = Some h ->
    forall (r : row) (en : En1) (att : Att1) (ty : Ty) (x : nat)
           (vm v : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (em em' e : tmD),
      In (r, en) (Spec.delta_inst.dlo_rows DOm) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      dprow (snd r) = Some x ->
      datt YTm YAm att r = Spec.delta_inst.dl_ok vm ->
      demb vm = Spec.delta_inst.dl_ok em ->
      dpse_src_sorted (Spec.base_term.t_att att (Spec.base_term.t_gen r)) em ->
      tfa h em = inl em' ->
      datt YT YA att (fst r, x) = Spec.delta_inst.dl_ok v ->
      demb v = Spec.delta_inst.dl_ok e ->
      dpse_eqD em' e.

  (* D3. Type-algebra equations: each equation (a, b) of y(tm)'s type
     algebra, embedded (ea = eb, well sorted in Dm), goes under h to
     terms provably equal in D with Dm's values declared. *)
  Definition dpse_talg_at : Prop :=
    dpse_hyps ->
    forall h, dtf = Some h ->
    forall (a b : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (ea eb ea' eb' : tmD),
      In (a, b) (Spec.base_talg.talg_eqs YAm) ->
      demb a = Spec.delta_inst.dl_ok ea ->
      demb b = Spec.delta_inst.dl_ok eb ->
      dpse_src_sorted ea eb ->
      tfa h ea = inl ea' ->
      tfa h eb = inl eb' ->
      dpse_eqD ea' eb'.

End Setting.

Definition dpse_gap_fk : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dpse_fk_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.


Definition dpse_gap_att : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dpse_att_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

Definition dpse_gap_talg : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dpse_talg_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

(* ------------------------------------------------------------------ *)
(* Gap C (generic): the congruence of Proofs/prov_eq_cong_declared.v   *)
(* plus the sort bookkeeping, for a transform that need carry over     *)
(* only the WELL-SORTED equations of its source. Needed because M is   *)
(* not assumed well formed: Dm may hold an equation fk(r) = r' with r' *)
(* no generator of Dm (or att(r) = e of two sorts), which no transform *)
(* carries to a provable equation, so pu_tf_valid fails for every h,   *)
(* while such an equation is never used by provable (pv_ax needs both  *)
(* sides sorted).                                                      *)
(* ------------------------------------------------------------------ *)

Section Cong.

  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.

  Local Abbreviation TF :=
    (Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation sortI := (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation sortS := (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation eqI := (Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation app := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec).

  (* pu_tf_valid judged in tf_dst h with js declared, except that only
     the source equations with both sides of one sort (in the source's
     theory with some values declared) need carry over. *)
  Definition dpse_wv_gens (js : list (Obj * Ty)) (h : TF) : Prop :=
    forall g en,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
       exists u,
         Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u /\
         sortI (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.base_transform.tf_dst h) js) u
         = Some (inr en).

  Definition dpse_wv_sks (js : list (Obj * Ty)) (h : TF) : Prop :=
    forall s ty,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ty ->
       exists u,
         Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some u /\
         sortI (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.base_transform.tf_dst h) js) u
         = Some (inl ty).

  Definition dpse_wv_eqs (js : list (Obj * Ty)) (h : TF) : Prop :=
    forall e,
       In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src h)) ->
       (exists js' s,
          sortS (Spec.prov_eq_cong_declared.pcd_th_src (Spec.base_transform.tf_src h) js')
            (Spec.base_instance.ieq_lhs e) = Some s
          /\ sortS (Spec.prov_eq_cong_declared.pcd_th_src (Spec.base_transform.tf_src h) js')
               (Spec.base_instance.ieq_rhs e) = Some s) ->
       exists l r,
         app h (Spec.base_instance.ieq_lhs e) = inl l /\
         app h (Spec.base_instance.ieq_rhs e) = inl r /\
         eqI (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.base_transform.tf_dst h) js) l r.

  Definition dpse_weak_valid (js : list (Obj * Ty)) (h : TF) : Prop :=
    dpse_wv_gens js h /\ dpse_wv_sks js h /\ dpse_wv_eqs js h.

  Local Abbreviation pusS := (Spec.pi_universal.pu_sort_with java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Obj_eq_dec En_eq_dec).
  Local Abbreviation pueS := (Spec.pi_universal.pu_eq_with java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Obj_eq_dec En_eq_dec).
  Local Abbreviation pusI := (Spec.pi_universal.pu_sort_with java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec En_eq_dec).
  Local Abbreviation pueI := (Spec.pi_universal.pu_eq_with java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec En_eq_dec).

  Definition dpse_cong_at (js : list (Obj * Ty)) (h : TF) : Prop :=
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) ->
    dpse_weak_valid js h ->
    forall a b s,
      pusS (Spec.base_transform.tf_src h) [] a = Some s ->
      pueS (Spec.base_transform.tf_src h) [] a b ->
      exists a' b',
        app h a = inl a' /\ app h b = inl b' /\
        pueI (Spec.base_transform.tf_dst h) js a' b' /\
        pusI (Spec.base_transform.tf_dst h) js a' = Some s /\
        pusI (Spec.base_transform.tf_dst h) js b' = Some s.

End Cong.

Definition dpse_gap_cong : Prop :=
  forall V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h,
    @dpse_cong_at V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h.

(* ------------------------------------------------------------------ *)
(* Gap B: the generator and labelled-null images of h have the right  *)
(* sorts in D (with Dm's values declared).                             *)
(* Gap E: the equations of Dm, well sorted, carry over to D, given     *)
(* the three per-equation facts D1 (fk), D2 (att), D3 (type algebra)   *)
(* at this setting. This is the inversion of In e (inst_eqs Dm) into   *)
(* the four kinds of Delta's equations (two of them empty).            *)
(* ------------------------------------------------------------------ *)

Definition dpse_gap_gens_sks : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dpse_hyps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    forall h,
      Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks
        (Spec.delta_inst.dlo_pres DOm) (Spec.delta_inst.dlo_pres DO) = Some h ->
      dpse_wv_gens V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        Obj_eq_dec En1_eq_dec
        (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
           (Spec.delta_inst.dlo_pres DOm)) h
      /\ dpse_wv_sks V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        Obj_eq_dec En1_eq_dec
        (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
           (Spec.delta_inst.dlo_pres DOm)) h.

Definition dpse_gap_eqs : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dpse_fk_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    @dpse_att_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    @dpse_talg_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    @dpse_hyps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    forall h,
      Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks
        (Spec.delta_inst.dlo_pres DOm) (Spec.delta_inst.dlo_pres DO) = Some h ->
      dpse_wv_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        Obj_eq_dec En1_eq_dec
        (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
           (Spec.delta_inst.dlo_pres DOm)) h.

(* ------------------------------------------------------------------ *)
(* Helpers.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma dpse_pres_sch
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = Spec.delta_inst.dl_ok out ->
  Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres out)
    = Spec.base_mapping.map_src M.
Proof.
  intro H. unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind in H.
  unfold Spec.delta_inst.delta_rows, Spec.delta_inst.dl_bind in H.
  destruct (Spec.delta_inst.dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w];
    [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (concat ls)) as [data|w]; [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w];
    [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (Spec.base_talg.talg_sks A)) as [e2|w];
    [|discriminate].
  cbn in H. injection H as <-. reflexivity.
Qed.


(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Theorem dpse_from_gaps :
  dpse_gap_fk -> dpse_gap_att -> dpse_gap_talg ->
  dpse_gap_gens_sks -> dpse_gap_eqs -> dpse_gap_cong ->
  Spec.delta_pres_shift_eqs.delta_pres_shift_eqs.
Proof.
  intros Gfk Gatt Gtalg Ggs Geqs Gcong.
  unfold Spec.delta_pres_shift_eqs.delta_pres_shift_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm
         Hwf Hts HT HA HD HTm HAm HDm Hans Hansm Hks.
  assert (Hh : dpse_hyps java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                 Att2_eq_dec Obj_eq_dec dY fuel M t tm ks YT YTm YA YAm DO DOm).
  { exact (conj Hwf (conj Hts (conj HT (conj HA (conj HD (conj HTm (conj HAm (conj HDm (conj Hans (conj Hansm Hks)))))))))). }
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t YT HT Hans) as SP.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_tf_some V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel M t tm ks YT YTm YAm DOm
              (Spec.delta_inst.dlo_pres DO) HT HTm SP SPm HAm HDm Hks) as [h Eh].
  exists h. split; [exact Eh|].
  intros a b s Hs Hab.
  assert (Esrc : Spec.base_transform.tf_src h = Spec.delta_inst.dlo_pres DOm
               /\ Spec.base_transform.tf_dst h = Spec.delta_inst.dlo_pres DO).
  { unfold Spec.delta_pres_shift_eqs.dpse_tf in Eh.
    destruct (Spec.pi_fk_path_comp.pfc_omap _ _); [|discriminate].
    destruct (Spec.pi_fk_path_comp.pfc_omap _ _); [|discriminate].
    injection Eh as <-. split; reflexivity. }
  destruct Esrc as [Es Ed].
  destruct (Ggs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ Hh h Eh) as [HG HS].
  pose proof (Geqs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ (Gfk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                (Gatt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                (Gtalg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                Hh h Eh) as HE.
  pose proof (Gcong V Ty En1 Sym Fk1 Att1 _ _ _ _ Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                Obj_eq_dec En1_eq_dec
                (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
                   (Spec.delta_inst.dlo_pres DOm)) h) as C.
  unfold dpse_cong_at in C.
  rewrite <- Es in Hs, Hab. rewrite <- Ed.
  apply C.
  - rewrite Es, Ed.
    rewrite (dpse_pres_sch _ _ _ _ _ _ _ _ _ _ _ _ M YTm YAm DOm HDm).
    rewrite (dpse_pres_sch _ _ _ _ _ _ _ _ _ _ _ _ M YT YA DO HD).
    reflexivity.
  - split; [exact HG|]. split; [exact HS|exact HE].
  - exact Hs.
  - exact Hab.
Qed.

Print Assumptions dpse_pres_sch.
Print Assumptions dpse_from_gaps.
