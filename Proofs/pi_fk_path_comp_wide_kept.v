(* Piece pi-fk-path-comp-wide: the kept row alpha of a
   part P carries LITD-equal terms of D = dlo_pres (pp_delta P) to
   WIDE-equal terms of I. Wide form of pi_plan_fixed_provable.v's pk_main:
   the input keeps a list js of accepted values. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Import Proofs.pi_fk_path_comp_wide_iface.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.pi_universal Spec.sigma_pointwise Spec.base_collage Spec.base_instance
  Spec.base_saturate_correct Spec.base_transform Spec.base_talg Spec.base_decide
  Spec.base_decide_sound Spec.prov_eq_cong_declared Spec.lit_bridge.
From CqlCoq Require Spec.pi_plan_fixed_provable Proofs.pi_plan_fixed_provable Proofs.prov_eq_cong_declared
  Proofs.lit_bridge Proofs.pi_declared_accepted Proofs.declare_monotone.

Set Warnings "-register-all".

Section PKW.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj.

Variable Hdr : Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI.
Variable Hsrc : Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M.
Variable Hpi : Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o.
Variable HP : In P (Spec.pi_inst.po_parts o).
Variable Ha : In alpha (Spec.pi_inst.pp_elems P).

Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation D := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
Local Abbreviation h := (Spec.pi_inst.pe_tf alpha).
Local Abbreviation po := (Spec.pi_inst.po_declared o).
Local Abbreviation ppf := (Spec.pi_plan_fixed_provable.ppf_d_values java_tys obj_test Ty_eq_dec D).
Local Abbreviation pdc := Spec.pi_inst.pi_dec_collage.
Local Abbreviation colth := Spec.base_saturate_correct.col_theory.
Local Abbreviation icol := Spec.base_collage.inst_collage.
Local Abbreviation thI js ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP js ts).
Local Abbreviation thD js ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec D js ts).
Local Abbreviation sortsI := (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (icol IP))).
Local Abbreviation sortsD := (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (icol D))).
Local Abbreviation VI ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sortsI ts).
Local Abbreviation VD ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sortsD ts).

Local Abbreviation PK_C123 := (Proofs.pi_plan_fixed_provable.pk_C123 V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dI dY fuel size M IP o P alpha Hpi HP Ha).
Local Abbreviation PK_R2 := (Proofs.pi_plan_fixed_provable.pk_R2 V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dI dY fuel size M IP o P Hsrc Hpi HP).
Local Abbreviation PK_L0 := (Proofs.pi_plan_fixed_provable.pk_L0 V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dI dY fuel size M IP o P Hsrc Hpi HP).
Local Abbreviation PK_VALID := (Proofs.pi_plan_fixed_provable.pk_valid V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dI dY fuel size M IP o P alpha Hdr Hsrc Hpi HP Ha).
Local Abbreviation PK_VDVI := (Proofs.pi_plan_fixed_provable.pk_VD_VI V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dI dY fuel size M IP o P alpha Hsrc Hpi HP).

Lemma pkw_main js t t' :
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    RD YD Obj_eq_dec En1_eq_dec (thD js [t; t']) [] t t' ->
  exists u u',
    Spec.base_transform.tf_apply RD YD h t = inl u /\
    Spec.base_transform.tf_apply RD YD h t' = inl u' /\
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thI ((po ++ ppf) ++ js) [u; u']) [] u u'.
Proof.
  intros Heq.
  destruct PK_C123 as (C1 & C2 & _).
  assert (Hpv : Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec
                    (Spec.prov_eq_cong_declared.pcd_th_src
                       (Spec.base_transform.tf_src h) (js ++ VD [t; t'])) t t').
  { unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_src.
    rewrite C1.
    rewrite <- (Proofs.declare_monotone.declare_monotone_dec_collage_proof
                  _ _ _ _ _ _ _ _ _ D (js ++ VD [t; t'])).
    exact Heq. }
  assert (Hsch : Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)
                 = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
    by (rewrite C1, C2; exact PK_R2).
  assert (Hcong : forall jsI,
            incl po jsI -> incl ppf jsI -> incl (js ++ VD [t; t']) jsI ->
            exists v v',
              Spec.base_transform.tf_apply RD YD h t = inl v /\
              Spec.base_transform.tf_apply RD YD h t' = inl v' /\
              Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                (colth (pdc IP jsI)) [] v v').
  { intros jsI J1 J2 Hincl.
    destruct (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof V Ty En1 Sym Fk1
      Att1 _ _ Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec h (js ++ VD [t; t'])
      jsI Hsch (PK_VALID jsI J1 J2) Hincl t t' Hpv)
      as (v & v' & Hv & Hv' & Hp).
    exists v, v'. split; [exact Hv|]. split; [exact Hv'|].
    unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst in Hp.
    rewrite C2 in Hp. exact Hp. }
  destruct (Hcong ((po ++ ppf) ++ js ++ VD [t; t'])) as (u & u' & Hu & Hu' & _).
  { intros p Hp. apply in_or_app. left. apply in_or_app. left. exact Hp. }
  { intros p Hp. apply in_or_app. left. apply in_or_app. right. exact Hp. }
  { intros p Hp. apply in_or_app. right. exact Hp. }
  pose proof (PK_VDVI t t' u u' Hu Hu') as Hvv.
  destruct (Hcong (((po ++ ppf) ++ js) ++ VI [u; u'])) as (v & v' & Hv & Hv' & Hp).
  { intros p Hp. apply in_or_app. left. apply in_or_app. left. apply in_or_app. left. exact Hp. }
  { intros p Hp. apply in_or_app. left. apply in_or_app. left. apply in_or_app. right. exact Hp. }
  { intros p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
    - apply in_or_app. left. apply in_or_app. right. exact Hp.
    - apply in_or_app. right. exact (Hvv p Hp). }
  rewrite Hu in Hv. injection Hv as <-.
  rewrite Hu' in Hv'. injection Hv' as <-.
  exists u, u'. split; [exact Hu|]. split; [exact Hu'|]. exact Hp.
Qed.

Local Abbreviation LOKI := (Spec.sigma_pointwise.lit_ok java_tys obj_test
  (Spec.base_instance.inst_sch IP)).
Local Abbreviation LOKD := (Spec.sigma_pointwise.lit_ok java_tys obj_test
  (Spec.base_instance.inst_sch D)).

Lemma pkw_lit_ok js :
  Forall LOKD js -> Forall LOKI ((po ++ ppf) ++ js).
Proof.
  intros Hjs. apply Forall_forall. intros p Hp.
  apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
  - apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
    + (* declared values of o *)
      apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
               java_tys obj_test Ty_eq_dec _ p)).
      exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof
               _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test cls_enum V_eq_dec
               Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
               Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
               size M IP o Hpi p Hp).
    + (* values of D's equations, accepted *)
      unfold Spec.pi_plan_fixed_provable.ppf_d_values,
        Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. destruct Hp as [_ Hacc].
      apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
               java_tys obj_test Ty_eq_dec _ p)).
      unfold Spec.lit_bridge.lb_accepted.
      assert (E : sortsD = Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig
                    (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP)))).
      { rewrite PK_L0. reflexivity. }
      rewrite <- E. exact Hacc.
  - rewrite <- PK_R2. exact (proj1 (Forall_forall _ _) Hjs p Hp).
Qed.

Lemma pkw_kept a b :
  Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    RD YD Obj_eq_dec En1_eq_dec (colth (icol D)) LOKD [] a b ->
  exists u u', Spec.base_transform.tf_apply RD YD h a = inl u /\
    Spec.base_transform.tf_apply RD YD h b = inl u' /\
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (colth (icol IP)) LOKI [] u u'.
Proof.
  intros Hl.
  destruct (proj1 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              RD YD Obj_eq_dec En1_eq_dec D a b) Hl) as (js & Hjs & Hpu).
  destruct (pkw_main js a b Hpu) as (u & u' & Hu & Hu' & Hp).
  exists u, u'. split; [exact Hu|]. split; [exact Hu'|].
  apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u u')).
  exists ((po ++ ppf) ++ js). split; [exact (pkw_lit_ok js Hjs)|exact Hp].
Qed.

End PKW.

Lemma pflw_kept_all_proof : Proofs.pi_fk_path_comp_wide_iface.pflw_kept_all.
Proof.
  unfold Proofs.pi_fk_path_comp_wide_iface.pflw_kept_all,
    Proofs.pi_fk_path_comp_wide_iface.pflw_kept_here.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
    fk_var P alpha a b Hset HP Ha Hl.
  pose proof Hset as (Hs1 & Hs2 & Hts & Hmw & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  exact (pkw_kept V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha
    HdI Hsch Hpi HP Ha a b Hl).
Qed.

Print Assumptions pflw_kept_all_proof.
