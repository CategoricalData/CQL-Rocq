(* Piece pi-fk-path-comp-wide: the wide port of
   Section Long / Inner of pi_fk_path_comp_long.v, with no inhabitation
   premise. The two Delta-side steps are the premises pflw_shift_all
   (step C) and pflw_kept_all (step D) of pi_fk_path_comp_wide_iface.v.
   Main result: pfcw_want_long_all_of_steps. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.base_talg Spec.pi_repr Spec.base_decide_sound Spec.base_instance Spec.base_collage
  Spec.base_transform Spec.base_term_type Spec.pi_universal Spec.pi_fk_sound
  Spec.pi_plan_fixed_given_faithful Spec.sigma_pointwise Spec.base_saturate_correct
  Spec.lit_bridge Spec.pi_plan_fixed_provable Spec.base_decide Spec.base_sig
  Spec.base_typeside.
From CqlCoq Require Proofs.pi_fk_path_comp_long Proofs.pi_fk_path_comp_reduce
  Proofs.pi_fk_path_comp_short Proofs.pi_fk_path_comp_want Proofs.pi_fk_target_sound
  Proofs.base_transform_id_comp Proofs.pi_plan_fixed_given_faithful
  Proofs.pi_plan_fixed_provable Proofs.pi_inst Proofs.lit_bridge
  Proofs.delta_pres_shift_eqs_gap_att3 Proofs.pi_fk_path_comp_faith
  Proofs.pi_fk_path_comp_wide_iface Proofs.pi_fk_path_comp_wide_reduce.
Set Warnings "-register-all".

Section LongW.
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
Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation DIR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI).
Local Abbreviation DYR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY).
Local Abbreviation EQI w v := (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
Local Abbreviation IMG a g := (Spec.base_transform.tf_sk_img
    (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf a) g).
Local Abbreviation REL P P' ks alpha := (Proofs.pi_fk_path_comp_reduce.pfc_rel V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec Fk2_eq_dec P P' ks alpha).
Local Abbreviation THI ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP
    (Spec.pi_inst.po_declared o) ts).
Local Abbreviation WIDE w v := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
    [] w v).
Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation DPRES P := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
Local Abbreviation TFA T u := (Spec.base_transform.tf_apply RD YD T u).
Local Abbreviation FULL f :=(f V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o).
Local Abbreviation FAITH fk_var := (Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M).
Local Abbreviation SETTING fk_var := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o).

Definition pflw_agree_at (P P' : PART) (ks : list Fk2) (alpha beta : ELEM)
    (x' : nat) (att : Att2) : Prop :=
  exists x w v,
    pfc_path_row Fk2_eq_dec P P' ks x' = Some x
    /\ IMG beta (inr (x', att)) = Some w
    /\ IMG alpha (inr (x, att)) = Some v
    /\ WIDE w v.

Definition pflw_agree (P P' : PART) (ks : list Fk2) (alpha beta : ELEM) : Prop :=
  forall x' att, In (inr (x', att)) (map fst (Spec.pi_inst.pp_plan P')) ->
    pflw_agree_at P P' ks alpha beta x' att.

Definition pflw_fixed_step : Prop :=
  forall t j (P : PART) (alpha : ELEM) ks t' j' (P' : PART) (beta : ELEM) x' att s,
    LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
    LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
    Forall2 (REL P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
    Spec.base_saturate.key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (inr (x', att)) (Spec.pi_inst.pp_plan P') = Some (Some s) ->
    pflw_agree_at P P' ks alpha beta x' att.

Section InnerW.
Hypothesis Hpi : PI = Spec.pi_inst.pi_ok o.
Hypothesis HdI : DIR.
Hypothesis HdY : DYR.
Hypothesis Hsch : Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M.
Hypothesis HS : NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).

Lemma pflw_agree_nil t (P : PART) (alpha : ELEM) :
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  pflw_agree P P [] alpha alpha.
Proof.
  intros HP Ha x' att Hin.
  destruct (FULL Proofs.pi_fk_path_comp_long.pfl_agree_nil Hpi HdI Hsch t P alpha HP Ha x' att Hin)
    as (x & w & v & H1 & H2 & H3 & H4).
  exists x, w, v. repeat split; try assumption.
  exact (FULL Proofs.pi_fk_path_comp_wide_reduce.pfcw_wide_of_eqI w v Hpi H4).
Qed.
(*... *)
Lemma pflw_agree_path (Hfix : pflw_fixed_step)
    (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :
  forall ks t j (P : PART) (alpha : ELEM) t' j' (P' : PART) (beta : ELEM),
  LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
  LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
  pflw_agree P P' ks alpha beta.
Proof.
  induction u as [v| | |k a IH| | |];
    intros ks t j P alpha t' j' P' beta HP Ha Hks Hend Hev HP' Hb;
    cbn [pfc_path_fks] in Hks; try discriminate Hks.
  - destruct (V_eq_dec v x) as [->|]; [|discriminate Hks].
    injection Hks as <-. cbn [pfc_path_end] in Hend. injection Hend as <-.
    cbn [Spec.pi_fk_sound.pfs_eval] in Hev.
    destruct (V_eq_dec x x) as [_|n]; [|contradiction].
    assert (Hj : j' = j) by congruence. subst j'.
    rewrite HP in HP'. injection HP' as <-. rewrite Ha in Hb. injection Hb as <-.
    exact (pflw_agree_nil t P alpha HP (nth_error_In _ _ Ha)).
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|] eqn:Ha0; [|discriminate Hks].
    injection Hks as <-.
    assert (Hks : pfc_path_fks V_eq_dec x (t_fk k a) = Some (ks0 ++ [k])).
    { cbn [pfc_path_fks]. rewrite Ha0. reflexivity. }
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ ks0 k t t' Hend)
      as (tm & Hend0 & Hk).
    assert (Hend1 : pfc_path_end En2_eq_dec Fk2_eq_dec TS tm [k] = Some t').
    { cbn [pfc_path_end]. rewrite Hk.
      destruct (En2_eq_dec tm tm) as [_|n]; [reflexivity|contradiction]. }
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o x a Hpi
                ks0 t j P alpha tm HP Ha Ha0 Hend0) as (jm & Pm & gamma & Hevm & HPm & Hgm).
    pose proof (IH ks0 t j P alpha tm jm Pm gamma HP Ha eq_refl Hend0 Hevm HPm Hgm) as HA0.
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_step_exists java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o tm jm Pm
                gamma k t' Hpi HPm Hgm Hk) as (l & j1 & Hl & Hk1).
    pose proof Hev as Hev0.
    cbn [Spec.pi_fk_sound.pfs_eval] in Hev. rewrite Hevm in Hev.
    unfold Spec.pi_universal.pu_key_eq_dec in Hev. rewrite Hl, Hk1 in Hev.
    assert (Hj : j' = j1) by congruence. subst j'.
    destruct (FULL Proofs.pi_fk_path_comp_reduce.pfc_reach_rel x (t_fk k a) Hpi HdY HS
                (ks0 ++ [k]) t j P alpha t' HP Ha Hks Hend)
      as (j2 & P2 & beta2 & Hev2 & HP2 & Hb2 & HF).
    assert (Hj2 : j2 = j1) by congruence. subst j2.
    rewrite HP' in HP2. injection HP2 as <-. rewrite Hb in Hb2. injection Hb2 as <-.
    intros x' att Hin.
    destruct (Proofs.pi_fk_path_comp_long.pfl_key_some (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) _ _ Hin)
      as [[s|] Hlk].
    + exact (Hfix t j P alpha (ks0 ++ [k]) t' j1 P' beta x' att s
               HP Ha Hend HP' Hb HF Hlk).
    + assert (Hfree : In (inr (x', att))
                (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
                   (Spec.pi_inst.pp_plan P'))).
      { unfold Spec.pi_inst.pi_free. apply in_map_iff.
        exists (inr (x', att), None). split; [reflexivity|].
        apply filter_In. split; [|reflexivity].
        exact (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Hlk). }
      destruct (FULL Proofs.pi_fk_path_comp_short.pfs_want_one tm jm Pm gamma l k t' j1
                  P' beta Hpi HdI HdY Hsch HPm Hgm Hl Hk1 HP' Hb Hend1)
        as (want & Hw & HAw).
      pose proof Hw as Hw'. unfold pfc_pre_want in Hw'.
      apply Proofs.pi_fk_path_comp_short.pfs_omap_Forall2 in Hw'.
      destruct (Proofs.pi_fk_path_comp_long.pfl_forall2_in_l _ _ _ _ Hw' Hfree) as ([g0 v1] & Hin1 & Hf).
      cbv beta iota in Hf.
      destruct (pfc_path_row Fk2_eq_dec Pm P' [k] x') as [x1|] eqn:Hr1;
        [|discriminate Hf].
      destruct (IMG gamma (inr (x1, att))) as [v1'|] eqn:Hv1;
        [|discriminate Hf].
      injection Hf as Hg0 Hv0. subst g0 v1'.
      destruct (HAw (inr (x', att)) v1 Hin1) as (w & Hwimg & Heq1).
      destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part tm Pm Hpi HPm)
        as (HPmin & _ & _).
      assert (Hinm : In (inr (x1, att)) (map fst (Spec.pi_inst.pp_plan Pm))).
      { rewrite <- (FULL Proofs.pi_fk_path_comp_want.pfw_alpha_keys Pm gamma Hpi HPmin
                      (nth_error_In _ _ Hgm)).
        exact (Proofs.pi_fk_path_comp_long.pfl_assoc_in _ _ _ _ Hv1). }
      destruct (HA0 x1 att Hinm) as (xr & w2 & v & Hrow0 & Hw2 & Hv & Heq2).
      rewrite Hv1 in Hw2. injection Hw2 as <-.
      destruct (FULL Proofs.pi_fk_path_comp_long.pfl_sorted Hpi HdI HdY Hsch t P alpha (ks0 ++ [k]) t' P' beta x' att HP
                  (nth_error_In _ _ Ha) Hend HP' (nth_error_In _ _ Hb) Hin)
        as (ty & x0 & w0 & v0 & Hr0 & Hw0 & Hv00 & Sw & Sv).
      rewrite (FULL Proofs.pi_fk_path_comp_long.pfl_row_compose Hpi HdY t tm t' P Pm P' ks0 k x' x1 xr HP HPm HP' Hend0 Hend1
                 Hr1 Hrow0) in Hr0.
      injection Hr0 as <-.
      rewrite Hwimg in Hw0. injection Hw0 as <-.
      rewrite Hv in Hv00. injection Hv00 as <-.
      exists xr, w, v. split; [|split; [exact Hwimg|split; [exact Hv|]]].
      * exact (FULL Proofs.pi_fk_path_comp_long.pfl_row_compose Hpi HdY t tm t' P Pm P' ks0 k x' x1 xr HP HPm HP' Hend0 Hend1
                 Hr1 Hrow0).
      * exact (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 _ _ _ w v1 v
                 (FULL Proofs.pi_fk_path_comp_wide_reduce.pfcw_wide_of_eqI w v1 Hpi Heq1) Heq2).
Qed.

(* Agreement at the free nulls is the want part. *)

Lemma pflw_want_of_agree t (P : PART) (alpha : ELEM) ks t' (P' : PART) (beta : ELEM) :
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  LKP t' = Some P' ->
  pflw_agree P P' ks alpha beta ->
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ forall g v, In (g, v) want -> exists w, IMG beta g = Some w /\ WIDE w v.
Proof.
  intros HP Ha Hend HP' HA.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfc_want_exists t P alpha ks t' P'
              Hpi HdY HP Ha HP' Hend) as (want & Hw).
  exists want. split; [exact Hw|]. intros g v Hin.
  destruct (Proofs.pi_fk_path_comp_want.pfc_want_entry V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Fk2_eq_dec Att2_eq_dec P P' ks alpha want g v Hw Hin)
    as (x' & att & x & -> & Hfree & Hrow & Hv).
  destruct (HA x' att (Proofs.pi_fk_path_comp_want.pfw_free_in _ _ Hfree))
    as (x0 & w & v0 & Hrow0 & Hw0 & Hv0 & Heq).
  rewrite Hrow in Hrow0. injection Hrow0 as <-.
  rewrite Hv in Hv0. injection Hv0 as <-.
  exists w. split; [exact Hw0|exact Heq].
Qed.

End InnerW.

(* Values y declares that are accepted are lit_ok for D's schema. *)
Lemma pflw_y_ok fk_var (Hset : SETTING fk_var) t (P' : PART) :
  LKP t = Some P' ->
  forall p, In p (Spec.pi_plan_fixed_provable.ppf_y_values java_tys obj_test Ty_eq_dec M
      (Spec.pi_inst.pp_en P')) ->
  Spec.sigma_pointwise.lit_ok java_tys obj_test
    (Spec.base_instance.inst_sch (DPRES P')) p.
Proof.
  intros HP' p Hp.
  destruct Hset as (Hs1 & Hs2 & Hts & Hmw & _ & _ & _ & _ & HdY & Hpi).
  destruct (FULL Proofs.pi_fk_path_comp_long.pfl_runs t P' Hpi HP') as (YA & E1 & E2 & E3).
  pose proof (Proofs.delta_pres_shift_eqs_gap_att3.g3_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3) as Esch.
  rewrite (Proofs.pi_fk_path_comp_long.pfl_lkp_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En2_eq_dec o t P' HP') in Hp.
  unfold Spec.pi_plan_fixed_provable.ppf_y_values, Spec.pi_universal.pu_term_values in Hp.
  apply filter_In in Hp. destruct Hp as [_ Hacc].
  apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
           java_tys obj_test Ty_eq_dec _ p)).
  unfold Spec.lit_bridge.lb_accepted. rewrite Esch, Hts. exact Hacc.
Qed.

Lemma pflw_fixed_step_proof fk_var (Hfa : FAITH fk_var)
    (Hshift : Proofs.pi_fk_path_comp_wide_iface.pflw_shift_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec dI dY fuel size M IP o)
    (Hkept : Proofs.pi_fk_path_comp_wide_iface.pflw_kept_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec dI dY fuel size M IP o)
    (Hset : SETTING fk_var) : pflw_fixed_step.
Proof.
  unfold pflw_fixed_step.
  intros t j P alpha ks t' j' P' beta x' att s HP Ha Hend HP' Hb HF Hpl.
  apply nth_error_In in Ha, Hb.
  pose proof Hset as Hset0.
  pose proof Hset as (Hs1 & Hs2 & Hts & Hmw & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (HPin & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t' P' Hpi HP') as (HP'in & _).
  pose proof (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Hpl) as Hpl'.
  (* B *)
  destruct (FULL Proofs.pi_fk_path_comp_long.pfl_plan_info P' _ s Hpi HP'in Hpl')
    as (_ & Hpls).
  pose proof (Proofs.pi_plan_fixed_given_faithful.pi_plan_fixed_given_faithful_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o P' (inr (x', att)) s Hs1 Hs2 Hts Hmw HdY Hfa Hpi HP'in Hpl') as Heq.
  assert (Hlit : Proofs.pi_fk_path_comp_wide_iface.pflw_litD V Ty Sym En1 Fk1 Att1 Att2 Obj Cls
                   java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec Att2_eq_dec Obj_eq_dec (DPRES P') (t_sk (inr (x', att))) s).
  { refine (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD
              Obj_eq_dec En1_eq_dec (DPRES P') (t_sk (inr (x', att))) s)
              (ex_intro _ _ (conj _ Heq))).
    apply Forall_forall. intros p Hp.
    exact (pflw_y_ok fk_var Hset0 t' P' HP' p Hp). }
  (* C *)
  destruct (Hshift fk_var t t' ks P P' Hset0 HP HP' Hend) as (h & Eh & Hsh).
  destruct (Hsh _ _ Hlit) as (a' & b' & Ha' & Hb' & Hlitd).
  destruct (FULL Proofs.pi_fk_path_comp_long.pfl_shift_img fk_var Hset0 t t' ks P P' h HP HP' Hend Eh)
    as (Hsk & Hgen).
  destruct (Hsk x' att a' Ha') as (x & Hrow & ->).
  assert (Hplb : Proofs.pi_fk_path_comp_long.pfl_plain b').
  { refine (Proofs.pi_fk_path_comp_long.pfl_plain_apply RD YD h _ s b' Hpls Hb').
    intros r' Y HY. destruct (Hgen r' Y HY) as (x0 & en & _ & -> & _). constructor. }
  (* D *)
  destruct (Hkept fk_var P alpha _ _ Hset0 HPin Ha Hlitd) as (u & u' & Hu & Hu' & HeqW).
  apply Proofs.base_transform_id_comp.tfa_sk_inv in Hu.
  (* E *)
  destruct (Proofs.pi_plan_fixed_provable.pi_plan_fixed_image_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P' beta _ s
              Hpi HP'in Hb Hpl) as (w & Hw & Hws).
  assert (Euw : u' = w).
  { exact (Proofs.pi_fk_path_comp_long.pfl_plain_comp RD YD RD YD (Spec.pi_inst.pe_tf beta) h
             (Spec.pi_inst.pe_tf alpha)
             (FULL Proofs.pi_fk_path_comp_long.pfl_gen_agree fk_var Hset0 t t' ks P P' alpha beta h
                HP HP' Hend Ha Hb HF Eh)
             s b' u' w Hpls Hb' Hu' Hws). }
  subst u'.
  (* F *)
  exists x, w, u. split; [exact Hrow|]. split; [exact Hw|]. split; [exact Hu|].
  exact (Proofs.lit_bridge.lit_provable_sym_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           _ _ _ u w HeqW).
Qed.

Lemma pflw_want_long_here
    (Hshift : Proofs.pi_fk_path_comp_wide_iface.pflw_shift_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec dI dY fuel size M IP o)
    (Hkept : Proofs.pi_fk_path_comp_wide_iface.pflw_kept_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec dI dY fuel size M IP o)
    (Hfa : forall fk_var : V, FAITH fk_var) :
  FULL Proofs.pi_fk_path_comp_wide_reduce.pfcw_want_long.
Proof.
  unfold Proofs.pi_fk_path_comp_wide_reduce.pfcw_want_long.
  intros fk_var x u ks t j alpha t' j' P P' beta _ Hset HS Hks Hend HP Ha Hev HP' Hb HF.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & _ & _ & _ & Hsch & _ & HdI & HdY & Hpi).
  pose proof (pflw_fixed_step_proof fk_var (Hfa fk_var) Hshift Hkept Hset) as Hfix.
  pose proof (pflw_agree_path Hpi HdI HdY Hsch HS Hfix x u ks t j P alpha t' j' P' beta
                HP Ha Hks Hend Hev HP' Hb) as HA.
  exact (pflw_want_of_agree Hpi HdY t P alpha ks t' P' beta HP (nth_error_In _ _ Ha)
           Hend HP' HA).
Qed.

End LongW.

Theorem pfcw_want_long_all_of_steps :
  Proofs.pi_fk_path_comp_wide_iface.pflw_shift_all ->
  Proofs.pi_fk_path_comp_wide_iface.pflw_kept_all ->
  Proofs.pi_fk_path_comp_wide_reduce.pfcw_want_long_all.
Proof.
  intros Hs Hk.
  unfold Proofs.pi_fk_path_comp_wide_reduce.pfcw_want_long_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  exact (pflw_want_long_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
           obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
           (Hs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
           (Hk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
           (fun fk_var => Proofs.pi_fk_path_comp_faith.pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)).
Qed.

Print Assumptions pfcw_want_long_all_of_steps.
