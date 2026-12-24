(* Piece pi-fk-path-comp-wide: step C, wide
   (pflw_shift_all of pi_fk_path_comp_wide_iface.v).
   Route: dpse_from_gaps2 (delta_pres_shift_eqs_reduce2.v) with its last
   step replaced by gcw_main (pi_fk_path_comp_wide_cong.v), wrapped in and
   out with the lit bridge (lit_bridge.v). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.pi_universal Spec.sigma_pointwise Spec.base_collage Spec.base_instance
  Spec.base_saturate_correct Spec.base_transform Spec.base_talg Spec.delta_pres_shift_eqs
  Spec.base_term_type Spec.base_decide Spec.base_decide_sound Spec.base_sig
  Spec.prov_eq_cong_declared Spec.lit_bridge Spec.base_typeside.
From CqlCoq Require Proofs.pi_fk_path_comp_long Proofs.pi_fk_path_comp_wide_iface
  Proofs.pi_fk_path_comp_wide_cong Proofs.pi_fk_path_comp_want
  Proofs.delta_pres_shift_eqs_reduce Proofs.delta_pres_shift_eqs_reduce2
  Proofs.delta_pres_shift_eqs_gap_att Proofs.delta_pres_shift_eqs_gap_fk
  Proofs.delta_pres_shift_eqs_gap_struct Proofs.delta_pres_shift_eqs_gap_att2
  Proofs.delta_pres_shift_eqs_gap_att3 Proofs.delta_pres_shift_eqs_gap_att4
  Proofs.delta_pres_shift_eqs_gap_eqs Proofs.delta_pres_shift_eqs_gap_vals
  Proofs.delta_pres_shift_eqs_row Proofs.ytab_nf_compose_b
  Proofs.declare_monotone Proofs.lit_bridge.
Set Warnings "-register-all".

Section Core.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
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
Hypothesis Hh : Proofs.delta_pres_shift_eqs_reduce.dpse_hyps java_tys obj_test
                 V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                 Att2_eq_dec Obj_eq_dec dY fuel M t tm ks YT YTm YA YAm DO DOm.

Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).

Lemma pfws_core :
  exists h,
    Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks
      (Spec.delta_inst.dlo_pres DOm) (Spec.delta_inst.dlo_pres DO) = Some h
    /\ Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DOm)
       = Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DO)
    /\ forall L a b,
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory
           (Spec.pi_inst.pi_declare
              (Spec.base_collage.inst_collage (Spec.delta_inst.dlo_pres DOm)) L)) [] a b ->
      exists a' b',
        Spec.base_transform.tf_apply RD YD h a = inl a'
        /\ Spec.base_transform.tf_apply RD YD h b = inl b'
        /\ Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec
             (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.delta_inst.dlo_pres DO)
                (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
                   (Spec.delta_inst.dlo_pres DOm) ++ L)) a' b'.
Proof.
  pose proof Proofs.delta_pres_shift_eqs_gap_fk.dpse_gap_fk_proof as Gfk.
  pose proof (Proofs.delta_pres_shift_eqs_gap_att.dga_gap_att_from_steps
                Proofs.delta_pres_shift_eqs_gap_att2.dga_att_same_proof
                (Proofs.delta_pres_shift_eqs_gap_att4.dga_att_sorted_from_same
                   Proofs.delta_pres_shift_eqs_gap_att2.dga_att_same_proof)) as Gatt.
  pose proof (Proofs.delta_pres_shift_eqs_gap_att.dga_gap_talg_from_steps
                Proofs.delta_pres_shift_eqs_gap_att3.dga_talg_col_proof
                Proofs.delta_pres_shift_eqs_gap_att2.dga_talg_sch_proof) as Gtalg.
  pose proof Proofs.delta_pres_shift_eqs_gap_struct.dpse_gap_gens_sks_proof as Ggs.
  pose proof Proofs.delta_pres_shift_eqs_gap_eqs.dpse_gap_eqs_proof as Geqs.
  pose proof Proofs.delta_pres_shift_eqs_gap_vals.dpse_gap_vals_proof as Gvals.
  pose proof Hh as Hh0.
  destruct Hh0 as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
  pose proof (Gvals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ Hh) as Hcov.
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
  assert (Hcov' : Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover
            (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
               (Spec.delta_inst.dlo_pres DOm))
            (Spec.base_transform.tf_src h) (Spec.base_transform.tf_dst h)).
  { rewrite Es, Ed. exact Hcov. }
  assert (Hsch : Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DOm)
               = Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DO)).
  { rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YTm YAm DOm HDm).
    rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YT YA DO HD).
    reflexivity. }
  split; [exact Hsch|].
  intros L a b Hab.
  rewrite <- Es in Hab.
  destruct (Proofs.pi_fk_path_comp_wide_cong.gcw_main V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec RD YD RD YD Obj_eq_dec En1_eq_dec
              (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
                 (Spec.delta_inst.dlo_pres DOm)) h L Hcov'
              (eq_ind_r (fun X => Spec.base_instance.inst_sch X
                 = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
                 (eq_ind_r (fun X => _ = Spec.base_instance.inst_sch X) Hsch Ed) Es)
              (conj HG (conj HS HE)) a b Hab) as (a' & b' & Ha & Hb & Hp).
  rewrite Ed in Hp.
  exists a', b'. repeat split; assumption.
Qed.

End Core.

Lemma pfws_pu_ok {V Ty En Sym Fk Att Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (S S' : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (p : Obj * Ty) :
  S = S' ->
  Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))) p = true ->
  Spec.sigma_pointwise.lit_ok java_tys obj_test S' p.
Proof.
  intros <- H.
  exact (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof V Ty En Sym Fk Att Obj Cls
                  java_tys obj_test Ty_eq_dec S p) H).
Qed.

Theorem pflw_shift_all_proof : Proofs.pi_fk_path_comp_wide_iface.pflw_shift_all.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  unfold Proofs.pi_fk_path_comp_wide_iface.pflw_shift_here.
  intros fk_var t t' ks P P' Hset HP HP' Hend.
  destruct Hset as (Hs1 & Hs2 & Hts & Hmw & _ & _ & _ & _ & HdY & Hpi).
  pose proof (Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel HdY) as Hans.
  destruct (Proofs.pi_fk_path_comp_long.pfl_runs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
              Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t P Hpi HP) as (YA & E1 & E2 & E3).
  destruct (Proofs.pi_fk_path_comp_long.pfl_runs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
              Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t' P' Hpi HP') as (YAm & E1m & E2m & E3m).
  destruct (pfws_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t t' ks
              (Spec.pi_inst.pp_ytab P) (Spec.pi_inst.pp_ytab P') YA YAm
              (Spec.pi_inst.pp_delta P) (Spec.pi_inst.pp_delta P')
              (conj Hs2 (conj Hts (conj E1 (conj E2 (conj E3 (conj E1m (conj E2m (conj E3m
                (conj (fun Z q _ Hq => Hans Z q Hq) (conj (fun Z q _ Hq => Hans Z q Hq)
                   Hend))))))))))) as (h & Eh & Hsch & Hmain).
  exists h. split; [exact Eh|].
  intros a b Hab.
  unfold Proofs.pi_fk_path_comp_wide_iface.pflw_litD in Hab.
  apply (proj1 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En1 Sym Fk1 Att1 _ _ Obj Cls
          java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
          Obj_eq_dec En1_eq_dec _ a b)) in Hab.
  destruct Hab as (L & HL & Heq).
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Heq.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Heq.
  destruct (Hmain _ a b Heq) as (a' & b' & Ha & Hb & Hp).
  exists a', b'. split; [exact Ha|]. split; [exact Hb|].
  unfold Proofs.pi_fk_path_comp_wide_iface.pflw_litD.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En1 Sym Fk1 Att1 _ _ Obj Cls
          java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
          Obj_eq_dec En1_eq_dec _ a' b')).
  exists (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
            (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P'))
          ++ (L ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage
                    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P'))))) [a; b])).
  split.
  - apply Forall_app; split; [|apply Forall_app; split].
    + apply Forall_forall. intros p Hq.
      unfold Spec.delta_pres_shift_eqs.dpse_dm_values, Spec.pi_universal.pu_term_values in Hq.
      apply filter_In in Hq.
      exact (pfws_pu_ok java_tys obj_test Ty_eq_dec _ _ p Hsch (proj2 Hq)).
    + eapply Forall_impl; [|exact HL].
      intros p Hq. rewrite <- Hsch. exact Hq.
    + apply Forall_forall. intros p Hq.
      apply filter_In in Hq.
      exact (pfws_pu_ok java_tys obj_test Ty_eq_dec _ _ p Hsch (proj2 Hq)).
  - unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
    unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst in Hp.
    rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hp |- *.
    refine (Proofs.declare_monotone.declare_monotone_provable_proof _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              Obj_eq_dec En1_eq_dec _ _ _ [] a' b' _ Hp).
    apply incl_appl. apply incl_refl.
Qed.

Print Assumptions pflw_shift_all_proof.
