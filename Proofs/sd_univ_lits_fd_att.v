(* sd-universal-lits: proof of sdul_sdus_att (the lits
   attribute case, Proofs/sd_univ_lits_fd_iface.v).

   The statement equals the plain sdus_att except that its validity
   hypothesis is sdn_tf_valid_lits and its mapping hypothesis is
   map_respects_lits.  The plain proof never uses those two hypotheses,
   so the plain sort lemma sdua_sort (Proofs/sd_univ_gap_sdus_att.v) is
   reused as it is, and the attribute body (sdus_att_from) is copied
   with the name changed.  Nothing admitted, no axioms. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural
  Spec.sd_counit Spec.sigma_trans.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Spec.base_transform_id_comp Spec.delta_trans
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.sd_univ_gap_fd_same Proofs.sd_nat_gap_unit_en
  Proofs.delta_inst_valid Proofs.sd_base Proofs.sd_counit Proofs.sigma_trans
  Proofs.base_transform_id_comp Proofs.base_saturate_roundtrip
  Proofs.sd_natural Proofs.sigma_pointwise Proofs.base_decide_sound
  Proofs.base_saturate_correct Proofs.base_talg Proofs.base_saturate
  Proofs.sd_univ_gap_fds_eval_sk Proofs.sd_nat_gap_counit_ty
  Proofs.sd_univ_gap_fds_sk Proofs.base_term Proofs.sort_with_check_agree
  Proofs.delta_null_types Proofs.check_sort_to_sort_of Proofs.base_collage.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

From CqlCoq Require Import Proofs.sd_univ_gap_sdus_att.
From CqlCoq Require Proofs.sd_univ_lits_fd_iface.


(* ------------------------------------------------------------------ *)
(* The attribute case, from the sort lemma.                            *)
(* ------------------------------------------------------------------ *)

Lemma sdul_sdus_att_from : sdua_sort_stmt -> Proofs.sd_univ_lits_fd_iface.sdul_sdus_att.
Proof.
  intro Hsort.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_sdus_att.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg.
  pose proof (Hsort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test
    fk_var dJ fuelJ M J JT JA D HM HJ HdJ HT HA HD) as Hsrt.
  clear Hsort.
  destruct HM as (_ & _ & _ & Hwf).
  pose proof HJ as [HschJ _].
  (* ---- D ---- *)
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M _ _ _ HD) as (HsP & HgP & Hdata).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec M JT JA D) as Hrows.
  assert (Hfst : forall r en, In (r, en) (dlo_rows D) -> fst r = en).
  { intros r en Hr. apply (proj1 (Hrows r en HD)) in Hr.
    destruct Hr as [_ (en2 & x & _ & _ & ->)]. reflexivity. }
  (* ---- J's tables ---- *)
  assert (HS : saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                 (map_dst M) (inst_collage J) = run_ok JT).
  { rewrite <- HschJ. exact HT. }
  assert (Hrt : forall x r, sat_repr JT x = Some r ->
                  talg_nf Fk2_eq_dec GenJ_eq_dec JT r = Some x).
  { intros x r Hrep. unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec x (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
  (* ---- the counit ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1)) as [HnK HsK].
  assert (Himg : forall y ty, In (y, ty) (inst_sks (dlo_pres D)) ->
    exists t,
      delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT
        (t_sk y) = dl_ok t /\
      tf_sk_img (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) (sdo_trans k) y
        = Some t).
  { intros y ty Hy. rewrite <- HsK in Hy.
    exact (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
             oB dB fuelB M J JT JA k y ty Hk Hy). }
  assert (Hgen : forall r en, In (r, en) (dlo_rows D) ->
    exists t, tf_gen_img (delta_row_eq_dec En1_eq_dec) (sdo_trans k) r = Some t
      /\ talg_nf Fk2_eq_dec GenJ_eq_dec JT t = Some (snd r)).
  { intros r en Hr.
    assert (Hr' : In r (map fst (inst_gens
                    (sgt_out_pres (sdo_sigma k))))).
    { rewrite HnK, HgP. apply in_map_iff. exists (r, en). split; [reflexivity|exact Hr]. }
    apply in_map_iff in Hr'. destruct Hr' as [[r2 e2] [Er Hr2]].
    cbn [fst] in Er. subst r2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                oB dB fuelB M _ _ _ k r e2 Hk Hr2) as [t [Hrep Himg']].
    exists t. split; [exact Himg'|]. exact (Hrt _ _ Hrep). }
  (* ---- the foreign key steps ---- *)
  assert (Hfk : forall a x k0 b,
    In ((a, x), a) (dlo_rows D) ->
    assoc_lookup Fk1_eq_dec k0 (sch_fks (map_src M)) = Some (a, b) ->
    exists st path y, map_fk_img Fk1_eq_dec M k0 = Some (st, path)
      /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec JT
           path x = dl_ok y
      /\ In (Build_inst_eq (t_fk k0 (t_gen (a, x))) (t_gen (b, y)))
            (inst_eqs (dlo_pres D))
      /\ In ((b, y), b) (dlo_rows D)).
  { intros a0 x k0 b0 Hr E.
    destruct (Hdata (a0, x) a0 Hr) as (dd & Hdd & Hsub).
    assert (Hkin : In (k0, b0) (fks_from En1_eq_dec Fk1_eq_dec (map_src M) a0)).
    { unfold fks_from. apply in_map_iff. exists (k0, (a0, b0)).
      split; [reflexivity|]. apply filter_In.
      split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Fk1_eq_dec _ k0 (a0, b0) E)|].
      cbn.
      destruct (En1_eq_dec a0 a0) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (Proofs.sd_nat_gap_unit_en.sdng4_row_fk V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M _ _ (a0, x) a0 dd k0 b0 Hdd Hkin) as [y0 [Hy0 Hin]].
    unfold delta_fk in Hy0.
    destruct (map_fk_img Fk1_eq_dec M k0) as [[st path]|] eqn:Hm; [|discriminate].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hy0) as [y [Hp H1]].
    rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc, E in H1.
    injection H1 as <-.
    exists st, path, y. split; [reflexivity|]. split; [exact Hp|].
    split; [exact (Hsub _ Hin)|].
    destruct (fk_step' (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec)
                java_tys obj_test fk_var M Hwf k0 a0 b0 E)
      as (st' & path' & t2 & Himg' & Ha & Hb2 & Hs).
    rewrite Hm in Himg'. injection Himg' as <- <-.
    destruct (proj1 (Hrows (a0, x) a0 HD) Hr)
      as [_ (en2 & x' & Hen2 & Hx & Er)].
    injection Er as <-.
    rewrite Ha in Hen2. injection Hen2 as <-.
    destruct (pathA obj_test _ path (t_var fk_var) [(fk_var, st)] t2 Hs)
      as [e1 [Hv0 Hpt]].
    destruct (my_hs_var1 obj_test _ fk_var st fk_var (s_en e1) Hv0) as [_ Ee].
    injection Ee as ->.
    pose proof (Proofs.sd_univ_gap_fds_eval_sk.sdue_path_end En2_eq_dec
                  Fk2_eq_dec (map_dst M) path st t2 Hpt) as Hpe.
    destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
                GenJ_eq_dec (map_dst M) dJ fuelJ (inst_collage J) JT HS
                path st t2 x Hx Hpe) as [y' [Hy' Hin']].
    rewrite (Proofs.delta_inst_valid.delta_path_tables Fk2_eq_dec JT path x y Hp)
      in Hy'.
    injection Hy' as <-.
    apply (proj2 (Hrows (b0, y) b0 HD)). split.
    - unfold map_en_img in Hb2. apply (lk_some En1_eq_dec) in Hb2.
      apply maps_to_in in Hb2.
      pose proof Hwf as (_ & _ & _ & W4 & _).
      exact (proj2 (W4 b0 t2 Hb2)).
    - exists t2, y. split; [exact Hb2|]. split; [exact Hin'|reflexivity]. }
  (* ---- the attribute case ---- *)
  intros a au s t2 bt v Hs Hmt Hb Hv.
  destruct (ksort_att_inv _ _ _ _ _ Hs) as [s0 [Hlk Hsu]].
  pose proof Hlk as Hlk0.
  cbn [col_to_kb kb_syms] in Hlk.
  rewrite Proofs.sort_with_check_agree.swc_lk_att in Hlk.
  change (col_atts (inst_collage (dlo_pres D)))
    with (sch_atts (inst_sch (dlo_pres D))) in Hlk.
  rewrite HsP in Hlk.
  destruct (assoc_lookup Att1_eq_dec a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
    [|discriminate Hlk].
  cbn [option_map fst snd] in Hlk.
  injection Hlk as Es0 Es. subst s0 s.
  (* u is provably a row *)
  destruct (Proofs.sd_univ_gap_fds_eval_sk.sdue_main
              (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk au en Hsu)
    as (t0 & w0 & x0 & Ht0 & Hw0 & Hn0 & Hr0 & Hpv0).
  cbn [map_trans_term] in Hmt. rewrite Ht0 in Hmt.
  destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Eimg; [|discriminate Hmt].
  injection Hmt as <-.
  (* D's equation for a at the row *)
  destruct (Hdata (en, x0) en Hr0) as (dd & Hdd & Hsub).
  assert (Hain : In (a, ty) (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)).
  { unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
    split; [reflexivity|]. apply filter_In.
    split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Att1_eq_dec _ a (en, ty) Ea)|].
    cbn.
    destruct (En1_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
  destruct (sdua_row_att V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M _ _ (en, x0) en dd a ty Hdd Hain)
    as (val & e & Hval & He & Hine).
  pose proof (sdua_embed_dc _ _ He) as Edc.
  unfold delta_att in Hval. rewrite Eimg in Hval.
  cbn [dl_of_option dl_bind snd] in Hval.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval) as [ret [Hret Hval1]].
  cbn beta in Hval1.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval1) as [tr [Htr Hiy]].
  cbn beta in Hiy.
  pose proof (sdua_roundtrip Hrt ret tr val Htr Hiy) as Eval.
  subst val.
  pose proof (sdua_atty (ai_var img) t0 w0 x0 Hw0 Hn0 (ai_term img) bt v ret
                Hb Hv Hret) as Ev.
  subst v.
  apply Hsub in Hine. rewrite <- Edc in Hine.
  pose proof (Hsrt a en ty x0 img ret Hr0 Ea Eimg Hret Hine) as Hsr.
  assert (Hsl : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec)
                  (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) []
                  (t_att a (t_gen (en, x0))) = Some (inl ty)).
  { eapply ksort_att_intro; [exact Hlk0|].
    exact (Proofs.sd_univ_gap_fds_eval_sk.sdue_gen_sort HgP Hfst _ _ Hr0). }
  unfold pres_provable.
  apply pv_trans with (t' := t_att a (t_gen (en, x0))).
  - apply pv_att with (s := inl ty).
    + exact Hpv0.
    + exact Hs.
    + exact Hsl.
  - apply pv_ax with (s := inl ty).
    + unfold col_theory, col_to_kb. cbn [kb_eqs].
      apply in_map_iff.
      exists (inst_eq_to_col (Build_inst_eq (t_att a (t_gen (en, x0)))
                (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj ret))).
      split; [reflexivity|].
      unfold inst_collage. cbn zeta. cbn [col_eqs].
      apply in_or_app. right. apply in_map. exact Hine.
    + intros ? ? [].
    + exact Hsl.
    + exact Hsr.
Qed.

(* ------------------------------------------------------------------ *)
(* The attribute case.                                                 *)
(* ------------------------------------------------------------------ *)


(* ------------------------------------------------------------------ *)
(* The lits attribute case.                                            *)
(* ------------------------------------------------------------------ *)

Lemma sdul_sdus_att_proof : Proofs.sd_univ_lits_fd_iface.sdul_sdus_att.
Proof. exact (sdul_sdus_att_from Proofs.sd_univ_gap_sdus_att.sdua_sort). Qed.

Print Assumptions sdul_sdus_att_proof.
