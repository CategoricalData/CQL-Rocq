(* Piece sd-valid: the step
   Proofs.sd_valid_cresp_iface.sdvcr_step_fk. Helpers carry the prefix
   sdvcrf_. Nothing assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_cresp_iface Proofs.sd_valid_counit_shape
  Proofs.sd_counit Proofs.sigma_tables Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.sd_nat_gap_counit_ty Proofs.sd_nat_lits_bridge
  Proofs.map_trans_respects_tables Proofs.sigma_pw_trans_sort
  Proofs.sigma_pointwise Proofs.sd_valid_deqs_asm Proofs.base_saturate
  Proofs.delta_comp_nested_finishes Proofs.base_saturate_correct
  Proofs.base_saturate_roundtrip.
From CqlCoq Require Spec.base_decide_sound Spec.sd_valid Spec.map_respects_lits
  Spec.pi_universal Spec.delta_inst_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section Path.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Context (Vd : forall x y : V, {x = y} + {x <> y})
          (Tyd : forall x y : Ty, {x = y} + {x <> y})
          (Symd : forall x y : Sym, {x = y} + {x <> y})
          (Fkd : forall x y : Fk, {x = y} + {x <> y})
          (Attd : forall x y : Att, {x = y} + {x <> y})
          (Gend : forall x y : Gen, {x = y} + {x <> y})
          (Skd : forall x y : Sk, {x = y} + {x <> y})
          (Objd : forall x y : Obj, {x = y} + {x <> y})
          (End : forall x y : En, {x = y} + {x <> y}).

  Local Abbreviation PP := (pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PE := (pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma sdvcrf_fk_sort
      (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) k u a b :
    key_lookup Fkd k (sch_fks (inst_sch I)) = Some (a, b) ->
    PE I a u -> PE I b (t_fk k u).
  Proof.
    intros E H.
    unfold pres_en_term, Spec.base_decide_sound.sort_of, col_theory in *.
    eapply Proofs.map_trans_respects_tables.ksort_fk_intro; [|exact H].
    rewrite Proofs.sigma_pw_trans_sort.ks_fk.
    change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    change (assoc_lookup Fkd k (sch_fks (inst_sch I)))
      with (key_lookup Fkd k (sch_fks (inst_sch I))).
    rewrite E. reflexivity.
  Qed.

  Lemma sdvcrf_path
      (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (Hs : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End I T)
      (p : list Fk) :
    forall f f' x u t,
      Spec.delta_inst_valid.path_end End Fkd (inst_sch I) f p = Some f' ->
      In (x, (f, t)) (sat_rows T) ->
      PE I f u -> PP I u t ->
      forall y, Spec.delta_inst_valid.tables_path Fkd T p x = Some y ->
      exists t', In (y, (f', t')) (sat_rows T) /\ PP I (apply_path p u) t'.
  Proof.
    induction p as [|k p IH]; intros f f' x u t Hpe Hrow Hu Hpv y Hp;
      cbn [Spec.delta_inst_valid.path_end Spec.delta_inst_valid.tables_path] in Hpe, Hp.
    - injection Hpe as <-. injection Hp as <-. exists t. split; [exact Hrow|exact Hpv].
    - destruct (key_lookup Fkd k (sch_fks (inst_sch I))) as [[e0 e1]|] eqn:Hk;
        [|discriminate].
      destruct (End e0 f) as [<-|N]; [|discriminate].
      destruct (sat_fk Fkd T k x) as [z|] eqn:Hz; [|discriminate].
      destruct Hs as (_ & Hrep & _ & _ & Hfkc & _).
      pose proof (Hrep x e0 t Hrow) as Ht.
      pose proof (sdvcrf_fk_sort I k u e0 e1 Hk Hu) as Su.
      pose proof (sdvcrf_fk_sort I k t e0 e1 Hk Ht) as St.
      destruct (Hfkc x e0 e1 t k Hrow St) as (z' & r' & Hz' & Hrz & Hpv').
      rewrite Hz in Hz'. injection Hz' as <-.
      assert (Pu : PP I (t_fk k u) r').
      { eapply Spec.base_decide_sound.pv_trans; [|exact Hpv'].
        apply Spec.base_decide_sound.pv_fk with (s := inr e1); [exact Hpv|exact Su|exact St]. }
      exact (IH e1 f' z (t_fk k u) r' Hpe Hrz Su Pu y Hp).
  Qed.
End Path.

Lemma sdvcrf_tf_path {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gd : forall x y : Gen1, {x = y} + {x <> y})
    (Sd : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (p : list Fk) :
  forall u w,
    Spec.base_transform.tf_apply Gd Sd T u = inl w ->
    Spec.base_transform.tf_apply Gd Sd T (Spec.base_translate.apply_path p u)
      = inl (Spec.base_translate.apply_path p w).
Proof.
  induction p as [|a p IH]; intros u w H; [exact H|].
  change (Spec.base_translate.apply_path (a :: p) u)
    with (Spec.base_translate.apply_path p (t_fk a u)).
  change (Spec.base_translate.apply_path (a :: p) w)
    with (Spec.base_translate.apply_path p (t_fk a w)).
  apply IH. cbn [Spec.base_transform.tf_apply]. rewrite H. reflexivity.
Qed.

Lemma sdvcr_step_fk_proof : Proofs.sd_valid_cresp_iface.sdvcr_step_fk.
Proof.
  unfold Proofs.sd_valid_cresp_iface.sdvcr_step_fk.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    HM _ HsJ _ HdJ _ _ JT JA HJT HJA Hk HD r en k e2 r' Hin Hfk HDF a b l rr
    Ha Hb Hl Hrr.
  pose proof (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run JP HJT) as HS0.
  pose proof (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ fuelJ JP JT HdJ HS0)
    as Hsat0.
  unfold Spec.base_saturate.saturate_inst in HS0.
  rewrite HsJ in HS0. rewrite HsJ in HJA.
  destruct HM as (HSs & _ & _ & HW).
  pose proof HW as HW'.
  destruct HW' as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  destruct HSs as (_ & HKF & HKA & _ & D5 & _).
  assert (W2 : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1d
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    exact (proj1 (D5 k0 e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0))). }
  assert (F : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1d
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1d M e = Some f
              /\ Spec.base_mapping.map_en_img En1d M e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1d M k0 = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2d Fk2d (Spec.base_mapping.map_dst M) f p
                 = Some f').
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    assert (Hh : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) k0)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1d _ k0
                (W9 k0 Hh)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1d Fk1d
      En2d Fk2d Att2d java_tys obj_test fk_var M HW (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k0 e e' q p Hk0 Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  destruct (Proofs.delta_inst_valid.delta_inst_fks_land_proof _ _ _ _ _ _ _ _ _ _ _ _
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    M dJ fuelJ (Spec.base_collage.inst_collage JP) JT JA
    (Spec.sd_counit.sdo_delta o) r en e2 k HS0 HJA HD W2 F Hin Hfk)
    as (fl & r'' & Hfl & Hr'' & Hin'').
  destruct (Proofs.delta_inst_valid.delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    M JT JA (Spec.sd_counit.sdo_delta o) r en e2 k HD Hin Hfk)
    as (q & p & y & fl' & Hq & Hp & Hfl' & Hy).
  rewrite Hfl in Hfl'. injection Hfl' as <-.
  rewrite Hr'' in Hy. injection Hy as ->.
  destruct (Proofs.delta_inst_valid.delta_fk_spec _ _ _ _ _ _ _ _ _ _ _ _
    Fk1d Fk2d M JT k r r' HDF) as (q' & p' & y0 & e1 & Hq' & Hp' & Hk' & Hy0).
  rewrite Hq in Hq'. injection Hq' as E1 E2. subst q' p'.
  rewrite Hp in Hp'. injection Hp' as E3. subst y0.
  pose proof (Proofs.base_saturate_roundtrip.fks_from_sch _ _ En1d Fk1d _ _ _ _ Hfk)
    as Hk1.
  rewrite Hk1 in Hk'. injection Hk' as _ Ee.
  assert (Er : r' = (e2, y)).
  { destruct r' as [ra rb]. cbn in Ee, Hy0. rewrite <- Ee, Hy0. reflexivity. }
  subst r'.
  pose proof (Proofs.base_saturate_correct.key_first _ _ Fk1d _ _ _ Hk1) as Hk0.
  destruct (F _ _ _ Hk0) as (f & f' & q' & p' & Hf & Hf' & Hq' & Hpe).
  rewrite Hq in Hq'. injection Hq' as E1 E2. subst q' p'.
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    M JT JA (Spec.sd_counit.sdo_delta o)) as HR.
  destruct (proj1 (HR r en HD) Hin) as (_ & en2 & x & Hen2 & Hx & Er).
  rewrite Hf in Hen2. injection Hen2 as E4. subst en2.
  subst r. cbn [snd] in Hp.
  (* generators *)
  destruct (Proofs.sd_counit.sd_counit_inv Hk) as (_ & Hs & HFg & _).
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ Vd En1d Fk1d Att1d M
              (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))
              (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma o))) Hsp)
    as (_ & _ & HGen & _).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d
              Att2d Gend Skd Objd M _ _ (Spec.sd_counit.sdo_delta o) HD)
    as [HgP _].
  assert (Hgen : forall rr0 e0,
      In (rr0, e0) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
      exists t,
        Spec.base_saturate.sat_repr JT (snd rr0) = Some t /\
        Spec.base_transform.tf_gen_img
          (Spec.delta_inst.delta_row_eq_dec En1d) (Spec.sd_counit.sdo_trans o) rr0
          = Some t).
  { intros rr0 e0 Hi.
    assert (Hi' : In (rr0, e0) (Spec.base_instance.inst_gens
                     (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))))
      by (rewrite HgP; exact Hi).
    destruct (Proofs.sd_counit.F2_in_l _ _ _ _ _ HGen _ Hi')
      as [[g' e'] [Hg' [Hfst Hmap]]].
    cbn in Hfst, Hmap. subst g'.
    exact (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M JP JT JA o rr0 e' Hk Hg'). }
  destruct (Hgen _ _ Hin) as (t1 & Hr1 & Hg1).
  destruct (Hgen _ _ Hin'') as (t2 & Hr2 & Hg2).
  cbn [snd] in Hr1, Hr2.
  (* rows *)
  pose proof Hsat0 as Hsat.
  destruct Hsat as (Hnd & Hrrow & _).
  destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in En2d JT f x) Hx)
    as (t0 & Hrow).
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row JT x f t0 Hnd Hrow) as Hr0.
  rewrite Hr0 in Hr1. injection Hr1 as <-.
  assert (Hu : Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fk2d Att2d
                 Gend Skd Objd En2d JP f t0) by exact (Hrrow _ _ _ Hrow).
  assert (Hpv : Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fk2d Att2d
                 Gend Skd Objd En2d JP t0 t0).
  { unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_refl; [|exact Hu].
    intros x0 s1 Hx0. destruct Hx0. }
  rewrite <- HsJ in Hpe.
  destruct (sdvcrf_path Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP JT Hsat0 p
              f f' x t0 t0 Hpe Hrow Hu Hpv y Hp) as (t' & Hrow' & Hpp).
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row JT y f' t' Hnd Hrow') as Hr'.
  rewrite Hr' in Hr2. injection Hr2 as <-.
  (* the two sides *)
  cbn [Spec.base_translate.map_trans_term] in Ha, Hb.
  rewrite Hq in Ha. injection Ha as <-. injection Hb as <-.
  assert (Hg1' : Spec.base_transform.tf_apply
            (Spec.delta_inst.delta_row_eq_dec En1d)
            (Spec.base_talg.talg_gen_eq_dec Att2d Skd) (Spec.sd_counit.sdo_trans o)
            (t_gen (en, x)) = inl t0).
  { cbn [Spec.base_transform.tf_apply]. rewrite Hg1. reflexivity. }
  pose proof (sdvcrf_tf_path _ _ _ p _ _ Hg1') as H1.
  pose proof (eq_trans (eq_sym H1) Hl) as E1. injection E1 as <-.
  cbn [Spec.base_transform.tf_apply] in Hrr. rewrite Hg2 in Hrr.
  injection Hrr as <-.
  exact (Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain java_tys obj_test
           Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP _ _ Hpp).
Qed.

Print Assumptions sdvcr_step_fk_proof.
