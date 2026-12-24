(* sd-universal-lits: Proofs.sd_univ_lits_fd_gr_iface.sdul_gr_eqs.
   Port of Proofs/sd_univ_gap_gr_eqs.v; helpers have the prefix sdulgq_. *)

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
  Spec.sd_counit Spec.sigma_trans Spec.base_mapping_eqs Spec.sigma_pointwise
  Spec.base_transform_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort
  Proofs.base_decide_sound.
From CqlCoq Require Spec.base_transform_id_comp Spec.delta_trans
  Spec.delta_inst_valid Spec.sd_natural_lits Spec.map_respects_lits
  Spec.pi_universal Spec.sigma_pointwise Spec.lit_bridge.
From CqlCoq Require Proofs.sd_univ_lits_fd_gr_iface Proofs.lit_bridge
  Proofs.sd4_ent_conserv Proofs.declare_monotone Proofs.sd_univ_lits_entity.
From CqlCoq Require Proofs.sd_univ_gap_fds_gen_row Proofs.sd_univ_gap_fds_eval_sk
  Proofs.sd_tri_gap_dt_gen_back Proofs.sigma_pw_trans_prov
  Proofs.sigma_pw_reflect_hs Proofs.sigma_types_commute_shape
  Proofs.sd_nat_gap_unit_en
  Proofs.delta_inst_valid Proofs.sd_counit Proofs.sigma_trans
  Proofs.base_transform_id_comp Proofs.base_saturate_roundtrip
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.sigma_pointwise.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Small facts.                                                        *)
(* ------------------------------------------------------------------ *)

(* A transform applied to a path of foreign keys, read backwards. *)
Lemma sdulgq_apply_path_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1d : forall x y : Gen1, {x = y} + {x <> y})
    (S1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (p : list Fk) :
  forall t a, tf_apply G1d S1d T (apply_path p t) = inl a ->
    exists a0, tf_apply G1d S1d T t = inl a0 /\ a = apply_path p a0.
Proof.
  induction p as [|k p IH]; intros t a H.
  - exists a. split; [exact H|reflexivity].
  - change (apply_path (k :: p) t) with (apply_path p (t_fk k t)) in H.
    destruct (IH _ _ H) as [a1 [H1 ->]].
    cbn [tf_apply] in H1.
    destruct (tf_apply G1d S1d T t) as [a0|m] eqn:E; [|discriminate H1].
    injection H1 as <-. exists a0. split; [reflexivity|reflexivity].
Qed.

(* An assoc lookup carried along a Forall2 that keeps the keys. *)
Lemma sdulgq_lk_F2 {G E1 E2 : Type} (d : forall x y : G, {x = y} + {x <> y})
    (img : E1 -> option E2) (l1 : list (G * E1)) (l2 : list (G * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ img (snd p) = Some (snd p')) l1 l2 ->
  forall g e1, assoc_lookup d g l1 = Some e1 ->
    exists e2, assoc_lookup d g l2 = Some e2 /\ img e1 = Some e2.
Proof.
  intro F. induction F as [|[g0 e0] [g0' e0'] l1 l2 [Ef Ei] F IH];
    intros g e1 H; cbn in H |- *; [discriminate H|].
  cbn [fst snd] in Ef, Ei. subst g0'.
  destruct (d g g0) as [_|_].
  - injection H as <-. exists e0'. split; [reflexivity|exact Ei].
  - exact (IH g e1 H).
Qed.

(* A row of an entity in tables (copy of delta_pres_obs_eqs.dpo_in_sat_en). *)
Lemma sdulgq_in_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en :
  In x (sat_en En_eq_dec T en) -> exists tx, In (x, (en, tx)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. intro H.
  apply in_map_iff in H. destruct H as ([x' tx] & E & H). simpl in E. subst x'.
  apply in_map_iff in H. destruct H as ([y [en' ty]] & E & H).
  simpl in E. injection E as <- <-.
  apply filter_In in H. destruct H as [H Hb]. simpl in Hb.
  destruct (En_eq_dec en' en) as [<-|_]; [|discriminate].
  exists ty. exact H.
Qed.

(* A theory with no external values added is the theory. *)
Lemma sdulgq_with_lits_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
  with_lits th [] = th.
Proof.
  destruct th as [a b c]. unfold with_lits. cbn. rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The gap.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma sdulgq_pu_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) ts t en :
  Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (Spec.base_saturate_correct.col_theory (inst_collage P)) [] t = Some (inr en) ->
  Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (Spec.pi_universal.pu_th_with java_tys obj_test Tyd P [] ts) [] t = Some (inr en).
Proof.
  intro H. rewrite Proofs.declare_monotone.dm_pu_th.
  apply (Proofs.declare_monotone.declare_monotone_sort_proof
           V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
           (inst_collage P) []
           (Spec.declare_monotone.dm_declared java_tys obj_test Tyd P [] ts)
           [] t (inr en)).
  - intros x Hx. destruct Hx.
  - rewrite Proofs.declare_monotone.dm_pd_nil. exact H.
Qed.

Lemma sdul_gr_eqs_proof : Proofs.sd_univ_lits_fd_gr_iface.sdul_gr_eqs.
Proof.
  unfold Proofs.sd_univ_lits_fd_gr_iface.sdul_gr_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg.
  destruct HM as (_ & _ & _ & Hwf).
  pose proof HJ as [HschJ _].
  pose proof HI as [HschI HwfI].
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
  assert (HJP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  Obj_eq_dec En2_eq_dec J JT).
  { pose proof HT as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (inst_sch J) (inst_collage J))
      as [Zs|w] eqn:HZ; [|cbn in HS'; discriminate HS'].
    destruct (dJ fuelJ Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En2 Sym
             Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ
             J Zs q JT HZ Hq (HdJ fuelJ Zs q Hq) HT). }
  (* ---- the counit on generators ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1) as SPm.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _ SPm) as [HnK _].
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in SPm.
  destruct SPm as (HschPm & _ & HgPm & HeqPm).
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
                oB dB fuelB M _ _ _ k r e2 Hk Hr2) as [t [Hrep Himg]].
    exists t. split; [exact Himg|].
    unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec (snd r) (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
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
      as [e1 [Hv Hpt]].
    destruct (my_hs_var1 obj_test _ fk_var st fk_var (s_en e1) Hv) as [_ Ee].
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
  (* ---- f(a), sigma_M(f)(a), g(a) ---- *)
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [S1 [_ [Ets _]]].
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ S1)) as [Hn1 _].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg)
    as [_ [_ [Hcg _]]].
  destruct Hf as (_ & _ & Hfs & _ & Hresp).
  (* ---- the I-terms: f then M, and M then g ---- *)
  assert (COM : forall t e1 l,
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En1_eq_dec
      (kb_syms (col_to_kb (inst_collage I))) [] t = Some (inr e1) ->
    tf_apply Gen_eq_dec Sk_eq_dec f t = inl l ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec
      (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) [] l = Some (inr e1)
    /\ forall t2 w2 w,
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t2 ->
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M l = tr_ok w2 ->
      tf_apply (delta_row_eq_dec En1_eq_dec)
        (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) (sdo_trans k) w2 = inl w ->
      tf_apply Gen_eq_dec Sk_eq_dec g t2 = inl w).
  { intro t.
    induction t as [x|fs args|at0 arg IH|k0 arg IH|a|sk|o ty];
      intros e1 l H Hfl.
    - cbn [kb_sort ctx_lookup] in H. discriminate.
    - exfalso.
      exact (Proofs.sd_tri_gap_dt_gen_back.sdg4_nent_inr _ [] (t_sym fs args) e1 Logic.I H).
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1.
      destruct (mem_inr _ _ _ _ H1) as [[g0 E]|[k1 E]]; discriminate.
    - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fk1_eq_dec k0 (col_fks (inst_collage I)))
        as [[a0 b0]|] eqn:E; [|discriminate].
      assert (Ha : s0 = inr a0) by (inversion H1; reflexivity).
      assert (Hb : b0 = e1) by (inversion H1; reflexivity).
      subst s0 b0.
      cbn [tf_apply] in Hfl.
      destruct (tf_apply Gen_eq_dec Sk_eq_dec f arg) as [l0|m] eqn:El0;
        [|discriminate].
      injection Hfl as <-.
      destruct (IH a0 l0 H2 eq_refl) as [IHs IHc].
      split.
      + eapply ksort_fk_intro; [|exact IHs].
        rewrite ks_fk.
        change (col_fks (inst_collage (dlo_pres D)))
          with (sch_fks (inst_sch (dlo_pres D))).
        change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)) in E.
        rewrite HsP. rewrite HschI in E. rewrite E. reflexivity.
      + intros t2 w2 w Ht2 Hw2 Hw.
        cbn [map_trans_term] in Ht2, Hw2.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg)
          as [r0|er] eqn:Er0; [|discriminate].
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M l0)
          as [v0|er] eqn:Ev0; [|discriminate].
        destruct (map_fk_img Fk1_eq_dec M k0) as [[st path]|] eqn:Hm;
          [|discriminate].
        injection Ht2 as <-. injection Hw2 as <-.
        destruct (sdulgq_apply_path_inv _ _ _ path v0 w Hw) as [w0 [Hw0 ->]].
        exact (Proofs.sd_univ_gap_fds_eval_sk.sdue_apply_path _ _ g path r0 w0
                 (IHc r0 v0 w0 eq_refl eq_refl Hw0)).
    - cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gen_eq_dec a (col_gens (inst_collage I)))
        as [e|] eqn:E; [|discriminate].
      assert (Hes : e = e1) by (cbn in H; inversion H; reflexivity). subst e.
      change (col_gens (inst_collage I)) with (inst_gens I) in E.
      apply (lk_some Gen_eq_dec) in E.
      cbn [tf_apply] in Hfl.
      destruct (tf_gen_img Gen_eq_dec f a) as [v|] eqn:Ev; [|discriminate].
      injection Hfl as <-.
      split.
      + pose proof (Hfs a e1 v) as H0. rewrite Efs, Efd in H0.
        pose proof (H0 E Ev) as H1. unfold Spec.pi_universal.pu_sort_with in H1.
        exact (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 (delta_row_eq_dec En1_eq_dec)
                 (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec En1_eq_dec
                 Cls java_tys obj_test _ _ _ _ _ _ H1).
      + intros t2 w2 w Ht2 Hw2 Hw.
        cbn [map_trans_term] in Ht2. injection Ht2 as <-.
        assert (HaI : In a (map fst (inst_gens (tf_src f)))).
        { rewrite Efs. apply in_map_iff. exists (a, e1). split; [reflexivity|].
          exact (maps_to_in _ _ _ E). }
        destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf HaI)
          as [v' [w1 [Hfa [Htrv Hsfa]]]].
        rewrite Hfa in Ev. injection Ev as ->.
        rewrite Htrv in Hw2. injection Hw2 as <-.
        assert (Hka : Spec.base_term_type.has_key
                        (inst_gens (tf_src (sto_trans sf))) a).
        { rewrite Ets.
          assert (Ha2 : In a (map fst (inst_gens (sgt_out_pres (sto_src sf)))))
            by (rewrite Hn1; exact HaI).
          apply in_map_iff in Ha2. destruct Ha2 as [[a2 e2] [Ea Ha2]].
          cbn [fst] in Ea. subst a2. exists e2. exact Ha2. }
        destruct (Hcg a Hka) as [v1 [w' [Hv1 [Hkw Hga]]]].
        rewrite Hsfa in Hv1. injection Hv1 as <-.
        rewrite Hkw in Hw. injection Hw as ->.
        cbn [tf_apply]. rewrite Hga. reflexivity.
    - exfalso.
      exact (Proofs.sd_tri_gap_dt_gen_back.sdg4_nent_inr _ [] (t_sk sk) e1 Logic.I H).
    - exfalso.
      exact (Proofs.sd_tri_gap_dt_gen_back.sdg4_nent_inr _ [] (t_obj o ty) e1 Logic.I H). }
  (* ---- the equation q of P and its source q0 in I ---- *)
  intros q e Hq Hl.
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1) as SPo.
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in SPo.
  destruct SPo as [Hsch1 [_ [HF2 Heqs]]].
  destruct (Proofs.sd_tri_gap_dt_gen_back.sdg4_F2_in_r _ _ _ _ Heqs Hq)
    as [q0 [Hq0 [Tl Tr]]].
  pose proof HwfI as (_ & _ & _ & _ & W).
  destruct (W q0 Hq0) as [s [Hsl Hsr]].
  unfold ic_has_sort in Hsl, Hsr.
  destruct s as [ty|e1].
  { exfalso.
    exact (Proofs.sigma_pw_reflect_hs.ty_tr_not_inr java_tys obj_test fk_var M
             (sgt_out_pres s1) Hwf _ _ _ _
             (Proofs.sigma_types_commute_shape.tyshape_of_has_sort obj_test
                _ _ _ _ Hsl) Tl Hl). }
  pose proof (Proofs.sigma_pw_reflect_hs.hs_en (Vd := V_eq_dec)
                (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec) (En1d := En1_eq_dec)
                (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec) (Gend := Gen_eq_dec)
                (Skd := Sk_eq_dec) (Objd := Obj_eq_dec) java_tys obj_test I _ _ Hsl)
    as Hl1.
  pose proof (Proofs.sigma_pw_reflect_hs.hs_en (Vd := V_eq_dec)
                (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec) (En1d := En1_eq_dec)
                (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec) (Gend := Gen_eq_dec)
                (Skd := Sk_eq_dec) (Objd := Obj_eq_dec) java_tys obj_test I _ _ Hsr)
    as Hr1.
  assert (Hq0' : In q0 (inst_eqs (tf_src f))) by (rewrite Efs; exact Hq0).
  destruct (Hresp q0 Hq0') as [l [r [[Hfl Hfr] Hpv]]].
  rewrite Efd in Hpv.
  destruct (COM _ _ _ Hl1 Hfl) as [Hsl' Hcl].
  destruct (COM _ _ _ Hr1 Hfr) as [Hsr' Hcr].
  assert (Hpv0 : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                   (delta_row_eq_dec En1_eq_dec)
                   (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
                   En1_eq_dec (dlo_pres D) l r).
  { unfold Spec.pi_universal.pu_eq_with in Hpv.
    exact (Proofs.sd4_ent_conserv.ec_F2_pu_proof V Ty En1 Sym Fk1 Att1
             (delta_row En1) (talg_gen SkJ Att2) Obj Cls V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk1_eq_dec Att1_eq_dec (delta_row_eq_dec En1_eq_dec)
             (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec En1_eq_dec
             java_tys obj_test (dlo_pres D) [] [l; r] l r e1
             (sdulgq_pu_sort java_tys obj_test _ _ _ _ _ _ _ _ _ _ [l; r] l e1
                Hsl') Hpv). }
  clear Hpv. rename Hpv0 into Hpv.
  destruct (Proofs.sd_univ_gap_fds_eval_sk.sdue_main
              (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk l e1 Hsl')
    as (tl & wl & x & Htl & Hwl & Hnfl & Hrowl & Hpvl).
  destruct (Proofs.sd_univ_gap_fds_eval_sk.sdue_main
              (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk r e1 Hsr')
    as (tr0 & wr & x' & Htr & Hwr & Hnfr & Hrowr & Hpvr).
  pose proof (Hcl _ _ _ Tl Htl Hwl) as Hgl.
  pose proof (Hcr _ _ _ Tr Htr Hwr) as Hgr.
  (* ---- the two rows are the same ---- *)
  assert (Hpvxx : pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec (delta_row_eq_dec En1_eq_dec)
                    (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
                    En1_eq_dec (dlo_pres D) (t_gen (e1, x)) (t_gen (e1, x'))).
  { unfold pres_provable in *.
    apply pv_trans with (t' := l); [apply pv_symm; exact Hpvl|].
    apply pv_trans with (t' := r); [exact Hpv|exact Hpvr]. }
  assert (Hgsx : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec
      (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) [] (t_gen (e1, x))
      = Some (inr e1)).
  { exact (Proofs.sd_univ_gap_fds_eval_sk.sdue_gen_sort HgP Hfst _ _ Hrowl). }
  assert (Hre : Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec
      (fun c l0 r0 => lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec Spec.base_mapping_eqs.empty_set_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
         c l0 r0) M).
  { intros se Hse. destruct (HMr se Hse) as (en2 & l2 & r2 & H1 & H2 & H3 & H4).
    exists en2, l2, r2. split; [exact H1|]. split; [exact H2|].
    split; [exact H3|].
    destruct (Proofs.lit_bridge.lit_bridge_col_eq_proof V Ty En2 Sym Fk2 Att2
                Empty_set Empty_set Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Spec.base_mapping_eqs.empty_set_eq_dec
                Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
                _ _ _ _ H4) as (L & HF & HP).
    exists L. split; [|exact HP].
    eapply Forall_impl; [|exact HF].
    intros p Hp. cbv beta in Hp.
    apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof V Ty En2 Sym
                    Fk2 Att2 Obj Cls java_tys obj_test Ty_eq_dec
                    (map_dst M) p)).
    exact Hp. }
  pose proof (Proofs.sigma_pw_trans_prov.pres_case java_tys obj_test fk_var M
                (dlo_pres D) (sgt_out_pres (sdo_sigma k)) Hwf HsP HschPm HgPm
                HeqPm Hre e1 (t_gen (e1, x)) (t_gen (e1, x'))
                (t_gen (e1, x)) (t_gen (e1, x')) Hgsx Hpvxx eq_refl eq_refl)
    as Hpm.
  assert (Hlk : assoc_lookup (delta_row_eq_dec En1_eq_dec) (e1, x)
                  (inst_gens (dlo_pres D)) = Some e1).
  { rewrite HgP. exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_fst _ _ _ _ Hfst Hrowl). }
  destruct (Proofs.sigma_pw_trans_sort.lk_gen_forall2
              (Gend := delta_row_eq_dec En1_eq_dec)
              _ (map_en_img En1_eq_dec M) _ _ HgPm (e1, x) e1 Hlk)
    as [e2 [Hlk2 _]].
  assert (Hpe : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec
      (kb_syms (col_to_kb (inst_collage (sgt_out_pres (sdo_sigma k))))) []
      (t_gen (e1, x)) = Some (inr e2)).
  { cbn [kb_sort]. rewrite Proofs.sigma_pw_trans_sort.ks_gen.
    cbn [inst_collage col_gens sch_collage app]. rewrite Hlk2. reflexivity. }
  assert (HPsch : inst_sch (sgt_out_pres (sdo_sigma k)) = inst_sch J).
  { rewrite HschPm, HschJ. reflexivity. }
  assert (HgenP : forall g0 e3,
    In (g0, e3) (inst_gens (sgt_out_pres (sdo_sigma k))) ->
    exists t, In (snd g0, (e3, t)) (sat_rows JT)).
  { intros g0 e3 Hge.
    destruct (Proofs.sd_tri_gap_dt_gen_back.sdg4_F2_in_r _ _ _ _ HgPm Hge)
      as [[g1 en1] [Hin0 [Efst Emap]]].
    cbn [fst snd] in Efst, Emap. subst g0.
    rewrite HgP in Hin0.
    destruct (proj1 (Hrows g1 en1 HD) Hin0) as [_ (en2 & y & Hen2 & Hy & Er)].
    subst g1. rewrite Hen2 in Emap. injection Emap as <-. cbn [snd].
    exact (sdulgq_in_sat_en _ _ _ _ Hy). }
  pose proof (Proofs.sd_tri_gap_dt_gen_back.sdg4_inst_ok V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M JT JA D HD _ HeqPm) as Hinst.
  assert (Exx : x = x').
  { apply (Proofs.sd_tri_gap_dt_gen_back.sdg4_sound V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
             (delta_row_eq_dec En1_eq_dec)
             (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec En2_eq_dec
             J JT (sgt_out_pres (sdo_sigma k)) snd
             HJP HPsch HgenP Hinst (t_gen (e1, x)) (t_gen (e1, x')) e2
             (fun _ _ => True)).
    - exact Hpm.
    - exact Hpe.
    - exact eq_refl.
    - exact eq_refl. }
  subst x'.
  exists wl, wr, x.
  split; [exact Hgl|]. split; [exact Hgr|]. split; [exact Hnfl|exact Hnfr].
Qed.

Print Assumptions sdul_gr_eqs_proof.
