(* Piece pi-universal-nodup: part (c) of step
   pun_step_onto_HB, pun6_HB_fkeqs of Proofs/pi_universal_nodup_s06_parts.v.
   Route: at a generator r = (en, x') of D = Delta_M(y t) and k: en -> e2,
   r' = (e2, x'') is a generator of D (tables_path_lands on y(t)'s tables).
   T_g gives J rows x (at r) and x2 (at r'). The J row y that M's path for
   k reaches from x is x2: y is the row of g.(w.pM) (sat_presents of J),
   which Y2 relates to g.w'' (w'' the representative of x''), which T_g
   relates to x2's representative; Y3 then gives y = x2. So T's images of
   the two sides are f's images of Delta_M(J)'s equation
   k(en, x) = (e2, y), which f respects. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_s06_parts
  Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.pi_universal_nodup_yon1 Proofs.pi_universal_nodup_yon2
  Proofs.pi_universal_nodup_yon3 Proofs.pi_universal_nodup_s07
  Proofs.pi_universal_nodup_s08
  Proofs.pi_fk_path_comp_reduce Proofs.pi_repr Proofs.ytab_nf_compose
  Proofs.pu_eq_with_trans Proofs.pi_values_complete Proofs.base_saturate_correct
  Proofs.delta_pres_shift_eqs_gap_eqs Proofs.delta_inst_valid
  Proofs.delta_comp_nested_finishes Proofs.base_saturate
  Proofs.base_saturate_roundtrip Proofs.pi_apply_all_sorted Proofs.base_term_type
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst
  Spec.pi_repr Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_saturate_correct Spec.base_term_type Spec.base_talg
  Spec.base_transform Spec.base_transform_check Spec.delta_inst Spec.delta_inst_valid.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Paths.                                                               *)
(* ------------------------------------------------------------------ *)

Lemma fk6_path_end {V Ty En Sym Fk Att Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (p : list Fk) :
  forall e,
  Spec.delta_inst_valid.path_end End Fkd S e p
  = Spec.pi_repr.fk_path_end End Fkd S e p.
Proof.
  induction p as [|k p IH]; intro e; cbn; [reflexivity|].
  destruct (Spec.base_saturate.key_lookup Fkd k (Spec.base_schema.sch_fks S))
    as [[e0 e1]|]; [|reflexivity].
  destruct (End e0 e); [apply IH|reflexivity].
Qed.

Lemma fk6_path_end_app {V Ty En Sym Fk Att Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (p q : list Fk) :
  forall e e1 e2,
  Spec.pi_repr.fk_path_end End Fkd S e p = Some e1 ->
  Spec.pi_repr.fk_path_end End Fkd S e1 q = Some e2 ->
  Spec.pi_repr.fk_path_end End Fkd S e (p ++ q) = Some e2.
Proof.
  induction p as [|k p IH]; intros e e1 e2 H1 H2; cbn in H1 |- *.
  - injection H1 as <-. exact H2.
  - destruct (Spec.base_saturate.key_lookup Fkd k (Spec.base_schema.sch_fks S))
      as [[a b]|]; [|discriminate H1].
    destruct (End a e); [|discriminate H1].
    exact (IH b e1 e2 H1 H2).
Qed.

Lemma fk6_fk_path_app {V Ty Sym Fk Att Gen Sk Obj : Type} (p q : list Fk)
    (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.pi_repr.fk_path (p ++ q) u = Spec.pi_repr.fk_path q (Spec.pi_repr.fk_path p u).
Proof. unfold Spec.pi_repr.fk_path. apply fold_left_app. Qed.

Lemma fk6_talg_nf_path {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (p : list Fk) : forall (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) x y,
  Spec.base_talg.talg_nf Fkd Gend T u = Some x ->
  Spec.delta_inst_valid.tables_path Fkd T p x = Some y ->
  Spec.base_talg.talg_nf Fkd Gend T (Spec.pi_repr.fk_path p u) = Some y.
Proof.
  induction p as [|k p IH]; intros u x y Hu Hp; cbn in Hp |- *.
  - injection Hp as <-. exact Hu.
  - destruct (Spec.base_saturate.sat_fk Fkd T k x) as [z|] eqn:Hz; [|discriminate].
    unfold Spec.pi_repr.fk_path in IH |- *. cbn.
    apply (IH (Spec.base_term.t_fk k u) z y); [|exact Hp].
    cbn. rewrite Hu. exact Hz.
Qed.

Lemma fk6_sat_nf_path {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (p : list Fk) : forall (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) x y,
  Spec.base_saturate_correct.sat_nf Fkd Gend T u = Some x ->
  Spec.delta_inst_valid.tables_path Fkd T p x = Some y ->
  Spec.base_saturate_correct.sat_nf Fkd Gend T (Spec.pi_repr.fk_path p u) = Some y.
Proof.
  induction p as [|k p IH]; intros u x y Hu Hp; cbn in Hp |- *.
  - injection Hp as <-. exact Hu.
  - destruct (Spec.base_saturate.sat_fk Fkd T k x) as [z|] eqn:Hz; [|discriminate].
    unfold Spec.pi_repr.fk_path in IH |- *. cbn.
    apply (IH (Spec.base_term.t_fk k u) z y); [|exact Hp].
    cbn. rewrite Hu. exact Hz.
Qed.

Lemma fk6_tp_dp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : list Fk2) :
  forall x y, Spec.delta_inst_valid.tables_path Fk2_eq_dec J p x = Some y ->
  Spec.delta_inst.delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec J p x = Spec.delta_inst.dl_ok y.
Proof.
  induction p as [|k p IH]; intros x y H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct (Spec.base_saturate.sat_fk Fk2_eq_dec J k x) as [z|]; [|discriminate H].
    exact (IH z y H).
Qed.

(* ------------------------------------------------------------------ *)
(* Rows.                                                                *)
(* ------------------------------------------------------------------ *)

Lemma fk6_row_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) x e e' r :
  NoDup (map fst (Spec.base_saturate.sat_rows T)) ->
  In x (Spec.base_saturate.sat_en End T e') ->
  In (x, (e, r)) (Spec.base_saturate.sat_rows T) -> e = e'.
Proof.
  intros HN Hx Hr.
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in Hx.
  rewrite map_map in Hx. apply in_map_iff in Hx.
  destruct Hx as ([x0 [e0 r0]] & E & Hin). apply filter_In in Hin.
  destruct Hin as [Hin Hf]. cbn [fst snd] in E, Hf. subst x0.
  destruct (End e0 e') as [->|_]; [|discriminate Hf].
  pose proof (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hin) as K1.
  pose proof (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hr) as K2.
  rewrite K1 in K2. injection K2 as <- _. reflexivity.
Qed.

(* Rows of a Delta output are its generators. *)
Lemma fk6_gens_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    M J A out :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = Spec.delta_inst.dl_ok out ->
  forall r en,
    In (r, en) (Spec.delta_inst.dlo_rows out) <->
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres out)) r en.
Proof.
  intros HD r en.
  assert (Hfst := Proofs.pi_apply_all_sorted.paas_delta_gens V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A out HD).
  assert (Hg : Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres out)
               = Spec.delta_inst.dlo_rows out).
  { unfold Spec.delta_inst.delta_inst in HD.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
    cbv beta zeta in H4. injection H4 as <-. reflexivity. }
  rewrite <- Hg. symmetry.
  apply (Proofs.base_term_type.maps_to_iff_in_proof _ _
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)).
  intros k0 v1 v2 H1 H2. exact (eq_trans (eq_sym (Hfst _ _ H1)) (Hfst _ _ H2)).
Qed.

(* ------------------------------------------------------------------ *)
(* The part.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma pun6_HB_fkeqs_proof : Proofs.pi_universal_nodup_s06_parts.pun6_HB_fkeqs.
Proof.
  unfold Proofs.pi_universal_nodup_s06_parts.pun6_HB_fkeqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Henum Hset Hn1 Hn2 HJ Hf Hg HP HDI Hsrc Hdst HTg HTs
    r en k e2 r' Hin Hfk HDF.
  (* ---- settings ---- *)
  pose proof HJ as (HschJ & _ & HdJ & HSJ & _ & HDJ).
  assert (HS0 : Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                  (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage JP)
                = Spec.base_saturate.run_ok JT).
  { unfold Spec.base_saturate.saturate_inst in HSJ. rewrite HschJ in HSJ. exact HSJ. }
  pose proof Hset as (HSs & _ & _ & HW & _ & _ & _ & _ & _ & Hpi).
  pose proof HW as HW'.
  destruct HW' as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  destruct HSs as (_ & _ & _ & _ & D5 & _).
  assert (W2 : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    exact (proj1 (D5 k0 e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0))). }
  assert (F : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
              /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k0 = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) f p = Some f').
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    assert (Hhk : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) k0)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k0
                (W9 k0 Hhk)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW
      (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k0 e e' q p Hk0 Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  assert (HP' := HP). unfold Spec.pi_universal.pu_part in HP'.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP')
    as (_ & _ & HYT & _).
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _ En2_eq_dec
              Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ HYT) as [_ HSY].
  unfold Spec.base_saturate.saturate_inst in HSY.
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdJ HSJ) as (HN & _ & HC & _).
  pose proof (fun x1 x2 e1 e2 r1 r2 =>
    Proofs.pi_universal_nodup_yon3.pun_yon_J_rows_unique_proof _ _ _ _ _ _ _ _ _ _ _ _ _
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M dJ fuelJ JP JT JA DJ x1 x2 e1 e2 r1 r2 HJ) as Y3.
  pose proof (fun u v H => Proofs.pu_eq_with_trans.pu_eq_with_symm_proof
    _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v H) as EqS.
  pose proof (fun u v w => Proofs.pi_universal_nodup_s07.pun_s07_eqJ_trans java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec JP u v w) as EqT.
  (* ---- the D side: r = (en, x'), r' = (e2, x'') ---- *)
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDI) Hin)
    as (Hens & fM & x' & HfM & Hx' & Er).
  subst r.
  destruct (Proofs.delta_inst_valid.delta_fk_spec _ _ _ _ _ _ _ _ _ _ _ _
    Fk1_eq_dec Fk2_eq_dec M (Spec.pi_inst.pp_ytab P) k (en, x') r' HDF)
    as (q & pM & x'' & e1 & Hq & Hpx & Hk' & Hy0).
  pose proof (Proofs.base_saturate_roundtrip.fks_from_sch _ _ En1_eq_dec Fk1_eq_dec
                _ _ _ _ Hfk) as Hk1.
  rewrite Hk1 in Hk'. injection Hk' as _ Ee.
  assert (Er' : r' = (e2, x'')).
  { destruct r' as [ra rb]. cbn in Ee, Hy0. rewrite <- Ee, Hy0. reflexivity. }
  subst r'. cbn [snd] in Hpx.
  pose proof (Proofs.base_saturate_correct.key_first _ _ Fk1_eq_dec _ _ _ Hk1) as Hk1st.
  destruct (F _ _ _ Hk1st) as (f0 & f' & q' & p' & Hf0 & Hf' & Hq' & Hpe).
  rewrite HfM in Hf0. injection Hf0 as <-.
  rewrite Hq in Hq'. injection Hq' as <- <-.
  destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec _ dY fuel _ _ HSY pM fM f' x' Hx' Hpe)
    as (y' & Hy' & Hx''). rewrite Hpx in Hy'. injection Hy' as <-.
  assert (Hin' : In ((e2, x''), e2) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P))).
  { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDI)).
    split; [exact (W2 _ _ _ Hk1st)|].
    exists f', x''. split; [exact Hf'|]. split; [exact Hx''|reflexivity]. }
  pose proof (fk6_gens_rows V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec M _ YA _ HDI) as GD.
  pose proof (fk6_gens_rows V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec M JT JA DJ HDJ) as GJ.
  (* ---- T_g at r and at r' ---- *)
  destruct (HTg en x' en (proj1 (GD _ _) Hin))
    as (e & w & u' & x & rx & u2 & HxY & HwY & Hgr & HxJ & HrxJ & Heq1 & HmJ & Hfu & HTu).
  destruct (HTg e2 x'' e2 (proj1 (GD _ _) Hin'))
    as (e' & w'' & u'2 & x2 & rx2 & u2' & HxY' & HwY' & Hgr' & HxJ' & HrxJ' & Heq2 & HmJ'
        & Hfu' & HTu').
  (* ---- the J side at r: (en, x) is a row of Delta_M(J), x at fM ---- *)
  pose proof (proj2 (GJ _ _) HmJ) as HinJ.
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) HinJ)
    as (_ & fM' & x0' & HfM' & Hx & Ex).
  injection Ex as <-. rewrite HfM in HfM'. injection HfM' as <-.
  pose proof (fk6_row_en En2_eq_dec JT x e fM rx HN Hx HxJ) as ->.
  destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
              GenJ_eq_dec _ dJ fuelJ _ _ HS0 pM fM f' x Hx Hpe)
    as (y & HyJ & _).
  (* ---- paths: w = p0(tt), u' = p0(g) ---- *)
  destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
              o t P x' fM w Hpi HP HxY) as (p0 & Ew & Hp0end).
  destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
              o t P x'' e' w'' Hpi HP HxY') as (p2 & Ew'' & _).
  assert (Eu' : u' = Spec.pi_repr.fk_path p0 (Spec.base_term.t_gen g)).
  { rewrite Ew in Hgr.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p0
               (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl) in Hgr.
    injection Hgr as <-. reflexivity. }
  assert (Eu'2 : u'2 = Spec.pi_repr.fk_path p2 (Spec.base_term.t_gen g)).
  { rewrite Ew'' in Hgr'.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p2
               (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl) in Hgr'.
    injection Hgr' as <-. reflexivity. }
  assert (Ob' : Spec.base_collage.term_objs u' = []).
  { rewrite Eu', Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
  assert (Ob'2 : Spec.base_collage.term_objs u'2 = []).
  { rewrite Eu'2, Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
  assert (Hpg : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                  (Spec.base_term.t_gen g) t)
    by (apply Proofs.pi_universal_nodup_onto.pun_path_gen; exact Hg).
  assert (Hpu' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u' fM).
  { rewrite Eu'. eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path;
      [exact Hpg|exact Hp0end]. }
  assert (HpeF : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) fM pM = Some f').
  { rewrite <- fk6_path_end. exact Hpe. }
  assert (Hpu'' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                    (Spec.pi_repr.fk_path pM u') f').
  { eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path; [exact Hpu'|exact HpeF]. }
  (* ---- sat_nf of u' is x ---- *)
  assert (He' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP fM u').
  { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu']. }
  destruct (HC fM u' He') as (x0 & r0 & Hnf0 & Hrow0 & Hprov0).
  assert (Hq0 : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec JP [] u' r0).
  { eapply Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with. exact Hprov0. }
  pose proof (Y3 x0 x fM fM r0 rx Hrow0 HxJ (EqT r0 u' rx Ob' (EqS u' r0 Hq0) Heq1)) as ->.
  (* ---- the row z of u'' = pM(u') is y ---- *)
  assert (He'' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP f'
                  (Spec.pi_repr.fk_path pM u')).
  { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu'']. }
  destruct (HC f' _ He'') as (z & rz & Hnfz & Hrowz & Hprovz).
  rewrite (fk6_sat_nf_path Fk2_eq_dec GenJ_eq_dec JT pM u' x y Hnf0 HyJ) in Hnfz.
  injection Hnfz as <-.
  assert (Hqz : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec JP [] (Spec.pi_repr.fk_path pM u') rz).
  { eapply Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with. exact Hprovz. }
  (* ---- Y2 along p0 ++ pM ---- *)
  destruct (Proofs.ytab_nf_compose.ytab_nf_repr_proof _ _ _ _ _ _ _ _ _ En2_eq_dec
              Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ fM x' HYT
              (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ x' fM w HxY))
    as (w0 & Hw0 & Hnfw).
  rewrite HwY in Hw0. injection Hw0 as <-.
  assert (Hend : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t (p0 ++ pM) = Some f')
    by exact (fk6_path_end_app En2_eq_dec Fk2_eq_dec _ p0 pM t fM f' Hp0end HpeF).
  assert (Hnf2 : Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                   (Spec.pi_inst.pp_ytab P)
                   (Spec.pi_repr.fk_path (p0 ++ pM)
                      (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
                 = Some x'').
  { rewrite fk6_fk_path_app, <- Ew.
    exact (fk6_talg_nf_path Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec _ pM w x' x'' Hnfw Hpx). }
  destruct (Proofs.pi_universal_nodup_yon2.pun_yon_nf_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
              M IP o dJ fuelJ JP JT JA DJ (Spec.base_term.t_gen g) t P (p0 ++ pM) f' x'' w''
              Hset HJ Hpg HP Hend Hnf2 HwY') as (u1 & u3 & G1 & G2 & Heq12).
  rewrite fk6_fk_path_app in G1.
  rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) pM
             _ _ (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p0
                    (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl)) in G1.
  injection G1 as <-. rewrite <- Eu' in Heq12.
  rewrite Hgr' in G2. injection G2 as <-.
  assert (Ob'' : Spec.base_collage.term_objs (Spec.pi_repr.fk_path pM u') = []).
  { rewrite Proofs.pi_universal_nodup_s07.pun_s07_objs_path. exact Ob'. }
  pose proof (Y3 y x2 f' e' rz rx2 Hrowz HxJ'
    (EqT rz (Spec.pi_repr.fk_path pM u') rx2 Ob'' (EqS _ rz Hqz)
       (EqT _ u'2 rx2 Ob'2 Heq12 Heq2))) as <-.
  (* ---- f respects Delta_M(J)'s equation k(en, x) = (e2, y) ---- *)
  assert (HDFJ : Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
                   Fk1_eq_dec Fk2_eq_dec M JT k (en, x) = Spec.delta_inst.dl_ok (e2, y)).
  { unfold Spec.delta_inst.delta_fk. rewrite Hq, Hk1. cbv beta iota. cbn [snd].
    rewrite (fk6_tp_dp (V := V) (Ty := Ty) (Sym := Sym) (En1 := En1) (Fk1 := Fk1)
               (Att1 := Att1) (Att2 := Att2) Fk2_eq_dec JT pM x y HyJ).
    reflexivity. }
  pose proof (Proofs.delta_pres_shift_eqs_gap_eqs.ge_fk_fwd V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec M JT JA DJ (en, x) en k e2 (e2, y) HDJ HinJ Hfk HDFJ) as Heqn.
  destruct Hf as (Hsrcf & _ & _ & _ & Hresp).
  rewrite <- Hsrcf in Heqn.
  destruct (Hresp _ Heqn) as (l0 & r00 & Him & Hpic).
  unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans in Him.
  cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs Spec.base_transform.tf_apply]
    in Him.
  rewrite Hfu, Hfu' in Him. destruct Him as [Hl Hr].
  injection Hl as <-. injection Hr as <-.
  assert (HTu1 : Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) T
                   (en, x') = Some u2) by exact HTu.
  assert (HTu2 : Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) T
                   (e2, x'') = Some u2') by exact HTu'.
  exists (Spec.base_term.t_fk k u2), u2'. split.
  - unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
    cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs Spec.base_transform.tf_apply].
    rewrite HTu1, HTu2. split; reflexivity.
  - exact Hpic.
Qed.

Print Assumptions pun6_HB_fkeqs_proof.
