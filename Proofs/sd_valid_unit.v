(* Helpers for piece sd-valid:
   the shape and sorts facts about the unit I -> delta_M(sigma_M(I)).
   sdvu_core reads off a finished sd_unit run: the source is I, the
   target is over map_src M, the image lists have the keys of
   first_keys, and every generator / labelled null of I has an image of
   the right sort in the target declarations (tsh_decls).
   The setup copies the one of Proofs.sd_nat_gap_unit_en.sdg_unit_en_proof.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Proofs.sd_gaps Proofs.sigma_sat_presents Proofs.sd_unit
  Proofs.delta_inst_valid Proofs.sd_base Proofs.sd_nat_gap_unit_en
  Proofs.base_transform_shape Proofs.sigma_tables Proofs.base_talg
  Proofs.pi_types Proofs.delta_null_types Proofs.sort_with_check_agree
  Proofs.sd_valid_gaps.
From CqlCoq Require Spec.base_transform_shape Spec.base_transform_check
  Spec.sd_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* List facts.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma sdvu_nodup_keys_agree {K X : Type} (l : list (K * X)) :
  NoDup (map fst l) -> keys_agree l.
Proof.
  induction l as [|[k v] l IH]; intros Hnd k' v1 v2 H1 H2; [destruct H1|].
  cbn in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hn Hnd'].
  destruct H1 as [E1|H1]; destruct H2 as [E2|H2].
  - congruence.
  - injection E1 as E1k E1v. subst. exfalso. apply Hn. exact (in_map fst _ _ H2).
  - injection E2 as E2k E2v. subst. exfalso. apply Hn. exact (in_map fst _ _ H1).
  - exact (IH Hnd' k' v1 v2 H1 H2).
Qed.

Lemma sdvu_first_keys_sub {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) p :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; cbn; [intro H; exact H|].
  intros [H|H]; [left; exact H|].
  apply filter_In in H. right. exact (IH (proj1 H)).
Qed.

Lemma sdvu_map_keys {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X K Z : Type}
    (key : X -> K)
    (f : X -> (K * Z) + sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (Hf : forall p b, f p = inl b -> fst b = key p) :
  forall L gs, sd_unit_map f L = inl gs -> map fst gs = map key L.
Proof.
  induction L as [|a L IH]; intros gs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate].
    destruct (sd_unit_map f L) as [bs|w] eqn:Em; [|discriminate].
    injection H as <-. cbn. rewrite (Hf a b Ef), (IH bs eq_refl). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* What a finished unit gives.                                         *)
(* ------------------------------------------------------------------ *)

Lemma sdvu_core
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (En1d : forall x y : En1, {x = y} + {x <> y})
  (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
  (Att1d : forall x y : Att1, {x = y} + {x <> y})
  (En2d : forall x y : En2, {x = y} + {x <> y})
  (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
  (Att2d : forall x y : Att2, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> obj_verdict)
  (fk_var : V)
  (dv : diverge_opts)
  (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
         (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat)
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (u : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
  inst_sch I = map_src M ->
  inst_wf java_tys obj_test I ->
  Spec.sd_valid.sdv_decider_right Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d d ->
  sd_unit Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd dv d fuel M I
    = sdu_ok u ->
  tf_src (sdu_out_trans u) = I
  /\ inst_sch (tf_dst (sdu_out_trans u)) = map_src M
  /\ map fst (tf_gens (sdu_out_trans u)) = map fst (first_keys Gend (inst_gens I))
  /\ map fst (tf_sks (sdu_out_trans u)) = map fst (first_keys Skd (inst_sks I))
  /\ (forall g en, maps_to (inst_gens I) g en ->
        exists w, tf_gen_img Gend (sdu_out_trans u) g = Some w
          /\ has_sort obj_test
               (Spec.base_transform_shape.tsh_decls java_tys (sdu_out_trans u))
               [] [] w (s_en en))
  /\ (forall s ty, maps_to (inst_sks I) s ty ->
        exists w, tf_sk_img Skd (sdu_out_trans u) s = Some w
          /\ has_sort obj_test
               (Spec.base_transform_shape.tsh_decls java_tys (sdu_out_trans u))
               [] [] w (s_ty ty)).
Proof.
  intros Hmok HsI Hiwf Hdec Hsdu.
  destruct Hmok as (_ & _ & _ & Hwf).
  destruct (Proofs.sd_unit.sdu_run_inv Hsdu) as (Hsrc & Hdst & Hgs & Hss).
  (* What sd_unit ran. *)
  assert (Hst :
    sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M I = sgt_ok (sdu_out_sigma u)
    /\ delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
         (sgt_out_tables (sdu_out_sigma u)) (sgt_out_talg (sdu_out_sigma u))
       = dl_ok (sdu_out_delta u)).
  { clear - Hsdu. unfold sd_unit in Hsdu.
    destruct (sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend
                Skd Objd dv d fuel M I) as [so|w] eqn:E1; [|discriminate].
    cbv beta iota zeta in Hsdu.
    destruct (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
                (sgt_out_tables so) (sgt_out_talg so)) as [K|w] eqn:E2;
      [|discriminate].
    repeat match type of Hsdu with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsdu as <-. cbn [sdu_out_sigma sdu_out_delta].
    split; [first [reflexivity|exact E1]|exact E2]. }
  destruct Hst as [Hsgt Hdi].
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I (sdu_out_sigma u)) Hsgt)
    as (Hsp & Hcol & _ & _ & Htalg).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d M I _) Hsp)
    as (_ & HJsks & _ & _).
  destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I (sdu_out_sigma u) Hdec Hsgt)
    as (_ & _ & EvJ & _).
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres Vd Tyd Symd En1d Fk1d
              Att1d En2d Fk2d Att2d Gend Skd Objd M _ _ _ Hdi) as (HsP & HgP & _).
  destruct (Proofs.delta_null_types.dnt_delta_out Vd Tyd Symd En1d Fk1d
              Att1d En2d Fk2d Att2d Gend Skd Objd M _ _ _ Hdi) as (_ & HkP).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M (sgt_out_tables (sdu_out_sigma u))
                (sgt_out_talg (sdu_out_sigma u)) (sdu_out_delta u)) as Hrows.
  assert (Hfst : forall r en, In (r, en) (dlo_rows (sdu_out_delta u)) ->
                   fst r = en).
  { intros r en Hr. apply (proj1 (Hrows r en Hdi)) in Hr.
    destruct Hr as [_ (en2 & x & _ & _ & ->)]. reflexivity. }
  assert (Hgen_ens : forall g e0,
            assoc_lookup Gend g (inst_gens I) = Some e0 ->
            In e0 (sch_ens (map_src M))).
  { intros g e0 E. apply (lk_some Gend) in E. apply maps_to_in in E.
    rewrite <- HsI. exact (proj1 (proj2 (proj2 Hiwf)) g e0 E). }
  assert (Hgen : forall g e0,
            assoc_lookup Gend g (inst_gens I) = Some e0 ->
            exists x, sat_gen Fk2d Gend (sgt_out_tables (sdu_out_sigma u)) g
                        = Some x
              /\ tf_gen_img Gend (sdu_out_trans u) g = Some (t_gen (e0, x))).
  { intros g e0 E.
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                dv d fuel M I u g e0 Hsdu) as (_ & _ & Hg).
    exact (Hg (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Gend _ g e0 E)). }
  assert (Hrow : forall u0 s t',
            kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
              (kb_syms (col_to_kb (inst_collage I))) [] u0 = Some (inr s) ->
            In s (sch_ens (map_src M)) ->
            map_trans_term Vd Fk1d Att1d M u0 = tr_ok t' ->
            exists x, talg_nf Fk2d Gend (sgt_out_tables (sdu_out_sigma u)) t'
                        = Some x
              /\ In ((s, x), s) (dlo_rows (sdu_out_delta u))).
  { intros u0 s t' Hk Hs Htr.
    pose proof Hwf as (_ & _ & _ & _ & _ & _ & W7 & _).
    destruct (has_key_lookup En1d _ _ (W7 s Hs)) as [s2 Hs2].
    destruct (sigma_pw_trans_sort_pres_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var M I (sgt_out_pres (sdu_out_sigma u))
                Hwf HsI Hsp s s2 u0 Hs2 Hk) as [u' [Htr' Hpe']].
    rewrite Htr in Htr'. injection Htr' as <-.
    destruct (EvJ s2 t' Hpe') as (x & r & Hnf & Hin & _).
    exists x. split.
    - rewrite Proofs.sd_base.sdb_talg_nf_sat_nf. exact Hnf.
    - apply (proj2 (Hrows (s, x) s Hdi)). split; [exact Hs|].
      exists s2, x. split; [exact Hs2|].
      split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_in_sat_en En2d _ _ _ _ Hin)
             |reflexivity]. }
  assert (HdD : tf_dst (sdu_out_trans u) = dlo_pres (sdu_out_delta u))
    by exact Hdst.
  split; [exact Hsrc|].
  split; [rewrite HdD; exact HsP|].
  split.
  { exact (sdvu_map_keys (@fst Gen En1) _
             (fun p b H => Proofs.sd_unit.sdu_gen_key Fk2d Gend _ p b H) _ _ Hgs). }
  split.
  { exact (sdvu_map_keys (@fst Sk Ty) _
             (fun p b H => Proofs.sd_unit.sdu_sk_key Att2d Skd _ p b H) _ _ Hss). }
  split.
  - (* generators *)
    intros g en Hm.
    pose proof (proj1 (Proofs.base_transform_shape.bt_mt_iff Gend _ _ _) Hm) as E.
    pose proof (Hgen_ens g en E) as Hs.
    destruct (Hgen g en E) as [x [Hsg Himg]].
    assert (Hk : kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
              (kb_syms (col_to_kb (inst_collage I))) [] (t_gen g) = Some (inr en)).
    { cbn [kb_sort]. rewrite ks_gen.
      change (assoc_lookup Gend g (col_gens (inst_collage I)))
        with (assoc_lookup Gend g (inst_gens I)).
      rewrite E. reflexivity. }
    destruct (Hrow (t_gen g) en (t_gen g) Hk Hs eq_refl) as [x' [Hnf Hr]].
    cbn [talg_nf] in Hnf. rewrite Hsg in Hnf. injection Hnf as <-.
    exists (t_gen (en, x)). split; [exact Himg|].
    apply hs_gen.
    + unfold Spec.base_transform_shape.tsh_decls. cbn [td_gens].
      rewrite HdD, HgP.
      apply (proj2 (Proofs.base_transform_shape.bt_mt_iff
                      (delta_row_eq_dec En1d) _ _ _)).
      exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_fst _ _ _ _ Hfst Hr).
    + unfold sort_declared, Spec.base_transform_shape.tsh_decls. cbn [td_ens].
      rewrite HdD, HsP. exact Hs.
  - (* labelled nulls *)
    intros s ty Hm.
    pose proof (proj1 (Proofs.base_transform_shape.bt_mt_iff Skd _ _ _) Hm) as E.
    pose proof (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Skd _ s ty E) as Hfk.
    exists (t_sk (inl s)). split.
    { exact (Proofs.sd_unit.sd_unit_sk_img_proof
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
               dv d fuel M I u s ty Hsdu Hfk). }
    apply hs_sk.
    + unfold Spec.base_transform_shape.tsh_decls. cbn [td_sks].
      rewrite HdD, HkP.
      assert (Hin : In (inl s, ty) (talg_sks (sgt_out_talg (sdu_out_sigma u)))).
      { apply (Proofs.base_talg.talg_of_null_gens_proof
                 V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd
                 (map_dst M) (sgt_out_col (sdu_out_sigma u))
                 (sgt_out_tables (sdu_out_sigma u)) _ s ty Htalg).
        rewrite Hcol. cbn [sigma_collage col_sks]. rewrite HJsks. exact Hfk. }
      assert (Hka : keys_agree (talg_sks (sgt_out_talg (sdu_out_sigma u)))).
      { rewrite (Proofs.delta_null_types.dnt_talg_sks Vd Tyd En2d Symd Fk2d Att2d
                   Gend Skd Objd _ _ _ _ Htalg).
        apply Proofs.pi_types.talg_gens_keys. }
      exact (proj2 (maps_to_iff_in_proof _ _ (talg_gen_eq_dec Att2d Skd) _ _ _ Hka) Hin).
    + unfold sort_declared, Spec.base_transform_shape.tsh_decls. cbn [td_sig].
      rewrite HdD, HsP, <- HsI.
      apply (proj1 (proj2 (proj2 (proj2 Hiwf))) s ty).
      exact (maps_to_in _ _ _ Hm).
Qed.

(* ------------------------------------------------------------------ *)
(* The shape gap and the sorts gap of the unit.                        *)
(* ------------------------------------------------------------------ *)

Import Spec.base_transform_shape Spec.base_transform_check.

Lemma sdvu_has_key_of_keys {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (gs : list (K * Y)) (L : list (K * X)) g w :
  map fst gs = map fst (first_keys dec L) -> In (g, w) gs -> has_key L g.
Proof.
  intros Hk Hin.
  assert (Hg : In g (map fst (first_keys dec L))).
  { rewrite <- Hk. exact (in_map fst _ _ Hin). }
  apply in_map_iff in Hg. destruct Hg as [[g' x] [Eg Hp]]. cbn in Eg. subst g'.
  exists x. exact (sdvu_first_keys_sub dec L _ Hp).
Qed.

Definition sdvu_gap_unit_shape_proof : Proofs.sd_valid_gaps.sdv_gap_unit_shape.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o
    Hmok _ HsI Hiwf Hdec Hsdu TE IM OK OV NM RT TEd IMd OKd OVd NMd RTd X.
  destruct (sdvu_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I o Hmok HsI Hiwf Hdec Hsdu)
    as (Hsrc & Hdsch & Hkg & Hks & Hg & Hk).
  apply Proofs.base_transform_shape.tf_shape_check_correct_proof.
  unfold tf_shape_wf, Spec.base_transform_shape.tsh_has_sort.
  rewrite Hsrc.
  assert (Hag : keys_agree (tf_gens (sdu_out_trans o))).
  { apply sdvu_nodup_keys_agree. rewrite Hkg.
    apply Proofs.sd_unit.sdu_first_keys_nodup. }
  assert (Hak : keys_agree (tf_sks (sdu_out_trans o))).
  { apply sdvu_nodup_keys_agree. rewrite Hks.
    apply Proofs.sd_unit.sdu_first_keys_nodup. }
  split; [exact Hag|].
  split; [exact Hak|].
  split.
  { unfold sch_xp_same, same_elems, same_map.
    repeat split; intros; first [reflexivity | tauto]. }
  split.
  { rewrite Hdsch, <- HsI.
    unfold sch_same, ts_same, ts_eqs_same, ts_eq_same, same_elems, same_map.
    repeat split; try (intros; tauto);
      intros e1 He1; exists e1; repeat split; try (intros; tauto); exact He1. }
  split.
  { intros g w Hin. exact (sdvu_has_key_of_keys Gend _ _ g w Hkg Hin). }
  split.
  { intros g w en Hin Hm. destruct (Hg g en Hm) as [w' [Ei Hs]].
    unfold tf_gen_img in Ei.
    apply Proofs.base_transform_shape.bt_alk_some_in in Ei.
    rewrite (Hag g w w' Hin Ei). exact Hs. }
  split.
  { intros g w Hin. exact (sdvu_has_key_of_keys Skd _ _ g w Hks Hin). }
  split.
  { intros g w ty Hin Hm. destruct (Hk g ty Hm) as [w' [Ei Hs]].
    unfold tf_sk_img in Ei.
    apply Proofs.base_transform_shape.bt_alk_some_in in Ei.
    rewrite (Hak g w w' Hin Ei). exact Hs. }
  split.
  { intros g en Hin.
    destruct (Proofs.base_transform_shape.bt_alk_in Gend g en _ Hin) as [v E].
    apply (Proofs.base_transform_shape.bt_mt_iff Gend) in E.
    destruct (Hg g v E) as [w [Ei _]]. unfold tf_gen_img in Ei.
    exists w. exact (Proofs.base_transform_shape.bt_alk_some_in Gend _ _ _ Ei). }
  { intros g ty Hin.
    destruct (Proofs.base_transform_shape.bt_alk_in Skd g ty _ Hin) as [v E].
    apply (Proofs.base_transform_shape.bt_mt_iff Skd) in E.
    destruct (Hk g v E) as [w [Ei _]]. unfold tf_sk_img in Ei.
    exists w. exact (Proofs.base_transform_shape.bt_alk_some_in Skd _ _ _ Ei). }
Qed.

Definition sdvu_gap_unit_sorts_proof : Proofs.sd_valid_gaps.sdv_gap_unit_sorts.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o
    Hmok _ HsI Hiwf Hdec Hsdu e He l r [Hl Hr].
  destruct (sdvu_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I o Hmok HsI Hiwf Hdec Hsdu)
    as (Hsrc & Hdsch & _ & _ & Hg & Hk).
  rewrite Hsrc in He.
  destruct (proj2 (proj2 (proj2 (proj2 Hiwf))) e He) as [s [Hls Hrs]].
  unfold ic_has_sort, ic_decls in Hls, Hrs.
  unfold Spec.base_transform_shape.tsh_decls in Hg, Hk.
  rewrite Hdsch, <- HsI in Hg, Hk.
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test Gend Skd
              (sdu_out_trans o) _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hls) as (l' & El & Hl').
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test Gend Skd
              (sdu_out_trans o) _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hrs) as (r' & Er & Hr').
  unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
  rewrite Hl in El. rewrite Hr in Er.
  injection El as <-. injection Er as <-.
  exists s.
  unfold Spec.base_transform_check.tfc_dst_type,
    Spec.base_transform_shape.tsh_type, Spec.base_transform_check.tfc_src_type,
    Spec.base_transform_check.tfc_src_decls, Spec.base_transform_shape.tsh_decls.
  rewrite Hsrc, Hdsch, <- HsI.
  repeat split;
    apply (proj2 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                    obj_test _ [] [] Vd Tyd En1d Symd Fk1d Att1d _ _ _ s));
    assumption.
Qed.

Print Assumptions sdvu_core.
Print Assumptions sdvu_gap_unit_shape_proof.
Print Assumptions sdvu_gap_unit_sorts_proof.
