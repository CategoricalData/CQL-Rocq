(* Gap Proofs.sd_univ_lits_fd_gr_iface.sdu_gr_gens (piece sd-universal).

   g = sigma_M(f); counit(J).  A generator a of P = sigma_M(I) of entity
   e comes from a generator (a, e0) of I with M(e0) = e.  As in
   Proofs.sd_univ_gap_fds_eval_sk.sdu_fds_gen_eval_proof, g(a) is the
   counit image of map_trans_term M (f a), and sdue_main (induction on the
   entity-sorted D-term f a) gives its normal form x in J's tables with
   (e0, x) a row of D = delta_M(J).  delta_inst_rows then says x is a row
   of J at M(e0) = e. *)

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
  Proofs.sd_natural Proofs.sigma_pointwise Proofs.base_saturate
  Proofs.sd_univ_lits_fd_gr_iface.
From CqlCoq Require Import Proofs.sd_univ_gap_fds_eval_sk.
From CqlCoq Require Proofs.sd_univ_lits_entity Spec.sd_natural_lits Spec.map_respects_lits Spec.pi_universal.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdul_gr_gens_proof : Proofs.sd_univ_lits_fd_gr_iface.sdul_gr_gens.
Proof.
  unfold Proofs.sd_univ_lits_fd_gr_iface.sdul_gr_gens.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a eP HinP.
  destruct HM as (_ & _ & _ & Hwf).
  pose proof HJ as [HschJ _].
  (* ---- the generator a of P comes from a generator (a, e0) of I ---- *)
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ Hs1) as HP1.
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in HP1.
  destruct HP1 as (_ & _ & HF & _).
  destruct (Proofs.sigma_trans.sgtr_forall2_in_r _ _ _ HF (a, eP) HinP)
    as [[a' e0] [HinI [Ea Hme]]].
  cbn [fst snd] in Ea, Hme. subst a'.
  assert (Hmt : maps_to (inst_gens I) a e0).
  { destruct HI as [_ [HkaI _]].
    destruct (assoc_lookup Gen_eq_dec a (inst_gens I)) as [e1|] eqn:EL.
    - apply (Proofs.base_term_type.lk_some Gen_eq_dec) in EL.
      pose proof (HkaI a e1 e0 (Proofs.base_term_type.maps_to_in _ _ _ EL) HinI) as <-.
      exact EL.
    - exfalso. exact (Proofs.base_term_type.lk_none Gen_eq_dec _ _ EL e0 HinI). }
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
  (* ---- the counit on generators ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1)) as [HnK _].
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
    (* the row (b0, y) of D *)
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
    pose proof (sdue_path_end En2_eq_dec Fk2_eq_dec (map_dst M) path st t2 Hpt)
      as Hpe.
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
  assert (HaI : In a (map fst (inst_gens (tf_src f)))).
  { rewrite Efs. apply in_map_iff. exists (a, e0). split; [reflexivity|].
    exact (maps_to_in _ _ _ Hmt). }
  destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf HaI)
    as [v [w1 [Hfa [Htrv Hsfa]]]].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg)
    as [_ [_ [Hcg _]]].
  assert (Hka : Spec.base_term_type.has_key
                  (inst_gens (tf_src (sto_trans sf))) a).
  { rewrite Ets.
    assert (Ha2 : In a (map fst (inst_gens (sgt_out_pres (sto_src sf)))))
      by (rewrite Hn1; exact HaI).
    apply in_map_iff in Ha2. destruct Ha2 as [[a2 e2] [Ea Ha2]].
    cbn [fst] in Ea. subst a2. exists e2. exact Ha2. }
  destruct (Hcg a Hka) as [v1 [w [Hv1 [Hw Hga]]]].
  rewrite Hsfa in Hv1. injection Hv1 as <-.
  (* ---- the sort of f(a) ---- *)
  destruct Hf as (_ & _ & Hfs0 & _).
  assert (Hfs : forall g en v,
     maps_to (inst_gens (tf_src f)) g en -> tf_gen_img Gen_eq_dec f g = Some v ->
     sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
       Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory
          (inst_collage (tf_dst f))) [] v = Some (inr en)).
  { intros g0 en0 v0 H1 H2.
    exact (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec _ _ Obj_eq_dec En1_eq_dec _ java_tys obj_test
      (tf_dst f) _ _ _ _ _ (Hfs0 g0 en0 v0 H1 H2)). }
  assert (Hsv : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) [] v
                = Some (inr e0)).
  { pose proof (Hfs a e0 v) as H0. rewrite Efs, Efd in H0.
    exact (H0 Hmt Hfa). }
  destruct (sdue_main (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk v e0 Hsv)
    as (t' & w' & x & Ht' & Hw' & Hnf & Hrow & _).
  rewrite Htrv in Ht'. injection Ht' as <-.
  rewrite Hw in Hw'. injection Hw' as <-.
  (* ---- the row x of D is a row of J at M(e0) = e ---- *)
  destruct (proj1 (Hrows (e0, x) e0 HD) Hrow)
    as [_ (en2 & x' & Hen2 & Hx & Er)].
  injection Er as <-.
  rewrite Hme in Hen2. injection Hen2 as <-.
  unfold sat_en in Hx. apply in_map_iff in Hx.
  destruct Hx as [[x0 tx] [Ex Hx]]. cbn [fst] in Ex. subst x0.
  exists w, x, tx.
  split; [exact Hga|]. split; [exact Hnf|].
  exact (Proofs.base_saturate.rows_of_in _ _ _ _ _ Hx).
Qed.

Print Assumptions sdul_gr_gens_proof.
