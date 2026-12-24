(* sd-universal-lits: the lits form of the
   dt_finishes gap, Proofs.sd_univ_lits_reduce.sdul_dt_finishes.
   A copy of Proofs.sd_nat_gap_dt_finishes.sdg_dt_finishes_proof with
   two changes: generator images, entity-sorted in the lits theory, have
   the same sort in the plain theory (Proofs.sd_univ_lits_entity); and
   null images are read in the collage with their literals declared
   (sdng1_intoY at that collage).  No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.delta_inst.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_decide_cong Spec.sd_natural
  Spec.talg_gens_exact Spec.delta_trans Spec.base_schema_check
  Spec.sigma_tables Spec.base_decide_free Spec.sd_natural_lits
  Spec.pi_universal Spec.pi_inst.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.base_talg
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts
  Proofs.map_trans_respects_tables Proofs.sd_tri_gap_dt_gens
  Proofs.sd_gaps Proofs.sd_nat_gap_dt_finishes Proofs.declare_monotone
  Proofs.sd_univ_lits_entity Proofs.sd_univ_lits_reduce.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdul_dt_finishes_proof : Proofs.sd_univ_lits_reduce.sdul_dt_finishes.
Proof.
  unfold Proofs.sd_univ_lits_reduce.sdul_dt_finishes.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M t J1 A1 J2 A2 Z1 Z2
    o1 o2 HMok Hs1 Hs2 HJ1 HJ2 Hval HZ1 HZ2 HA1 HA2 Hd1 Hd2.
  destruct HMok as [_ [Hwf2 _]].
  destruct Hwf2 as [_ [_ [Hka [Hatts _]]]].
  destruct Hval as [[Htg Hts] [_ [Hgs [Hss _]]]].
  destruct HJ1 as [J1Nd [J1Row [J1Nf _]]].
  destruct HJ2 as [J2Nd [J2Row [J2Nf _]]].
  assert (EZ1 : col_sks Z1 = inst_sks (Spec.base_transform.tf_src t))
    by (destruct HZ1 as [E|E]; subst Z1; reflexivity).
  assert (EZ2 : col_sks Z2 = inst_sks (Spec.base_transform.tf_dst t))
    by (destruct HZ2 as [E|E]; subst Z2; reflexivity).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ Hd1)
    as [E1g E1s].
  (* the chain hypotheses *)
  assert (Hfks : col_fks (inst_collage (Spec.base_transform.tf_src t))
                 = col_fks (inst_collage (Spec.base_transform.tf_dst t))).
  { cbn [inst_collage col_fks sch_collage]. rewrite Hs1, Hs2. reflexivity. }
  assert (Hgen : forall g e,
      assoc_lookup Gen1_eq_dec g
        (col_gens (inst_collage (Spec.base_transform.tf_src t))) = Some e ->
      exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec t g = Some u /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
          Obj_eq_dec En2_eq_dec (Spec.base_transform.tf_dst t) e u).
  { intros g e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                         _ _ Gen1_eq_dec _ _ _) Hge) as Hm.
    destruct (Htg g (ex_intro _ e (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                     _ _ _ _ Hge))) as [u Hu].
    exists u. split; [exact Hu|].
    exact (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
             Obj_eq_dec En2_eq_dec _ java_tys obj_test _ _ _ [] u e
             (Hgs g e u Hm Hu)). }
  pose proof (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                _ _ t Hfks Hgen) as Chain.
  (* generators *)
  assert (Hgens : exists gs,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec t J1 J2)
      (inst_gens (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok gs).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [r en] Hp.
    rewrite E1g in Hp.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ r en Hd1)
                Hp)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
    destruct Hx as [a Ha].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Ha) as Hrepr.
    destruct (Chain a en2 (J1Row _ _ _ Ha)) as [b [Hb Hpb]].
    destruct (J2Nf en2 b Hpb) as [y [ry [Hy _]]].
    exists ((en, x), t_gen (en, y)).
    unfold Spec.delta_trans.delta_trans_gen. cbn [fst snd].
    rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
         Spec.delta_trans.dt_bind].
    rewrite Hb. cbn [Spec.delta_trans.dt_bind].
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hy. reflexivity. }
  (* labelled nulls *)
  assert (Hsks : exists ss,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
         Gen2_eq_dec Sk2_eq_dec t J1 J2 A2)
      (inst_sks (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok ss).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [y ty] Hp.
    rewrite E1s in Hp.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) as [Hdecl _].
    pose proof (Hdecl _ _ Hp) as Hy.
    destruct y as [s|[x att]].
    - (* a labelled null of P1 *)
      destruct Hy as [_ Hkl]. rewrite EZ1 in Hkl.
      rewrite Proofs.talg_nf_sorts.tns_kl_al in Hkl.
      pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                           _ _ Sk1_eq_dec _ _ _) Hkl) as Hm.
      destruct (Hts s (ex_intro _ ty (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                       _ _ _ _ Hkl))) as [v Hv].
      pose proof (Hss s ty v Hm Hv) as Hsv.
      unfold Spec.pi_universal.pu_sort_with in Hsv.
      rewrite Proofs.declare_monotone.dm_pu_th in Hsv.
      unfold Spec.base_decide_sound.sort_of,
        Spec.base_saturate_correct.col_theory in Hsv.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                  (Spec.pi_inst.pi_declare
                     (inst_collage (Spec.base_transform.tf_dst t))
                     (Spec.declare_monotone.dm_declared java_tys obj_test
                        Ty_eq_dec (Spec.base_transform.tf_dst t) [] [v]))
                  J2 A2)
        with (b := v) (ty := ty) as [w Hw].
      + (* nulls of P2 *)
        intros s2 ty2 Hin.
        cbn [Spec.pi_inst.pi_declare inst_collage col_sks sch_collage app] in Hin.
        destruct (Proofs.sigma_pointwise.pw_key_lookup_some Sk2_eq_dec _ _ _ Hin)
          as [ty3 Hk3].
        exists ty3.
        eapply Proofs.base_talg.talg_of_null_gens_proof; [exact HA2|].
        rewrite EZ2. exact (Proofs.talg_nf_sorts.tns_kl_first _ _ _ _ Hk3).
      + (* attribute values of P2 *)
        intros a en ty2 z Hin Hz.
        cbn [Spec.pi_inst.pi_declare inst_collage col_atts sch_collage] in Hin.
        rewrite Hs2 in Hin.
        exists ty2.
        eapply Proofs.base_talg.talg_of_att_gens_proof; [exact HA2| | exact Hz |].
        * exact (proj2 (Hatts a en ty2 Hin)).
        * apply Proofs.talg_nf_sorts.tns_maps_first.
          exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof
                          _ _ Att2_eq_dec _ _ _ Hka) Hin).
      + (* entity terms of P2 *)
        intros u en Hu.
        apply (Proofs.sd_univ_lits_entity.sdule_ent_sort V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
                 Obj_eq_dec En2_eq_dec) in Hu.
        destruct (J2Nf en u Hu) as [z [rz [Hz [Hzr _]]]].
        exists z. split.
        * rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf. exact Hz.
        * apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
          exists rz. exact Hzr.
      + exact Hsv.
      + eexists.
        unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
        cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
             Spec.delta_trans.dt_of_src].
        cbn [Spec.base_transform.tf_apply]. rewrite Hv.
        rewrite Hw. cbn [Spec.delta_trans.dt_of_dst Spec.delta_trans.dt_bind].
        reflexivity.
    - (* an attribute value inr (x, att) of J1 *)
      destruct Hy as [en [Hen [Hx [Hatt _]]]].
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx)
        as [r Hrow].
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Hrow)
        as Hrepr.
      destruct (Chain r en (J1Row _ _ _ Hrow)) as [b [Hb Hpb]].
      pose proof (Proofs.sd_nat_gap_dt_finishes.sdng1_dt_tf En1 Fk1 Att1 Gen1_eq_dec Sk1_eq_dec t r b Hb)
        as Hbt.
      destruct (J2Nf en b Hpb) as [z [rz [Hz [Hzr _]]]].
      assert (Hzin : In z (sat_en En2_eq_dec J2 en)).
      { apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
        exists rz. exact Hzr. }
      assert (Hz2 : In (inr (z, att), ty) (talg_sks A2)).
      { eapply Proofs.base_talg.talg_of_att_gens_proof;
          [exact HA2|exact Hen|exact Hzin|exact Hatt]. }
      assert (Hmem : talg_gen_mem Att2_eq_dec Sk2_eq_dec (inr (z, att))
                       (talg_sks A2) = true).
      { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk2_eq_dec _ _)).
        exists ty. exact Hz2. }
      eexists.
      unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
      cbn [Spec.delta_inst.delta_reprT]. rewrite Hrepr.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind
           Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src].
      cbn [Spec.base_transform.tf_apply]. rewrite Hbt.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind].
      rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hz.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
      unfold talg_att_value. rewrite Hmem.
      cbn. reflexivity. }
  destruct Hgens as [gs Hgs'].
  destruct Hsks as [ss Hss'].
  eexists.
  unfold Spec.delta_trans.delta_trans.
  rewrite Hd1, Hd2.
  cbn [Spec.delta_trans.dt_of_src Spec.delta_trans.dt_of_dst
       Spec.delta_trans.dt_bind].
  rewrite Hgs'. cbn [Spec.delta_trans.dt_bind].
  rewrite Hss'. cbn [Spec.delta_trans.dt_bind].
  reflexivity.
Qed.

Print Assumptions sdul_dt_finishes_proof.
