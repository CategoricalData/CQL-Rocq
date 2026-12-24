(* Gap (G3) of the right triangle law (sd-3): Delta_M of the counit k
   finishes on every labelled null of K. Proof of
   Proofs.sd_tri_gaps.sdt_gap_dt_sks. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit Spec.sd_triangles
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Proofs.base_talg Proofs.sigma_tables Proofs.sigma_trans
  Proofs.sd_unit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_decide_cong Spec.sd_natural
  Spec.base_instance_check Spec.talg_gens_exact Spec.sat_repr_total
  Spec.sigma_sat_presents Spec.delta_inst_valid Spec.delta_trans
  Spec.base_decide_free.
From CqlCoq Require Proofs.sigma_types_if_eqs Proofs.base_transform_id_comp
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.sd_counit
  Proofs.sat_repr_total Proofs.sigma_sat_presents Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts.
From CqlCoq Require Proofs.sd_tri_gaps Proofs.base_saturate_correct
  Proofs.sigma_pres.

Set Warnings "-register-all".

(* A first entry is an entry (copy of sd_triangles' sdt_first_keys_in). *)
Lemma sdg3_first_keys_in {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) p :
  In p (Spec.base_saturate.first_keys dec l) -> In p l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intros [E|H]; [left; exact E|].
  right. apply filter_In in H. destruct H as [H _]. exact (IH H).
Qed.

(* An entity-sorted ground term of a presentation JP is sent by a
   transform h, whose generator images land in rows of the right
   entity of the tables JT, to a term that JT reads as a row of that
   entity. *)
Section sdg3_Main.
  Context {V Ty Sym En Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj.
  Variable sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
  Variable dJ : Spec.base_decide.decider V Ty En Sym Fk Att Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En Sym Fk Att Gen2 Sk2 Obj).
  Variable fuel : nat.
  Variable C : Spec.base_collage.collage V Ty En Sym Fk Att Gen2 Sk2 Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj.
  Variable HS : Spec.base_saturate.saturate En_eq_dec Fk_eq_dec Gen2_eq_dec
                  dJ fuel sc C = Spec.base_saturate.run_ok JT.
  Variable Hsc : Spec.base_schema.sch_fks (Spec.base_instance.inst_sch JP)
                 = Spec.base_schema.sch_fks sc.
  Variable h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable Hgen : forall g e,
    In (g, e) (Spec.base_instance.inst_gens JP) ->
    exists b z,
      Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some b /\
      Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec JT b = Some z /\
      In z (Spec.base_saturate.sat_en En_eq_dec JT e).

  Lemma sdg3_en_terms (u : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj) :
    forall e,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage JP)) [] u
    = Some (inr e) ->
    exists b z,
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl b /\
      Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec JT b = Some z /\
      In z (Spec.base_saturate.sat_en En_eq_dec JT e).
  Proof.
    induction u as [x|f args|a u IH|k u IH|g|s0|o ty]; intros e H;
      apply Proofs.base_saturate_correct.ground_shape in H;
      destruct H as [[k' [u' [e1 [Eq [Hsl Hu]]]]]|[g' [Eq Hsl]]];
      try discriminate Eq.
    - (* foreign key *)
      injection Eq as <- <-.
      destruct (IH e1 Hu) as [b [z [Hb [Hz Hzin]]]].
      rewrite Proofs.base_saturate_correct.sl_fk_key in Hsl.
      change (Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP))
        with (Spec.base_schema.sch_fks (Spec.base_instance.inst_sch JP)) in Hsl.
      rewrite Hsc in Hsl.
      destruct (Spec.base_saturate.key_lookup Fk_eq_dec k
                  (Spec.base_schema.sch_fks sc)) as [[a1 a2]|] eqn:Hk;
        [|discriminate Hsl].
      injection Hsl as E1 E2. subst a1 a2.
      destruct (Proofs.delta_inst_valid.sat_fk_step En_eq_dec Fk_eq_dec
                  Gen2_eq_dec sc dJ fuel C JT HS z e1 k e Hzin Hk)
        as [z' [Hz' Hz'in]].
      eexists. exists z'. split; [|split].
      + cbn [Spec.base_transform.tf_apply]. rewrite Hb. reflexivity.
      + cbn [Spec.base_talg.talg_nf]. rewrite Hz. exact Hz'.
      + exact Hz'in.
    - (* generator *)
      injection Eq as <-.
      rewrite Proofs.base_saturate_correct.sl_gen_key in Hsl.
      change (Spec.base_collage.col_gens (Spec.base_collage.inst_collage JP))
        with (Spec.base_instance.inst_gens JP) in Hsl.
      destruct (Spec.base_saturate.key_lookup Gen1_eq_dec g
                  (Spec.base_instance.inst_gens JP)) as [e0|] eqn:Hg;
        [|discriminate Hsl].
      injection Hsl as E0. subst e0.
      apply (Proofs.sigma_pointwise.pw_key_lookup_in Gen1_eq_dec) in Hg.
      destruct (Hgen g e Hg) as [b [z [Hb [Hz Hzin]]]].
      exists b, z. split; [|split; assumption].
      cbn [Spec.base_transform.tf_apply]. rewrite Hb. reflexivity.
  Qed.
End sdg3_Main.

Lemma sdt_gap_dt_sks_proof : Proofs.sd_tri_gaps.sdt_gap_dt_sks.
Proof.
  unfold Proofs.sd_tri_gaps.sdt_gap_dt_sks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s
    HMok HMr HJon HdJ HdA HJT HJA HD Hs k K Hk HK p Hp.
  (* the counit's pieces are D and s *)
  destruct (Proofs.sd_counit.sd_counit_inv Hk) as [HD' [Hs' _]].
  rewrite HD in HD'. injection HD' as ED.
  rewrite <- ED in Hs'. rewrite Hs in Hs'. injection Hs' as Es.
  (* what sigma_M(D) = s is *)
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp [Ecol [_ [_ Htalg]]]].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M (Spec.delta_inst.dlo_pres D)
              (Spec.sigma_tables.sgt_out_pres s)) Hsp)
    as [EJsch [EJsks [HF2 _]]].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D HD)
    as [EDg EDs].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              Obj_eq_dec M _ _ K HK)
    as [_ EKs].
  destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htalg) as [Hdecl _].
  unfold Spec.sd_natural.sdn_inst_on in HJon. destruct HJon as [EJ _].
  rewrite EKs in Hp.
  destruct p as [y ty].
  pose proof (Hdecl y ty Hp) as Hy.
  destruct y as [s0|[x att]].
  - (* a labelled null of D: as in (G5) *)
    destruct Hy as [Hy _]. rewrite Ecol in Hy. apply sdg3_first_keys_in in Hy.
    assert (Hin : In (s0, ty) (Spec.base_instance.inst_sks
                    (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)))).
    { rewrite <- Es. exact Hy. }
    destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M J JT JA k s0 ty Hk Hin) as [t [Ht Hkt]].
    assert (Hy2 : In (s0, ty) (Spec.base_talg.talg_sks JA)).
    { rewrite <- EDs, <- EJsks. exact Hy. }
    assert (Hmem : Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec s0
                     (Spec.base_talg.talg_sks JA) = true).
    { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk_eq_dec s0 _)).
      exists ty. exact Hy2. }
    eexists.
    unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
    cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
         Spec.delta_trans.dt_of_src].
    cbn [Spec.base_transform.tf_apply]. rewrite Hkt.
    destruct s0 as [s1|[x a]].
    + cbn [Spec.delta_inst.delta_reprT] in Ht. injection Ht as <-.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option].
      unfold Spec.base_talg.talg_sk_value. rewrite Hmem.
      cbn. reflexivity.
    + cbn [Spec.delta_inst.delta_reprT] in Ht.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er;
        cbn in Ht; [|discriminate].
      injection Ht as <-.
      pose proof (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJT Er) as Hnf.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind].
      rewrite Hnf.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
      unfold Spec.base_talg.talg_att_value. rewrite Hmem.
      cbn. reflexivity.
  - (* an attribute value inr (x, att) of the Sigma tables *)
    unfold Spec.talg_gens_exact.talg_gen_declared in Hy.
    destruct Hy as [en [Hen [Hx [Hatt _]]]].
    destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                HdA Hs) as [Hnd [Hrows _]].
    destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx) as [r Hrow].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ Hnd Hrow) as Hrepr.
    pose proof (Hrows x en r Hrow) as Hr.
    (* the generators of s go to rows of the right entity of JT *)
    assert (Hgen : forall g e,
      In (g, e) (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s)) ->
      exists b z,
        Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.sd_counit.sdo_trans k) g = Some b /\
        Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec JT b = Some z /\
        In z (Spec.base_saturate.sat_en En2_eq_dec JT e)).
    { intros g e Hg.
      destruct (Proofs.sigma_trans.sgtr_forall2_in_r _ _ _ HF2 (g, e) Hg)
        as [[g1 en1] [Hg1 [Ef Ee]]].
      cbn [fst snd] in Ef, Ee. subst g1.
      rewrite EDg in Hg1.
      destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D g en1 HD) Hg1)
        as [_ [en2 [x2 [Hen2 [Hx2 Er]]]]].
      rewrite Ee in Hen2. injection Hen2 as Een2. subst en2. subst g.
      assert (Hg' : In ((en1, x2), e) (Spec.base_instance.inst_gens
                      (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)))).
      { rewrite <- Es. exact Hg. }
      destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  oA dA fuelA M J JT JA k (en1, x2) e Hk Hg') as [t [Ht Himg]].
      exists t, x2. split; [exact Himg|]. split; [|exact Hx2].
      exact (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJT Ht). }
    assert (Hsc : Spec.base_schema.sch_fks
                    (Spec.base_instance.inst_sch (Spec.sigma_tables.sgt_out_pres s))
                  = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch J)).
    { rewrite EJsch, EJ. reflexivity. }
    destruct (sdg3_en_terms V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec En2_eq_dec Gen_eq_dec
                (Spec.sigma_tables.sgt_out_pres s)
                (Spec.base_instance.inst_sch J) dJ fuelJ
                (Spec.base_collage.inst_collage J) JT HJT Hsc
                (Spec.sd_counit.sdo_trans k) Hgen r en Hr)
      as [b [z [Hb [Hz Hzin]]]].
    assert (Hz2 : In (inr (z, att), ty) (Spec.base_talg.talg_sks JA)).
    { apply (Proofs.base_talg.talg_of_att_gens_proof
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ en z att ty HJA).
      - rewrite EJ. exact Hen.
      - exact Hzin.
      - rewrite EJ. exact Hatt. }
    assert (Hmem : Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (z, att))
                     (Spec.base_talg.talg_sks JA) = true).
    { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk_eq_dec _ _)).
      exists ty. exact Hz2. }
    eexists.
    unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
    cbn [Spec.delta_inst.delta_reprT]. rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind
         Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src].
    cbn [Spec.base_transform.tf_apply]. rewrite Hb.
    cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
         Spec.delta_inst.dl_bind].
    rewrite Hz.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
    unfold Spec.base_talg.talg_att_value. rewrite Hmem.
    cbn. reflexivity.
Qed.
