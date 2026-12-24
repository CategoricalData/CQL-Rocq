(* Proofs for pi-universal-nodup, step pun_step_rows_unique_pic.
   Route: sat_presents of Pi's table IT (rows with provably equal
   representatives are equal, ent_conserv_lits for pic_eq), so equal
   generator images up to pic_eq give the same pe_assign; free nulls
   via pwb_pic_lit; then Proofs.pi_fk_sound_wide_uniq.pfsw_rows_unique_lemma. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_fk_sound_wide_uniq Proofs.pi_inst Proofs.pi_inst_complete
  Proofs.pi_values_complete Proofs.ent_conserv_lits Proofs.declare_monotone
  Proofs.base_saturate_correct Proofs.pi_nodup_unique_match Proofs.pi_functor
  Proofs.pi_fk_path_comp_reduce Proofs.base_term_type Proofs.lit_bridge
  Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst Spec.base_saturate_correct
  Spec.declare_monotone Spec.ent_conserv_lits.
Set Warnings "-register-all,-notation-for-abbreviation".

Section S04.
  Variables V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  (* Rows of the saturated tables whose representatives are pic_eq are equal. *)
  Lemma pun_row_of_pic IT i j en en' u u' :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT ->
    In i (Spec.base_saturate.sat_en En1_eq_dec IT en) ->
    Spec.base_saturate.sat_repr IT i = Some u ->
    In j (Spec.base_saturate.sat_en En1_eq_dec IT en') ->
    Spec.base_saturate.sat_repr IT j = Some u' ->
    Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u u' ->
    i = j.
  Proof.
    intros HPr Hi Hu Hj Hu' (js & _ & Hpe).
    destruct HPr as (HN & HR & _ & HU & _).
    destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                En1_eq_dec IT i en Hi) as (r0 & Hr0).
    destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                En1_eq_dec IT j en' Hj) as (r1 & Hr1).
    unfold Spec.base_saturate.sat_repr in Hu, Hu'.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hr0) in Hu.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hr1) in Hu'.
    injection Hu as <-. injection Hu' as <-.
    pose proof (HR i en r0 Hr0) as Hs0.
    refine (HU i j en en' r0 r1 Hr0 Hr1 _).
    unfold Spec.base_saturate_correct.pres_provable.
    refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
              V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec En1_eq_dec IP js [r0; r1] r0 r1 en _ Hpe).
    unfold Spec.pi_universal.pu_th_with.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               _ _ _ _ _ _ _ _ _ IP).
    eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
    exact Hs0.
  Qed.

  (* Saturation tables of a right decider present the instance. *)
  Lemma pun_sat_presents dI fuel IT :
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT.
  Proof.
    intros HdR HSat.
    pose proof HSat as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP)) as [Zs|w] eqn:HZ;
      [|cbn in HS'; discriminate HS'].
    destruct (dI fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    pose proof (HdR fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
    rewrite Proofs.pi_values_complete.pvc_declare_nil in HA.
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec dI fuel IP Zs q IT HZ Hq HA HSat).
  Qed.

End S04.

(* Two association lists with the same keys (no repeats), agreeing on
   every key, are equal. *)
Lemma pun_assoc_eq {A B : Type} (l1 l2 : list (A * B)) :
  map fst l1 = map fst l2 -> NoDup (map fst l1) ->
  (forall k i j, In (k, i) l1 -> In (k, j) l2 -> i = j) -> l1 = l2.
Proof.
  revert l2. induction l1 as [|[k i] l1 IH]; intros [|[k' j] l2] Hk Hn Hv;
    try discriminate Hk; [reflexivity|].
  cbn [map fst] in Hk, Hn. injection Hk as <- Hk.
  inversion Hn as [|? ? _ Hn']; subst.
  assert (Eij : i = j) by (apply (Hv k); [left; reflexivity|left; reflexivity]).
  subst j. f_equal. apply IH; [exact Hk|exact Hn'|].
  intros k0 i0 j0 H1 H2. exact (Hv k0 i0 j0 (or_intror H1) (or_intror H2)).
Qed.

Lemma pun_part_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) t P :
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  In P (Spec.pi_inst.po_parts o).
Proof.
  unfold Spec.pi_universal.pu_part. intro H.
  apply Proofs.base_saturate.key_lookup_in in H.
  apply in_map_iff in H. destruct H as (q & Eq & Hq).
  injection Eq as _ <-. exact Hq.
Qed.

Lemma pun_step_rows_unique_pic_proof : Proofs.pi_universal_nodup_iface.pun_step_rows_unique_pic.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ t P j1 j2 a1 a2 _ Hset HS HD _ Hpart
    H1 H2 Hsame.
  pose proof (pun_part_in En2_eq_dec o t P Hpart) as HP.
  destruct Hset as (_&_&_&_&_&_&_&HdR&_&Hpi).
  pose proof (nth_error_In _ _ H1) as Ha1.
  pose proof (nth_error_In _ _ H2) as Ha2.
  destruct Hsame as (Hg & Hs).
  destruct (Proofs.pi_inst_complete.part_inv2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec cls_enum
              En2_eq_dec Fk2_eq_dec dI dY fuel size M IP o Hpi) as (IT & HSat & HPs).
  pose proof (pun_sat_presents V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec IP dI fuel IT HdR HSat) as HPr.
  destruct (Proofs.pi_nodup_unique_match.pi_nodup_gens_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi HS HP) as (Hnd & Hlk).
  assert (K1 : map fst (Spec.pi_inst.pe_assign a1)
    = map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))).
  { eapply Proofs.pi_fk_path_comp_reduce.pfc_elem_keys; eassumption. }
  assert (K2 : map fst (Spec.pi_inst.pe_assign a2)
    = map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))).
  { eapply Proofs.pi_fk_path_comp_reduce.pfc_elem_keys; eassumption. }
  assert (Hassign : Spec.pi_inst.pe_assign a1 = Spec.pi_inst.pe_assign a2).
  { apply pun_assoc_eq.
    - rewrite K1, K2. reflexivity.
    - rewrite K1. exact Hnd.
    - intros k i j Hki Hkj.
      assert (Hkin : In k (map fst (Spec.base_instance.inst_gens
                (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))).
      { rewrite <- K1. apply in_map_iff. exists (k, i). split; [reflexivity|exact Hki]. }
      apply in_map_iff in Hkin. destruct Hkin as ([k' en0] & Ek & Hin).
      cbn [fst] in Ek. subst k'.
      pose proof (Hlk a1 k i Ha1 Hki) as L1.
      pose proof (Hlk a2 k j Ha2 Hkj) as L2.
      destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P a1 k en0
                  HSat Hpi HP Ha1 Hin) as (i1 & u1' & L1' & Hi1 & Hu1 & Ht1).
      destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P a2 k en0
                  HSat Hpi HP Ha2 Hin) as (i2 & u2' & L2' & Hi2 & Hu2 & Ht2).
      rewrite L1 in L1'. injection L1' as <-.
      rewrite L2 in L2'. injection L2' as <-.
      destruct (Proofs.base_term_type.has_key_lookup (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
                  k (ex_intro _ en0 Hin)) as [en Hen].
      apply Proofs.base_term_type.lk_some in Hen.
      destruct (Hg k en Hen) as (u1 & u2 & T1 & T2 & Hpic).
      change (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
        with (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) in T1, T2.
      rewrite Ht1 in T1. injection T1 as <-.
      rewrite Ht2 in T2. injection T2 as <-.
      exact (pun_row_of_pic V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec IP IT _ _ en0 en0 u1' u2' HPr Hi1 Hu1 Hi2 Hu2 Hpic). }
  refine (Proofs.pi_fk_sound_wide_uniq.pfsw_rows_unique_lemma V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o P j1 j2 a1 a2 Hpi HD HdR HP H1 H2 Hassign _).
  intros g wa we Hgf Ia Ie.
  destruct (HPs P HP) as (t0 & YT & DO & pl & vs & ncs & Hprep & HDe & _ & Hpl & _).
  pose proof (Proofs.pi_functor.prep_plan_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprep) as Hpk.
  unfold Spec.pi_inst.pi_free in Hgf.
  apply in_map_iff in Hgf. destruct Hgf as ([g' x] & Eg & Hin0).
  apply filter_In in Hin0. destruct Hin0 as [Hin0 _]. cbn [fst] in Eg. subst g'.
  assert (Hink : In g (map fst (Spec.base_instance.inst_sks
            (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))).
  { rewrite HDe, <- Hpk, <- Hpl. apply in_map_iff. exists (g, x). split; [reflexivity|exact Hin0]. }
  apply in_map_iff in Hink. destruct Hink as ([g' ty] & Eg & Hin1).
  cbn [fst] in Eg. subst g'.
  destruct (Proofs.base_term_type.has_key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
              g (ex_intro _ ty Hin1)) as [ty' Hty].
  apply Proofs.base_term_type.lk_some in Hty.
  destruct (Hs g ty' Hty) as (u1 & u2 & S1 & S2 & Hpic).
  rewrite Ia in S1. injection S1 as <-.
  rewrite Ie in S2. injection S2 as <-.
  pose proof (Proofs.pi_universal_nodup_wide_bridge.pwb_pic_lit java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    IP wa we Hpic) as Hl.
  exists we. split; [|eapply Proofs.lit_bridge.lit_provable_trans_proof; [eapply Proofs.lit_bridge.lit_provable_sym_proof; exact Hl|exact Hl]].
  eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact Hl|].
  eapply Proofs.lit_bridge.lit_provable_trans_proof;
    [eapply Proofs.lit_bridge.lit_provable_sym_proof; exact Hl|exact Hl].
Qed.
Print Assumptions pun_row_of_pic.
Print Assumptions pun_sat_presents.
Print Assumptions pun_assoc_eq.
Print Assumptions pun_step_rows_unique_pic_proof.
