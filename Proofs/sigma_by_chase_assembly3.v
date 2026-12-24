(* Assembly of interface round 3 (piece sigma-by-chase):
   the pieces of Proofs.sigma_by_chase_iface3 give
   Proofs.sigma_by_chase_sub_round_stage.srs_round_rest.
   Proved here from the round itself: sbc2_typed of the new tables
   (sbc2_sat_typed_proof on the pushout's guarded saturation), the
   shape's schema clause (colim_pres_sch_proof), source clause and
   null-domain clause (sbc3_compose_img with the old shape).  The
   witnesses are sbc3_igb', sbc3_isb'. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Proofs.rel_colimit
  Proofs.sigma_by_chase_sub_round_stage Proofs.sigma_by_chase_sub_sat_typed.

Theorem sbc3_assembly :
  sbc3_parts_shape -> sbc3_compose_img -> sbc3_c_node -> sbc3_rename_lit ->
  sbc3_check -> sbc3_declared -> sbc3_igens -> sbc3_isks -> sbc3_ieqs ->
  sbc3_qgens -> sbc3_qsks -> sbc3_qeqs ->
  Proofs.sigma_by_chase_sub_round_stage.srs_round_rest.
Proof.
  intros Hps Hci Hcn Hrl Hchk Hdcl Hig His Hie Hqg Hqs Hqe.
  unfold Proofs.sigma_by_chase_sub_round_stage.srs_round_rest.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t'.
  cbv zeta. intros Hig0 His0 Hst Htr Hr Hc.
  assert (Hctx : sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po
      d_s fuel rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t')
    by exact (conj Hig0 (conj His0 (conj Hst (conj Htr (conj Hr Hc))))).
  pose proof (Hci V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as (Esrc & _ & _ & _ & Edom).
  pose proof (Hchk Hps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kchk.
  pose proof (Hdcl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kdcl.
  pose proof (Hig Hps Hci Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kig.
  pose proof (His Hps Hci Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kis.
  pose proof (Hie Hps Hci Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kie.
  pose proof (Hqg Hps Hci Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kqg.
  pose proof (Hqs Hps Hci Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kqs.
  pose proof (Hqe Hps Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Kqe.
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & _).
  destruct Hsh0 as (HQ & _ & _ & _ & _ & _ & _ & (Hs1 & Hs2) & _).
  destruct (Proofs.sigma_by_chase_sub_round_stage.srs_round_out
              _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (D & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & Hsat' & Hta).
  pose proof (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ Hp) as Hpsch.
  cbn [cs_schema] in Hpsch.
  assert (HsC : Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec
      Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) C
      = Spec.base_schema_check.sch_ok).
  { destruct Hsat as (Hsc & _). rewrite HQ in Hsc. exact Hsc. }
  split; [exact Kchk|].
  split.
  { rewrite HJ' in Kchk |- *. cbn [chi_pres chi_tables] in Kchk |- *.
    refine (Proofs.sigma_by_chase_sub_sat_typed.sbc2_sat_typed_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
              (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
              Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) o d_po
              fuel _ _ _ _ Kchk (or_introl eq_refl) Hsat').
    exact (eq_trans (f_equal (fun Sc => Spec.base_schema_check.sch_check
             _ _ _ _ _ _ _ _ Sc) Hpsch) HsC). }
  split; [exact Kdcl|].
  exists (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb
            isb inj_g inj_s J
            (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec
               (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
               (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
               Obj_eq_dec inj_g inj_s J ts)),
         (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb).
  unfold sbc2_shape. cbv zeta.
  refine (conj _ (conj Kig (conj Kis (conj Kie (conj Kqg (conj Kqs
            (conj Kqe (conj _ _)))))))).
  - rewrite HJ'. cbn [chi_pres]. exact Hpsch.
  - rewrite Esrc. exact (conj Hs1 Hs2).
  - intros s w Hw. rewrite <- Hs2. exact (Edom s w Hw).
Qed.

Print Assumptions sbc3_assembly.
