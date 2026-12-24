(* sbc5_gens_cls (piece sigma-by-chase).
   Every generator of the pushout J' is (C, inj_g g) for a generator g of J,
   or (A, k x) / (B, k x) for a part p of ps.  Modelled on sqs_round_sks of
   Proofs.sigma_by_chase_sub3_qsks. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_qsks Proofs.rel_colimit.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).

Lemma sqg_cop_gens {V Ty En Sym Fk Att Gen Sk Obj N E : Type}
    (N_eq_dec : EqDec N) (E_eq_dec : EqDec E) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk)
    (S : schema V Ty En Sym Fk Att Obj)
    (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
    (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj) n g en :
  colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
  In ((n, g), en) (inst_gens P) ->
  exists I, In (n, I) (dg_insts D) /\ In (g, en) (inst_gens I).
Proof.
  intros Hp Hin.
  apply (proj1 (Proofs.rel_colimit.colim_pres_gens_iff_proof _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ Hp)) in Hin as (I0 & HI0 & Hg).
  apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI0.
  apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hg.
  exists I0. split; assumption.
Qed.

Lemma sqg_round_gens {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u ps :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  ch_all_parts V_eq_dec inj_g inj_s (chi_tables I) 0
    (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
  forall g' en, In (g', en) (inst_gens (chi_pres J')) ->
    (exists c, g' = (chn_C, c) /\
      In (c, en) (inst_gens (ch_rename_pres inj_g inj_s (chi_pres I)))) \/
    (exists p, In p ps /\
      ((exists v, In (v, en) (inst_gens (chp_front p)) /\
          g' = (chn_A, chg_new (chp_pos p) v)) \/
       (exists v, In (v, en) (inst_gens (chp_back p)) /\
          g' = (chn_B, chg_new (chp_pos p) v)))).
Proof.
  intros H Hps g' en Hin.
  unfold ch_round in H. cbv zeta in H. rewrite Hps in H. cbv iota in H.
  Proofs.sigma_by_chase_sub3_qsks.sqs_dm H. injection H as <- _.
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E as (Ha & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E0 as (Hb & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E1 as (Hp & _ & _).
  cbn [chi_pres] in Hin.
  destruct g' as [nn c].
  apply (proj1 (Proofs.rel_colimit.colim_pres_gens_iff_proof _ _ _ _ _ _ _ _ _ _ _
           _ _ _ _ _ _ _ _ _ _ Hp)) in Hin as (I0 & HI0 & Hs).
  apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI0.
  apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hs.
  cbn [ch_pushout_diagram dg_insts] in HI0.
  destruct HI0 as [E2|[E2|[E2|[]]]]; injection E2 as <- <-.
  - right. cbn [ch_rename_pres inst_gens] in Hs.
    apply in_map_iff in Hs as ([[n0 v0] en0] & Eg & Hg0). cbn in Eg.
    injection Eg as E1 E2. subst c en0.
    destruct (sqg_cop_gens _ _ _ _ _ _ _ _ _ _ Ha Hg0) as (I1 & HI1 & Hg1).
    cbn [ch_coproduct dg_insts] in HI1.
    apply in_map_iff in HI1 as (p & E3 & Hpp).
    injection E3 as <- <-. 
    exists p. split; [exact Hpp|]. left. exists v0. split; [exact Hg1|reflexivity].
  - right. cbn [ch_rename_pres inst_gens] in Hs.
    apply in_map_iff in Hs as ([[n0 v0] en0] & Eg & Hg0). cbn in Eg.
    injection Eg as E1 E2. subst c en0.
    destruct (sqg_cop_gens _ _ _ _ _ _ _ _ _ _ Hb Hg0) as (I1 & HI1 & Hg1).
    cbn [ch_coproduct dg_insts] in HI1.
    apply in_map_iff in HI1 as (p & E3 & Hpp).
    injection E3 as <- <-.
    exists p. split; [exact Hpp|]. right. exists v0. split; [exact Hg1|reflexivity].
  - left. exists c. split; [reflexivity | exact Hs].
Qed.

Theorem sbc5_gens_cls_proof : Proofs.sigma_by_chase_iface5.sbc5_gens_cls.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_gens_cls.
  intros Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hap g' en Hin.
  destruct (Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps0 & Hap0 & _ & Hall).
  rewrite Hap0 in Hap. injection Hap as <-.
  destruct Hctx as (_ & _ & _ & _ & Hr & _).
  destruct (sqg_round_gens _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ _ Hr Hap0
              g' en Hin) as [(c & -> & Hc0)|(p & Hp & [(v & Hv & ->)|(v & Hv & ->)])].
  - cbn [ch_rename_pres inst_gens] in Hc0.
    apply in_map_iff in Hc0 as ([g0 en0] & Eg & Hg0). cbn in Eg.
    injection Eg as E1 E2. subst c en0.
    left. exists g0. split; [reflexivity | exact Hg0].
  - right.
    destruct (Hall p Hp) as (s0 & r & e0 & Q).
    pose proof Q as Q'.
    destruct Q' as (_ & _ & _ & _ & _ & _ & _ & _ & Hf & _ & _ & _ & _).
    rewrite Hf in Hv. cbn [inst_gens] in Hv. destruct Hv as [Hv|[]].
    injection Hv as <- <-.
    exists p, s0, r, e0. split; [exact Hp|]. split.
    + exact Q.
    + split; [reflexivity | left; reflexivity].
  - right.
    destruct (Hall p Hp) as (s0 & r & e0 & Q).
    pose proof Q as Q'.
    destruct Q' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbg & _ & _).
    rewrite Hbg in Hv. cbn in Hv. destruct Hv as [Hv|[]].
    injection Hv as <- <-.
    exists p, s0, r, e0. split; [exact Hp|]. split.
    + exact Q.
    + split; [reflexivity | right; reflexivity].
Qed.
Print Assumptions sbc5_gens_cls_proof.
