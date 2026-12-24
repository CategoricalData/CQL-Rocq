(* Assemblies for the yt split (piece rel-delta-eq-eval):
   rdec_yt_* pieces (Proofs/rel_delta_eq_eval_cv_yt_iface.v) give
   rdec_sh_m_where_core, rdec_sh_m_atteq_core and rdec_sh_n_sk_ppr.
   Proved, no Admitted. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_yt_iface.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_m_where_copy.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_m_where Proofs.rel_delta_eq_eval_cv_sh_m_atteq
  Proofs.rel_delta_eq_eval_cv_sh_n_sk Proofs.base_talg.
From CqlCoq Require Proofs.eval_id_law_c4.
Set Warnings "-register-all".
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* rsh_same is symmetric and transitive when the type side's equality is. *)
Section Same.
  Context {Ty En R W : Type} (car : En -> R -> Prop)
    (TS : W -> option (Ty + Empty_set)) (TP : W -> W -> Prop).

  Lemma yt_same_sym :
    (forall u w, TP u w -> TP w u) ->
    forall s v v', rsh_same car TS TP s v v' -> rsh_same car TS TP s v' v.
  Proof.
    intros Hs s v v'. unfold rsh_same.
    destruct s as [ty|e]; destruct v as [x|u]; destruct v' as [y|w]; try tauto.
    - intros (A & B & C). split; [exact B|split; [exact A|apply Hs; exact C]].
    - intros [A B]. subst y. split; [exact A|reflexivity].
  Qed.

  Lemma yt_same_trans :
    (forall u w, TP u w -> TP w u) ->
    (forall u v w, TP u v -> TP v w -> TP u w) ->
    forall s v v' v'', rsh_same car TS TP s v v' -> rsh_same car TS TP s v' v'' ->
    rsh_same car TS TP s v v''.
  Proof.
    intros Hs Ht s v v' v''. unfold rsh_same.
    destruct s as [ty|e]; destruct v as [x|u]; destruct v' as [y|w];
      destruct v'' as [z|w']; try tauto.
    - intros (A & B & C) (D & E & G). split; [exact A|split; [exact E|eapply Ht; eassumption]].
    - intros [A B] [C D]. subst y z. split; [exact A|reflexivity].
  Qed.
End Same.

Theorem rdec_yt_m_where_core_of :
  rdec_yt_block_where -> rdec_yt_read -> rdec_yt_bterm -> rdec_yt_do_eqs ->
  rdec_yt_search ->
  Proofs.rel_delta_eq_eval_cv_sh_m_where.rdec_sh_m_where_core.
Proof.
  intros Y1 Y3 Y6 Y7 Y8.
  unfold Proofs.rel_delta_eq_eval_cv_sh_m_where.rdec_sh_m_where_core.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  intros Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms.
  intros t j b w Ht Hj Hb Hw s rho rho' H1 H2.
  lazymatch goal with |- rsh_holds ?E ?Sm _ _ _ _ _ => set (EV := E); set (SAME := Sm) end.
  pose proof (Y1
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G1.
  cbv zeta in G1.
  specialize (G1 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y3
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G3.
  cbv zeta in G3.
  specialize (G3 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y6
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G6.
  cbv zeta in G6.
  specialize (G6 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y7
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G7.
  cbv zeta in G7.
  specialize (G7 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y8
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G8.
  cbv zeta in G8.
  specialize (G8 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  assert (Ssym : forall s v v', SAME s v v' -> SAME s v' v).
  { intros s0 v v' HS. unfold SAME in *. eapply yt_same_sym; [|exact HS].
    intros u0 w1 Hp. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
    eapply Spec.base_decide_sound.pv_symm; exact Hp. }
  assert (Strans : forall s v v' v'', SAME s v v' -> SAME s v' v'' -> SAME s v v'').
  { intros s0 v v' v'' HS1 HS2. unfold SAME in *. eapply yt_same_trans; [| |exact HS1|exact HS2].
    - intros u0 w1 Hp. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
      eapply Spec.base_decide_sound.pv_symm; exact Hp.
    - intros u0 v0 w1 Hp1 Hp2. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
      eapply Spec.base_decide_sound.pv_trans; [exact Hp1|exact Hp2]. }
  assert (Srefl : forall s v v', SAME s v v' -> SAME s v' v').
  { intros s0 v v' HS. eapply Strans; [apply Ssym; exact HS|exact HS]. }
  unfold rsh_holds.
  destruct (G1 t b w Ht Hb Hw) as (c & Hc & [(m & p & ty & s1 & qY & Hm & Hprep & Hqd & Hl & Hr)
                                         | (e & He & Hl & Hr)]).
  - (* a search equation sk_m = found term *)
    destruct (G3 t j c Hc) as [_ R2].
    specialize (R2 m p ty Hm).
    rewrite Hl in H1 |- *.
    destruct (G8 t j c m p ty s1 qY s Ht Hj Hc Hm Hprep Hqd H1)
      as (w0 & v' & Hw0 & Hv' & S1).
    destruct (G6 t j c _ (ieq_rhs w) s rho' Ht Hj Hc Hr H2)
      as (b' & v'' & Hb' & Hv'' & S2).
    rewrite Hv' in Hv''. injection Hv'' as <-.
    exists (inr w0), b'. split; [|split; [exact Hb'|]].
    + unfold EV. rewrite mw_ev_copy. cbn [rsh_ev]. rewrite R2, Hw0. reflexivity.
    + eapply Strans; [exact S1|apply Ssym; exact S2].
  - (* one of Delta_F(y(t))'s equations, renamed *)
    destruct (G6 t j c (ieq_lhs e) (ieq_lhs w) s rho Ht Hj Hc Hl H1)
      as (a & v & Ha & Hv & S1).
    destruct (G6 t j c (ieq_rhs e) (ieq_rhs w) s rho' Ht Hj Hc Hr H2)
      as (b' & v' & Hb' & Hv' & S2).
    pose proof (G7 t j c e s v v' Ht Hj Hc He Hv Hv' (Srefl _ _ _ S1) (Srefl _ _ _ S2)) as S3.
    exists a, b'. split; [exact Ha|split; [exact Hb'|]].
    eapply Strans; [exact S1|]. eapply Strans; [exact S3|]. apply Ssym; exact S2.
Qed.

Print Assumptions rdec_yt_m_where_core_of.

Theorem rdec_yt_m_atteq_core_of :
  rdec_yt_block_att -> rdec_yt_bterm -> rdec_yt_att_value ->
  Proofs.rel_delta_eq_eval_cv_sh_m_atteq.rdec_sh_m_atteq_core.
Proof.
  intros Y2 Y6 Y9.
  unfold Proofs.rel_delta_eq_eval_cv_sh_m_atteq.rdec_sh_m_atteq_core.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  intros Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms.
  intros t j a ty r y Ht Hj Hat Hr Hy s rho rho' H1 H2.
  lazymatch goal with |- rsh_holds ?E ?Sm _ _ _ _ _ => set (EV := E); set (SAME := Sm) end.
  pose proof (Y2
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G2.
  cbv zeta in G2.
  specialize (G2 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y6
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G6.
  cbv zeta in G6.
  specialize (G6 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  pose proof (Y9
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G9.
  cbv zeta in G9.
  specialize (G9 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd dl Hdl js ms Hms).
  assert (Ssym : forall s v v', SAME s v v' -> SAME s v' v).
  { intros s0 v v' HS. unfold SAME in *. eapply yt_same_sym; [|exact HS].
    intros u0 w1 Hp. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
    eapply Spec.base_decide_sound.pv_symm; exact Hp. }
  assert (Strans : forall s v v' v'', SAME s v v' -> SAME s v' v'' -> SAME s v v'').
  { intros s0 v v' v'' HS1 HS2. unfold SAME in *. eapply yt_same_trans; [| |exact HS1|exact HS2].
    - intros u0 w1 Hp. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
      eapply Spec.base_decide_sound.pv_symm; exact Hp.
    - intros u0 v0 w1 Hp1 Hp2. unfold Spec.base_inst_model_sound.ims_talg_provable in *.
      eapply Spec.base_decide_sound.pv_trans; [exact Hp1|exact Hp2]. }
  assert (Srefl : forall s v v', SAME s v v' -> SAME s v' v').
  { intros s0 v v' HS. eapply Strans; [apply Ssym; exact HS|exact HS]. }
  unfold rsh_holds.
  destruct (G2 t a ty r Ht Hat Hr) as (c & s0 & s1 & Hc & Hi & He & Hbt).
  destruct (G6 t j c s1 r s rho' Ht Hj Hc Hbt H2) as (b' & v' & Hb' & Hv' & S1).
  pose proof (G9 t j a ty c s0 s1 y v' s Ht Hj Hat Hc Hi He Hy Hv' H1
                (Srefl _ _ _ S1)) as S2.
  exists (inr y), b'. split; [|split; [exact Hb'|]].
  - destruct (proj1 (Proofs.base_talg.talg_att_value_spec_proof _ _ _ _ _ _
                       Att2_eq_dec Sk_eq_dec JA j a y) Hy) as [Hyeq _].
    subst y. reflexivity.
  - apply Ssym. eapply Strans; [exact S1|exact S2].
Qed.

Print Assumptions rdec_yt_m_atteq_core_of.

Theorem rdec_yt_n_sk_ppr_of :
  rdec_yt_sk_inv -> rdec_yt_sk_tie -> rdec_yt_sk_sort ->
  Proofs.rel_delta_eq_eval_cv_sh_n_sk.rdec_sh_n_sk_ppr.
Proof.
  intros N1 N2 N3.
  unfold Proofs.rel_delta_eq_eval_cv_sh_n_sk.rdec_sh_n_sk_ppr.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  cbv zeta.
  intros Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd k ty Hk.
  pose proof (N1
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G1.
  cbv zeta in G1.
  specialize (G1 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd).
  pose proof (N2
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G2.
  cbv zeta in G2.
  specialize (G2 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd).
  pose proof (N3
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out) as G3.
  cbv zeta in G3.
  specialize (G3 Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd).
  destruct (G1 k ty Hk) as (m & j & t & c & p & -> & Ht & Hj & Hc & Hm).
  destruct (G2 m j t c p ty Ht Hj Hc Hm Hk) as (w & Hw & Hpp).
  exists w. split; [|exact Hpp].
  exact (G3 m j t c p ty w Ht Hj Hc Hm Hk Hw).
Qed.

Print Assumptions rdec_yt_n_sk_ppr_of.
