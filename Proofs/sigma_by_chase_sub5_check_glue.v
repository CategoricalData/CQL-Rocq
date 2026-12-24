(* sbc5_check_glue (piece sigma-by-chase): sk3_rest from the pieces sch, gens_cls,
   sks_cls, eqs_cls, ab_in, rename_sort, en_sort, concl_sort. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_mapping Spec.sigma_by_chase Spec.rel_chase.
From CqlCoq Require Spec.base_instance_check Spec.base_schema_check
  Spec.base_saturate_correct Proofs.base_term_type Proofs.base_instance_check
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_iface5 Proofs.sigma_by_chase_sub3_check.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Lemma sbc5cg_schema_ens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : EqDec En1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) C :
  sbc_schema En1_eq_dec M = inl C ->
  forall s, In s (sch_ens (map_src M)) -> In (inl s) (sch_ens C).
Proof.
  unfold sbc_schema.
  destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M))) as [links|e];
    intro H; [|discriminate H].
  injection H as <-. intros s Hs. cbn [sch_ens].
  apply in_or_app. left. apply in_map. exact Hs.
Qed.

Lemma sbc5cg_gen_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Gen_eq_dec : EqDec Gen)
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g e :
  keys_agree (inst_gens Q) -> In (g, e) (inst_gens Q) ->
  In e (sch_ens (inst_sch Q)) ->
  Spec.base_instance_check.ic_has_sort java_tys obj_test Q (t_gen g) (s_en e).
Proof.
  intros Kg Hin Hd.
  unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls.
  apply hs_gen.
  - apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Gen_eq_dec _ _ _ Kg)).
    exact Hin.
  - cbn. exact Hd.
Qed.

Theorem sbc5_check_glue_proof : Proofs.sigma_by_chase_iface5.sbc5_check_glue.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_check_glue.
  intros Hshape Hcnode Hsch Hgens Hsks Heqs Hab Hren Hen Hconcl.
  unfold Proofs.sigma_by_chase_sub3_check.sk3_rest.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx.
  pose proof Hctx as Hctx0.
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hst.
  destruct Hst as (Hhyps & HsC & Hed & Hshp & Hsat & _).
  destruct Hshp as (HschJ & _).
  unfold Proofs.sigma_by_chase_iface2.sbc2_saturated in Hsat.
  destruct Hsat as (HschOk & HinstOk & _).
  apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof _ _ _ _ _ _ _ _ _ _
    java_tys obj_test _ _ _ _ _ _ _ _ (chi_pres J))) in HinstOk as HwfJ.
  destruct HwfJ as (KgJ & KsJ & DgJ & DsJ & EqJ).
  pose proof (Hsch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as HschJ'.
  pose proof (Hcnode V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Cn.
  destruct Cn as (Cg & Cs & Ceq & Kg & Ks).
  pose proof ((Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hsh.
  destruct Hsh as (ps & Hap & _ & Hall).
  assert (Hren' : forall w srt,
    Spec.base_instance_check.ic_has_sort java_tys obj_test (chi_pres J) w srt ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test (chi_pres J')
      (Proofs.sigma_by_chase_iface3.sbc3_up inj_g inj_s w) srt).
  { intros w srt Hw.
    refine (Hren _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test
      (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
      (fun g => (chn_C, inj_g g)) (fun s => (chn_C, inj_s s))
      (chi_pres J) (chi_pres J') _ Cg Cs Kg Ks w srt Hw).
    rewrite HschJ', HschJ. reflexivity. }
  refine (conj _ (conj _ _)).
  - intros g' en Hin. rewrite HschJ'.
    pose proof ((Hgens Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hg0.
    destruct (Hg0 ps Hap g' en Hin) as
      [(g & -> & Hg) | (p & s & r & e0 & Hp & Hpart & -> & _)].
    + pose proof (DgJ _ _ Hg) as H. rewrite HschJ in H. exact H.
    + unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
      destruct Hpart as (Hs & _).
      exact (sbc5cg_schema_ens En1_eq_dec M C HsC s Hs).
  - intros k ty Hin. rewrite HschJ'.
    pose proof ((Hsks Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hs0.
    destruct (Hs0 k ty Hin) as (s0 & -> & Hs0').
    pose proof (DsJ _ _ Hs0') as H. rewrite HschJ in H. exact H.
  - intros q Hq.
    pose proof ((Heqs Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as He0.
    destruct (He0 ps Hap q Hq) as
      [(q0 & Hq0 & ->)
      | [(p & s & r & e0 & l & r' & Hp & Hpart & Hl & ->)
      | [(p & s & r & e0 & Hp & Hpart & ->)
      | (p & s & r & e0 & Hp & Hpart & ->)]]].
    + destruct (EqJ q0 Hq0) as (srt & H1 & H2).
      exists srt. split; cbn [ieq_lhs ieq_rhs]; apply Hren'; assumption.
    + pose proof ((Hab Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hab0.
      pose proof (Hab0 ps Hap p s r e0 Hp Hpart) as (HA & HB & _).
      unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
      destruct Hpart as (Hs & Hrule & Hedn & _).
      pose proof (Hconcl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hc0.
      destruct (Hc0 (ch_g Gen V) (ch_s Sk V)
        (Spec.rel_chase.ch_g_eq_dec Gen_eq_dec V_eq_dec) (chi_pres J')
        (fun v => (chn_B, chg_new (chp_pos p) v))
        (fun v => (chn_B, chk_new (chp_pos p) v)) s e0 l r'
        HschJ' Kg HB Hrule Hedn Hl) as (srt & H1 & H2).
      exists srt. split; cbn [ieq_lhs ieq_rhs];
        unfold Proofs.sigma_by_chase_iface5.sbc5_atB; assumption.
    + pose proof ((Hab Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hab0.
      pose proof (Hab0 ps Hap p s r e0 Hp Hpart) as (HA & HB & _).
      unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
      destruct Hpart as (Hs & _).
      assert (Hd : In (inl s) (sch_ens (inst_sch (chi_pres J')))).
      { rewrite HschJ'. exact (sbc5cg_schema_ens En1_eq_dec M C HsC s Hs). }
      exists (s_en (inl s)). split; cbn [ieq_lhs ieq_rhs];
        apply (sbc5cg_gen_sort java_tys obj_test (ch_g_eq_dec Gen_eq_dec V_eq_dec)); assumption.
    + pose proof ((Hab Hshape) V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx0) as Hab0.
      pose proof (Hab0 ps Hap p s r e0 Hp Hpart) as (HA & HB & _).
      unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
      destruct Hpart as (Hs & Hrule & Hedn & Hpres & _).
      assert (Hd : In (inl s) (sch_ens (inst_sch (chi_pres J')))).
      { rewrite HschJ'. exact (sbc5cg_schema_ens En1_eq_dec M C HsC s Hs). }
      pose proof (Hen _ _ _ _ _ _ _ _ _ _ java_tys obj_test _ _ _ _ _ _ _ _ _
        (chi_pres J) (inl s) r HschOk HinstOk Hpres) as Hr0.
      exists (s_en (inl s)). split; cbn [ieq_lhs ieq_rhs].
      * apply (sbc5cg_gen_sort java_tys obj_test (ch_g_eq_dec Gen_eq_dec V_eq_dec)); assumption.
      * apply Hren'. exact Hr0.
Qed.

Print Assumptions sbc5_check_glue_proof.
