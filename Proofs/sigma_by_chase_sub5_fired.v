(* sbc5_fired (piece sigma-by-chase).
   A fired rule holds in J' at up r, r the part's row representative.
   Route: from ab_in, (A,kx)=(B,kx), (A,kx)=up r and the
   frozen conclusions at (B,kx) are equations of J'; sbc5_atB k (frozen l)
   = l[x:= (B,kx)]; sorts: the gens (A,kx), (B,kx) have entity inl s
   (c_node: one entity per gen), up r has it (rename_lit), and the rule
   sides have one sort tau at x: inl s (rnt_typed_goal, closed, moved
   from J to J' by rename_lit and the subst/rename fusion); then
   congruence (rnt_subst_cong) and the axioms, in context [] with no
   literals. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.rel_chase.
From CqlCoq Require Spec.base_decide_sound Spec.base_decide_cong
  Spec.base_saturate_correct Spec.base_translate Spec.sigma_pointwise Spec.sigma_by_chase
  Proofs.base_term
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_c_node Proofs.sigma_by_chase_sub3_rename_lit
  Proofs.sigma_by_chase_sub_rules_of_no_triggers
  Proofs.sigma_by_chase_rnt_assembly
  Proofs.sigma_by_chase_sub_rnt_map_att Proofs.sigma_by_chase_sub_rnt_map_fk
  Proofs.sigma_by_chase_sub_rnt_C_sorts Proofs.sigma_by_chase_sub_rnt_lit_sort
  Proofs.sigma_by_chase_sub_rnt_lift_sort Proofs.sigma_by_chase_sub_rnt_subst_sort
  Proofs.eval_comp_law_coeval_kit Proofs.sigma_by_chase_sub5_sch
  Proofs.sigma_by_chase_sub5_round_glue Proofs.lit_bridge.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* rnt_typed_goal, closed. *)
Lemma f5_typed : Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal.
Proof.
  exact (Proofs.sigma_by_chase_rnt_assembly.rnt_assembly
    Proofs.sigma_by_chase_sub_rnt_map_att.rnt_map_att_proof
    Proofs.sigma_by_chase_sub_rnt_map_fk.rnt_map_fk_proof
    Proofs.sigma_by_chase_sub_rnt_C_sorts.rnt_C_sorts_proof
    Proofs.sigma_by_chase_sub_rnt_lit_sort.rnt_lit_sort_proof
    Proofs.sigma_by_chase_sub_rnt_lift_sort.rnt_lift_sort_proof
    Proofs.sigma_by_chase_sub_rnt_subst_sort.rnt_subst_sort_proof).
Qed.

(* Renaming commutes with putting w for x in a lifted schema term. *)
Lemma f5_rename_subst {V Ty Sym Fk Att G1 S1 G2 S2 Obj : Type}
    (V_eq_dec : forall a b : V, {a = b} + {a <> b})
    (fg : G1 -> G2) (fs : S1 -> S2) (x : V)
    (w : term V Ty Sym Fk Att G1 S1 Obj) :
  forall l : sch_term V Ty Sym Fk Att Obj,
    ch_rename fg fs (Spec.base_translate.term_subst1 V_eq_dec x w
                       (Spec.base_translate.sch_term_lift l))
    = Spec.base_translate.term_subst1 V_eq_dec x (ch_rename fg fs w)
        (Spec.base_translate.sch_term_lift l).
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
            _ _ _ _ _ _ _ _).
  - intros y. cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    destruct (V_eq_dec x y); reflexivity.
  - intros f args IH.
    cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    unfold ch_rename in *. cbn [term_fold]. f_equal.
    induction IH as [|a l Ha Hl IHl]; [reflexivity|].
    cbn [map]. rewrite Ha. f_equal. exact IHl.
  - intros a u IH.
    cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    unfold ch_rename in *. cbn [term_fold]. rewrite IH. reflexivity.
  - intros k u IH.
    cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    unfold ch_rename in *. cbn [term_fold]. rewrite IH. reflexivity.
  - intros [].
  - intros [].
  - intros o ty. reflexivity.
Qed.

(* sbc5_atB k (frozen l) = l[x:= (B, k x)]. *)
Lemma f5_atB_freeze {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall a b : V, {a = b} + {a <> b}) (k : nat) (x : V) (en : En) :
  forall l : sch_term V Ty Sym Fk Att Obj,
    @Proofs.sigma_by_chase_iface5.sbc5_atB V Ty Sym Fk Att Gen Sk Obj k
      (ch_freeze_term V_eq_dec [(x, @s_en Ty En en)] l)
    = Spec.base_translate.term_subst1 V_eq_dec x (t_gen (chn_B, chg_new k x))
        (Spec.base_translate.sch_term_lift l).
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
            _ _ _ _ _ _ _ _).
  - intros y. unfold Proofs.sigma_by_chase_iface5.sbc5_atB, ch_rename, ch_freeze_term.
    cbn [term_fold Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1
         assoc_lookup].
    destruct (V_eq_dec y x) as [->|Hne].
    + destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction].
    + destruct (V_eq_dec x y) as [->|_]; [contradiction|reflexivity].
  - intros f args IH.
    unfold Proofs.sigma_by_chase_iface5.sbc5_atB, ch_rename, ch_freeze_term in *.
    cbn [term_fold Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    f_equal. rewrite map_map.
    induction IH as [|a l Ha Hl IHl]; [reflexivity|].
    cbn [map]. rewrite Ha. f_equal. exact IHl.
  - intros a u IH.
    unfold Proofs.sigma_by_chase_iface5.sbc5_atB, ch_rename, ch_freeze_term in *.
    cbn [term_fold Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    rewrite IH. reflexivity.
  - intros a u IH.
    unfold Proofs.sigma_by_chase_iface5.sbc5_atB, ch_rename, ch_freeze_term in *.
    cbn [term_fold Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
    rewrite IH. reflexivity.
  - intros [].
  - intros [].
  - intros o ty. reflexivity.
Qed.

(* An equation of a presentation is an axiom of its collage theory, in
   the empty context. *)
Lemma f5_eq_ax {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) a b :
  In (Build_inst_eq a b) (inst_eqs Q) ->
  In ([], a, b) (Spec.base_decide_free.kb_eqs
                   (Spec.base_saturate_correct.col_theory (inst_collage Q))).
Proof.
  intros H. unfold Spec.base_saturate_correct.col_theory, col_to_kb.
  cbn [Spec.base_decide_free.kb_eqs].
  apply (in_map col_eq_to_kb _ (Build_col_eq [] a b)).
  unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
  apply (in_map inst_eq_to_col _ (Build_inst_eq a b)). exact H.
Qed.

(* An equation of a presentation with both sides of one sort is a
   provable literal (no literals needed). *)
Lemma f5_ax_litp {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) a b sg :
  In (Build_inst_eq a b) (inst_eqs Q) ->
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage Q)) [] a = Some sg ->
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage Q)) [] b = Some sg ->
  Proofs.sigma_by_chase_iface2.sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q a b.
Proof.
  intros Hin Ha Hb.
  unfold Proofs.sigma_by_chase_iface2.sbc2_litp, Spec.sigma_pointwise.lit_provable.
  exists []. split; [constructor|].
  rewrite Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_with_nil.
  eapply Spec.base_decide_sound.pv_ax.
  - exact (f5_eq_ax Q a b Hin).
  - intros ? ? [].
  - exact Ha.
  - exact Hb.
Qed.

(* The reduction: ab_in gives the equations and generators in J'. *)
Theorem sbc5_fired_of_ab_in :
  Proofs.sigma_by_chase_iface5.sbc5_ab_in -> Proofs.sigma_by_chase_iface5.sbc5_fired.
Proof.
  intros Hab Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 l r' Hin Hpart Hlr.
  set (En_eq_dec := Spec.sigma_by_chase.sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  set (Fk_eq_dec := Spec.sigma_by_chase.sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  set (Att_eq_dec := Spec.sigma_by_chase.sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  set (G'_eq_dec := ch_g_eq_dec Gen_eq_dec V_eq_dec).
  set (S'_eq_dec := ch_s_eq_dec Sk_eq_dec V_eq_dec).
  destruct (Hab Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 Hin Hpart)
    as (GA & GB & EAB & EAU & EBK).
  specialize (EBK l r' Hlr).
  destruct (Proofs.sigma_by_chase_sub3_c_node.sbc3_c_node_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (Cg & Cs & Ce & Ug & Us).
  pose proof Hctx as Hctx0.
  destruct Hctx0 as (_ & _ & Hpre & _).
  pose proof (f5_typed
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t) as HT.
  cbv zeta in HT. specialize (HT Hpre).
  unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
  destruct Hpart as (_ & He0 & Hs & Hr & _).
  destruct (HT e0 s l r' He0 Hs Hlr) as (tau & Htl & Htr). clear HT.
  (* schemas *)
  assert (HschJ : inst_sch (chi_pres J) = C).
  { destruct Hpre as (_ & _ & _ & Hsh & _). destruct Hsh as (HQC & _). exact HQC. }
  assert (HschJ' : inst_sch (chi_pres J') = C).
  { exact (Proofs.sigma_by_chase_sub5_sch.sbc5_sch_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
      inj_g inj_s ts J' u t' Hctx). }
  destruct (Proofs.sigma_by_chase_sub3_rename_lit.sbc3_rename_lit_proof
    V Ty (En1 + En2)%type Sym (Spec.sigma_by_chase.sbc_fk En1 Fk1 Fk2)
    (Att1 + Att2)%type G S (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec
    (fun g => (chn_C, inj_g g)) (fun s0 => (chn_C, inj_s s0))
    (chi_pres J) (chi_pres J') (eq_trans HschJ' (eq_sym HschJ)) Cg Cs Ce Ug Us)
    as [RS _].
  unfold Proofs.sigma_by_chase_iface3.sbc3_up in *.
  (* sorts in J' of up r and of the A and B generators *)
  pose proof (RS r _ Hr) as HU.
  pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_gen_sort
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G'_eq_dec S'_eq_dec
    Obj_eq_dec En_eq_dec (chi_pres J') _ (inl s)
    (fun e' H => eq_sym (Ug _ _ _ GA H)) GA) as HA.
  pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_gen_sort
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G'_eq_dec S'_eq_dec
    Obj_eq_dec En_eq_dec (chi_pres J') _ (inl s)
    (fun e' H => eq_sym (Ug _ _ _ GB H)) GB) as HB.
  unfold Spec.base_saturate_correct.pres_en_term in HA, HB, Hr.
  (* up r ~ A ~ B *)
  pose proof (f5_ax_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec (chi_pres J') _ _ _
    EAU HA HU) as LAU.
  pose proof (f5_ax_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec (chi_pres J') _ _ _
    EAB HA HB) as LAB.
  assert (LUB : Proofs.sigma_by_chase_iface2.sbc2_litp java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec
    (chi_pres J')
    (ch_rename (fun g => (chn_C, inj_g g)) (fun s0 => (chn_C, inj_s s0)) r)
    (t_gen (chn_B, chg_new (chp_pos p) x))).
  { unfold Proofs.sigma_by_chase_iface2.sbc2_litp in LAU, LAB |- *.
    eapply Proofs.lit_bridge.lit_provable_trans_proof; [|exact LAB].
    apply Proofs.lit_bridge.lit_provable_sym_proof. exact LAU. }
  (* a rule side's sort at x: inl s, in J' *)
  assert (Hside : forall l0 : sch_term V Ty Sym (Spec.sigma_by_chase.sbc_fk En1 Fk1 Fk2)
                                (Att1 + Att2) Obj,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
      [(x, inr (inl s))] (Spec.base_translate.sch_term_lift l0) = Some tau ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J')))
      [(x, inr (inl s))] (Spec.base_translate.sch_term_lift l0) = Some tau).
  { intros l0 Hl0.
    unfold Spec.base_decide_sound.sort_of in Hl0, HU |- *.
    rewrite <- (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G'_eq_dec S'_eq_dec Obj_eq_dec _ x _ _ HU).
    rewrite <- f5_rename_subst.
    apply RS.
    unfold Spec.base_decide_sound.sort_of.
    unfold Spec.base_decide_sound.sort_of in Hr.
    rewrite (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec Obj_eq_dec _ x _ _ Hr).
    exact Hl0. }
  pose proof (Hside l Htl) as SL'.
  pose proof (Hside r' Htr) as SR'.
  (* the sides at B *)
  assert (HsB : forall t0 : term V Ty Sym (Spec.sigma_by_chase.sbc_fk En1 Fk1 Fk2)
                              (Att1 + Att2) (ch_g Gen V) (ch_s Sk V) Obj,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J')))
      [(x, inr (inl s))] t0 = Some tau ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J'))) []
      (Spec.base_translate.term_subst1 V_eq_dec x (t_gen (chn_B, chg_new (chp_pos p) x)) t0)
      = Some tau).
  { intros t0 H0. unfold Spec.base_decide_sound.sort_of in H0, HB |- *.
    rewrite (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G'_eq_dec S'_eq_dec Obj_eq_dec _ x _ _ HB).
    exact H0. }
  (* the frozen conclusion at B *)
  rewrite !f5_atB_freeze in EBK.
  pose proof (f5_ax_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G'_eq_dec S'_eq_dec Obj_eq_dec En_eq_dec (chi_pres J') _ _ _
    EBK (HsB _ SL') (HsB _ SR')) as LBK.
  (* congruence along up r ~ B *)
  pose proof (Proofs.sigma_by_chase_sub5_round_glue.rg_cong java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G'_eq_dec S'_eq_dec
    Obj_eq_dec En_eq_dec (chi_pres J') x _ _ _ HU HB LUB) as Hc.
  cbv zeta in Hc.
  pose proof (Hc _ _ SL') as Cl.
  pose proof (Hc _ _ SR') as Cr.
  unfold Proofs.sigma_by_chase_iface2.sbc2_litp in Cl, Cr, LBK |- *.
  eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact Cl|].
  eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact LBK|].
  apply Proofs.lit_bridge.lit_provable_sym_proof. exact Cr.
Qed.

Print Assumptions sbc5_fired_of_ab_in.

(* The sbc5_fired takes no sbc5_ab_in premise; the reduction
   above is applied to sbc5_ab_in_proof. *)
From CqlCoq Require Proofs.sigma_by_chase_sub5_ab_in.
Theorem sbc5_fired_proof : Proofs.sigma_by_chase_iface5.sbc5_fired.
Proof. exact (sbc5_fired_of_ab_in Proofs.sigma_by_chase_sub5_ab_in.sbc5_ab_in_proof). Qed.
Print Assumptions sbc5_fired_proof.
