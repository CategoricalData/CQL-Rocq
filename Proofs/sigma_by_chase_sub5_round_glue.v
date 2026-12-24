(* sbc5_round_glue (piece sigma-by-chase).  T3 (sbc5_round_rules) from T1 (trig_cover)
   and T2 (fired).
   Route.  sbc3_parts_shape_proof gives the round's parts ps; T1 at w.
   Met case: sbc3_rename_lit_proof (hypotheses from sbc3_c_node_proof,
   sbc5_sch_proof and clause 1 of sbc2_shape) carries litp from J to J';
   ch_rename commutes with putting w for x (rg_rename_subst).
   Fired case: T2 at the part's representative r0; litp J w r0 is carried
   to J' (litp J' (up w) (up r0)); then congruence through each rule side
   (rnt_subst_cong, in the theory with the literal list of that proof),
   with the sorts: up w and up r0 of entity inl s (rename_lit's sort
   half), the rule side of one sort tau at x: inl s (rnt_typed_goal,
   closed by rnt_assembly, moved to J' by rnt_sort_subst and rename_lit);
   then symmetry and transitivity (lit_bridge). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase.
From CqlCoq Require Spec.base_decide_sound Spec.base_decide_cong
  Spec.base_saturate_correct Spec.base_translate Spec.sigma_pointwise
  Proofs.base_term Proofs.lit_bridge Proofs.lit_bridge_b3
  Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_c_node Proofs.sigma_by_chase_sub3_rename_lit
  Proofs.sigma_by_chase_sub3_parts_shape Proofs.sigma_by_chase_sub5_sch
  Proofs.sigma_by_chase_sub5_litp_kit
  Proofs.sigma_by_chase_sub_rules_of_no_triggers
  Proofs.sigma_by_chase_rnt_assembly
  Proofs.sigma_by_chase_sub_rnt_map_att Proofs.sigma_by_chase_sub_rnt_map_fk
  Proofs.sigma_by_chase_sub_rnt_C_sorts Proofs.sigma_by_chase_sub_rnt_lit_sort
  Proofs.sigma_by_chase_sub_rnt_lift_sort Proofs.sigma_by_chase_sub_rnt_subst_sort.
Import Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_iface3.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* rnt_typed_goal, closed. *)
Lemma rg_typed : Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal.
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
Lemma rg_rename_subst {V Ty Sym Fk Att G1 S1 G2 S2 Obj : Type}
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

(* Congruence of litp through one substituted variable. *)
Section Cong.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).

  Local Abbreviation SO th c t :=
    (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t).

  Lemma rg_sort_wl (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      L c (t : term V Ty Sym Fk Att Gen Sk Obj) s :
    SO th c t = Some s -> SO (Spec.sigma_pointwise.with_lits th L) c t = Some s.
  Proof.
    intros H.
    rewrite <- (Proofs.sigma_by_chase_sub5_litp_kit.lk_sort_nil V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t)
      in H.
    exact (Proofs.lit_bridge_b3.lb3_wl_sort_mono V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec th [] L c t s (incl_nil_l L) H).
  Qed.

  Lemma rg_cong (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) x
      (a b : term V Ty Sym Fk Att Gen Sk Obj) sg :
    let th := Spec.base_saturate_correct.col_theory (inst_collage Q) in
    SO th [] a = Some sg -> SO th [] b = Some sg ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q a b ->
    forall t tau, SO th [(x, sg)] t = Some tau ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q
      (Spec.base_translate.term_subst1 V_eq_dec x a t)
      (Spec.base_translate.term_subst1 V_eq_dec x b t).
  Proof.
    intros th Ha Hb Hab t0 tau Ht.
    destruct Hab as (L & HL & Hp).
    exists L. split; [exact HL|].
    exact (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_subst_cong
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (Spec.sigma_pointwise.with_lits th L) x a b sg
      (rg_sort_wl th L [] a sg Ha) (rg_sort_wl th L [] b sg Hb) Hp t0 tau
      (rg_sort_wl th L [(x, sg)] t0 tau Ht)).
  Qed.
End Cong.

Theorem sbc5_round_glue_proof : Proofs.sigma_by_chase_iface5.sbc5_round_glue.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_round_glue.
  intros Htc Hfired Hkit.
  unfold Proofs.sigma_by_chase_iface5.sbc5_round_rules.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx e0 s l r w He0 Hs Hlr Hw.
  destruct (Proofs.sigma_by_chase_sub3_parts_shape.sbc3_parts_shape_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps & Hps & _).
  pose proof (Proofs.sigma_by_chase_sub3_c_node.sbc3_c_node_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (Cg & Cs & Ce & Ug & Us).
  pose proof (Proofs.sigma_by_chase_sub5_sch.sbc5_sch_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as HschJ'.
  pose proof Hctx as Hctx0.
  destruct Hctx0 as (_ & _ & Hst & _).
  pose proof Hst as Hst0.
  destruct Hst0 as (_ & _ & _ & Hsh0 & _).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (HschJ & _).
  assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)) by congruence.
  destruct (Proofs.sigma_by_chase_sub3_rename_lit.sbc3_rename_lit_proof
              V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
              (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
              (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
              Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
              (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
              (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [HRS HRL].
  destruct (Htc Proofs.sigma_by_chase_sub3_parts_shape.sbc3_parts_shape_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps e0 s w He0 Hs Hw)
    as [Hmet | (p & r0 & Hp & Hpart & Hwr0)].
  - (* met in J: rename into the C node *)
    pose proof (HRL _ _ (Hmet l r Hlr)) as H.
    rewrite !rg_rename_subst in H.
    exact H.
  - (* fired: T2 at r0, then congruence along up w = up r0 *)
    pose proof (Hfired Proofs.sigma_by_chase_sub3_parts_shape.sbc3_parts_shape_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
      inj_g inj_s ts J' u t' Hctx ps Hps p s r0 e0 l r Hp Hpart Hlr) as Hf.
    pose proof Hpart as Hpart0.
    unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart0.
    destruct Hpart0 as (_ & _ & _ & Hr0 & _).
    destruct (rg_typed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
      java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
      eds0 igb isb J t Hst e0 s l r He0 Hs Hlr) as (tau & Htl & Htr).
    pose proof (HRS w _ Hw) as Hw'.
    pose proof (HRS r0 _ Hr0) as Hr0'.
    pose proof (HRL _ _ Hwr0) as Hwr0'.
    (* a rule side's sort at x: inl s, in J' *)
    assert (Hside : forall l0 : sch_term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj,
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
        (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
        (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
        (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
        [(x, inr (inl s))] (Spec.base_translate.sch_term_lift l0) = Some tau ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
        (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
        (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
        (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J')))
        [(x, inr (inl s))] (Spec.base_translate.sch_term_lift l0) = Some tau).
    { intros l0 Hl0.
      unfold Spec.base_decide_sound.sort_of in Hl0 |- *.
      rewrite <- (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
        V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
        (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
        _ x _ _ Hw').
      rewrite <- rg_rename_subst.
      apply HRS.
      unfold Spec.base_decide_sound.sort_of.
      rewrite (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
        V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
        (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
        _ x _ _ Hw).
      exact Hl0. }
    pose proof (rg_cong java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
      (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') x _ _ _
      Hw' Hr0' Hwr0') as Hc.
    cbv zeta in Hc.
    pose proof (Hc _ _ (Hside l Htl)) as Cl.
    pose proof (Hc _ _ (Hside r Htr)) as Cr.
    unfold sbc2_litp in Cl, Cr, Hf |- *.
    eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact Cl|].
    eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact Hf|].
    apply Proofs.lit_bridge.lit_provable_sym_proof. exact Cr.
Qed.

Print Assumptions sbc5_round_glue_proof.
