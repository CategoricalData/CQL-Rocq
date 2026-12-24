(* sbc5_qgens_glue (piece sigma-by-chase).
   The A/B half of sbc3_qgens from the pieces.  For g' = (A|B, k x) of entity
   inl s: igb' g' is the back of the aaa entry (aaa_at), K (q_key) gives the
   theta image p' with link s (up r) = p', and the edge equations (ab_in)
   with the kit give t_gen g' = up r; the sorts come from the generators and
   from the rename sort clause of sbc3_rename_lit. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_decide_cong Spec.sigma_pointwise Spec.base_translate
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_qgens Proofs.sigma_by_chase_sub3_rename_lit
  Proofs.sigma_by_chase_sub5_sch Proofs.lit_bridge Proofs.base_term
  Proofs.base_saturate_correct.
Import Proofs.sigma_by_chase_iface3.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Gl.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
    {En_eq_dec : forall x y : En, {x = y} + {x <> y}}.

  Local Notation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Definition gl_lits (L : list (Obj * Ty))
    : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))) :=
    map (fun p : Obj * Ty => (h_obj (fst p) (snd p), (@nil (Ty + En), @inl Ty En (snd p)))) L.

  Lemma gl_app h l1 l2 :
    SL h (l1 ++ l2) = match SL h l1 with Some v => Some v | None => SL h l2 end.
  Proof.
    exact (Proofs.base_saturate_correct.sl_app Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h l1 l2).
  Qed.

  Lemma gl_lits_none h L :
    (match h with h_obj _ _ => False | _ => True end) -> SL h (gl_lits L) = None.
  Proof.
    intros Hh. unfold gl_lits.
    induction L as [|p L IH]; [reflexivity|].
    destruct h; cbn in Hh; try contradiction; simpl; exact IH.
  Qed.

  Lemma gl_ks_fk S c k u a r :
    SL (h_fk k) S = Some ([a], r) -> KS S c u = Some a -> KS S c (t_fk k u) = Some r.
  Proof.
    intros H1 H2. simpl. rewrite H1, H2,
      (Proofs.base_saturate_correct.srt_eqb_refl Ty En Ty_eq_dec En_eq_dec).
    reflexivity.
  Qed.

  Lemma gl_ks_fk_inv S c k u r :
    KS S c (t_fk k u) = Some r ->
    exists a, SL (h_fk k) S = Some ([a], r) /\ KS S c u = Some a.
  Proof.
    simpl. intro H.
    destruct (SL (h_fk k) S) as [[[|a [|b ss]] r0]|] eqn:E; try discriminate H.
    destruct (KS S c u) as [a'|] eqn:Eu; [|discriminate H].
    destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec a a') eqn:Eb;
      [|discriminate H].
    apply (Proofs.base_saturate_correct.srt_eqb_true Ty En Ty_eq_dec En_eq_dec) in Eb.
    subst a'. injection H as <-. exists a. split; reflexivity.
  Qed.

  Lemma gl_ks_gen S c g r :
    SL (h_gen g) S = Some ([], r) -> KS S c (t_gen g) = Some r.
  Proof. intro H. simpl. rewrite H. reflexivity. Qed.

  Lemma gl_gen (X : collage V Ty En Sym Fk Att Gen Sk Obj) g e :
    key_lookup Gen_eq_dec g (col_gens X) = Some e ->
    KS (kb_syms_of X) [] (t_gen g) = Some (inr e).
  Proof.
    intro H.
    refine (Proofs.base_saturate_correct.ks_gen V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec X [] g e _).
    rewrite (Proofs.base_saturate_correct.sl_gen_key V Ty En Sym Fk Att Gen Sk Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec X g), H.
    reflexivity.
  Qed.

  Lemma gl_mono (X : collage V Ty En Sym Fk Att Gen Sk Obj) L :
    forall t e, KS (kb_syms_of X) [] t = Some (inr e) ->
      KS (kb_syms_of X ++ gl_lits L) [] t = Some (inr e).
  Proof.
    match goal with |- forall w, @?P w =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
      [intros x | intros f args IH | intros a arg IH | intros k arg IH
      | intros g | intros s | intros o ty]; intros e H;
      destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En Sym Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec En_eq_dec X [] _ e H)
        as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
    - cbn in Hx. discriminate Hx.
    - injection Ht as H1 H2. subst k' u'.
      refine (gl_ks_fk _ _ k arg (inr e1) (inr e) _ (IH e1 Hu)).
      rewrite gl_app,
        (Proofs.base_saturate_correct.fk_lookup V Ty En Sym Fk Att Gen Sk Obj
          Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec X k),
        Hk.
      reflexivity.
    - injection Ht as H1. subst g'.
      refine (gl_ks_gen _ _ g _ _).
      rewrite gl_app,
        (Proofs.base_saturate_correct.gen_lookup V Ty En Sym Fk Att Gen Sk Obj
          Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec X g),
        Hg.
      reflexivity.
  Qed.

  (* A fk term well sorted in the theory with literals is well sorted
     without them, with the same sort, on every argument of its source sort. *)
  Lemma gl_fk3 (X : collage V Ty En Sym Fk Att Gen Sk Obj) L k u v e1 s0 :
    KS (kb_syms_of X ++ gl_lits L) [] (t_fk k u) = Some s0 ->
    KS (kb_syms_of X) [] u = Some (inr e1) ->
    KS (kb_syms_of X) [] v = Some (inr e1) ->
    KS (kb_syms_of X) [] (t_fk k u) = Some s0 /\
    KS (kb_syms_of X) [] (t_fk k v) = Some s0.
  Proof.
    intros H Hu Hv.
    destruct (gl_ks_fk_inv _ _ _ _ _ H) as (sa & Hs & Hk).
    pose proof (gl_mono X L u e1 Hu) as Hu'. rewrite Hk in Hu'.
    injection Hu' as ->.
    rewrite gl_app, (gl_lits_none (h_fk k) L I) in Hs.
    assert (Hs' : SL (h_fk k) (kb_syms_of X) = Some ([inr e1], s0)).
    { destruct (SL (h_fk k) (kb_syms_of X)) as [w|] eqn:E;
        [exact Hs | discriminate Hs]. }
    split; refine (gl_ks_fk _ _ k _ (inr e1) s0 Hs' _); assumption.
  Qed.
End Gl.

Theorem sbc5_qgens_glue_proof : Proofs.sigma_by_chase_iface5.sbc5_qgens_glue.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_qgens_glue,
    Proofs.sigma_by_chase_sub3_qgens.sq_qgens_AB,
    Proofs.sigma_by_chase_sub3_qgens.sq_qgens_on.
  intros Hgc Hab Haaa Hkit Hqk Hrr Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx g' ep HPn Hin.
  pose proof Hps as Hps0. specialize (Hps0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx).
  destruct Hps0 as (ps & Hall & _ & _).
  pose proof Hcn as Hcn0. specialize (Hcn0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx). destruct Hcn0 as (Cg & Cs & Ce & Ug & Us).
  pose proof Proofs.sigma_by_chase_sub5_sch.sbc5_sch_proof as HSch. specialize (HSch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx).
  pose proof (Hgc Hps) as Hgc0. specialize (Hgc0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx).
  specialize (Hgc0 ps Hall g' ep Hin).
  pose proof (Hab Hps) as Hab0. specialize (Hab0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx). specialize (Hab0 ps Hall).
  pose proof (Haaa Hps) as Haaa0. specialize (Haaa0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx). specialize (Haaa0 ps Hall).
  pose proof (Hqk Hrr) as Hqk0. specialize (Hqk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' Hctx).
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & Hdec & Hdecl).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (Sh1 & Sh2 & Sh3 & Sh4 & Sh5 & Sh6 & Sh7 & [Sh8g Sh8s] & Sh9).
  destruct Hgc0 as [(g & Eg & Hg) | (p & s & r & e0 & Hp & Hpart & Een & Eg')].
  - exfalso. subst g'. exact (HPn eq_refl).
  - subst ep.
    pose proof Hpart as Hpart'.
    unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart'.
    destruct Hpart' as (_ & _ & _ & Hpres & _).
    specialize (Hab0 p s r e0 Hp Hpart).
    destruct Hab0 as (HA & HB & HAB & HAr & _).
    specialize (Haaa0 p s r e0 Hp Hpart).
    specialize (Hqk0 s r Hpres).
    destruct Hqk0 as (pb & e2 & Hback & Hen & Hpe & p' & Hth & HL).
    exists pb, e2.
    refine (conj _ (conj Hen (conj Hpe _))).
    { destruct Eg' as [E|E]; subst g'; unfold sbc3_igb'; cbn [fst snd];
        rewrite Haaa0; exact Hback. }
    exists p'. split; [exact Hth|].
    cbn match.
    (* sorts *)
    assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)) by congruence.
    destruct (Hrl V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
                (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
                (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
                Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
                (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
                (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [Hsort _].
    assert (Hsr : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') (inl s)
      (sbc3_up inj_g inj_s r)).
    { exact (Hsort r (inr (inl s)) Hpres). }
    assert (Hgg : forall g0 e, In (g0, e) (inst_gens (chi_pres J')) ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') e (t_gen g0)).
    { intros g0 e Hge.
      destruct (Proofs.sigma_by_chase_sub3_rename_lit.srl_kl_ex
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) g0 _ e Hge) as [v Hv].
      pose proof (Proofs.sigma_by_chase_sub3_rename_lit.srl_kl_in _ _ _ _ Hv) as Hv2.
      rewrite (Ug _ _ _ Hv2 Hge) in Hv.
      exact (gl_gen (inst_collage (chi_pres J')) g0 e Hv). }
    (* the kit *)
    pose proof (Hkit V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type
      (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')) as Hk0.
    cbv zeta in Hk0. destruct Hk0 as (K1 & K2 & K3 & K4 & K5).
    (* the literal-extended sort of the fk term *)
    pose proof HL as HL0.
    unfold Proofs.sigma_by_chase_iface2.sbc2_litp in HL0.
    destruct (Proofs.lit_bridge.lit_provable_well_sorted_proof _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ HL0) as (_ & s0 & (L & _ & HLs) & _).
    destruct (gl_fk3 (inst_collage (chi_pres J')) L (sbcf_link s) (sbc3_up inj_g inj_s r)
      (t_gen g') (inl s) s0 HLs Hsr (Hgg g' (inl s) Hin)) as [Hf1 Hf2].
    refine (K4 _ _ _ (K5 (sbcf_link s) (t_gen g') (sbc3_up inj_g inj_s r) s0 ?[Hcl] Hf2 Hf1) HL).
    [Hcl]: {
      destruct Eg' as [E|E]; subst g'.
      - exact (K1 _ _ _ HAr (Hgg _ _ HA) Hsr).
      - exact (K4 _ _ _ (K3 _ _ (K1 _ _ _ HAB (Hgg _ _ HA) (Hgg _ _ HB)))
                 (K1 _ _ _ HAr (Hgg _ _ HA) Hsr)).
    }
Qed.

Print Assumptions sbc5_qgens_glue_proof.
