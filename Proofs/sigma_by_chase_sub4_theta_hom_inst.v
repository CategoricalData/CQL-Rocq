(* Proof of Proofs.sigma_by_chase_sub4_theta_hom.sbc4_theta_hom_inst_goal
   and so of Proofs.sigma_by_chase_iface4.sbc4_theta_hom (row
   sigma-by-chase).
   Route: an equation q of P = sgt_out_pres out is the translation along
   M of an equation qI of I (sigma_pres_ok). Its two sides have one sort
   in I (inst_wf). theta_src takes qI's sides to terms l0, r0 of Q
   equal with literals (shape clause 4). A square, by induction on a
   term u of I: theta of the translation of u is provably equal to
   theta_src of u, behind the link of u's entity when u is an entity
   term. Foreign keys: the rule of the key (sbc_fk_ed), attributes: the
   rule of the attribute (sbc_att_ed), both hold in Q (sbc2_rules_hold).
   Helpers in Proofs.sigma_by_chase_sub4_theta_hom_inst_gen. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_decide_free Spec.base_decide_cong
  Spec.base_translate Spec.base_instance_check Spec.base_mapping_check.
From CqlCoq Require Proofs.sigma_by_chase_iface4 Proofs.lit_bridge
  Proofs.lit_bridge_b3 Proofs.sigma_by_chase_sub4_theta_hom
  Proofs.sigma_by_chase_sub4_theta_hom_cong
  Proofs.sigma_by_chase_sub_read_r2 Proofs.base_schema_check
  Proofs.base_instance_check Proofs.base_mapping_check
  Proofs.sigma_tables Proofs.sigma_pres.
From CqlCoq Require Import Proofs.sigma_by_chase_sub4_theta_hom_inst_gen.
Set Warnings "-register-all,-notation-for-abbreviation".

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

Lemma hi_F_F2 {A D : Type} (P : A -> Prop) (H : A -> D -> Prop) (R : A -> Prop) l ds :
  (forall a d, P a -> H a d -> R a) -> Forall P l -> Forall2 H l ds -> Forall R l.
Proof.
  intros Hi HP HH. revert HP. induction HH as [|a d l ds Had _ IH]; intro HP;
    [constructor|].
  inversion HP as [|? ? Pa Pl]; subst. constructor; [exact (Hi a d Pa Had)|exact (IH Pl)].
Qed.

Section HI.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S).
  Variables (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj).

  Local Abbreviation En_eq_dec := (sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation Fk_eq_dec := (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation Att_eq_dec := (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  Local Abbreviation P := (sgt_out_pres out).
  Local Abbreviation Q := (chi_pres J).
  Local Abbreviation thP := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory (inst_collage Q)).
  Local Abbreviation lokP := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)).
  Local Abbreviation lokQ := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)).
  Local Abbreviation th := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t).
  Local Abbreviation ths := (sbc2_theta_src (Fk2 := Fk2) (Att2 := Att2)
    Gen_eq_dec Sk_eq_dec t).
  Local Abbreviation gi := (sbc2_ch_gimg Gen_eq_dec I t).
  Local Abbreviation si := (sbc2_ch_simg Sk_eq_dec t).
  Local Abbreviation MT := (Spec.base_translate.map_trans_term (Gen := Gen) (Sk := Sk)
    V_eq_dec Fk1_eq_dec Att1_eq_dec M).

  Hypothesis Hok : sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
    C eds0 igb isb J t.

  Variable L : list (Obj * Ty).
  Hypothesis HL : Forall lokP L.

  Local Abbreviation th1 := (Spec.sigma_pointwise.with_lits thP L).
  Local Abbreviation SO1 u := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
    th1 [] u).
  Local Abbreviation SOQ u := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec th2 [] u).
  Local Abbreviation LQ u v := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
    th2 lokQ [] u v).
  Local Abbreviation LSQ u s := (Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
    th2 lokQ [] u s).
  Local Abbreviation HSI u s := (Spec.base_instance_check.ic_has_sort java_tys
    obj_test I u s).

  Local Abbreviation REFL := (Proofs.lit_bridge_b3.lit_provable_refl_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).
  Local Abbreviation SYM := (Proofs.lit_bridge_b3.lit_provable_sym_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).
  Local Abbreviation TRANS := (Proofs.lit_bridge_b3.lit_provable_trans_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).
  Local Abbreviation WS := (Proofs.lit_bridge_b3.lit_provable_well_sorted_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).
  Local Abbreviation CSYM := (Proofs.lit_bridge_b3.lit_provable_cong_sym_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).
  Local Abbreviation CFK := (Proofs.lit_bridge_b3.lit_provable_cong_fk_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec En_eq_dec th2 lokQ []).

  Local Ltac hi_get :=
    let Hk0 := fresh "Hk0" in let Hh := fresh "Hh" in let Hs := fresh "Hs" in
    let Hsat := fresh "Hsat" in let HchkS := fresh "HchkS" in
    let HchkT := fresh "HchkT" in let Hichk := fresh "Hichk" in
    let HchkM := fresh "HchkM" in let Htab := fresh "Htab" in
    let HchkQ := fresh "HchkQ" in let HichkQ := fresh "HichkQ" in
    let Hsp := fresh "Hsp" in
    pose proof Hok as Hk0;
    destruct Hk0 as [[Hh [HC [Heds [Hs [Hsat _]]]]] Hrules];
    unfold sbc_hyps in Hh; cbv zeta in Hh;
    destruct Hh as (_&_&_&_&_&Hsch&_&HchkS&HchkT&Hichk&HchkM&Htab);
    unfold sbc2_shape in Hs; cbv zeta in Hs;
    destruct Hs as (HQC & Hcl2 & Hcl3 & Hcl4 & _);
    destruct Hsat as (HchkQ & _);
    pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkS) as HwS;
    pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkQ) as HwQ;
    pose proof (proj1 (Proofs.base_mapping_check.map_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkM) as HwM;
    pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hichk) as HwI;
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _];
    destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp) as (_ & _ & _ & Heqs).

  (* ---------------- theta on one constructor ---------------- *)

  Lemma hi_ths_att a (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    ths (t_att a u) = option_map (t_att (@inl Att1 Att2 a)) (ths u).
  Proof. reflexivity. Qed.
  Lemma hi_ths_fk k (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    ths (t_fk k u) = option_map (t_fk (@sbcf_src En1 Fk1 Fk2 k)) (ths u).
  Proof. reflexivity. Qed.
  Lemma hi_ths_gen g : ths (t_gen g) = tf_gen_img Gen_eq_dec t g.
  Proof. reflexivity. Qed.
  Lemma hi_ths_sk s : ths (t_sk s) = si s.
  Proof. reflexivity. Qed.
  Lemma hi_th_gen g : th (t_gen g) = gi g.
  Proof. reflexivity. Qed.
  Lemma hi_th_sk s : th (t_sk s) = si s.
  Proof. reflexivity. Qed.

  Lemma hi_cd : Spec.base_decide_sound.ctx_declared th2 [].
  Proof. intros v s0 H. destruct H. Qed.

  Lemma hi_HSc tm s : SO1 tm = Some s -> exists p, th tm = Some p /\ exists s2, LSQ p s2.
  Proof.
    intro H.
    destruct (Proofs.sigma_by_chase_sub4_theta_hom.ti_HSc V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
      Hok L [] [] tm s eq_refl H) as (p & Hp & Hk).
    exists p. split; [exact Hp|]. eexists.
    exists (L ++ Proofs.map_trans_respects_tables.col_objs (inst_collage P)).
    split; [|exact Hk].
    exact (Proofs.sigma_by_chase_sub4_theta_hom.ti_L2 V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
      Hok L HL).
  Qed.

  (* ---------------- Part A: theta_src of a term of I ---------------- *)

  Lemma hi_novar y s : ~ HSI (t_var y) s.
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H as [y' ty Hm _ _|y' en Hm _ _| | | | | |];
      destruct Hm as (l1 & l2 & Heq & _); destruct l1; discriminate.
  Qed.

  Lemma hi_A : forall u s, HSI u s ->
    exists a, ths u = Some a /\
      (forall e, s = s_en e -> SOQ a = Some (inr (inl e))).
  Proof.
    intro u.
    induction u as [y|f args IHa|a u IH|k u IH|g|sk|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs.
    - exfalso. exact (hi_novar y s Hs).
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      assert (HE : Forall (fun a => exists x0, ths a = Some x0) args).
      { apply (hi_F_F2 _ _ _ args dom (fun a d Pa Had =>
          match Pa (s_ty d) Had with ex_intro _ x0 (conj H0 _) => ex_intro _ x0 H0 end)
          IHa HF). }
      destruct (hi_F_some _ _ HE) as (xs & Hxs).
      exists (t_sym f xs). split; [|intros e He; discriminate He].
      unfold sbc2_theta_src, sbc_lift_src.
      exact (hi_gs_sym _ _ _ _ f args xs Hxs).
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | |a' arg en ty Hm Hu Hd| | |]; subst.
      destruct (IH _ Hu) as (a0 & Ha0 & _).
      exists (t_att (inl a) a0). split; [|intros e He; discriminate He].
      rewrite hi_ths_att, Ha0. reflexivity.
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | |k' arg en1 en2 Hm Hu Hd| |]; subst.
      destruct (IH _ Hu) as (a0 & Ha0 & Hs0).
      exists (t_fk (sbcf_src k) a0).
      split; [rewrite hi_ths_fk, Ha0; reflexivity|].
      intros e He. injection He as <-.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hm) as Hin. cbn in Hin. rewrite Hsch in Hin.
      pose proof (hi_C_src En1_eq_dec M C k en1 en2 HC Hin) as HinC.
      rewrite <- HQC in HinC.
      exact (Proofs.sigma_by_chase_sub_read_r2.rr_fk_sort V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
        (inst_collage Q) (sbcf_src k) a0 (inl en1) (inl en2)
        (proj1 (proj2 HwQ)) HinC (Hs0 en1 eq_refl)).
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | | |g' en Hm Hd|]; subst.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hm) as Hin. cbn in Hin.
      destruct (Hcl2 g en Hin) as (u0 & Eu & Hu & _).
      exists u0. split; [rewrite hi_ths_gen; exact Eu|].
      intros e He. injection He as <-. exact Hu.
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | | | |sk' ty Hm Hd]; subst.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hm) as Hin. cbn in Hin.
      destruct (Hcl3 sk ty Hin) as (s' & Es & _).
      exists (t_sk s'). split; [|intros e He; discriminate He].
      rewrite hi_ths_sk. unfold sbc2_ch_simg. rewrite Es. reflexivity.
    - unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| |o' ty' c Hm Ho Hd| | | | |]; subst.
      exists (t_obj o ty). split; [reflexivity|intros e He; discriminate He].
  Qed.

  (* ---------------- Part B: the square ---------------- *)

  Lemma hi_sx_fk (k : sbc_fk En1 Fk1 Fk2)
      (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
        (t_fk k (t_var (Ty := Ty) (Sym := Sym) (Att := Att1 + Att2)
           (Gen := Empty_set) (Sk := Empty_set) (Obj := Obj) x))) = t_fk k w.
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma hi_sx_fk2 (k1 k2 : sbc_fk En1 Fk1 Fk2)
      (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
        (t_fk k1 (t_fk k2 (t_var (Ty := Ty) (Sym := Sym) (Att := Att1 + Att2)
           (Gen := Empty_set) (Sk := Empty_set) (Obj := Obj) x)))) =
    t_fk k1 (t_fk k2 w).
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma hi_sx_att (b : Att1 + Att2)
      (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
        (t_att b (t_var (Ty := Ty) (Sym := Sym) (Fk := sbc_fk En1 Fk1 Fk2)
           (Gen := Empty_set) (Sk := Empty_set) (Obj := Obj) x))) = t_att b w.
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma hi_B : forall u s, HSI u s ->
    forall u' s', MT u = Spec.base_translate.tr_ok u' -> SO1 u' = Some s' ->
    exists a p, ths u = Some a /\ th u' = Some p /\
      match s with
      | s_en e => LQ p (t_fk (@sbcf_link En1 Fk1 Fk2 e) a)
      | s_ty _ => LQ p a
      end.
  Proof.
    intro u.
    induction u as [y|f args IHa|a u IH|k u IH|g|sk|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs u' s' Hm Hso.
    - exfalso. exact (hi_novar y s Hs).
    - (* sym *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | |f' args' dom cod Hmf HF Hd| | | |]; subst.
      destruct (hi_mt_sym V_eq_dec Fk1_eq_dec Att1_eq_dec M f args u' Hm)
        as (rs & -> & Hrs).
      pose proof Hso as Hso'.
      unfold Spec.base_decide_sound.sort_of in Hso'.
      pose proof (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_sym
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hso') as HSa.
      assert (HT : Forall2 (fun a r => exists x0 y0, ths a = Some x0 /\
                     th r = Some y0 /\ LQ y0 x0) args rs).
      { refine (hi_f2_combine _ _ _ _ _ args dom rs _ IHa HF Hrs HSa).
        intros a r d Pa Had Har (s1 & Hs1).
        destruct (Pa _ Had r s1 Har Hs1) as (x0 & y0 & E1 & E2 & HL0).
        exists x0, y0. split; [exact E1|]. split; [exact E2|]. exact HL0. }
      destruct (hi_f2_split _ _ _ _ _ HT) as (xs & ys & Hxs & Hys & HLs).
      assert (Hth : th (t_sym f rs) = Some (t_sym f ys)).
      { unfold sbc2_theta, sbc_lift_dst. exact (hi_gs_sym _ _ _ _ f rs ys Hys). }
      exists (t_sym f xs), (t_sym f ys).
      split; [unfold sbc2_theta_src, sbc_lift_src; exact (hi_gs_sym _ _ _ _ f args xs Hxs)|].
      split; [exact Hth|].
      destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
      rewrite Hth in Hp. injection Hp as <-.
      exact (CSYM f ys xs s2 hi_cd HLs HS2).
    - (* att *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | |a' arg en ty Hma Hu Hd| | |]; subst.
      cbn [Spec.base_translate.map_trans_term] in Hm.
      destruct (Spec.base_translate.map_trans_term _ _ _ _ u) as [r|er] eqn:Er;
        [|discriminate Hm].
      destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate Hm].
      injection Hm as <-.
      destruct (hi_A _ _ Hu) as (a0 & Ha0 & Hs0).
      hi_get.
      pose proof (hi_maps_in _ _ _ Hma) as Hin. cbn in Hin. rewrite Hsch in Hin.
      destruct HwS as (_ & _ & HKa & Hatts & _).
      destruct (Hatts a en ty Hin) as (_ & He).
      destruct (hi_att_rule V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
        a en ty Heds HKa Hin He) as (i' & Ei' & r0 & Hr0 & Hen & Hlr).
      rewrite Ei in Ei'. injection Ei' as <-.
      pose proof (Hrules r0 en _ _ a0 Hr0 Hen Hlr (Hs0 en eq_refl)) as Hrule.
      unfold sbc2_litp in Hrule.
      destruct HwM as (_ & _ & _ & _ & _ & Hai & _).
      destruct (Hai a i (hi_assoc_in _ _ _ _ Ei)) as (en' & ty' & _ & _ & Hhs).
      pose proof (hi_vok_hs V_eq_dec obj_test _ _ _ _ _ Hhs) as Hvok.
      rewrite hi_sx_att, hi_sub_lift, hi_sub_swap, hi_sx_fk in Hrule.
      2:{ rewrite hi_vok_lift. unfold sbc_lift_dst. rewrite hi_vok_map. exact Hvok. }
      destruct (hi_occ V_eq_dec (ai_var i) (ai_term i)) eqn:Eo.
      + pose proof Hso as Hso'.
        unfold Spec.base_decide_sound.sort_of in Hso'.
        destruct (hi_KS_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hso'
          (eq_trans (hi_occ_lift _ _ _) Eo)) as (s0 & Hs0').
        destruct (IH _ Hu r s0 eq_refl Hs0') as (a1 & p0 & Ha1 & Hp0 & HL0).
        rewrite Ha0 in Ha1. injection Ha1 as <-.
        assert (Hth : th (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) r
                       (Spec.base_translate.sch_term_lift (ai_term i))) =
          Some (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0
            (Spec.base_translate.sch_term_lift (sbc_lift_dst (ai_term i))))).
        { exact (hi_gs_subst gi si sbcf_dst inr V_eq_dec (ai_var i) r p0 (ai_term i)
            (fun _ => Hp0)). }
        exists (t_att (inl a) a0),
          (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0
            (Spec.base_translate.sch_term_lift (sbc_lift_dst (ai_term i)))).
        split; [rewrite hi_ths_att, Ha0; reflexivity|].
        split; [exact Hth|].
        destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
        rewrite Hth in Hp. injection Hp as <-.
        exact (TRANS _ _ _ (hi_ctx_cong _ _ _ _ _ _ _ _ _ _ _ _
          hi_cd (ai_var i) p0 (t_fk (sbcf_link en) a0) _ s2 (fun _ => HL0) HS2)
          (SYM _ _ Hrule)).
      + assert (Hth : th (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) r
                       (Spec.base_translate.sch_term_lift (ai_term i))) =
          Some (Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
            (t_fk (sbcf_link en) a0)
            (Spec.base_translate.sch_term_lift (sbc_lift_dst (ai_term i))))).
        { refine (hi_gs_subst gi si sbcf_dst inr V_eq_dec (ai_var i) r
            (t_fk (sbcf_link en) a0) (ai_term i) _).
          intro Hx. rewrite Eo in Hx. discriminate Hx. }
        exists (t_att (inl a) a0),
          (Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
            (t_fk (sbcf_link en) a0)
            (Spec.base_translate.sch_term_lift (sbc_lift_dst (ai_term i)))).
        split; [rewrite hi_ths_att, Ha0; reflexivity|].
        split; [exact Hth|].
        exact (SYM _ _ Hrule).
    - (* fk *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | |k' arg en1 en2 Hmk Hu Hd| |]; subst.
      cbn [Spec.base_translate.map_trans_term] in Hm.
      destruct (Spec.base_translate.map_trans_term _ _ _ _ u) as [r|er] eqn:Er;
        [|discriminate Hm].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ek; [|discriminate Hm].
      injection Hm as <-.
      pose proof Hso as Hso'.
      unfold Spec.base_decide_sound.sort_of in Hso'.
      destruct (hi_KS_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hso')
        as (s0 & Hs0').
      destruct (IH _ Hu r s0 eq_refl Hs0') as (a0 & p0 & Ha0 & Hp0 & HL0).
      destruct (hi_A _ _ Hu) as (a1 & Ha1 & Hs1).
      rewrite Ha0 in Ha1. injection Ha1 as <-.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hmk) as Hin. cbn in Hin. rewrite Hsch in Hin.
      destruct HwS as (_ & HKf & _ & _ & Hfks & _).
      destruct (Hfks k en1 en2 Hin) as (_ & He1).
      destruct (Proofs.sigma_by_chase_sub_read_r2.rr_rule V_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec x M eds0 k en1 en2 Heds HKf Hin He1)
        as (st' & path' & Ek' & r0 & Hr0 & Hen & Hlr).
      rewrite Ek in Ek'. injection Ek' as <- <-.
      pose proof (Hrules r0 en1 _ _ a0 Hr0 Hen Hlr (Hs1 en1 eq_refl)) as Hrule.
      unfold sbc2_litp in Hrule.
      rewrite hi_sx_fk2, Proofs.sigma_by_chase_sub_read_r2.rr_subst_path, hi_sx_fk
        in Hrule.
      pose proof (Proofs.sigma_by_chase_sub_read_r2.rr_th_path Gen_eq_dec Sk_eq_dec
        I t path r p0 Hp0) as Hth.
      exists (t_fk (sbcf_src k) a0),
        (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) p0).
      split; [rewrite hi_ths_fk, Ha0; reflexivity|].
      split; [exact Hth|].
      destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
      rewrite Hth in Hp. injection Hp as <-.
      exact (TRANS _ _ _ (hi_LP_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL0 HS2) (SYM _ _ Hrule)).
    - (* gen *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | | |g' en Hmg Hd|]; subst.
      cbn [Spec.base_translate.map_trans_term] in Hm. injection Hm as <-.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hmg) as Hin. cbn in Hin.
      destruct (Hcl2 g en Hin) as (u0 & Eu & _).
      assert (El : sbc_lookup Gen_eq_dec g (inst_gens I) = Some en)
        by exact (hi_maps_lookup Gen_eq_dec _ _ _ Hmg).
      assert (Hth : th (t_gen g) = Some (t_fk (sbcf_link en) u0)).
      { rewrite hi_th_gen. unfold sbc2_ch_gimg. rewrite El, Eu. reflexivity. }
      exists u0, (t_fk (sbcf_link en) u0).
      split; [rewrite hi_ths_gen; exact Eu|].
      split; [exact Hth|].
      destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
      rewrite Hth in Hp. injection Hp as <-.
      exact (REFL _ s2 hi_cd HS2).
    - (* sk *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| | | | | | |sk' ty Hmk Hd]; subst.
      cbn [Spec.base_translate.map_trans_term] in Hm. injection Hm as <-.
      hi_get.
      pose proof (hi_maps_in _ _ _ Hmk) as Hin. cbn in Hin.
      destruct (Hcl3 sk ty Hin) as (s1 & Es & _).
      assert (Hth : th (t_sk sk) = Some (t_sk s1)).
      { rewrite hi_th_sk. unfold sbc2_ch_simg. rewrite Es. reflexivity. }
      exists (t_sk s1), (t_sk s1).
      split; [rewrite hi_ths_sk; unfold sbc2_ch_simg; rewrite Es; reflexivity|].
      split; [exact Hth|].
      destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
      rewrite Hth in Hp. injection Hp as <-.
      exact (REFL _ s2 hi_cd HS2).
    - (* obj *)
      unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs as [| |o' ty' c Hmo Ho Hd| | | | |]; subst.
      cbn [Spec.base_translate.map_trans_term] in Hm. injection Hm as <-.
      assert (Hth : th (t_obj o ty) = Some (t_obj o ty)) by reflexivity.
      exists (t_obj o ty), (t_obj o ty).
      split; [reflexivity|]. split; [exact Hth|].
      destruct (hi_HSc _ _ Hso) as (p & Hp & s2 & HS2).
      rewrite Hth in Hp. injection Hp as <-.
      exact (REFL _ s2 hi_cd HS2).
  Qed.

  (* ---------------- the equations of P ---------------- *)

  Lemma hi_main q s : In q (inst_eqs P) ->
    SO1 (ieq_lhs q) = Some s -> SO1 (ieq_rhs q) = Some s ->
    exists l r, th (ieq_lhs q) = Some l /\ th (ieq_rhs q) = Some r /\ LQ l r.
  Proof.
    intros Hq Hl Hr. hi_get.
    destruct (hi_f2_in_r _ _ _ _ Heqs Hq) as (qI & HqI & HMl & HMr).
    destruct HwI as (_ & _ & _ & _ & Hew).
    destruct (Hew qI HqI) as (sI & HlI & HrI).
    destruct (Hcl4 qI HqI) as (l0 & r0 & El0 & Er0 & HLR).
    destruct (hi_B _ _ HlI _ _ HMl Hl) as (a & p & Ea & Ep & HLa).
    destruct (hi_B _ _ HrI _ _ HMr Hr) as (b & p' & Eb & Ep' & HLb).
    rewrite El0 in Ea. injection Ea as <-.
    rewrite Er0 in Eb. injection Eb as <-.
    exists p, p'. split; [exact Ep|]. split; [exact Ep'|].
    destruct sI as [ty|e].
    - exact (TRANS _ _ _ HLa (TRANS _ _ _ HLR (SYM _ _ HLb))).
    - destruct (WS _ _ HLa) as (_ & s2 & _ & HS2).
      exact (TRANS _ _ _ HLa (TRANS _ _ _ (CFK _ _ _ _ HLR HS2) (SYM _ _ HLb))).
  Qed.

End HI.

Theorem hi_goal : Proofs.sigma_by_chase_sub4_theta_hom.sbc4_theta_hom_inst_goal.
Proof.
  unfold Proofs.sigma_by_chase_sub4_theta_hom.sbc4_theta_hom_inst_goal.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t.
  cbv zeta. intros Hok L HL q s Hq Hl Hr.
  exact (hi_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
    Hok L HL q s Hq Hl Hr).
Qed.

Theorem sbc4_theta_hom_proof : Proofs.sigma_by_chase_iface4.sbc4_theta_hom.
Proof.
  exact (Proofs.sigma_by_chase_sub4_theta_hom.sbc4_theta_hom_of_inst hi_goal).
Qed.

Print Assumptions sbc4_theta_hom_proof.
