(* Piece sd-natural: sdnl_g3_step_sort_decl (sort transport
   along sigma, in the theories declared with the external values L, L').
   Route: kb_sort in the declared theory of I with L is kb_sort in
   with_lits (symbol-table inclusion), coreL of
   Proofs/sigma_pointwise_types_lpa.v transports it to J with a longer
   list L2, and the sort is restricted back to the declared theory of J
   with L' (the extra values of L2 are accepted at J's types and occur
   in u, so pu_term_values u contains them). No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_schema Spec.base_mapping
  Spec.base_instance
  Spec.base_collage Spec.base_translate Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_typeside Spec.base_typeside_check Spec.base_decide_cong
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise
  Spec.sigma_pres Spec.pi_inst Spec.sd_natural Spec.pi_universal
  Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_reflect_tab
  Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_lpa
  Proofs.lit_bridge_b2 Proofs.base_decide_cong Proofs.declare_monotone Proofs.sd_nat_lits_g3_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Sym.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma wv_wl : forall (C : col) L h e,
    symlook h (kb_syms (col_to_kb (with_vals C L))) = Some e ->
    symlook h (kb_syms (with_lits (col_to_kb C) L)) = Some e.
  Proof.
    intros C L h e H. destruct h as [f|k|a|g|s|o ty].
    all: try (rewrite lk_nonobj_wv in H by (intros; reflexivity);
              rewrite lkX by discriminate; exact H).
    apply lk_obj_out in H. destruct H as [-> Hin].
    apply colobjs_wv in Hin. destruct Hin as [Hin|Hin].
    - cbn [with_lits kb_syms]. rewrite lk_app.
      rewrite (lk_obj_in _ _ _ Hin). reflexivity.
    - apply lkO_in. exact Hin.
  Qed.
End Sym.

(* Every external value met by the sources of the step is accepted at
   the types of J. *)
Lemma g3sd_lit_ok {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V)
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  sdn_mapping_ok java_tys obj_test fk_var M ->
  sdn_inst_on java_tys obj_test (map_src M) I ->
  inst_sch J = map_dst M ->
  forall p, In p (col_objs (inst_collage I)) \/
            In p (flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)) ->
  lit_ok java_tys obj_test (inst_sch J) p.
Proof.
  intros Hmo Hon HJ p Hp.
  destruct Hmo as (Hws & _ & Hts & Hwf).
  destruct Hon as (Hsch & Hiwf).
  assert (ETs : sch_ts (map_src M) = sch_ts (inst_sch J)) by (rewrite HJ; exact Hts).
  destruct Hp as [Hp|Hp].
  - unfold col_objs in Hp. apply in_flat_map in Hp. destruct Hp as [e [He Hp]].
    cbn [inst_collage col_eqs sch_collage] in He.
    rewrite !in_app_iff in He. destruct He as [[He|He]|He];
      apply in_map_iff in He; destruct He as [q [<- Hq]].
    + cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_sch_lift in Hp.
      rewrite Hsch in Hq.
      destruct Hws as (_ & _ & _ & _ & _ & Heqw).
      destruct (Heqw q Hq) as [_ [s [Hl Hr]]].
      apply in_app_iff in Hp.
      assert (HP : objP obj_test (sch_decls java_tys (map_src M)) p)
        by (destruct Hp as [Hp|Hp];
            [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
            |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | cbn; rewrite ETs; reflexivity].
    + cbn [ts_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_ts_lift in Hp.
      rewrite Hsch in Hq.
      destruct Hws as ([_ Htw] & _).
      destruct (Htw q Hq) as [_ [_ [ty [Hl Hr]]]].
      apply in_app_iff in Hp.
      assert (HP : objP obj_test (ts_decls java_tys (ts_sig (sch_ts (map_src M)))) p)
        by (destruct Hp as [Hp|Hp];
            [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
            |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | cbn; rewrite ETs; reflexivity].
    + cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Hp.
      destruct Hiwf as (_ & _ & _ & _ & Hiq).
      destruct (Hiq q Hq) as [s [Hl Hr]].
      apply in_app_iff in Hp.
      assert (HP : objP obj_test (ic_decls java_tys I) p)
        by (destruct Hp as [Hp|Hp];
            [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
            |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | cbn; rewrite Hsch, ETs; reflexivity].
  - apply in_flat_map in Hp. destruct Hp as [[a img] [Hq Hp]].
    cbn [snd] in Hp.
    destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
    destruct (W6 a img Hq) as [en' [ty' [_ [_ H3]]]].
    assert (HP : objP obj_test (dst_decls java_tys M) p)
      by exact (hs_objs obj_test _ _ _ _ _ H3 p Hp).
    refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
      [reflexivity | cbn; rewrite HJ; reflexivity].
Qed.

Lemma sdnl_g3_step_sort_decl_proof : Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_sort_decl.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var M I J L L' v u Hmo Hon Hsp HLL' Hacc Htr.
  pose proof Hmo as Hmo0. pose proof Hon as Hon0.
  destruct Hmo as (Hws & _ & Hts & Hwf).
  destruct Hon as (Hsch & Hiwf).
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) Hsp)
    as (HJ & Hsk & Hg & _).
  set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  set (L2 := L ++ col_objs (inst_collage I) ++ AO).
  assert (HL : forall p, In p (col_objs (inst_collage I)) \/ In p L -> In p L2).
  { intros p [Hp|Hp]; unfold L2; apply in_or_app;
      [right; apply in_or_app; left|left]; exact Hp. }
  assert (HA : forall a img p, In (a, img) (map_atts M) ->
            In p (term_objs (ai_term img)) -> In p L2).
  { intros a img p H1 H2. unfold L2. apply in_or_app. right. apply in_or_app. right.
    unfold AO. apply in_flat_map. exists (a, img). split; assumption. }
  assert (Hlit := g3sd_lit_ok java_tys obj_test fk_var M I J Hmo0 Hon0 HJ).
  assert (Hcore : forall s,
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (col_theory (pi_dec_collage I L)) [] v = Some s ->
    exists s2, simg (En1d := En1_eq_dec) M s = Some s2 /\
      sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (pi_dec_collage J L')) [] u = Some s2).
  { intros s H. unfold sort_of in H.
    rewrite (declare_monotone_dec_collage_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj I L)
      in H.
    change (col_theory (pi_declare (inst_collage I) L))
      with (col_to_kb (with_vals (inst_collage I) L)) in H.
    pose proof (ksort_mono (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
      (Fkd := Fk1_eq_dec) (Attd := Att1_eq_dec) (Gend := Gen_eq_dec)
      (Skd := Sk_eq_dec) (Objd := Obj_eq_dec) (End := En1_eq_dec)
      _ _ (wv_wl (inst_collage I) L) [] v s H) as H1.
    destruct (coreL (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
      (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
      (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
      (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
      java_tys obj_test fk_var M I J Hwf Hts Hsch HJ Hsk Hg L L2 HL HA
      v s H1) as [u' [s2 [Htr' [Hs2 Hk]]]].
    rewrite Htr in Htr'. injection Htr' as <-.
    exists s2. split; [exact Hs2|].
    unfold sort_of.
    rewrite (declare_monotone_dec_collage_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj J L').
    change (col_theory (pi_declare (inst_collage J) L'))
      with (col_to_kb (with_vals (inst_collage J) L')).
    refine (ksort_restrict (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
      (Fkd := Fk2_eq_dec) (Attd := Att2_eq_dec) (Gend := Gen_eq_dec)
      (Skd := Sk_eq_dec) (Objd := Obj_eq_dec) (End := En2_eq_dec)
      _ _ _ [] u s2 Hk _).
    - intros h e Hh Hl. rewrite lk_nonobj_wv by exact Hh.
      destruct h as [f0|k0|a0|g0|s0|o0 ty0].
      all: try (rewrite lkX in Hl by discriminate; exact Hl).
      exfalso. pose proof (Hh o0 ty0) as Hf.
      rewrite (Proofs.base_decide_cong.heqb_refl Ty Sym Fk2 Att2 Gen Sk Obj
        Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (h_obj o0 ty0)) in Hf. discriminate Hf.
    - intros o ty e Hin Hl. apply lkO_out in Hl. destruct Hl as [-> Hl].
      apply lk_obj_in. apply colobjs_wv.
      destruct Hl as [Hl|Hl]; [left; exact Hl|right].
      assert (Hacc' : forall p, In p L2 -> In p (term_objs u) -> In p L').
      { intros p Hp Hpu. unfold L2 in Hp. apply in_app_iff in Hp.
        destruct Hp as [Hp|Hp]; [apply HLL'; exact Hp|].
        apply Hacc. unfold pu_term_values. apply filter_In. split.
        - cbn [flat_map]. rewrite app_nil_r. exact Hpu.
        - apply (proj1 (lb_lit_ok_acc java_tys obj_test Ty_eq_dec J p)).
          apply Hlit. apply in_app_iff in Hp. destruct Hp as [Hp|Hp];
            [left; exact Hp|right; exact Hp]. }
      exact (Hacc' (o, ty) Hl Hin). }
  split.
  - intros e e' H1 H2.
    destruct (Hcore _ H1) as [s2 [Hs2 Hk]]. cbn in Hs2. rewrite H2 in Hs2.
    injection Hs2 as <-. exact Hk.
  - intros ty H1.
    destruct (Hcore _ H1) as [s2 [Hs2 Hk]]. cbn in Hs2. injection Hs2 as <-. exact Hk.
Qed.

Print Assumptions sdnl_g3_step_sort_decl_proof.
