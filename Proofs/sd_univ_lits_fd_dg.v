(* Sub-gap dg of sd-universal: Delta_M of
   g = sigma_M(f); counit(J) finishes.
   Proves Proofs.sd_univ_lits_fd_iface.sdul_fd_dg.

   Route: as Proofs.sd_nat_gap_dt_finishes.sdg_dt_finishes_proof, but the
   facts on the images of labelled nulls come from how g is built (each
   is the counit applied to map_trans_term M of an image of f), not from
   sdn_tf_valid g (which can fail on literals, see sdng3).

   Helpers (prefix sduld_):
     sduld_good        a structural "good term" predicate: function
                     symbols over good terms, attributes whose argument
                     passes a test Pa, labelled nulls passing Ps, and
                     external values (any literal);
     sduld_intoY       delta_intoY finishes on every good term;
     sduld_tf          a transform keeps good terms good;
     sduld_subst_en / sduld_subst_ty   an attribute image of M, with an
                     entity-sorted term put for its variable;
     sduld_mtt         map_trans_term M of a type-sorted term is good. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.delta_inst
  Spec.sigma_tables Spec.sd_unit Spec.sigma_pres Spec.sigma_trans
  Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.sd_natural Spec.delta_trans Spec.base_decide_sound
  Spec.base_decide_cong Spec.base_decide_free Spec.base_mapping_check
  Spec.base_schema_check Spec.talg_gens_exact.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.base_talg
  Proofs.base_translate Proofs.base_transform_id_comp
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts
  Proofs.map_trans_respects_tables Proofs.sd_tri_gap_dt_gens
  Proofs.sd_nat_gap_dt_finishes Proofs.sigma_pw_trans_sort
  Proofs.sigma_pres Proofs.sigma_trans Proofs.sigma_tables
  Proofs.sigma_sat_presents Proofs.sd_counit Proofs.base_saturate_correct
  Proofs.sd_univ_gap_fd Proofs.sd_univ_lits_fd_iface
  Proofs.sd_univ_lits_entity Proofs.declare_monotone.
From CqlCoq Require Spec.sd_natural_lits Spec.map_respects_lits
  Spec.pi_universal Spec.pi_inst Spec.sigma_types_iff.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Good terms.                                                         *)
(* ------------------------------------------------------------------ *)

Section sduld_Good.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable Pa : Att -> term V Ty Sym Fk Att Gen Sk Obj -> Prop.
  Variable Ps : Sk -> Prop.

  Inductive sduld_good : term V Ty Sym Fk Att Gen Sk Obj -> Prop :=
  | sduld_g_sym f args : Forall sduld_good args -> sduld_good (t_sym f args)
  | sduld_g_att a arg : Pa a arg -> sduld_good (t_att a arg)
  | sduld_g_sk s : Ps s -> sduld_good (t_sk s)
  | sduld_g_obj o ty : sduld_good (t_obj o ty).

  Lemma sduld_inv_sym f args :
    sduld_good (t_sym f args) -> Forall sduld_good args.
  Proof. intros H. inversion H. assumption. Qed.

  Lemma sduld_inv_att a arg : sduld_good (t_att a arg) -> Pa a arg.
  Proof. intros H. inversion H. assumption. Qed.

  Lemma sduld_inv_sk s : sduld_good (t_sk s) -> Ps s.
  Proof. intros H. inversion H. assumption. Qed.

  Lemma sduld_inv_var x : ~ sduld_good (t_var x).
  Proof. intros H. inversion H. Qed.

  Lemma sduld_inv_fk k arg : ~ sduld_good (t_fk k arg).
  Proof. intros H. inversion H. Qed.

  Lemma sduld_inv_gen g : ~ sduld_good (t_gen g).
  Proof. intros H. inversion H. Qed.
End sduld_Good.

(* ------------------------------------------------------------------ *)
(* delta_intoY finishes on good terms.                                 *)
(* ------------------------------------------------------------------ *)

Section sduld_IntoY.
  Variables V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj : Type.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable J : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable Pa : Att -> term V Ty Sym Fk Att Gen Sk Obj -> Prop.
  Variable Ps : Sk -> Prop.

  Local Abbreviation ITY :=
    (delta_intoY V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
       Fkd Attd Gend Skd A J).
  Local Abbreviation GOY :=
    (Proofs.delta_inst_valid.goY V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
       Fkd Attd Gend Skd J A).

  Variable HPa : forall a arg, Pa a arg ->
    exists z ty', talg_nf Fkd Gend J arg = Some z /\
      In (inr (z, a), ty') (talg_sks A).
  Variable HPs : forall s, Ps s -> exists ty', In (inl s, ty') (talg_sks A).

  Lemma sduld_intoY : forall b, sduld_good Pa Ps b -> exists v, ITY b = dl_ok v.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros x H. exfalso. exact (sduld_inv_var Pa Ps x H).
    - intros f args IH H.
      apply sduld_inv_sym in H.
      assert (G : forall l,
        Forall (fun u => sduld_good Pa Ps u -> exists v, ITY u = dl_ok v) l ->
        Forall (sduld_good Pa Ps) l ->
        exists vs, GOY l = dl_ok vs).
      { clear. induction l as [|u us IHl]; intros F1 F2.
        - exists []. reflexivity.
        - destruct (Forall_inv F1 (Forall_inv F2)) as [v Hv].
          destruct (IHl (Forall_inv_tail F1) (Forall_inv_tail F2))
            as [vs Hvs].
          exists (v :: vs).
          rewrite Proofs.delta_inst_valid.goY_cons, Hv. cbn [dl_bind].
          rewrite Hvs. reflexivity. }
      destruct (G args IH H) as [vs Hvs].
      exists (t_sym f vs).
      rewrite Proofs.delta_inst_valid.ITY_sym, Hvs. reflexivity.
    - intros a arg _ H.
      apply sduld_inv_att in H.
      destruct (HPa a arg H) as [z [ty2 [Hz Hmem]]].
      exists (t_sk (inr (z, a))).
      cbn [delta_intoY]. rewrite Hz. cbn [dl_of_option dl_bind].
      unfold talg_att_value.
      rewrite (proj2 (Proofs.base_talg.talg_gen_mem_iff Attd Skd _ _)
                 (ex_intro _ ty2 Hmem)).
      reflexivity.
    - intros k arg _ H. exfalso. exact (sduld_inv_fk Pa Ps k arg H).
    - intros g H. exfalso. exact (sduld_inv_gen Pa Ps g H).
    - intros s H.
      apply sduld_inv_sk in H.
      destruct (HPs s H) as [ty2 Hmem].
      exists (t_sk (inl s)).
      cbn [delta_intoY]. unfold talg_sk_value.
      rewrite (proj2 (Proofs.base_talg.talg_gen_mem_iff Attd Skd _ _)
                 (ex_intro _ ty2 Hmem)).
      reflexivity.
    - intros o ty0 _. exists (t_obj o ty0). reflexivity.
  Qed.
End sduld_IntoY.

(* ------------------------------------------------------------------ *)
(* A transform keeps good terms good.                                  *)
(* ------------------------------------------------------------------ *)

Section sduld_Tf.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variable G1d : forall x y : Gen1, {x = y} + {x <> y}.
  Variable S1d : forall x y : Sk1, {x = y} + {x <> y}.
  Variable h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1
                 Gen2 Sk2 Obj.
  Variable Pa1 : Att -> term V Ty Sym Fk Att Gen1 Sk1 Obj -> Prop.
  Variable Ps1 : Sk1 -> Prop.
  Variable Pa2 : Att -> term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop.
  Variable Ps2 : Sk2 -> Prop.

  Local Abbreviation TF := (Spec.base_transform.tf_apply G1d S1d h).

  Variable HA : forall a arg, Pa1 a arg ->
    exists b, TF arg = inl b /\ Pa2 a b.
  Variable HS : forall s t, Ps1 s ->
    Spec.base_transform.tf_sk_img S1d h s = Some t -> sduld_good Pa2 Ps2 t.

  Lemma sduld_tf : forall v, sduld_good Pa1 Ps1 v ->
    forall w, TF v = inl w -> sduld_good Pa2 Ps2 w.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1
              Obj _ _ _ _ _ _ _ _).
    - intros x H. exfalso. exact (sduld_inv_var Pa1 Ps1 x H).
    - intros f args IH H w Hw.
      apply sduld_inv_sym in H.
      rewrite Proofs.base_transform_id_comp.tfa_eq_sym in Hw.
      destruct (Proofs.base_transform_id_comp.tfa_list G1d S1d h args)
        as [ys|e] eqn:Ey; [|discriminate Hw].
      injection Hw as <-.
      constructor.
      clear f. revert ys Ey IH H.
      induction args as [|u us IHl]; intros ys Ey IH H.
      + cbn in Ey. injection Ey as <-. constructor.
      + rewrite Proofs.base_transform_id_comp.tfa_list_cons_eq in Ey.
        destruct (TF u) as [y|e] eqn:Eu; [|discriminate Ey].
        destruct (Proofs.base_transform_id_comp.tfa_list G1d S1d h us)
          as [ys'|e] eqn:Eus; [|discriminate Ey].
        injection Ey as <-.
        constructor.
        * exact (Forall_inv IH (Forall_inv H) y Eu).
        * exact (IHl ys' eq_refl (Forall_inv_tail IH) (Forall_inv_tail H)).
    - intros a arg _ H w Hw.
      apply sduld_inv_att in H.
      destruct (HA a arg H) as [b [Hb Hpb]].
      rewrite Proofs.base_transform_id_comp.tfa_eq_att, Hb in Hw.
      injection Hw as <-. constructor. exact Hpb.
    - intros k arg _ H. exfalso. exact (sduld_inv_fk Pa1 Ps1 k arg H).
    - intros g H. exfalso. exact (sduld_inv_gen Pa1 Ps1 g H).
    - intros s H w Hw.
      apply sduld_inv_sk in H.
      apply Proofs.base_transform_id_comp.tfa_sk_inv in Hw.
      exact (HS s w H Hw).
    - intros o ty _ w Hw. cbn in Hw. injection Hw as <-. constructor.
  Qed.
End sduld_Tf.

(* ------------------------------------------------------------------ *)
(* Translating a type-sorted term along M gives a good term.           *)
(* ------------------------------------------------------------------ *)

Section sduld_Mtt.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym,  {x = y} + {x <> y}.
  Variable E1d  : forall x y : En1,  {x = y} + {x <> y}.
  Variable F1d  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable A1d  : forall x y : Att1, {x = y} + {x <> y}.
  Variable E2d  : forall x y : En2,  {x = y} + {x <> y}.
  Variable F2d  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable A2d  : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gd   : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Od   : forall x y : Obj,  {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable lv : list (Obj * Ty).
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Q : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hwf : Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.
  Variable Hka1 : keys_agree (sch_atts (map_src M)).
  Variable Hsch : inst_sch P = map_src M.
  Variable Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M P
                 = Spec.sigma_pres.sp_ok Q.

  Local Abbreviation ks1 :=
    (Spec.base_decide_cong.kb_sort Vd Tyd Symd F1d A1d Gd Skd Od E1d
       (Spec.base_decide_free.kb_syms
       (col_to_kb (Spec.pi_inst.pi_declare (inst_collage P) lv))) []).
  Local Abbreviation PET2 :=
    (Spec.base_saturate_correct.pres_en_term Vd Tyd Symd F2d A2d Gd Skd Od
       E2d Q).
  Local Abbreviation PET1 :=
    (Spec.base_saturate_correct.pres_en_term Vd Tyd Symd F1d A1d Gd Skd Od
       E1d P).
  Local Abbreviation MTT :=
    (Spec.base_translate.map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M).
  Local Abbreviation DD :=
    (Spec.base_mapping_check.dst_decls java_tys M).
  Local Abbreviation STM := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation TM2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).

  Definition sduld_Pa2 (a : Att2) (arg : TM2) : Prop :=
    exists en ty, In (a, (en, ty)) (sch_atts (map_dst M)) /\ PET2 en arg.
  Definition sduld_Ps2 (s : Sk) : Prop := exists ty, In (s, ty) (inst_sks Q).

  Lemma sduld_Q_sch : inst_sch Q = map_dst M.
  Proof.
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M P Q)
      Hsp)).
  Qed.

  Lemma sduld_Q_sks : inst_sks Q = inst_sks P.
  Proof.
    exact (proj1 (proj2 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M P Q)
      Hsp))).
  Qed.

  Lemma sduld_hs_sym_inv ct ce f (args : list STM) srt :
    has_sort obj_test DD ct ce (t_sym f args) srt ->
    exists dom cod, srt = s_ty cod /\
      Forall2 (fun u d => has_sort obj_test DD ct ce u (s_ty d)) args dom.
  Proof. intros H. inversion H; subst. eauto. Qed.

  Lemma sduld_hs_att_inv ct ce a (arg : STM) srt :
    has_sort obj_test DD ct ce (t_att a arg) srt ->
    exists en ty, srt = s_ty ty /\ maps_to (td_atts DD) a (en, ty) /\
      has_sort obj_test DD ct ce arg (s_en en).
  Proof. intros H. inversion H; subst. eauto 6. Qed.

  Section Subst.
    Variable x : V.
    Variable e2 : En2.
    Variable r : TM2.
    Variable Hr : PET2 e2 r.

    Lemma sduld_subst_en : forall (p : STM) e,
      has_sort obj_test DD [] [(x, e2)] p (s_en e) ->
      PET2 e (term_subst1 Vd x r (sch_term_lift p)).
    Proof.
      intros p. induction p as [y|f args|a arg IH|k arg IH|g|s|o ty];
        intros e H.
      - destruct (Proofs.sigma_pw_trans_sort.my_hs_var1 obj_test DD _ _ _ _ H)
          as [-> E]. injection E as ->.
        cbn [sch_term_lift term_subst1].
        destruct (Vd x x) as [_|n]; [exact Hr | exfalso; exact (n eq_refl)].
      - destruct (sduld_hs_sym_inv _ _ _ _ _ H) as [dom [cod [E _]]].
        discriminate E.
      - destruct (sduld_hs_att_inv _ _ _ _ _ H) as [en [ty [E _]]].
        discriminate E.
      - destruct (Proofs.sigma_pw_trans_sort.my_hs_fk_inv obj_test DD
                    _ _ _ _ _ H) as [en1 [en3 [E [Hm Ha]]]].
        injection E as ->.
        specialize (IH en1 Ha).
        cbn [sch_term_lift term_subst1].
        unfold Spec.base_saturate_correct.pres_en_term,
          Spec.base_decide_sound.sort_of in IH |- *.
        eapply Proofs.map_trans_respects_tables.ksort_fk_intro;
          [|exact IH].
        unfold Spec.base_saturate_correct.col_theory.
        rewrite Proofs.sigma_pw_trans_sort.ks_fk.
        change (col_fks (inst_collage Q)) with (sch_fks (inst_sch Q)).
        rewrite sduld_Q_sch.
        assert (Hm' : maps_to (sch_fks (map_dst M)) k (en1, en3)) by exact Hm.
        rewrite (Proofs.base_term_type.maps_to_lookup F2d _ _ _ Hm').
        reflexivity.
      - destruct g.
      - destruct s.
      - inversion H.
    Qed.

    Lemma sduld_subst_ty : forall (p : STM) ty,
      has_sort obj_test DD [] [(x, e2)] p (s_ty ty) ->
      sduld_good sduld_Pa2 sduld_Ps2 (term_subst1 Vd x r (sch_term_lift p)).
    Proof.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2
                Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
      - intros y ty H.
        destruct (Proofs.sigma_pw_trans_sort.my_hs_var1 obj_test DD _ _ _ _ H)
          as [_ E]. discriminate E.
      - intros f args IH ty H.
        destruct (sduld_hs_sym_inv _ _ _ _ _ H) as [dom [cod [_ HF]]].
        cbn [sch_term_lift term_subst1]. constructor.
        clear H. revert IH. induction HF as [|u d us ds Hu _ IHF]; intros IH.
        + constructor.
        + cbn [map]. constructor.
          * exact (Forall_inv IH d Hu).
          * exact (IHF (Forall_inv_tail IH)).
      - intros a arg _ ty H.
        destruct (sduld_hs_att_inv _ _ _ _ _ H) as [en [ty0 [_ [Hm Ha]]]].
        cbn [sch_term_lift term_subst1]. constructor.
        exists en, ty0. split.
        + exact (Proofs.base_term_type.maps_to_in _ _ _ Hm).
        + exact (sduld_subst_en arg en Ha).
      - intros k arg _ ty H.
        destruct (Proofs.sigma_pw_trans_sort.my_hs_fk_inv obj_test DD
                    _ _ _ _ _ H) as [en1 [en3 [E _]]].
        discriminate E.
      - intros g. destruct g.
      - intros s. destruct s.
      - intros o ty0 _ _. cbn. constructor.
    Qed.
  End Subst.

  Lemma sduld_mtt : forall (v : term V Ty Sym Fk1 Att1 Gen Sk Obj) ty,
    ks1 v = Some (inl ty) -> forall v', MTT v = Spec.base_translate.tr_ok v' ->
    sduld_good sduld_Pa2 sduld_Ps2 v'.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros y ty H. cbn in H. discriminate H.
    - intros f args IH ty H v' Hv.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [H1 HF]].
      apply Proofs.map_trans_respects_tables.lk_in in H1.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sym_shape _ _ _ _ H1)
        as [d [c [-> _]]].
      rewrite (Proofs.base_translate.eq_sym V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj Vd F1d A1d M f args) in Hv.
      destruct (Proofs.base_translate.tr_list V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj Vd F1d A1d M args) as [rs|e] eqn:Ers;
        [|discriminate Hv].
      injection Hv as <-. constructor.
      clear f H1 H. revert d HF rs Ers.
      induction args as [|u us IHl]; intros d HF rs Ers.
      + cbn in Ers. injection Ers as <-. constructor.
      + destruct d as [|d0 d]; [inversion HF|].
        cbn [map] in HF.
        assert (Hu0 : ks1 u = Some (inl d0)) by (inversion HF; assumption).
        assert (HF' : Forall2 (fun a x => ks1 a = Some x) us (map inl d))
          by (inversion HF; assumption).
        cbn [Proofs.base_translate.tr_list] in Ers.
        destruct (MTT u) as [r|e] eqn:Eu; [|discriminate Ers].
        destruct (Proofs.base_translate.tr_list V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj Vd F1d A1d M us) as [rs'|e] eqn:Eus;
          [|discriminate Ers].
        injection Ers as <-. constructor.
        * exact (Forall_inv IH d0 Hu0 r Eu).
        * exact (IHl (Forall_inv_tail IH) d HF' rs' eq_refl).
    - intros a arg _ ty H v' Hv.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s0 [H1 Harg]].
      apply Proofs.map_trans_respects_tables.lk_in in H1.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_att_shape _ _ _ _ H1)
        as [en [ty0 [E1 [E2 Hin]]]].
      injection E1 as ->. injection E2 as <-.
      change (In (a, (en, ty)) (sch_atts (inst_sch P))) in Hin.
      rewrite Hsch in Hin.
      rewrite (Proofs.base_translate.eq_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj Vd F1d A1d M a arg) in Hv.
      destruct (Spec.base_mapping.map_att_img A1d M a) as [img|] eqn:Ei.
      2:{ destruct (MTT arg); discriminate Hv. }
      pose proof Hwf as Hwf'.
      destruct Hwf' as [_ [_ [_ [_ [_ [W6 _]]]]]].
      assert (Hai : In (a, img) (map_atts M)).
      { apply Proofs.base_term_type.maps_to_in.
        apply (Proofs.base_term_type.lk_some A1d). exact Ei. }
      destruct (W6 a img Hai) as [en' [ty' [Hm1 [Hm2 Hhs]]]].
      assert (Hm0 : maps_to (sch_atts (map_src M)) a (en, ty)).
      { exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ A1d _ _ _
                        Hka1) Hin). }
      pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm0 Hm1) as E.
      injection E as <- <-.
      assert (Himg : Spec.base_mapping.map_en_img E1d M en = Some (ai_en img)).
      { unfold Spec.base_mapping.map_en_img.
        apply (Proofs.base_term_type.maps_to_lookup E1d). exact Hm2. }
      assert (Hpe : PET1 en arg).
      { unfold Spec.base_saturate_correct.pres_en_term.
        exact (Proofs.sd_univ_lits_entity.sdule_ent_sort Vd Tyd Symd F1d A1d
                 Gd Skd Od E1d (inst_collage P) lv [] arg en Harg). }
      destruct (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_pres_proof
                  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Vd E1d F1d A1d Tyd Symd E2d F2d A2d Gd Skd Od
                  java_tys obj_test fk_var M P Q Hwf Hsch Hsp
                  en (ai_en img) arg Himg Hpe) as [r [Hr Hpr]].
      rewrite Hr in Hv. injection Hv as <-.
      exact (sduld_subst_ty (ai_var img) (ai_en img) r Hpr (ai_term img) ty Hhs).
    - intros k arg _ ty H.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s0 [H1 _]].
      apply Proofs.map_trans_respects_tables.lk_in in H1.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_fk_shape _ _ _ _ H1)
        as [e E]. discriminate E.
    - intros g ty H. cbn [Spec.base_decide_cong.kb_sort] in H.
      destruct (Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (h_gen Ty Sym Fk1 Att1 Gen Sk Obj g)
                  (Spec.base_decide_free.kb_syms
                    (col_to_kb (Spec.pi_inst.pi_declare (inst_collage P) lv))))
        as [[ss r]|] eqn:E; [|discriminate H].
      destruct ss; [|discriminate H]. injection H as H.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_gen_shape _ _ _ _ E)
        as [e E']. subst r. discriminate E'.
    - intros s ty H v' Hv. cbn in Hv. injection Hv as <-.
      cbn [Spec.base_decide_cong.kb_sort] in H.
      destruct (Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (h_sk Ty Sym Fk1 Att1 Gen Sk Obj s)
                  (Spec.base_decide_free.kb_syms
                    (col_to_kb (Spec.pi_inst.pi_declare (inst_collage P) lv))))
        as [[ss r]|] eqn:E; [|discriminate H].
      destruct ss; [|discriminate H]. injection H as H.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sk_shape _ _ _ _ E)
        as [ty' [_ Hin]].
      constructor. exists ty'. rewrite sduld_Q_sks. exact Hin.
    - intros o ty0 ty _ v' Hv. cbn in Hv. injection Hv as <-. constructor.
  Qed.
End sduld_Mtt.

(* A generator of the second list of a name-keeping Forall2 comes from
   one of the first. *)
Lemma sduld_lk_back {G E1 E2 : Type} (Gd : forall x y : G, {x = y} + {x <> y})
    (f : E1 -> option E2) (L1 : list (G * E1)) (L2 : list (G * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
  forall g e', assoc_lookup Gd g L2 = Some e' ->
  exists e, assoc_lookup Gd g L1 = Some e /\ f e = Some e'.
Proof.
  intros HF.
  induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e' H;
    cbn in H; [discriminate|].
  cbn in Hf, Hm. subst g2. cbn.
  destruct (Gd g g1) as [->|n].
  - injection H as <-. exists e1. split; [reflexivity | exact Hm].
  - exact (IH g e' H).
Qed.

(* ------------------------------------------------------------------ *)
(* The sub-gap.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma sdul_fd_dg_proof : Proofs.sd_univ_lits_fd_iface.sdul_fd_dg.
Proof.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fd_dg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk
    sf g Hsf Hsrc Hdst Hg.
  rewrite Hsrc.
  (* the mapping *)
  destruct HM as [Hwf1 [Hwf2 [_ Hmwf]]].
  destruct Hwf1 as [_ [_ [Hka1 _]]].
  destruct Hwf2 as [_ [_ [Hka2 [Hatts2 _]]]].
  (* f *)
  destruct Hfv as [_ [_ [Hgs [Hss _]]]].
  rewrite Hfd in Hgs, Hss.
  unfold Spec.pi_universal.pu_sort_with in Hgs, Hss.
  (* sigma_trans sf *)
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [_ [_ [Etsrc _]]].
  rewrite Hsrc in Etsrc.
  (* the counit k *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              oB dB fuelB M _ _ _ k Hk) as [Ek1 [Ek2 _]].
  rewrite HD in Ek1. injection Ek1 as Ek1.
  rewrite <- Ek1 in Ek2. rewrite Hs2 in Ek2. injection Ek2 as Ek2.
  (* sigma_M(I) = s1 *)
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs1)
    as [Hsp1 [Ecol1 [_ [_ HA1]]]].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I (Spec.sigma_tables.sgt_out_pres s1)) Hsp1)
    as [Hsch1 [Hsks1 [HF1 _]]].
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M _ _
                HdA Hs1) as SP1.
  destruct SP1 as [S1Nd [S1Row _]].
  (* sigma_M(D) = s2 *)
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs2)
    as [Hsp2 _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M (Spec.delta_inst.dlo_pres D)
              (Spec.sigma_tables.sgt_out_pres s2)) Hsp2)
    as [Hsch2 [Hsks2 [HF2 _]]].
  (* D = delta_M(J) *)
  pose proof (Proofs.sd_univ_gap_fd.sdf_delta_sch V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M JT JA D HD) as HschD.
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ HD)
    as [EDg EDs].
  (* K = delta_M(s1) *)
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ HK)
    as [EKg EKs].
  (* J's tables present J *)
  assert (HJP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  Obj_eq_dec En2_eq_dec J JT).
  { pose proof HJT as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (inst_sch J) (inst_collage J))
      as [Zs|w] eqn:HZ; [|cbn in HS'; discriminate HS'].
    destruct (dJ fuelJ Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En2 Sym
             Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ
             J Zs q JT HZ Hq (HdJ fuelJ Zs q Hq) HJT). }
  destruct HJP as [JNd [JRow [JNf [JUniq _]]]].
  rewrite (proj1 HJon) in HJA.
  (* the counit's chain *)
  assert (Hfks_k : col_fks (inst_collage (Spec.sigma_tables.sgt_out_pres s2))
                   = col_fks (inst_collage J)).
  { cbn [inst_collage col_fks sch_collage].
    rewrite Hsch2, (proj1 HJon). reflexivity. }
  assert (Hgen_k : forall r e,
      assoc_lookup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
        (col_gens (inst_collage (Spec.sigma_tables.sgt_out_pres s2)))
        = Some e ->
      exists t, Spec.base_transform.tf_gen_img
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.sd_counit.sdo_trans k) r = Some t /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
          Obj_eq_dec En2_eq_dec J e t).
  { intros r e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    apply Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in in Hge.
    pose proof Hge as Hge'. rewrite Ek2 in Hge'.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec oB dB fuelB M J JT JA k r e Hk Hge')
      as [t [Ht1 Ht2]].
    exists t. split; [exact Ht2|].
    destruct (Proofs.sd_tri_gap_dt_gens.sdg2_F2_in_r _ _ _ _ HF2 Hge)
      as [[g0 en1] [Hin0 [Efst Emap]]].
    cbn [fst snd] in Efst, Emap. subst r.
    rewrite EDg in Hin0.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ g0 en1 HD)
                Hin0)
      as [_ [e' [y [Hme [Hy Eg]]]]].
    subst g0. rewrite Hme in Emap. injection Emap as <-.
    cbn [snd] in Ht1.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hy.
    destruct Hy as [r Hr].
    rewrite (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd Hr) in Ht1.
    injection Ht1 as <-.
    exact (JRow _ _ _ Hr). }
  pose proof (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
                _ _ (Spec.sd_counit.sdo_trans k) Hfks_k Hgen_k) as Chain_k.
  (* g's chain *)
  assert (Hfks_g : col_fks (inst_collage (Spec.sigma_tables.sgt_out_pres s1))
                   = col_fks (inst_collage J)).
  { cbn [inst_collage col_fks sch_collage].
    rewrite Hsch1, (proj1 HJon). reflexivity. }
  assert (Hgen_g : forall a e,
      assoc_lookup Gen_eq_dec a
        (col_gens (inst_collage (Spec.sigma_tables.sgt_out_pres s1)))
        = Some e ->
      exists t, Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some t /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
          Obj_eq_dec En2_eq_dec J e t).
  { intros a e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    destruct (sduld_lk_back Gen_eq_dec (Spec.base_mapping.map_en_img En1_eq_dec M)
                _ _ HF1 a e Hge) as [ea [Hea Himg]].
    destruct (Proofs.base_transform_id_comp.tfc_img_gen Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                PresSD_eq_dec (Spec.sigma_trans.sto_trans sf)
                (Spec.sd_counit.sdo_trans k) g a Hg)
      as [v [w [Hv1 [Hvw Hw]]]].
    { rewrite Etsrc. exists e.
      exact (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in _ _ _ _ Hge). }
    exists w. split; [exact Hw|].
    assert (HaI : In a (map fst (inst_gens (Spec.base_transform.tf_src f)))).
    { rewrite Hfs. apply in_map_iff. exists (a, ea). split; [reflexivity|].
      exact (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in _ _ _ _ Hea). }
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf HaI)
      as [v0 [v0' [Hv0 [Hmv0 Htv0]]]].
    rewrite Htv0 in Hv1. injection Hv1 as Ev. subst v0'.
    assert (Hm : maps_to (inst_gens (Spec.base_transform.tf_src f)) a ea).
    { rewrite Hfs. exact (Proofs.base_term_type.lk_some Gen_eq_dec _ _ _ Hea). }
    pose proof (Hgs a ea v0 Hm Hv0) as Hsv.
    apply (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
             (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
             Obj_eq_dec En1_eq_dec) in Hsv.
    destruct (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_pres_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 _ _ Obj Cls
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec java_tys obj_test fk_var M
                (Spec.delta_inst.dlo_pres D) (Spec.sigma_tables.sgt_out_pres s2)
                Hmwf HschD Hsp2 ea e v0 Himg Hsv) as [v1 [Hmv1 Hpv1]].
    rewrite Hmv0 in Hmv1. injection Hmv1 as Ev1. subst v1.
    destruct (Chain_k v e Hpv1) as [b [Hb Hpb]].
    pose proof (Proofs.sd_nat_gap_dt_finishes.sdng1_dt_tf En1 Fk1 Att1
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  (Spec.sd_counit.sdo_trans k) v b Hb) as Hbt.
    rewrite Hvw in Hbt. injection Hbt as Ebt. subst b. exact Hpb. }
  pose proof (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                En2_eq_dec _ _ g Hfks_g Hgen_g) as Chain.
  (* generators *)
  assert (Hgens : exists gs,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      GenJ SkJ Obj
      (Spec.delta_trans.delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen Sk GenJ SkJ Obj Fk2_eq_dec Gen_eq_dec GenJ_eq_dec g
         (Spec.sigma_tables.sgt_out_tables s1) JT)
      (inst_gens (Spec.delta_inst.dlo_pres K))
    = Spec.delta_trans.dtr_ok gs).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [r en] Hp.
    rewrite EKg in Hp.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ r en HK)
                Hp)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
    destruct Hx as [a Ha].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ S1Nd Ha) as Hrepr.
    destruct (Chain a en2 (S1Row _ _ _ Ha)) as [b [Hb Hpb]].
    destruct (JNf en2 b Hpb) as [y [ry [Hy _]]].
    exists ((en, x), t_gen (en, y)).
    unfold Spec.delta_trans.delta_trans_gen. cbn [fst snd].
    rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
         Spec.delta_trans.dt_bind].
    rewrite Hb. cbn [Spec.delta_trans.dt_bind].
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hy. reflexivity. }
  (* labelled nulls *)
  pose (PaJ := fun (a : Att2) (b : term V Ty Sym Fk2 Att2 GenJ SkJ Obj) =>
    exists z ty', talg_nf Fk2_eq_dec GenJ_eq_dec JT b = Some z /\
      In (inr (z, a), ty') (talg_sks JA)).
  pose (PsJ := fun (s : SkJ) => exists ty', In (inl s, ty') (talg_sks JA)).
  destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJA) as [HdeclJ _].
  assert (Hsks : exists ss,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      GenJ SkJ Obj
      (Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen Sk GenJ SkJ Obj Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         GenJ_eq_dec SkJ_eq_dec g (Spec.sigma_tables.sgt_out_tables s1) JT JA)
      (inst_sks (Spec.delta_inst.dlo_pres K))
    = Spec.delta_trans.dtr_ok ss).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [y ty] Hp.
    rewrite EKs in Hp.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) as [Hdecl _].
    pose proof (Hdecl _ _ Hp) as Hy.
    destruct y as [s|[x att]].
    - (* a labelled null of sigma_M(I) *)
      destruct Hy as [_ Hkl].
      rewrite Ecol1 in Hkl.
      change (col_sks (Spec.sigma_tables.sigma_collage
                         (Spec.sigma_tables.sgt_out_pres s1)))
        with (inst_sks (Spec.sigma_tables.sgt_out_pres s1)) in Hkl.
      rewrite Proofs.talg_nf_sorts.tns_kl_al in Hkl.
      destruct (Proofs.base_transform_id_comp.tfc_img_sk Gen_eq_dec Sk_eq_dec
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  PresSD_eq_dec (Spec.sigma_trans.sto_trans sf)
                  (Spec.sd_counit.sdo_trans k) g s Hg)
        as [v [w [Hv1 [Hvw Hw]]]].
      { rewrite Etsrc. exists ty.
        exact (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in _ _ _ _ Hkl). }
      assert (HsI : In s (map fst (inst_sks (Spec.base_transform.tf_src f)))).
      { rewrite Hfs, <- Hsks1. apply in_map_iff. exists (s, ty).
        split; [reflexivity|].
        exact (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in _ _ _ _ Hkl). }
      destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  Obj_eq_dec oA dA fuelA oB dB fuelB M f sf s Hsf HsI)
        as [v0 [v0' [Hv0 [Hmv0 Htv0]]]].
      rewrite Htv0 in Hv1. injection Hv1 as Ev. subst v0'.
      assert (Hm : maps_to (inst_sks (Spec.base_transform.tf_src f)) s ty).
      { rewrite Hfs, <- Hsks1.
        exact (Proofs.base_term_type.lk_some Sk_eq_dec _ _ _ Hkl). }
      pose proof (Hss s ty v0 Hm Hv0) as Hsv.
      rewrite Proofs.declare_monotone.dm_pu_th in Hsv.
      unfold Spec.base_decide_sound.sort_of,
        Spec.base_saturate_correct.col_theory in Hsv.
      pose proof (sduld_mtt V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                    Obj_eq_dec java_tys obj_test fk_var _ M
                    (Spec.delta_inst.dlo_pres D)
                    (Spec.sigma_tables.sgt_out_pres s2)
                    Hmwf Hka1 HschD Hsp2 v0 ty Hsv v Hmv0) as Hgood.
      assert (HgoodJ : sduld_good PaJ PsJ w).
      { refine (sduld_tf (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  (Spec.sd_counit.sdo_trans k) _ _ PaJ PsJ _ _ v Hgood w Hvw).
        - intros a arg [en [ty2 [Hin Hpe]]].
          destruct (Chain_k arg en Hpe) as [b [Hb Hpb]].
          exists b. split.
          + exact (Proofs.sd_nat_gap_dt_finishes.sdng1_dt_tf En1 Fk1 Att1
                     (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                     (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                     (Spec.sd_counit.sdo_trans k) arg b Hb).
          + destruct (JNf en b Hpb) as [z [rz [Hz [Hzr _]]]].
            exists z, ty2. split.
            * rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf. exact Hz.
            * eapply Proofs.base_talg.talg_of_att_gens_proof;
                [exact HJA| | |].
              -- exact (proj2 (Hatts2 a en ty2 Hin)).
              -- apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
                 exists rz. exact Hzr.
              -- apply Proofs.talg_nf_sorts.tns_maps_first.
                 exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof
                                 _ _ Att2_eq_dec _ _ _ Hka2) Hin).
        - intros y t [ty2 Hy] Ht.
          pose proof Hy as Hy'. rewrite Ek2 in Hy'.
          destruct (Proofs.sd_counit.sd_counit_sk_img_proof
                      _ _ _ _ _ _ _ _ _ _ _ _
                      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                      SkJ_eq_dec Obj_eq_dec oB dB fuelB M _ _ _ k y ty2 Hk Hy')
            as [t' [Hrepr Ht']].
          rewrite Ht in Ht'. injection Ht' as Et. subst t'.
          rewrite Hsks2, EDs in Hy.
          destruct y as [s0|[x a]].
          + cbn [Spec.delta_inst.delta_reprT] in Hrepr.
            injection Hrepr as <-. constructor. exists ty2. exact Hy.
          + destruct (HdeclJ _ _ Hy) as [en [Hen [Hx [Hatt _]]]].
            destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx)
              as [rr Hrow].
            pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd Hrow)
              as Hrr.
            cbn [Spec.delta_inst.delta_reprT] in Hrepr. rewrite Hrr in Hrepr.
            cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind] in Hrepr.
            injection Hrepr as <-.
            constructor. exists x, ty2. split; [|exact Hy].
            rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf.
            destruct (JNf en rr (JRow _ _ _ Hrow)) as [z [rz [Hz [Hzr Hprov]]]].
            rewrite Hz. f_equal. symmetry.
            exact (JUniq _ _ _ _ _ _ Hrow Hzr Hprov). }
      destruct (sduld_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JT JA PaJ PsJ
                  (fun a b H => H) (fun s H => H) w HgoodJ) as [wv Hwv].
      eexists.
      unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
      cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
           Spec.delta_trans.dt_of_src].
      cbn [Spec.base_transform.tf_apply]. rewrite Hw.
      rewrite Hwv. cbn [Spec.delta_trans.dt_of_dst Spec.delta_trans.dt_bind].
      reflexivity.
    - (* an attribute value inr (x, att) of s1's tables *)
      destruct Hy as [en [Hen [Hx [Hatt _]]]].
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx)
        as [r Hrow].
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ S1Nd Hrow)
        as Hrepr.
      destruct (Chain r en (S1Row _ _ _ Hrow)) as [b [Hb Hpb]].
      pose proof (Proofs.sd_nat_gap_dt_finishes.sdng1_dt_tf En1 Fk1 Att1
                    Gen_eq_dec Sk_eq_dec g r b Hb) as Hbt.
      destruct (JNf en b Hpb) as [z [rz [Hz [Hzr _]]]].
      assert (Hzin : In z (sat_en En2_eq_dec JT en)).
      { apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
        exists rz. exact Hzr. }
      assert (Hz2 : In (inr (z, att), ty) (talg_sks JA)).
      { eapply Proofs.base_talg.talg_of_att_gens_proof;
          [exact HJA|exact Hen|exact Hzin|exact Hatt]. }
      assert (Hmem : talg_gen_mem Att2_eq_dec SkJ_eq_dec (inr (z, att))
                       (talg_sks JA) = true).
      { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec SkJ_eq_dec _ _)).
        exists ty. exact Hz2. }
      eexists.
      unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
      cbn [Spec.delta_inst.delta_reprT]. rewrite Hrepr.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind
           Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src].
      cbn [Spec.base_transform.tf_apply]. rewrite Hbt.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind].
      rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hz.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
      unfold talg_att_value. rewrite Hmem.
      cbn. reflexivity. }
  destruct Hgens as [gs Hgs'].
  destruct Hsks as [ss Hss'].
  eexists.
  unfold Spec.delta_trans.delta_trans.
  rewrite HK, HD.
  cbn [Spec.delta_trans.dt_of_src Spec.delta_trans.dt_of_dst
       Spec.delta_trans.dt_bind].
  rewrite Hgs'. cbn [Spec.delta_trans.dt_bind].
  rewrite Hss'. cbn [Spec.delta_trans.dt_bind].
  reflexivity.
Qed.

Print Assumptions sdul_fd_dg_proof.
