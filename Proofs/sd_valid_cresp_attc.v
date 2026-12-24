(* Piece sd-valid: the step
   Proofs.sd_valid_cresp_iface.sdvcr_step_fk. Helpers carry the prefix
   sdvcrc_. Nothing assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_cresp_iface Proofs.sd_valid_counit_shape
  Proofs.sd_counit Proofs.sigma_tables Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.sd_nat_gap_counit_ty Proofs.sd_nat_lits_bridge
  Proofs.map_trans_respects_tables Proofs.sigma_pw_trans_sort
  Proofs.sigma_pointwise Proofs.sd_valid_deqs_asm Proofs.base_saturate
  Proofs.delta_comp_nested_finishes Proofs.base_saturate_correct
  Proofs.base_saturate_roundtrip Proofs.sd_univ_gap_sdus_att
  Proofs.sd_univ_lits_fs_tail Proofs.declare_monotone Proofs.check_sort_to_sort_of
  Proofs.sort_with_check_agree Proofs.sd_nat_gap_unit_en Proofs.pi_repr Proofs.sd_base.
From CqlCoq Require Spec.base_decide_sound Spec.sd_valid Spec.map_respects_lits
  Spec.pi_universal Spec.delta_inst_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.


(* ------------------------------------------------------------------ *)
(* Objects: the external values of t stay in rr.                       *)
(* ------------------------------------------------------------------ *)

Lemma sdvcrc_gf_objs {V Ty Sym Fk Att Gen Sk Obj : Type}
    (q : term V Ty Sym Fk Att Gen Sk Obj) :
  Proofs.base_saturate.gf q -> term_objs q = [].
Proof.
  induction q as [x|f args|a arg IH|k arg IH|g|s|o ty]; cbn; intro H;
    try contradiction; try reflexivity.
  exact (IH H).
Qed.

Section Tf.
  Context {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type}.
  Variable G1d : forall x y : G1, {x = y} + {x <> y}.
  Variable S1d : forall x y : S1, {x = y} + {x <> y}.
  Variable T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj.

  Fixpoint sdvcrc_tfl (xs : list (term V Ty Sym Fk Att G1 S1 Obj))
      : list (term V Ty Sym Fk Att G2 S2 Obj) + tf_missing G1 S1 :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match tf_apply G1d S1d T x with
        | inr e => inr e
        | inl y => match sdvcrc_tfl xs' with
                   | inl ys => inl (y :: ys)
                   | inr e => inr e
                   end
        end
    end.

  Lemma sdvcrc_tf_sym f us :
    tf_apply G1d S1d T (t_sym f us) =
    match sdvcrc_tfl us with inl ys => inl (t_sym f ys) | inr e => inr e end.
  Proof. reflexivity. Qed.

  Lemma sdvcrc_tfl_objs : forall us,
    Forall (fun b => forall rr, tf_apply G1d S1d T b = inl rr ->
              forall p, In p (term_objs b) -> In p (term_objs rr)) us ->
    forall ws, sdvcrc_tfl us = inl ws ->
    forall p, In p (flat_map term_objs us) -> In p (flat_map term_objs ws).
  Proof.
    induction us as [|u us IH]; intros HF ws Hw p Hp.
    - contradiction.
    - cbn [sdvcrc_tfl] in Hw.
      destruct (tf_apply G1d S1d T u) as [y|e] eqn:Ey; [|discriminate Hw].
      destruct (sdvcrc_tfl us) as [ys|e] eqn:Eys; [|discriminate Hw].
      injection Hw as <-.
      cbn [flat_map] in Hp |- *. apply in_app_or in Hp. apply in_or_app.
      destruct Hp as [Hp|Hp].
      + left. exact (Forall_inv HF y Ey p Hp).
      + right. exact (IH (Forall_inv_tail HF) ys eq_refl p Hp).
  Qed.

  Lemma sdvcrc_tf_objs : forall b rr, tf_apply G1d S1d T b = inl rr ->
    forall p, In p (term_objs b) -> In p (term_objs rr).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
      (fun b => forall rr, tf_apply G1d S1d T b = inl rr ->
         forall p, In p (term_objs b) -> In p (term_objs rr)) _ _ _ _ _ _ _).
    - intros x rr H p Hp. contradiction.
    - intros f args HF rr H p Hp.
      rewrite sdvcrc_tf_sym in H.
      destruct (sdvcrc_tfl args) as [ys|e] eqn:Eys; [|discriminate H].
      injection H as <-. cbn [term_objs].
      exact (sdvcrc_tfl_objs args HF ys Eys p Hp).
    - intros a arg IH rr H p Hp. cbn [tf_apply] in H.
      destruct (tf_apply G1d S1d T arg) as [y|e] eqn:Ey; [|discriminate H].
      injection H as <-. cbn [term_objs] in *. exact (IH y eq_refl p Hp).
    - intros k arg IH rr H p Hp. cbn [tf_apply] in H.
      destruct (tf_apply G1d S1d T arg) as [y|e] eqn:Ey; [|discriminate H].
      injection H as <-. cbn [term_objs] in *. exact (IH y eq_refl p Hp).
    - intros g rr H p Hp. contradiction.
    - intros s rr H p Hp. contradiction.
    - intros o ty rr H p Hp. cbn [tf_apply] in H. injection H as <-. exact Hp.
  Qed.
End Tf.

Section Mt.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Local Abbreviation DC := (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj).
  Local Abbreviation MT := (map_trans_term (Gen := delta_row En1) (Sk := talg_gen Sk Att2)
                              Vd Fk1d Att1d M).

  Fixpoint sdvcrc_mtl (l : list (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj))
      : list (term V Ty Sym Fk2 Att2 (delta_row En1) (talg_gen Sk Att2) Obj)
        + trans_error Fk1 Att1 :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | tr_err e => inr e
        | tr_ok r => match sdvcrc_mtl l' with inr e => inr e | inl rs => inl (r :: rs) end
        end
    end.

  Lemma sdvcrc_mt_sym f l :
    MT (t_sym f l) =
    match sdvcrc_mtl l with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
  Proof. reflexivity. Qed.

  Lemma sdvcrc_dc_sym f (args : list (talg_term V Ty Sym Sk Att2 Obj)) :
    DC (t_sym f args) = t_sym f (map DC args).
  Proof.
    cbn [Spec.delta_trans.dt_convert].
    first [reflexivity
          | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdvcrc_mtl_objs : forall (us : list (talg_term V Ty Sym Sk Att2 Obj)),
    Forall (fun v => forall b, MT (DC v) = tr_ok b ->
              forall p, In p (term_objs (DC v)) -> In p (term_objs b)) us ->
    forall rs, sdvcrc_mtl (map DC us) = inl rs ->
    forall p, In p (flat_map term_objs (map DC us)) -> In p (flat_map term_objs rs).
  Proof.
    induction us as [|u us IH]; intros HF rs Hr p Hp.
    - contradiction.
    - cbn [map sdvcrc_mtl] in Hr.
      destruct (MT (DC u)) as [y|e] eqn:Ey; [|discriminate Hr].
      destruct (sdvcrc_mtl (map DC us)) as [ys|e] eqn:Eys; [|discriminate Hr].
      injection Hr as <-.
      cbn [map flat_map] in Hp |- *. apply in_app_or in Hp. apply in_or_app.
      destruct Hp as [Hp|Hp].
      + left. exact (Forall_inv HF y Ey p Hp).
      + right. exact (IH (Forall_inv_tail HF) ys eq_refl p Hp).
  Qed.

  Lemma sdvcrc_mt_objs : forall (v : talg_term V Ty Sym Sk Att2 Obj) b,
    MT (DC v) = tr_ok b -> forall p, In p (term_objs (DC v)) -> In p (term_objs b).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set (talg_gen Sk Att2) Obj
      (fun v => forall b, MT (DC v) = tr_ok b ->
         forall p, In p (term_objs (DC v)) -> In p (term_objs b)) _ _ _ _ _ _ _).
    - intros x b H p Hp. contradiction.
    - intros f args HF b H p Hp.
      rewrite sdvcrc_dc_sym, sdvcrc_mt_sym in H.
      destruct (sdvcrc_mtl (map DC args)) as [rs|e] eqn:Er; [|discriminate H].
      injection H as <-. rewrite sdvcrc_dc_sym in Hp. cbn [term_objs] in *.
      exact (sdvcrc_mtl_objs args HF rs Er p Hp).
    - intros a; destruct a.
    - intros k; destruct k.
    - intros g; destruct g.
    - intros s b H p Hp. contradiction.
    - intros o ty b H p Hp. cbn [Spec.delta_trans.dt_convert map_trans_term] in H.
      injection H as <-. exact Hp.
  Qed.
End Mt.

Section Rpt.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hgf : forall x q, sat_repr JT x = Some q -> term_objs q = [].

  Local Abbreviation DC := (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj).
  Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT).

  Lemma sdvcrc_rptl_objs : forall (us : list (talg_term V Ty Sym Sk Att2 Obj)),
    Forall (fun v => forall t, RPT v = dl_ok t -> term_objs t = term_objs (DC v)) us ->
    forall ws, Proofs.delta_inst_valid.goR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT us = dl_ok ws ->
    flat_map term_objs ws = flat_map term_objs (map DC us).
  Proof.
    induction us as [|u us IH]; intros HF ws Hw.
    - cbn in Hw. injection Hw as <-. reflexivity.
    - rewrite Proofs.delta_inst_valid.goR_cons in Hw.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hw) as [y [Ey E1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [ys [Eys E2]].
      injection E2 as <-.
      cbn [map flat_map]. f_equal.
      + exact (Forall_inv HF y Ey).
      + exact (IH (Forall_inv_tail HF) ys Eys).
  Qed.

  Lemma sdvcrc_rpt_objs : forall (v : talg_term V Ty Sym Sk Att2 Obj) t,
    RPT v = dl_ok t -> term_objs t = term_objs (DC v).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set (talg_gen Sk Att2) Obj
      (fun v => forall t, RPT v = dl_ok t -> term_objs t = term_objs (DC v))
      _ _ _ _ _ _ _).
    - intros x t H. cbn in H. discriminate H.
    - intros f args HF t H.
      rewrite Proofs.delta_inst_valid.RPT_sym in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [ws [Hws E]].
      injection E as <-. rewrite sdvcrc_dc_sym. cbn [term_objs].
      exact (sdvcrc_rptl_objs args HF ws Hws).
    - intros a; destruct a.
    - intros k; destruct k.
    - intros g; destruct g.
    - intros s t H. destruct s as [s|[x a]].
      + cbn in H. injection H as <-. reflexivity.
      + cbn in H.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [q [Eq E]].
        injection E as <-.
        apply Proofs.delta_inst_valid.dl_of_option_ok in Eq.
        cbn [term_objs]. exact (Hgf x q Eq).
    - intros o ty t H. cbn in H. injection H as <-. reflexivity.
  Qed.
End Rpt.

(* ------------------------------------------------------------------ *)
(* Sorts: the value attY gives, repr'd back, has the term's sort.       *)
(* ------------------------------------------------------------------ *)

Section RetSort.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Dd : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls.
  Variable Dc : term_decls Ty En2 Sym Fk2 Att2 Gen Sk Cls.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable xv : V.
  Variable e0 : En2.
  Variable x0 : nat.
  Variable Hsig : td_sig Dc = td_sig Dd.
  Variable Hjv : td_java_tys Dc = td_java_tys Dd.
  Variable Hens : td_ens Dc = td_ens Dd.
  Variable Hatts : td_atts Dc = td_atts Dd.

  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation ATX :=
    (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d JT).
  Local Abbreviation ATY :=
    (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk2d Att2d Skd JA JT).
  Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT).

  Variable Hattx : forall (arg : stm2) e' y,
    has_sort obj_test Dd [] [(xv, e0)] arg (s_en e') ->
    ATX arg x0 = dl_ok y -> In y (sat_en En2d JT e').
  Variable Hrow : forall y en, In y (sat_en En2d JT en) -> forall q,
    sat_repr JT y = Some q -> has_sort obj_test Dc [] [] q (s_en en).

  Lemma sdvcrc_decl : forall s,
    sort_declared Dd s -> sort_declared Dc s.
  Proof.
    intros [ty|en]; cbn; [rewrite Hsig|rewrite Hens]; exact (fun x => x).
  Qed.

  Lemma sdvcrc_ret_list : forall (args : list stm2),
    Forall (fun u => forall ty ret t,
      has_sort obj_test Dd [] [(xv, e0)] u (s_ty ty) ->
      ATY u x0 = dl_ok ret -> RPT ret = dl_ok t ->
      has_sort obj_test Dc [] [] t (s_ty ty)) args ->
    forall dom ws ts,
      Forall2 (fun u d => has_sort obj_test Dd [] [(xv, e0)] u (s_ty d)) args dom ->
      Proofs.delta_inst_valid.goA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Fk2d Att2d Skd JT JA x0 args = dl_ok ws ->
      Proofs.delta_inst_valid.goR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT ws
        = dl_ok ts ->
      Forall2 (fun u d => has_sort obj_test Dc [] [] u (s_ty d)) ts dom.
  Proof.
    induction args as [|u us IH]; intros HF dom ws ts H2 Hws Hts.
    - inversion H2; subst. cbn in Hws. injection Hws as <-.
      cbn in Hts. injection Hts as <-. constructor.
    - inversion H2 as [|u' d us' dom' Hud H2']; subst.
      rewrite Proofs.delta_inst_valid.goA_cons in Hws.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws) as [w1 [Ew1 Hws1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws1) as [ws1 [Ews1 Hws2]].
      cbn in Hws2. injection Hws2 as <-.
      rewrite Proofs.delta_inst_valid.goR_cons in Hts.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hts) as [t1 [Et1 Hts1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hts1) as [ts1 [Ets1 Hts2]].
      cbn in Hts2. injection Hts2 as <-.
      constructor.
      + exact (Forall_inv HF d w1 t1 Hud Ew1 Et1).
      + exact (IH (Forall_inv_tail HF) dom' ws1 ts1 H2' Ews1 Ets1).
  Qed.

  Lemma sdvcrc_ret_sort : forall (T : stm2) ty ret t,
    has_sort obj_test Dd [] [(xv, e0)] T (s_ty ty) ->
    ATY T x0 = dl_ok ret -> RPT ret = dl_ok t ->
    has_sort obj_test Dc [] [] t (s_ty ty).
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x ty ret t _ H. cbn in H. discriminate H.
    - intros f args HF ty ret t Hs Hr Ht.
      inversion Hs as [| | |f' args' dom cod Hm HF2 Hd| | | |]; subst.
      rewrite Proofs.delta_inst_valid.ATY_sym in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [ws [Hws Hr1]].
      cbn in Hr1. injection Hr1 as <-.
      rewrite Proofs.delta_inst_valid.RPT_sym in Ht.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [ts [Hts Ht1]].
      cbn in Ht1. injection Ht1 as <-.
      eapply hs_sym.
      + rewrite Hsig. exact Hm.
      + exact (sdvcrc_ret_list args HF dom ws ts HF2 Hws Hts).
      + exact (sdvcrc_decl _ Hd).
    - intros a arg _ ty ret t Hs Hr Ht.
      inversion Hs as [| | | |a' arg' en ty' Hm Harg Hd| | |]; subst.
      cbn [delta_att_y] in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [y [Ey Hr1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hr1.
      unfold talg_att_value in Hr1.
      destruct (talg_gen_mem Att2d Skd (inr (y, a)) (talg_sks JA));
        [|discriminate Hr1].
      injection Hr1 as <-.
      cbn in Ht.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [q [Eq E]].
      injection E as <-.
      apply Proofs.delta_inst_valid.dl_of_option_ok in Eq.
      eapply hs_att.
      + rewrite Hatts. exact Hm.
      + exact (Hrow y en (Hattx arg en y Harg Ey) q Eq).
      + exact (sdvcrc_decl _ Hd).
    - intros k arg _ ty ret t _ H. cbn in H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty ty0 ret t Hs Hr Ht.
      inversion Hs; subst.
      cbn in Hr. injection Hr as <-.
      cbn in Ht. injection Ht as <-.
      eapply hs_obj.
      + rewrite Hjv. eassumption.
      + eassumption.
      + exact (sdvcrc_decl _ ltac:(eassumption)).
  Qed.
End RetSort.

Lemma sdvcrc_pu_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) t ty :
  has_sort obj_test (ic_decls java_tys P) [] [] t (s_ty ty) ->
  Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] t
  = Some (inl ty).
Proof.
  intro H.
  set (J := [] ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
              (Spec.base_sig.sig_sorts
                 (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) [t]).
  unfold Spec.pi_universal.pu_sort_with, Spec.base_decide_sound.sort_of,
    Spec.pi_universal.pu_th_with.
  change (Spec.base_decide_free.kb_syms
            (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)))
    with (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P J)).
  change (Some (inl ty)) with (Some (@Proofs.check_sort_to_sort_of.csso_osw Ty En (s_ty ty))).
  apply (Proofs.check_sort_to_sort_of.csso_complete obj_test V_eq_dec Ty_eq_dec
           En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _
           (ic_decls java_tys P) J).
  - apply Proofs.check_sort_to_sort_of.csso_tbl_inst.
  - exact H.
  - intros [o ty0] Hp. subst J. apply in_or_app. right.
    unfold Spec.pi_universal.pu_term_values. apply filter_In. split.
    + apply in_flat_map. exists t. split; [left; reflexivity|exact Hp].
    + destruct (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ t _ H (o, ty0) Hp)
        as (c & Hc & Hok & Hd).
      unfold Spec.pi_universal.pu_obj_accepted. simpl in Hc, Hok, Hd |- *.
      destruct (mem_dec Ty_eq_dec ty0 _) eqn:Em;
        [|apply Proofs.base_term_type.mem_false in Em; contradiction].
      rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Hok.
      reflexivity.
Qed.

Lemma sdvcr_step_att_c_proof : Proofs.sd_valid_cresp_iface.sdvcr_step_att_c.
Proof.
  unfold Proofs.sd_valid_cresp_iface.sdvcr_step_att_c.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7 JT JA Hgd HJA Hc HD r en att ty v em Hr Hatt Hv Hem
    img ret t Em Eret Et Hv3 a b l rr Ta Tb El Er.
  assert (HT : Spec.base_saturate.saturate_inst En2d Fk2d Gend dJ fuelJ JP
                 = Spec.base_saturate.run_ok JT).
  { exact (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run JP Hgd). }
  assert (HS : Spec.base_saturate.saturate En2d Fk2d Gend dJ fuelJ
                 (inst_sch JP) (inst_collage JP) = Spec.base_saturate.run_ok JT)
    by exact HT.
  assert (Hrt : forall x r, sat_repr JT x = Some r ->
                  talg_nf Fk2d Gend JT r = Some x).
  { intros x r0 Hrep. unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec x (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
  assert (Hgf : forall x q, sat_repr JT x = Some q -> term_objs q = []).
  { intros x q Hq. apply sdvcrc_gf_objs.
    exact (Proofs.delta_inst_valid.sat_repr_gf En2d Fk2d Gend (inst_sch JP) dJ
             fuelJ (inst_collage JP) JT HS x q Hq). }
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_roundtrip Hrt ret t v Et Hv3)
    as Hvr.
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_embed_dc v em Hem) as Hdc.
  assert (Hobjs : forall p, In p (term_objs t) -> In p (term_objs rr)).
  { intros p Hp.
    assert (Hmt : map_trans_term Vd Fk1d Att1d M
                    (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj ret)
                  = Spec.base_translate.tr_ok b).
    { rewrite <- Hvr, Hdc. exact Tb. }
    rewrite (sdvcrc_rpt_objs JT Hgf ret t Et) in Hp.
    exact (sdvcrc_tf_objs _ _ _ b rr Er p (sdvcrc_mt_objs Vd Fk1d Att1d M ret b Hmt p Hp)). }
  assert (HwfJ : Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch JP)).
  { rewrite H3. exact (proj1 (proj2 H1)). }
  assert (Hsort : exists ty', Spec.pi_universal.pu_sort_with java_tys obj_test
            Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP [] t = Some (inl ty')).
  { exists ty.
    apply (sdvcrc_pu_sort java_tys obj_test Vd Tyd En2d Symd Fk2d Att2d Gend Skd
             Objd JP t ty).
    pose proof H1 as (_ & _ & Hts & Hwf).
    pose proof Hwf as (_ & _ & _ & _ & _ & W6 & _).
    assert (Ea : assoc_lookup Att1d att (sch_atts (map_src M)) = Some (en, ty)).
    { unfold atts_from in Hatt. apply in_map_iff in Hatt.
      destruct Hatt as [[a0 [e0' ty0]] [E0 Hp]].
      cbn in E0. injection E0 as <- <-. apply filter_In in Hp as [Hp He].
      cbn in He.
      destruct (En1d e0' en) as [<-|N]; [|discriminate].
      apply (Proofs.base_term_type.maps_to_lookup Att1d).
      exact (Proofs.sd_base.sdb_first_keys_maps_to _ _ _ _ Hp). }
    unfold map_att_img in Em.
    apply (Proofs.base_term_type.lk_some Att1d) in Em.
    apply Proofs.base_term_type.maps_to_in in Em.
    destruct (W6 att img Em) as (en' & ty'' & Hm1 & Hm2 & Hhs).
    pose proof (Proofs.base_term_type.maps_to_lookup Att1d _ _ _ Hm1) as Ea'.
    rewrite Ea in Ea'. injection Ea' as <- <-.
    unfold Spec.base_mapping_check.att_img_has_sort in Hhs.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ Vd Tyd Symd En1d Fk1d Att1d
                En2d Fk2d Att2d Gend Skd Objd M JT JA (sdo_delta o) r en HD) Hr)
      as [_ (en2 & x & Hen2 & Hx & ErR)].
    subst r.
    unfold map_en_img in Hen2.
    rewrite (Proofs.base_term_type.maps_to_lookup En1d _ _ _ Hm2) in Hen2.
    injection Hen2 as <-.
    cbn in Eret.
    assert (HS' : Spec.base_saturate.saturate En2d Fk2d Gend dJ fuelJ
                    (map_dst M) (inst_collage JP) = Spec.base_saturate.run_ok JT).
    { rewrite <- H3. exact HS. }
    assert (Hfkstep : forall z e k e1, In z (sat_en En2d JT e) ->
              maps_to (td_fks (Spec.base_mapping_check.dst_decls java_tys M)) k (e, e1) ->
              exists z', sat_fk Fk2d JT k z = Some z' /\ In z' (sat_en En2d JT e1)).
    { intros z e k e1 Hz Hmk.
      apply (Proofs.delta_inst_valid.sat_fk_step En2d Fk2d Gend (map_dst M) dJ
               fuelJ (inst_collage JP) JT HS' z e k e1 Hz).
      rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc.
      exact (Proofs.base_term_type.maps_to_lookup Fk2d _ _ _ Hmk). }
    assert (Hrow : forall y en0, In y (sat_en En2d JT en0) -> forall q,
              sat_repr JT y = Some q ->
              has_sort obj_test (ic_decls java_tys JP) [] [] q (s_en en0)).
    { intros y en0 Hy q Hq.
      destruct (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate Vd Tyd
                  Symd Fk2d Att2d Gend Skd Objd En2d dJ fuelJ JP JT H5 HT)
        as (Hnd & Hrr & _).
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in
                  En2d JT en0 y) Hy) as [r0 Hrow0].
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row JT y
                    en0 r0 Hnd Hrow0) as E0.
      rewrite E0 in Hq. injection Hq as <-.
      pose proof (Hrr y en0 r0 Hrow0) as Hr0.
      unfold pres_en_term in Hr0.
      exact (Proofs.sd_valid_counit_shape.sdvcc_bridge java_tys obj_test Vd Tyd
               Symd Fk2d Att2d En2d Gend Skd Objd JP _ (inr en0) HwfJ H4 Hr0). }
    exact (sdvcrc_ret_sort (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) Fk2d Att2d En2d Skd obj_test (Spec.base_mapping_check.dst_decls java_tys M)
             (ic_decls java_tys JP) JT JA (ai_var img) (ai_en img) x
             ltac:(unfold ic_decls, Spec.base_mapping_check.dst_decls, Spec.base_schema_check.sch_decls; cbn; rewrite H3; reflexivity)
             ltac:(unfold ic_decls, Spec.base_mapping_check.dst_decls, Spec.base_schema_check.sch_decls; cbn; reflexivity)
             ltac:(unfold ic_decls, Spec.base_mapping_check.dst_decls, Spec.base_schema_check.sch_decls; cbn; rewrite H3; reflexivity)
             ltac:(unfold ic_decls, Spec.base_mapping_check.dst_decls, Spec.base_schema_check.sch_decls; cbn; rewrite H3; reflexivity)
             (fun arg e' y Hs Hx' =>
                Proofs.sd_univ_gap_sdus_att.sdua_attx_row
                  (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) En2d Fk2d obj_test
                  (Spec.base_mapping_check.dst_decls java_tys M) JT (ai_var img) (ai_en img) x Hx
                  Hfkstep arg e' y Hs Hx')
             Hrow (ai_term img) ty ret t Hhs Eret Et). }
  destruct Hsort as [ty' Hsort].
  destruct (Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dJ fuelJ dv d fuel M JP JT JA o t ty' v
              H1 (conj H3 H4) H5 HT HJA Hc Hsort Hv3)
    as (u & w & Hu & Hw & Heq).
  rewrite Hdc in Hu.
  rewrite Hu in Tb. injection Tb as <-.
  rewrite Hw in Er. injection Er as <-.
  eapply (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
            V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
            Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP [] [] [w; t] [l; w]).
  - unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values.
    intros p Hp. apply in_app_or in Hp. apply in_or_app.
    destruct Hp as [Hp|Hp]; [contradiction|right].
    apply filter_In in Hp as [Hp Hacc]. apply filter_In. split; [|exact Hacc].
    cbn [flat_map] in Hp |- *. rewrite !in_app_iff in Hp |- .
    destruct Hp as [Hp|[Hp|Hp]].
    + apply in_or_app; right; apply in_or_app; left; exact Hp.
    + apply in_or_app; right; apply in_or_app; left; exact (Hobjs p Hp).
    + contradiction.
  - eapply Spec.base_decide_sound.pv_symm. exact Heq.
Qed.

Print Assumptions sdvcr_step_att_c_proof.
