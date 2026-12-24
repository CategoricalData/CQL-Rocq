(* dpf-l-transfer, reduction: the obligations of
   Proofs/dpf_l_transfer_defs.v imply Spec.dpf_l_transfer.dpf_l_transfer
   (theorem dlt_reduce). Uses SOUND and model_subst of
   Proofs/dpf_l_transfer_model.v. Discharged here, not left open:
   eqD symmetric and transitive, Rel_refl, SYMC (from TOT), SUBST
   (model_subst), the equations o = o of the declared values (from TOT),
   the split of y(t)'s equations into typeside / schema / declared, and
   the final assembly (SOUND at the empty context plus FS on g and s).
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_sound.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_free
  Spec.base_collage Spec.base_schema Spec.base_typeside Spec.base_mapping
  Spec.base_saturate Spec.base_saturate_correct Spec.base_talg
  Spec.delta_inst Spec.pi_inst Spec.pi_repr Spec.pi_universal
  Spec.delta_pres_decider_faithful Spec.dpf_l_transfer.
From CqlCoq Require Import Proofs.dpf_l_transfer_model Proofs.dpf_l_transfer_defs.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* dm_interp is Proofs/dpf_l_transfer_model.v's interp (convertible). *)
Lemma dm_interp_sym {V Ty Sym Fk Att Gen Sk Obj FkD AttD GenD SkD : Type}
    (FK : Fk -> nat -> option nat) (GE : Gen -> option nat)
    (SKV : Sk -> option (nat + term V Ty Sym FkD AttD GenD SkD Obj))
    (AT : Att -> nat -> term V Ty Sym FkD AttD GenD SkD Obj) E f
    (l : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  dm_interp FK GE SKV AT E (t_sym f l) =
  match interps FK GE SKV AT E l with
  | Some r => Some (inr (t_sym f r)) | None => None end.
Proof. exact (interp_sym FK GE SKV AT E f l). Qed.

Section Reduce.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable fk_var : V.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj.
  Variable YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  Local Abbreviation tm1 :=
    (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation Yth := (Spec.dpf_l_transfer.dlt_Yth java_tys obj_test
                               Ty_eq_dec M t).

  Variable HTOT : dlt_h_TOT java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Variable HAXts : dlt_h_AX_ts java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Variable HAXobs : dlt_h_AX_obs java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Variable HAXent : dlt_h_AX_ent java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Variable HFSen : dlt_h_FS_en java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Variable HFSty : dlt_h_FS_ty java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.

  Local Abbreviation eqD := (dlt_eqD java_tys obj_test V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec M t DO).
  Local Abbreviation valid := (dlt_valid java_tys obj_test V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
     Obj_eq_dec M t YT DO).

  Lemma r_symm g s a b : eqD g s a b -> eqD g s b a.
  Proof. intro H. apply pv_symm, H. Qed.

  Lemma r_trans g s a b d : eqD g s a b -> eqD g s b d -> eqD g s a d.
  Proof. intros H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma r_refl g s srt w : valid g s srt w -> Rel (eqD g s) w w.
  Proof.
    destruct srt as [ty|en], w as [x|a]; unfold dlt_valid, Rel; intro H;
      try contradiction; [|reflexivity].
    eapply pv_refl; [intros x0 s0 []| exact H].
  Qed.

  Lemma r_symc g s g' s' : dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s' ->
    forall c f ts us srt E as1 as2,
      dlt_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Obj_eq_dec M t YT DO
        g s c E ->
      dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t g' s' c (t_sym f ts) = Some srt ->
      dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t g' s' c (t_sym f us) = Some srt ->
      interps (dlt_FK Fk2_eq_dec YT) (dlt_GE Fk2_eq_dec YT) dlt_SKV dlt_AT E ts
        = Some as1 ->
      interps (dlt_FK Fk2_eq_dec YT) (dlt_GE Fk2_eq_dec YT) dlt_SKV dlt_AT E us
        = Some as2 ->
      Forall2 (eqD g s) as1 as2 -> eqD g s (t_sym f as1) (t_sym f as2).
  Proof.
    intros Hrun c f ts us srt E as1 as2 HE H1 H2 Ea Eb HF.
    destruct (HTOT g s g' s' Hrun c _ srt E HE H1) as [w1 [Hw1 Hv1]].
    destruct (HTOT g s g' s' Hrun c _ srt E HE H2) as [w2 [Hw2 Hv2]].
    unfold dlt_I in Hw1, Hw2.
    rewrite dm_interp_sym, Ea in Hw1. rewrite dm_interp_sym, Eb in Hw2.
    injection Hw1 as <-. injection Hw2 as <-.
    destruct srt as [ty|en]; unfold dlt_valid in Hv1, Hv2; [|contradiction].
    unfold dlt_eqD.
    eapply pv_sym with (s := inl ty); [intros x0 s0 []| | exact Hv1 | exact Hv2].
    clear -HF. induction HF; constructor; assumption.
  Qed.

  Lemma r_same g s g' s' : dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s' ->
    forall c l srt E,
      dlt_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Obj_eq_dec M t YT DO
        g s c E ->
      dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t g' s' c l = Some srt ->
      dlt_relT java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t YT DO
        g s E l l.
  Proof.
    intros Hrun c l srt E HE H1.
    destruct (HTOT g s g' s' Hrun c l srt E HE H1) as [w [Hw Hv]].
    exists w, w. split; [exact Hw|]. split; [exact Hw|].
    exact (r_refl g s srt w Hv).
  Qed.

  Lemma r_ax g s g' s' : dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s' ->
    forall c l r srt,
      In (c, l, r) (Spec.base_decide_free.kb_eqs (Yth g' s')) ->
      ctx_declared (Yth g' s') c ->
      dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t g' s' c l = Some srt ->
      dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t g' s' c r = Some srt ->
      forall E,
      dlt_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Obj_eq_dec M t YT DO
        g s c E ->
      dlt_relT java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t YT DO
        g s E l r.
  Proof.
    intros Hrun c l r srt Hin Hd H1 H2 E HE.
    unfold Spec.dpf_l_transfer.dlt_Yth, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb in Hin.
    cbn [Spec.base_decide_free.kb_eqs] in Hin.
    apply in_map_iff in Hin. destruct Hin as [e [He Hin]].
    unfold Spec.base_collage.col_eq_to_kb in He.
    injection He as Hc Hl Hr. subst c l r.
    unfold Spec.pi_inst.pi_declare in Hin.
    cbn [Spec.base_collage.col_eqs] in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - unfold Spec.dpf_l_transfer.dlt_Yc, Spec.base_collage.inst_collage,
        Spec.pi_repr.repr_pres, Spec.base_collage.sch_collage in Hin.
      cbn [Spec.base_collage.col_eqs Spec.base_instance.inst_eqs
           Spec.base_instance.inst_sch map] in Hin.
      rewrite app_nil_r in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      + destruct srt as [ty|en].
        * exact (HAXobs g s g' s' Hrun e ty Hin Hd H1 H2 E HE).
        * exact (HAXent g s g' s' Hrun e en Hin Hd H1 H2 E HE).
      + exact (HAXts g s g' s' Hrun e srt Hin Hd H1 H2 E HE).
    - apply in_map_iff in Hin. destruct Hin as [p [<- _]].
      exact (r_same g s g' s' Hrun _ _ srt E HE H1).
  Qed.

  Lemma dlt_reduce_at : Spec.dpf_l_transfer.dlt_transfer_at java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
  Proof.
    intros g s g' s' Hset HdY Hq Hg Hs Hp.
    assert (Hrun : dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s')
      by exact (conj Hset (conj HdY (conj Hq (conj Hg Hs)))).
    set (E0 := fun _ : V => @inl nat tm1 0).
    assert (HE0 : dlt_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Obj_eq_dec
        M t YT DO g s [] E0).
    { intros x srt H. discriminate H. }
    pose proof (SOUND V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      En2_eq_dec (Yth g' s')
      (dlt_FK Fk2_eq_dec YT) (dlt_GE Fk2_eq_dec YT) dlt_SKV dlt_AT
      (eqD g s) (r_symm g s) (r_trans g s) (valid g s) (r_refl g s)
      (HTOT g s g' s' Hrun) (r_ax g s g' s' Hrun) (r_symc g s g' s' Hrun)
      (model_subst V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
         En2_eq_dec (Yth g' s')
         (dlt_FK Fk2_eq_dec YT) (dlt_GE Fk2_eq_dec YT) dlt_SKV dlt_AT)
      [] g' s' Hp E0 HE0) as HS.
    destruct HS as [w [w' [Hw [Hw' HR]]]].
    destruct Hq as [_ [sD [Hsg Hss]]].
    unfold Spec.pi_universal.pu_eq_with.
    destruct sD as [ty|en1].
    - destruct (HFSty g s g' s' Hrun g g' ty E0 (or_introl (conj eq_refl eq_refl)) Hsg)
        as [a [Ha Hga]].
      destruct (HFSty g s g' s' Hrun s s' ty E0 (or_intror (conj eq_refl eq_refl)) Hss)
        as [b [Hb Hsb]].
      pose proof (eq_trans (eq_sym Hw) Ha) as Ew. injection Ew as ->.
      pose proof (eq_trans (eq_sym Hw') Hb) as Ew'. injection Ew' as ->.
      unfold Rel in HR.
      unfold dlt_eqD, dlt_DT in Hga, Hsb, HR.
      eapply pv_trans; [exact Hga|].
      eapply pv_trans; [exact HR|]. apply pv_symm, Hsb.
    - destruct (HFSen g s g' s' Hrun g g' en1 E0 (or_introl (conj eq_refl eq_refl)) Hsg)
        as [x [Ha Hga]].
      destruct (HFSen g s g' s' Hrun s s' en1 E0 (or_intror (conj eq_refl eq_refl)) Hss)
        as [x' [Hb Hsb]].
      pose proof (eq_trans (eq_sym Hw) Ha) as Ew. injection Ew as ->.
      pose proof (eq_trans (eq_sym Hw') Hb) as Ew'. injection Ew' as ->.
      unfold Rel in HR. subst x'.
      unfold dlt_eqD, dlt_DT in Hga, Hsb.
      eapply pv_trans; [exact Hga|]. apply pv_symm, Hsb.
  Qed.
End Reduce.

Theorem dlt_reduce :
  dlt_h_TOT_all -> dlt_h_AX_ts_all -> dlt_h_AX_obs_all -> dlt_h_AX_ent_all ->
  dlt_h_FS_en_all -> dlt_h_FS_ty_all -> Spec.dpf_l_transfer.dpf_l_transfer.
Proof.
  unfold dlt_h_TOT_all, dlt_h_AX_ts_all, dlt_h_AX_obs_all, dlt_h_AX_ent_all,
    dlt_h_FS_en_all, dlt_h_FS_ty_all, dlt_all.
  intros H1 H2 H3 H4 H5 H6. unfold Spec.dpf_l_transfer.dpf_l_transfer. intros.
  apply dlt_reduce_at; [apply H1 | apply H2 | apply H3 | apply H4 | apply H5 | apply H6].
Qed.

Print Assumptions dlt_reduce.
