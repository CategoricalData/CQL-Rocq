(* Proofs for pi-universal-nodup, step pun_step_nat_Ttm.
   Route: part1 of Proofs.pi_universal_nodup_evalsound (sort preservation
   under the setting, as assembled in pun_eval_sound_wide) gives, for a
   closed J-term u of type ty, a value pv_tm w with some accepted list D
   declared and w of sort ty in I's theory with D declared; ev_closed
   turns ev into pu_eval; the declared-list lemma pun_shrink then
   replaces D by the accepted values of w alone, which is pic_sort. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_evalsound
  Proofs.pi_universal_nodup_wide_bridge Proofs.base_inst_model_sound_lookup
  Proofs.declare_monotone Proofs.base_term
  Spec.pi_universal Spec.pi_inst_complete Spec.pi_universal_nodup Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_collage Spec.pi_inst Spec.base_saturate_correct.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden,-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Agree.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Notation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  (* kb_sort in two symbol tables that agree on the heads of w. *)
  Lemma pun_ks_agree (syms1 syms2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    (forall f, SL (h_sym f) syms1 = SL (h_sym f) syms2) ->
    (forall f, SL (h_fk f) syms1 = SL (h_fk f) syms2) ->
    (forall f, SL (h_att f) syms1 = SL (h_att f) syms2) ->
    (forall f, SL (h_gen f) syms1 = SL (h_gen f) syms2) ->
    (forall f, SL (h_sk f) syms1 = SL (h_sk f) syms2) ->
    forall (w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) c s,
      (forall x ty e, In (x, ty) (Spec.base_collage.term_objs w) ->
         SL (h_obj x ty) syms1 = Some e -> SL (h_obj x ty) syms2 = Some e) ->
      KS syms1 c w = Some s -> KS syms2 c w = Some s.
  Proof.
    intros Hs Hf Ha Hg Hk w.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun w => forall c s,
        (forall x ty e, In (x, ty) (Spec.base_collage.term_objs w) ->
           SL (h_obj x ty) syms1 = Some e -> SL (h_obj x ty) syms2 = Some e) ->
        KS syms1 c w = Some s -> KS syms2 c w = Some s) _ _ _ _ _ _ _ w).
    - intros x c s _ H. exact H.
    - intros f args IH c s Ho H.
      apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
      apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) in H.
      destruct H as (ss & E & HF). exists ss. split; [rewrite <- Hs; exact E|].
      clear E.
      induction HF as [|u s0 us ss' Hu HF IHF]; [constructor|].
      inversion IH as [|u0 us0 IHu IHus]; subst.
      constructor.
      + apply (IHu c s0); [|exact Hu].
        intros x ty e Hin. apply Ho. cbn [Spec.base_collage.term_objs]. apply in_or_app. left. exact Hin.
      + apply IHF; [exact IHus|].
        intros x ty e Hin. apply Ho. cbn [Spec.base_collage.term_objs]. apply in_or_app. right. exact Hin.
    - intros a u IH c s Ho H.
      destruct (Proofs.base_inst_model_sound_lookup.ks_att_inv _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ c a u s H)
        as (s0 & E1 & E2).
      eapply Proofs.base_inst_model_sound_lookup.ks_att_intro; [rewrite <- Ha; exact E1|].
      exact (IH c s0 Ho E2).
    - intros k u IH c s Ho H.
      destruct (Proofs.base_inst_model_sound_lookup.ks_fk_inv _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ c k u s H)
        as (s0 & E1 & E2).
      eapply Proofs.base_inst_model_sound_lookup.ks_fk_intro; [rewrite <- Hf; exact E1|].
      exact (IH c s0 Ho E2).
    - intros g c s _ H.
      apply (Proofs.base_inst_model_sound_lookup.ks_gen_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
      apply (Proofs.base_inst_model_sound_lookup.ks_gen_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) in H.
      rewrite <- Hg. exact H.
    - intros g c s _ H.
      apply (Proofs.base_inst_model_sound_lookup.ks_sk_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
      apply (Proofs.base_inst_model_sound_lookup.ks_sk_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) in H.
      rewrite <- Hk. exact H.
    - intros x ty c s Ho H.
      apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
      apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) in H.
      apply (Ho x ty _ (or_introl eq_refl) H).
  Qed.
End Agree.

Section Shrink.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Local Notation IC := (Spec.base_collage.inst_collage IP).
  Local Notation XI D := (Spec.pi_inst.pi_declare IC D).
  Local Notation SOD D := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (XI D))).
  Local Notation ACC D := (forall p, In p D ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) p = true).
  Local Notation TV w := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) [w]).

  Lemma pun_cols_decl_in D p :
    In p D -> In p (Proofs.base_inst_model_sound_lookup.col_objs (XI D)).
  Proof.
    intro H. unfold Proofs.base_inst_model_sound_lookup.col_objs. apply in_flat_map.
    exists (Spec.base_collage.Build_col_eq [] (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))).
    split.
    - cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists p. auto.
    - destruct p. cbn. auto.
  Qed.

  Lemma pun_cols_decl_mono D p :
    In p (Proofs.base_inst_model_sound_lookup.col_objs IC) ->
    In p (Proofs.base_inst_model_sound_lookup.col_objs (XI D)).
  Proof.
    intro H. unfold Proofs.base_inst_model_sound_lookup.col_objs in *.
    apply in_flat_map in H. destruct H as (e & He & Hx).
    apply in_flat_map. exists e. split; [|exact Hx].
    cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs]. apply in_or_app. left. exact He.
  Qed.

  Lemma pun_cols_decl_inv D p :
    In p (Proofs.base_inst_model_sound_lookup.col_objs (XI D)) ->
    In p (Proofs.base_inst_model_sound_lookup.col_objs IC) \/ In p D.
  Proof.
    intro H. unfold Proofs.base_inst_model_sound_lookup.col_objs in H.
    apply in_flat_map in H. destruct H as (e & He & Hx).
    cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs] in He.
    apply in_app_or in He. destruct He as [He|He].
    - left. unfold Proofs.base_inst_model_sound_lookup.col_objs. apply in_flat_map.
      exists e. auto.
    - right. apply in_map_iff in He. destruct He as (q & <- & Hq).
      destruct p as [x ty]. destruct q as [qx qy]. cbn in Hx.
      destruct Hx as [Hx|[Hx|[]]]; inversion Hx; subst; exact Hq.
  Qed.

  (* Declared-list lemma: a sort found with an accepted list D declared
     is found with only the accepted values of the term declared. *)
  Lemma pun_shrink D w c s :
    ACC D -> SOD D c w = Some s -> SOD (TV w) c w = Some s.
  Proof.
    intros HA H. unfold Spec.base_decide_sound.sort_of in *.
    cbn [Spec.base_saturate_correct.col_theory] in *.
    refine (pun_ks_agree V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec En_eq_dec (Spec.base_collage.kb_syms_of (XI D))
              (Spec.base_collage.kb_syms_of (XI (TV w))) _ _ _ _ _ w c s _ H).
    - intro f. rewrite !(Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
    - intro f. rewrite !(Proofs.base_inst_model_sound_lookup.fk_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
    - intro f. rewrite !(Proofs.base_inst_model_sound_lookup.att_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
    - intro f. rewrite !(Proofs.base_inst_model_sound_lookup.gen_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
    - intro f. rewrite !(Proofs.base_inst_model_sound_lookup.sk_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
    - intros x ty e Hin He.
      destruct (Proofs.base_inst_model_sound_lookup.obj_lk_some _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ x ty e He)
        as [-> Hin2].
      apply (Proofs.base_inst_model_sound_lookup.obj_lk_in _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
      destruct (pun_cols_decl_inv D (x, ty) Hin2) as [H1|H1].
      + exact (pun_cols_decl_mono _ _ H1).
      + apply pun_cols_decl_in.
        unfold Spec.pi_universal.pu_term_values. apply filter_In. split.
        * cbn [flat_map]. rewrite app_nil_r. exact Hin.
        * exact (HA _ H1).
  Qed.

  Lemma pun_pic_sort_of D w ty :
    ACC D -> SOD D [] w = Some (inl ty) ->
    Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IP w = Some (inl ty).
  Proof.
    intros HA H.
    unfold Spec.pi_inst_complete.pic_sort, Spec.pi_universal.pu_sort_with,
      Spec.pi_universal.pu_th_with.
    rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof.
    exact (pun_shrink D w [] _ HA H).
  Qed.
End Shrink.

Lemma pun_step_nat_Ttm_proof : Proofs.pi_universal_nodup_iface.pun_step_nat_Ttm.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h u ty
    Henum Hset Hsrc Hdst HsJ Hhom Hsort.
  destruct HsJ as (HJ & HwfJ & _).
  unfold Spec.pi_universal.pu_sort_with, Spec.pi_universal.pu_th_with in Hsort.
  rewrite app_nil_l in Hsort.
  remember (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
              (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage JP))) [u])
    as DL eqn:HD.
  assert (Hg : Proofs.pi_universal_nodup_evalsound.h_gens_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj En2_eq_dec GenJ_eq_dec o JP h DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.gens_of_hom; eassumption).
  assert (Hk : Proofs.pi_universal_nodup_evalsound.h_sks_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                 SkJ_eq_dec Obj_eq_dec IP JP h DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.sks_of_hom; eassumption).
  assert (Ho : Proofs.pi_universal_nodup_evalsound.objs_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test Ty_eq_dec IP JP DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.objs_of_setting; eassumption).
  assert (Hy : Proofs.pi_universal_nodup_evalsound.syms_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj Sym_eq_dec IP JP DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.syms_of_setting; eassumption).
  assert (Hf : Proofs.pi_universal_nodup_evalsound.fks_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj En2_eq_dec Fk2_eq_dec o JP DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.fks_of_setting; eassumption).
  assert (Ha : Proofs.pi_universal_nodup_evalsound.atts_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                 Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP DL)
    by (eapply Proofs.pi_universal_nodup_evalsound.atts_of_setting; eassumption).
  pose proof (Proofs.pi_universal_nodup_evalsound.part1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h DL Hg Hk Ho Hy Hf Ha) as P1.
  set (rho := fun x : V => Spec.pi_universal.pv_tm (En2 := En2)
        (Spec.base_term.t_var (Sym := Sym) (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) (Obj := Obj) (Ty := Ty) x)).
  destruct (P1 [] u (inl ty) rho rho (fun x s H => match H with end) Hsort
               (Proofs.pi_universal_nodup_evalsound.vs_nil _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP DL rho rho))
    as (a & b & Ea & Eb & Hsame).
  destruct a as [r|w]; destruct b as [r'|w']; try (cbn in Hsame; contradiction).
  destruct Hsame as (D & HA & Hw & _).
  exists w. split.
  - refine (Proofs.pi_universal_nodup_evalsound.ev_closed _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec o JP h DL u _ rho _ Ea).
    rewrite Hsort. discriminate.
  - eapply pun_pic_sort_of; eassumption.
Qed.

Print Assumptions pun_step_nat_Ttm_proof.
