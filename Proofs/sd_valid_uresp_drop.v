(* Piece sd-valid: proof of the step
   Proofs.sd_valid_uresp_iface.sdvur_step_drop.

   Idea. Both theories are pu_th_with P [] ts for term lists ts = u::v::ms
   (big) and [u;v] (small), i.e. the collage theory of P's collage with
   the lists D1 and D2 of accepted values declared. The values D1 holds
   are values of P's own equations or are in D2 (the hypothesis, plus
   pu_term_values (u::v::ms) = pu_term_values [u;v] ++ pu_term_values ms).
   So every symbol of the big theory is a symbol of the small one with
   the same sort, and every equation of the big theory is an equation of
   the small one or an equation  o = o  of a value o that has a sort in
   the small theory (pv_refl). Hence provable big -> provable small
   (a copy of pvc_pv_mono whose pv_ax case takes a derivability
   hypothesis instead of membership). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_instance Spec.base_collage Spec.base_saturate_correct
  Spec.base_sig Spec.pi_inst Spec.pi_universal Spec.declare_monotone.
From CqlCoq Require Proofs.sd_valid_uresp_iface
  Proofs.pi_values_complete_lemmas Proofs.sort_with_check_agree.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Default Proof Using "All".

#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments Spec.base_term.h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Drop.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation thy :=
    (Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pa := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation eobjs :=
    (@Proofs.sort_with_check_agree.swc_eq_objs V Ty En Sym Fk Att Gen Sk Obj).

  (* A copy of pvc_pv_mono: pv_ax takes a derivability hypothesis. *)
  Lemma sdvurd_pv_mono (t1 t2 : thy) :
    (forall s, In s (Spec.base_decide_free.kb_tys t1) ->
               In s (Spec.base_decide_free.kb_tys t2)) ->
    (forall h e, lk h (Spec.base_decide_free.kb_syms t1) = Some e ->
                 lk h (Spec.base_decide_free.kb_syms t2) = Some e) ->
    (forall c l r s, In (c, l, r) (Spec.base_decide_free.kb_eqs t1) ->
        Spec.base_decide_sound.ctx_declared t2 c ->
        so t2 c l = Some s -> so t2 c r = Some s -> pv t2 c l r) ->
    forall c (a b : tm), pv t1 c a b -> pv t2 c a b.
  Proof.
    intros HT HL HE.
    assert (HS : forall c (t : tm) s, so t1 c t = Some s -> so t2 c t = Some s).
    { intros c t s E.
      exact (Proofs.pi_values_complete_lemmas.pvc_ks_mono V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
               _ _ HL c t s E). }
    assert (HD : forall c, Spec.base_decide_sound.ctx_declared t1 c ->
                           Spec.base_decide_sound.ctx_declared t2 c).
    { intros c Hc x s Hx. exact (HT s (Hc x s Hx)). }
    intros c a b H.
    induction H as [c t s Hd Hs|c t t' _ IH|c t t' t'' _ IH1 _ IH2
                   |c l r s Hin Hd Hl Hr|c f ts us s Hd _ IH Hl Hr
                   |c a u u' s _ IH Hl Hr|c k u u' s _ IH Hl Hr
                   |gamma theta t t' sigma _ IH Hd Hm|c|c t u ts us _ IH _ IH0]
      using Proofs.pi_values_complete_lemmas.pvc_pv_mut
      with (P0 := fun c ts us _ => pa t2 c ts us).
    - eapply Spec.base_decide_sound.pv_refl; [exact (HD c Hd)|exact (HS _ _ _ Hs)].
    - eapply Spec.base_decide_sound.pv_symm; exact IH.
    - eapply Spec.base_decide_sound.pv_trans; [exact IH1|exact IH2].
    - exact (HE c l r s Hin (HD c Hd) (HS _ _ _ Hl) (HS _ _ _ Hr)).
    - eapply Spec.base_decide_sound.pv_sym;
        [exact (HD c Hd)|exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_att; [exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_fk; [exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_subst; [exact IH|exact (HD _ Hd)|].
      intros x s Hx. apply HS. apply Hm. exact Hx.
    - apply Spec.base_decide_sound.pa_nil.
    - apply Spec.base_decide_sound.pa_cons; [exact IH|exact IH0].
  Qed.

  Lemma sdvurd_pdc_fields (P : IP) (D : list (Obj * Ty)) :
    Spec.base_collage.col_sig (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_sig (Spec.base_collage.inst_collage P) /\
    Spec.base_collage.col_ens (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_ens (Spec.base_collage.inst_collage P) /\
    Spec.base_collage.col_atts (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_atts (Spec.base_collage.inst_collage P) /\
    Spec.base_collage.col_fks (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_fks (Spec.base_collage.inst_collage P) /\
    Spec.base_collage.col_gens (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_gens (Spec.base_collage.inst_collage P) /\
    Spec.base_collage.col_sks (Spec.pi_inst.pi_dec_collage P D)
      = Spec.base_collage.col_sks (Spec.base_collage.inst_collage P).
  Proof.
    destruct D as [|d D]; repeat split; reflexivity.
  Qed.

  Lemma sdvurd_pdc_eq_in (P : IP) (D : list (Obj * Ty))
      (e : Spec.base_collage.col_eq V Ty En Sym Fk Att Gen Sk Obj) :
    In e (Spec.base_collage.col_eqs (Spec.pi_inst.pi_dec_collage P D)) ->
    In e (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)) \/
    exists p, In p D /\
      e = Spec.base_collage.Build_col_eq []
            (Spec.base_term.t_obj (fst p) (snd p))
            (Spec.base_term.t_obj (fst p) (snd p)).
  Proof.
    destruct D as [|d D]; [intro H; left; exact H|].
    unfold Spec.pi_inst.pi_dec_collage, Spec.pi_inst.pi_declare.
    cbn [Spec.base_collage.col_eqs]. intro H. apply in_app_or in H.
    destruct H as [H|H]; [left; exact H|right].
    apply in_map_iff in H. destruct H as (p & <- & Hp).
    exists p. split; [exact Hp|reflexivity].
  Qed.

  Lemma sdvurd_sort_obj (syms : list entry) (o : Obj) (ty : Ty) :
    lk (Spec.base_term.h_obj o ty) syms = Some ([], inl ty) ->
    ks syms [] (Spec.base_term.t_obj o ty) = Some (inl ty).
  Proof.
    intro H. simpl. rewrite H. reflexivity.
  Qed.

  Lemma sdvurd_pdc_mono (P : IP) (D1 D2 : list (Obj * Ty)) :
    (forall p, In p D1 ->
       In p (eobjs (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)))
       \/ In p D2) ->
    forall c (a b : tm),
      pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P D1)) c a b ->
      pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P D2)) c a b.
  Proof.
    intros H.
    pose proof (sdvurd_pdc_fields P D1) as (a1 & b1 & c1 & d1 & e1 & f1).
    pose proof (sdvurd_pdc_fields P D2) as (a2 & b2 & c2 & d2 & e2 & f2).
    assert (Hle := Proofs.pi_values_complete_lemmas.pvc_le_pdc P D2).
    destruct Hle as (_ & _ & _ & _ & _ & _ & Hle).
    assert (Hin2 : forall p, In p (eobjs (Spec.base_collage.col_eqs
                       (Spec.base_collage.inst_collage P))) ->
                     In p (eobjs (Spec.base_collage.col_eqs
                       (Spec.pi_inst.pi_dec_collage P D2)))).
    { intros p Hp. eapply Proofs.pi_values_complete_lemmas.pvc_eobjs_incl;
        [exact Hle|exact Hp]. }
    assert (Hobj : forall p, In p (eobjs (Spec.base_collage.col_eqs
                       (Spec.pi_inst.pi_dec_collage P D1))) ->
                     In p (eobjs (Spec.base_collage.col_eqs
                       (Spec.pi_inst.pi_dec_collage P D2)))).
    { intros p Hp.
      destruct (Proofs.sort_with_check_agree.swc_pdc_eqs_objs P D1 p Hp) as [Hi|Hd].
      - exact (Hin2 p Hi).
      - destruct (H p Hd) as [Hi|Hd2]; [exact (Hin2 p Hi)|].
        exact (Proofs.pi_values_complete_lemmas.pvc_pdc_objs P D2 p Hd2). }
    apply sdvurd_pv_mono.
    - intros s Hs.
      unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb in *.
      cbn [Spec.base_decide_free.kb_tys] in *.
      unfold Spec.base_collage.kb_tys_of in *.
      rewrite a1, b1 in Hs. rewrite a2, b2. exact Hs.
    - intros h e E.
      unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb in *.
      cbn [Spec.base_decide_free.kb_syms] in *.
      assert (Esig : Spec.base_collage.col_sig (Spec.pi_inst.pi_dec_collage P D1)
                     = Spec.base_collage.col_sig (Spec.pi_inst.pi_dec_collage P D2))
        by (rewrite a1, a2; reflexivity).
      assert (Efks : Spec.base_collage.col_fks (Spec.pi_inst.pi_dec_collage P D1)
                     = Spec.base_collage.col_fks (Spec.pi_inst.pi_dec_collage P D2))
        by (rewrite d1, d2; reflexivity).
      assert (Eatts : Spec.base_collage.col_atts (Spec.pi_inst.pi_dec_collage P D1)
                     = Spec.base_collage.col_atts (Spec.pi_inst.pi_dec_collage P D2))
        by (rewrite c1, c2; reflexivity).
      assert (Egens : Spec.base_collage.col_gens (Spec.pi_inst.pi_dec_collage P D1)
                     = Spec.base_collage.col_gens (Spec.pi_inst.pi_dec_collage P D2))
        by (rewrite e1, e2; reflexivity).
      assert (Esks : Spec.base_collage.col_sks (Spec.pi_inst.pi_dec_collage P D1)
                     = Spec.base_collage.col_sks (Spec.pi_inst.pi_dec_collage P D2))
        by (rewrite f1, f2; reflexivity).
      destruct h as [f|k|a|g|k|o ty].
      + rewrite Proofs.sort_with_check_agree.swc_lk_sym in E |- *. rewrite <- Esig. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_fk in E |- *. rewrite <- Efks. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_att in E |- *. rewrite <- Eatts. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_gen in E |- *. rewrite <- Egens. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_sk in E |- *. rewrite <- Esks. exact E.
      + apply Proofs.sort_with_check_agree.swc_lk_obj in E. destruct E as [-> Hin].
        apply Proofs.pi_values_complete_lemmas.pvc_lk_obj_found. exact (Hobj _ Hin).
    - intros c l r s Hin Hd Hl Hr.
      unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb in Hin.
      cbn [Spec.base_decide_free.kb_eqs] in Hin.
      apply in_map_iff in Hin. destruct Hin as (e & Heq & He).
      destruct (sdvurd_pdc_eq_in P D1 e He) as [Hi|(p & Hp & ->)].
      + eapply Spec.base_decide_sound.pv_ax; [|exact Hd|exact Hl|exact Hr].
        unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb.
        cbn [Spec.base_decide_free.kb_eqs]. rewrite <- Heq.
        apply in_map. exact (Hle e Hi).
      + unfold Spec.base_collage.col_eq_to_kb in Heq. cbn in Heq.
        injection Heq as <- <- <-.
        destruct p as [o ty]. cbn.
        assert (Hlk : lk (Spec.base_term.h_obj o ty)
                  (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P D2))
                  = Some ([], inl ty)).
        { apply Proofs.pi_values_complete_lemmas.pvc_lk_obj_found.
          apply Hobj. exact (Proofs.pi_values_complete_lemmas.pvc_pdc_objs P D1 _ Hp). }
        eapply Spec.base_decide_sound.pv_refl; [intros x s' Hx; destruct Hx|].
        exact (sdvurd_sort_obj _ o ty Hlk).
  Qed.

End Drop.

Lemma sdvurd_values_app {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (sorts : list Ty)
    (ts us : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts (ts ++ us)
  = Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts ts
    ++ Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts us.
Proof.
  unfold Spec.pi_universal.pu_term_values.
  rewrite flat_map_app, filter_app. reflexivity.
Qed.

Lemma sdvur_step_drop_proof : Proofs.sd_valid_uresp_iface.sdvur_step_drop.
Proof.
  unfold Proofs.sd_valid_uresp_iface.sdvur_step_drop.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test Vd Tyd Symd Fkd
    Attd Gend Skd Objd End P u v ms Hcov Hpv.
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in *.
  eapply (sdvurd_pdc_mono Vd Tyd End Symd Fkd Attd Gend Skd Objd P); [|exact Hpv].
  intros p Hp.
  rewrite app_nil_l in Hp.
  change (u :: v :: ms) with ([u; v] ++ ms) in Hp.
  rewrite sdvurd_values_app in Hp.
  rewrite app_nil_l.
  apply in_app_or in Hp. destruct Hp as [Hp|Hp]; [right; exact Hp|].
  assert (Hp' : In p (Spec.declare_monotone.dm_declared java_tys obj_test Tyd P [] ms))
    by exact Hp.
  destruct (Hcov p Hp') as [Hc|Hc]; [left; exact Hc|right; exact Hc].
Qed.

Print Assumptions sdvur_step_drop_proof.
