(* Bridges from the wide facts (pi_fk_sound_wide, lit_provable with
   lit_ok) to the reading of pi_universal_nodup (pic_eq), row
   pi-universal-nodup.

   Proved here (all Qed, closed under the global context):
     - pwb_lit_pic: lit_provable over I's collage theory with lit_ok of
       I's schema, empty context, gives pic_eq.  No setting needed.
     - pwb_pic_lit: the converse (pic_eq gives lit_provable).
     - pwb_val_same: pfsw_val_same IP a b -> pun_val_same IP a b.
     - schs_of_fk_wide: the wide analogue of
       Proofs.pi_universal_nodup_evalsound.schs_of_fk
       (pi_fk_sound_wide -> schs_ok), under pu_setting_pi, NoDup of
       both entity lists and inst_sch JP = map_dst M.
     - schs_ok_wide: schs_ok with no fk hypothesis (from
       pi_fk_sound_wide_proof).
     - pun_eval_sound_wide: Proofs.pi_universal_nodup_evalsound.pun_eval_sound
       with the hypothesis Spec.pi_fk_sound.pi_fk_sound removed (same
       other hypotheses, same conclusion). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_fk_sound_wide Spec.pi_universal_nodup
  Spec.pi_inst_complete Spec.sigma_pointwise Spec.pi_universal
  Proofs.pi_fk_sound_wide Proofs.lit_bridge Proofs.lit_bridge_b2
  Proofs.pi_universal_nodup_evalsound.
Set Warnings "-register-all".

Section Bridge.
  Context {V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).

  Local Notation LITP u v :=
    (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
       (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
       [] u v).

  Local Notation PIC u v :=
    (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u v).

  (* lit_provable (wide) gives pic_eq: lit_bridge_pu_eq turns it into
     pu_eq_with at a list js of lit_ok values, and lit_ok is
     pu_obj_accepted at the sorts of I's collage (lb_lit_ok_acc). *)
  Lemma pwb_lit_pic (u v : tmI) : LITP u v -> PIC u v.
  Proof.
    intro H.
    destruct (proj1 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En1 Sym Fk1 Att1
                       Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                       En1_eq_dec IP u v) H) as (js & HF & Hp).
    exists js. split; [|exact Hp].
    intros p Hin.
    apply (proj1 (Proofs.lit_bridge_b2.lb_lit_ok_acc java_tys obj_test Ty_eq_dec IP p)).
    rewrite Forall_forall in HF. exact (HF p Hin).
  Qed.

  (* The converse: pic_eq gives lit_provable. *)
  Lemma pwb_pic_lit (u v : tmI) : PIC u v -> LITP u v.
  Proof.
    intros (js & HA & Hp).
    apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En1 Sym Fk1 Att1
                    Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                    En1_eq_dec IP u v)).
    exists js. split; [|exact Hp].
    apply Forall_forall. intros p Hin.
    apply (proj2 (Proofs.lit_bridge_b2.lb_lit_ok_acc java_tys obj_test Ty_eq_dec IP p)).
    exact (HA p Hin).
  Qed.

  (* The wide "same value" gives pi_universal_nodup's. *)
  Lemma pwb_val_same (a b : Spec.pi_universal.pu_val En2 tmI) :
    Spec.pi_fk_sound_wide.pfsw_val_same java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      IP a b ->
    Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      IP a b.
  Proof.
    destruct a as [r|u]; destruct b as [r'|u']; cbn; try tauto.
    apply pwb_lit_pic.
  Qed.

End Bridge.

Section Evalsound.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.

  Local Notation SCHS :=
    (Proofs.pi_universal_nodup_evalsound.schs_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP).

  Section Setting.
    Variable cls_enum : Cls -> option (list Obj).
    Variable fk_var : V.
    Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
    Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
    Variables fuel size : nat.
    Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
    Hypothesis Hset : Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fk_var dI dY fuel size M IP o.
    Hypothesis Hsrc : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
    Hypothesis Hdst : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
    Hypothesis HJ : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M.

    (* The wide analogue of evalsound's schs_of_fk. *)
    Lemma schs_of_fk_wide : Spec.pi_fk_sound_wide.pi_fk_sound_wide -> SCHS.
    Proof.
      intros Hfk e j al He Hr. rewrite HJ in He.
      destruct (Hfk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
                  cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  fk_var dI dY fuel size M IP o _ j al e Hset Hsrc Hdst Hr He eq_refl)
        as (a & b & E1 & E2 & S).
      exists a, b. split; [exact E1|]. split; [exact E2|].
      exact (pwb_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP a b S).
    Qed.

    (* schs_ok with nothing assumed beyond the setting. *)
    Lemma schs_ok_wide : SCHS.
    Proof.
      exact (schs_of_fk_wide Proofs.pi_fk_sound_wide.pi_fk_sound_wide_proof).
    Qed.
  End Setting.

  Local Notation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).

  (* pun_eval_sound of evalsound, with no pi_fk_sound hypothesis. *)
  Theorem pun_eval_sound_wide
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ (term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (DJ : list (Obj * Ty))
      (cls_enum : Cls -> option (list Obj)) (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj) :
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DO ->
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
    forall (u v : tmJ),
      DJ = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
             (Spec.base_sig.sig_sorts
                (Spec.base_collage.col_sig (Spec.base_collage.inst_collage JP))) [u; v] ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v ->
    exists a b,
      Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
        o h u = Spec.pi_universal.pu_ok a
      /\ Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
        o h v = Spec.pi_universal.pu_ok b
      /\ Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          IP a b.
  Proof.
    intros Hset Hsrc Hdst HsJ Hhom u v HD H.
    destruct HsJ as (HJ & HwfJ & _).
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in H.
    rewrite app_nil_l, <- HD in H.
    pose proof (Proofs.pi_universal_nodup_evalsound.eval_sound_conditional _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h DJ) as ESC.
    assert (Hg : Proofs.pi_universal_nodup_evalsound.h_gens_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj En2_eq_dec GenJ_eq_dec o JP h DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.gens_of_hom; eassumption).
    assert (Hk : Proofs.pi_universal_nodup_evalsound.h_sks_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                   Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                   SkJ_eq_dec Obj_eq_dec IP JP h DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.sks_of_hom; eassumption).
    assert (Ho : Proofs.pi_universal_nodup_evalsound.objs_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test Ty_eq_dec IP JP DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.objs_of_setting; eassumption).
    assert (Hy : Proofs.pi_universal_nodup_evalsound.syms_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj Sym_eq_dec IP JP DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.syms_of_setting; eassumption).
    assert (Hf : Proofs.pi_universal_nodup_evalsound.fks_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj En2_eq_dec Fk2_eq_dec o JP DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.fks_of_setting; eassumption).
    assert (Ha : Proofs.pi_universal_nodup_evalsound.atts_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                   Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.atts_of_setting; eassumption).
    assert (Hi := Proofs.pi_universal_nodup_evalsound.ieqs_of_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h Hhom).
    assert (Hs : SCHS) by (eapply schs_ok_wide; eassumption).
    assert (P1 := Proofs.pi_universal_nodup_evalsound.part1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h DJ Hg Hk Ho Hy Hf Ha).
    assert (Ht : Proofs.pi_universal_nodup_evalsound.tss_ok V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                   Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                   Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                   IP o JP h DJ)
      by (eapply Proofs.pi_universal_nodup_evalsound.tss_of_setting; eassumption).
    exact (ESC Hg Hk Ho Hy Hf Ha Hi Hs Ht u v H).
  Qed.

End Evalsound.

Print Assumptions pwb_lit_pic.
Print Assumptions pwb_pic_lit.
Print Assumptions pwb_val_same.
Print Assumptions schs_of_fk_wide.
Print Assumptions schs_ok_wide.
Print Assumptions pun_eval_sound_wide.
