(* c4_rename_pv of Proofs/eval_id_law_c4.v: up ((@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj)) keeps provability,
   by mutual induction on provable / provable_args. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_talg Spec.eval_id_law.
From CqlCoq Require Spec.base_decide_sound Spec.eval_coeval_pres.
From CqlCoq Require Import Proofs.base_term Proofs.eval_id_law_c4.
From CqlCoq Require Spec.rel_delta_eq_eval Proofs.rel_delta_eq_eval_cv_sh_iface.

Set Warnings "-register-all".

Scheme erp_pv_mut := Induction for Spec.base_decide_sound.provable Sort Prop
  with erp_pa_mut := Induction for Spec.base_decide_sound.provable_args Sort Prop.

Section Rn.
  Context {V Ty Sym Fk Att En Sk Att2 Obj En2 : Type}.

  Local Abbreviation ttm := (term V Ty Sym Empty_set Empty_set Empty_set
                           (talg_gen Sk Att2) Obj).
  Local Abbreviation up := (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj).

  Lemma erp_up_sym : forall f (args : list ttm),
    up (t_sym V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj f args)
    = t_sym V Ty Sym Fk Att _ _ Obj f (map up args).
  Proof.
    intros f args. unfold Spec.rel_delta_eq_eval.rde_up.
    cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
  Qed.

  Lemma erp_subst_sym : forall (sigma : V -> ttm) f (args : list ttm),
    Spec.base_decide_sound.tm_subst sigma
      (t_sym V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj f args)
    = t_sym V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj f
        (map (Spec.base_decide_sound.tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [Spec.base_decide_sound.tm_subst]. f_equal.
  Qed.

  Lemma erp_subst_sym2 : forall (sigma : V -> term V Ty Sym Fk Att
        (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj) f args,
    Spec.base_decide_sound.tm_subst sigma
      (t_sym V Ty Sym Fk Att _ _ Obj f args)
    = t_sym V Ty Sym Fk Att _ _ Obj f
        (map (Spec.base_decide_sound.tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [Spec.base_decide_sound.tm_subst]. f_equal.
  Qed.

  Lemma erp_up_subst : forall (sigma : V -> ttm) (t : ttm),
    up (Spec.base_decide_sound.tm_subst sigma t)
    = Spec.base_decide_sound.tm_subst (fun x => up (sigma x)) (up t).
  Proof.
    intros sigma.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      (talg_gen Sk Att2) Obj _ _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. rewrite erp_subst_sym, !erp_up_sym, erp_subst_sym2.
      f_equal. induction HF as [|u l Hu HF IH]; cbn [map].
      + reflexivity.
      + f_equal; [exact Hu | exact IH].
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma erp_lookup : forall (Vd : forall x y : V, {x = y} + {x <> y}) x
      (c : dp_ctx V Ty Empty_set),
    ctx_lookup V Ty En Vd x (c4_ctx_up c)
    = option_map c4_srt_up (ctx_lookup V Ty Empty_set Vd x c).
  Proof.
    intros Vd x c. induction c as [|[y s] c IH]; cbn.
    - reflexivity.
    - destruct (Vd x y); [reflexivity | exact IH].
  Qed.
End Rn.

Lemma erp_decl {V Ty Sym Fk Att En Sk Att2 Obj En2 : Type}
    (thA : kb_theory V Ty Empty_set Sym Empty_set Empty_set Empty_set
             (talg_gen Sk Att2) Obj)
    (thP : kb_theory V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
             (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj) c :
  (forall s, In s (kb_tys thA) -> In (c4_srt_up s) (kb_tys thP)) ->
  Spec.base_decide_sound.ctx_declared thA c ->
  Spec.base_decide_sound.ctx_declared thP (c4_ctx_up c).
Proof.
  intros H2 Hd x s Hin. unfold c4_ctx_up in Hin.
  apply in_map_iff in Hin as [[y s0] [E Hin]]. cbn in E.
  injection E as <- <-. apply H2. exact (Hd _ _ Hin).
Qed.


Lemma rdec_sh_rename_pv_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_rename_pv.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_rename_pv.
  intros V Ty Sym Fk Att En Sk Att2 Obj En2 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec thA thP.
  cbv zeta. intros H1 H2 H3 c t t' Hp.
  induction Hp as
    [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
    | c l r s Hin Hd Hl Hr | c f ts us s Hd _ IH Hl Hr
    | c a u u' s _ IH Hl Hr | c k u u' s _ IH Hl Hr
    | gamma theta t t' sigma _ IH Hd Hm | c | c t u ts us _ IH _ IH0]
    using erp_pv_mut with
      (P0 := fun c ts us _ =>
        Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec
          (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
          (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
             Att2_eq_dec)
          Obj_eq_dec En_eq_dec thP (c4_ctx_up c) (map (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj) ts)
          (map (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj) us)).
  all: try (apply Spec.base_decide_sound.pa_nil).
  all: try (cbn [map]; apply Spec.base_decide_sound.pa_cons; assumption).
  all: try (match goal with a : Empty_set |- _ => destruct a end).
  all: try (apply Spec.base_decide_sound.pv_symm; assumption).
  all: try (eapply Spec.base_decide_sound.pv_trans; eassumption).
  - (* refl *)
    eapply Spec.base_decide_sound.pv_refl;
      [ exact (erp_decl _ _ _ H2 Hd) | exact (H1 _ _ _ Hs) ].
  - (* ax *)
    exact (H3 c l r s Hin Hd Hl Hr).
  - (* sym *)
    rewrite !erp_up_sym.
    eapply Spec.base_decide_sound.pv_sym;
      [ exact (erp_decl _ _ _ H2 Hd) | exact IH
      | rewrite <- erp_up_sym; exact (H1 _ _ _ Hl)
      | rewrite <- erp_up_sym; exact (H1 _ _ _ Hr) ].
  - (* subst *)
    rewrite !erp_up_subst.
    eapply Spec.base_decide_sound.pv_subst;
      [ exact IH | exact (erp_decl _ _ _ H2 Hd) | ].
    intros x s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
    cbn [kb_sort] in Hs. rewrite erp_lookup in Hs.
    destruct (ctx_lookup V Ty Empty_set V_eq_dec x theta) as [s1|] eqn:E;
      cbn in Hs; [ | discriminate Hs ].
    injection Hs as <-.
    exact (H1 _ _ _ (Hm x s1 E)).
Qed.
Print Assumptions rdec_sh_rename_pv_proof.
