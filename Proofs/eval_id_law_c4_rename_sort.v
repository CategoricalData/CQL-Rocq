(* Piece eval-id-law: c4_rename_sort (sorts survive eil_up).
   Structural induction on the type algebra's term; attributes and
   foreign keys are empty there, and the symbol-table hypotheses give
   the head cases. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_talg
  Spec.base_collage Spec.base_saturate Spec.eval_id_law.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_decide_free Spec.eval_coeval_pres.
From CqlCoq Require Proofs.base_term.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Import Proofs.eval_id_law_c4.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma c4_ctx_lookup_up {V Ty En : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (x : V)
    (c : dp_ctx V Ty Empty_set) :
  Spec.base_decide_cong.ctx_lookup V Ty En V_eq_dec x (c4_ctx_up c)
  = option_map c4_srt_up (Spec.base_decide_cong.ctx_lookup V Ty Empty_set V_eq_dec x c).
Proof.
  induction c as [|[y s] c IH]; [reflexivity|]. cbn.
  destruct (V_eq_dec x y); [reflexivity|exact IH].
Qed.

Lemma c4_srt_eqb_up {Ty En : Type}
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (En0_eq_dec : forall x y : Empty_set, {x = y} + {x <> y}) (s s' : Ty + Empty_set) :
  Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec (c4_srt_up s) (c4_srt_up s')
  = Spec.base_decide_cong.srt_eqb Ty_eq_dec En0_eq_dec s s'.
Proof.
  destruct s as [a|[]], s' as [b|[]]; reflexivity.
Qed.

Lemma c4_rename_sort_proof : Proofs.eval_id_law_c4.c4_rename_sort.
Proof.
  intros V Ty Sym Fk Att En Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec En_eq_dec Sk_eq_dec Obj_eq_dec thA thP.
  cbv zeta. intros Hsym Hsk Hobj c t s.
  unfold Spec.base_decide_sound.sort_of.
  revert c s.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall c s,
       Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
         Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
         Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
         Obj_eq_dec Spec.base_talg.empty_set_eq_dec
         (Spec.base_decide_free.kb_syms thA) c t = Some s ->
       Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec _ _ Obj_eq_dec En_eq_dec
         (Spec.base_decide_free.kb_syms thP) (c4_ctx_up c) (eil_up t)
       = Some (c4_srt_up s)) _ _ _ _ _ _ _ t).
  - intros x c s H. cbn in H |- *. rewrite c4_ctx_lookup_up, H. reflexivity.
  - intros f args HF c s H.
    apply ks_sym_iff in H as [ss [Hl Ha]].
    cbn [eil_up Spec.eval_coeval_pres.ce_term_map].
    apply ks_sym_iff. exists (map c4_srt_up ss). split; [apply Hsym; exact Hl|].
    clear Hl. revert ss Ha.
    induction args as [|u us IH]; intros ss Ha;
      inversion Ha as [|u0 s0 us0 ss0 Hu Hus]; subst.
    + constructor.
    + inversion HF as [|u1 us1 Hu' Hus']; subst. cbn. constructor.
      * exact (Hu' _ _ Hu).
      * exact (IH Hus' _ Hus).
  - intros [].
  - intros [].
  - intros [].
  - intros y c s H. apply ks_sk_iff in H. cbn [eil_up Spec.eval_coeval_pres.ce_term_map].
    apply ks_sk_iff. exact (Hsk y [] s H).
  - intros o ty c s H. apply ks_obj_iff in H. cbn [eil_up Spec.eval_coeval_pres.ce_term_map].
    apply ks_obj_iff. exact (Hobj o ty [] s H).
Qed.

Print Assumptions c4_rename_sort_proof.
