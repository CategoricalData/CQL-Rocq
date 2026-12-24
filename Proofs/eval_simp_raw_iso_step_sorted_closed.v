(* Step sorted_closed of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v). A presentation whose equations
   are all provable is closed: provable_well_sorted gives both sides a
   sort in the collage's theory; a generator or labelled null has a sort
   only if it is declared. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_term Spec.base_saturate Spec.base_saturate_correct
  Spec.base_collage Spec.base_decide_sound Spec.base_decide_free
  Proofs.base_saturate Proofs.base_decide_sound
  Proofs.base_inst_model_sound_lookup.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma ssc_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  Spec.base_saturate.key_lookup dec k l = Some v ->
  existsb (fun p : K * X => if dec k (fst p) then true else false) l = true.
Proof.
  induction l as [|[k' y] l IH]; cbn [existsb Spec.base_saturate.key_lookup fst].
  - discriminate.
  - destruct (dec k k') as [->|Hne]; [reflexivity|]. exact (IH).
Qed.

Lemma step_sorted_closed_proof : step_sorted_closed.
Proof.
  intros V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec P row_dec ygen_dec H.
  unfold esr_closed. apply forallb_forall. intros e He.
  specialize (H e He).
  pose proof (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
    En2_eq_dec _ _ _ _ H) as [_ [s [Hl Hr]]].
  assert (main : forall t s,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P)) [] t
      = Some s ->
    esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec P t = true).
  { intro t. revert t.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x s0 _. reflexivity.
    - intros f args IH s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [esr_names_ok].
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in Hs as [ss [_ HF]].
      revert ss HF. induction args as [|x xs IHx]; intros ss HF; [reflexivity|].
      inversion IH as [|? ? Hx IH']; subst.
      inversion HF as [|? ? ? ? Hx1 HF']; subst.
      cbn. rewrite (Hx _ Hx1). cbn. exact (IHx IH' _ HF').
    - intros a u IH s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [esr_names_ok].
      apply Proofs.base_inst_model_sound_lookup.ks_att_inv in Hs as (s1 & _ & Hs1).
      exact (IH _ Hs1).
    - intros k u IH s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [esr_names_ok].
      apply Proofs.base_inst_model_sound_lookup.ks_fk_inv in Hs as (s1 & _ & Hs1).
      exact (IH _ Hs1).
    - intros g s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [esr_names_ok esr_has_gen].
      apply Proofs.base_inst_model_sound_lookup.ks_gen_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        Spec.base_collage.col_to_kb] in Hs.
      rewrite Proofs.base_inst_model_sound_lookup.gen_lk in Hs.
      cbn [Spec.base_collage.inst_collage Spec.base_collage.col_gens
        Spec.base_collage.sch_collage app] in Hs.
      destruct (Spec.base_saturate.key_lookup row_dec g (Spec.base_instance.inst_gens P)) as [e0|] eqn:Ek;
        [|discriminate Hs].
      exact (ssc_has _ _ _ _ Ek).
    - intros y s0 Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [esr_names_ok esr_has_sk].
      apply Proofs.base_inst_model_sound_lookup.ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        Spec.base_collage.col_to_kb] in Hs.
      rewrite Proofs.base_inst_model_sound_lookup.sk_lk in Hs.
      cbn [Spec.base_collage.inst_collage Spec.base_collage.col_sks
        Spec.base_collage.sch_collage app] in Hs.
      destruct (Spec.base_saturate.key_lookup ygen_dec y (Spec.base_instance.inst_sks P)) as [e0|] eqn:Ek;
        [|discriminate Hs].
      exact (ssc_has _ _ _ _ Ek).
    - intros o ty s0 _. reflexivity. }
  rewrite (main _ _ Hl), (main _ _ Hr). reflexivity.
Qed.
