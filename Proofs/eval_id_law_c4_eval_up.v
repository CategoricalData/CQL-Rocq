(* c4_eval_up (Proofs/eval_id_law_c4.v): a typed closed term u of the type
   algebra evaluates, once lifted by eil_up, to itself. By induction on u:
   a labelled null y that has a sort has y among the sks of A, so
   cip_sk_value finds it; symbols go argument by argument; external
   values are themselves; the other heads cannot occur (Empty_set). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.eval_coeval_pres Spec.eval_id_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.pi_inst Spec.pi_universal Spec.base_typeside
  Spec.base_sig Spec.base_term_type Spec.eval_coeval_id_presents.
From CqlCoq Require Proofs.base_term Proofs.base_inst_model_sound_part1 Proofs.eval_coeval_id_presents_core Proofs.base_saturate.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Import Proofs.eval_id_law_c4.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma ceu_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) ms :
  col_sks (Spec.pi_inst.pi_dec_collage P ms) = inst_sks P.
Proof. destruct ms; reflexivity. Qed.

Lemma ceu_sig {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) ms :
  col_sig (Spec.pi_inst.pi_dec_collage P ms)
  = Spec.base_typeside.ts_sig (sch_ts (inst_sch P)).
Proof. destruct ms; reflexivity. Qed.

Section EvalUp.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable S : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable rho : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj.

  Variable ms : list (Obj * Ty).
  Local Notation SOR := (fun (u : talg_term V Ty Sym Sk Att Obj) s =>
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (eil_talg_pres S A) ms)) [] u = Some s).

  Lemma eval_up_gen : forall (u : talg_term V Ty Sym Sk Att Obj) s,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (eil_talg_pres S A) ms)) [] u = Some s ->
    Spec.eval_coeval_id_presents.cip_eval En_eq_dec Fk_eq_dec Att_eq_dec
      Sk_eq_dec T A rho (@eil_up V Ty Sym Fk Att En Sk Obj u) = Some (inr u).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set (talg_gen Sk Att) Obj (fun u => forall s,
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
          Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
          Obj_eq_dec Spec.base_talg.empty_set_eq_dec
          (Spec.base_saturate_correct.col_theory
             (Spec.pi_inst.pi_dec_collage (eil_talg_pres S A) ms)) [] u = Some s ->
        Spec.eval_coeval_id_presents.cip_eval En_eq_dec Fk_eq_dec Att_eq_dec
          Sk_eq_dec T A rho (@eil_up V Ty Sym Fk Att En Sk Obj u) = Some (inr u))
      _ _ _ _ _ _ _).
    - intros x s H. discriminate H.
    - intros f args HF s Hs.
      unfold Spec.base_decide_sound.sort_of in Hs.
      apply ks_sym_iff in Hs as [ss [_ Hargs]].
      assert (Hup : @eil_up V Ty Sym Fk Att En Sk Obj (t_sym f args)
        = t_sym f (map (@eil_up V Ty Sym Fk Att En Sk Obj) args))
        by (unfold eil_up; cbn [Spec.eval_coeval_pres.ce_term_map]; f_equal).
      rewrite Hup, (Proofs.eval_coeval_id_presents_core.ev_sym V Ty En Sym Fk
        Att Gen Sk Obj Fk_eq_dec Att_eq_dec Sk_eq_dec En_eq_dec T A rho).
      assert (Gq : forall args' : list (talg_term V Ty Sym Sk Att Obj),
        Forall (fun u => forall s, SOR u s ->
          Spec.eval_coeval_id_presents.cip_eval En_eq_dec Fk_eq_dec Att_eq_dec
            Sk_eq_dec T A rho (@eil_up V Ty Sym Fk Att En Sk Obj u) = Some (inr u)) args' ->
        forall ss', Forall2 (fun u s0 => SOR u s0) args' ss' ->
        Proofs.eval_coeval_id_presents_core.ev_list V Ty En Sym Fk Att Gen Sk Obj
          Fk_eq_dec Att_eq_dec Sk_eq_dec En_eq_dec T A rho
          (map (@eil_up V Ty Sym Fk Att En Sk Obj) args') = Some args').
      { induction args' as [|u us IH]; intros HF' ss' H2.
        - reflexivity.
        - destruct ss' as [|s0 ss']; [inversion H2|].
          inversion H2 as [|u0 s1 us0 ss0 Hu Hus]; subst.
          inversion HF' as [|u1 us1 Hu' Hus']; subst.
          cbn [map Proofs.eval_coeval_id_presents_core.ev_list].
          rewrite (Hu' s0 Hu), (IH Hus' ss' Hus). reflexivity. }
      rewrite (Gq args HF ss Hargs). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros y s Hs.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hs.
      rewrite sk_lk, ceu_sks in Hs.
      cbn [inst_sks eil_talg_pres] in Hs.
      destruct (key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y (talg_sks A))
        as [ty|] eqn:Ey; [|discriminate].
      unfold eil_up. cbn [Spec.eval_coeval_pres.ce_term_map
        Spec.eval_coeval_id_presents.cip_eval Spec.eval_coeval_id_presents.cip_sk_value].
      rewrite (Proofs.base_inst_model_sound_part1.gen_mem_in Att_eq_dec Sk_eq_dec y ty
        _ (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Ey)).
      reflexivity.
    - intros o ty s Hs. reflexivity.
  Qed.
End EvalUp.

Lemma c4_eval_up_proof : Proofs.eval_id_law_c4.c4_eval_up.
Proof.
  unfold c4_eval_up.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    S A T js rho u ty H.
  unfold eil_talg_sort, eil_pres_sort, Spec.pi_universal.pu_sort_with,
    Spec.pi_universal.pu_th_with in H.
  exact (eval_up_gen V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec S A T rho
    _ u _ H).
Qed.

Print Assumptions c4_eval_up_proof.
