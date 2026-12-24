(* rdec_sh_eval_up: copy of c4_eval_up (Proofs/eval_id_law_c4.v): a typed closed term u of the type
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
From CqlCoq Require Import Proofs.eval_id_law_c4 Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Spec.rel_delta_eq_eval.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.


Section EvalUp.
  Context {V Ty Sym Fk Att Sk Att2 Obj En2 En' Fk' R : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable SA : Spec.base_schema.schema V Ty En' Sym Fk' Att2 Obj.
  Variable A : talg V Ty Sym Sk Att2 Obj.
  Variable ms : list (Obj * Ty).
  Variable gv : Spec.eval_coeval_pres.ce_gen V En2 -> option R.
  Variable kv : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 ->
               option (talg_term V Ty Sym Sk Att2 Obj).
  Variable fkf : Fk -> R -> option R.
  Variable attf : Att -> R -> option (talg_term V Ty Sym Sk Att2 Obj).
  Variable rho : V -> (R + talg_term V Ty Sym Sk Att2 Obj)%type.
  Variable Hkv : forall y, kv (inr y) = Some (t_sk y).

  Local Notation EV := (rsh_ev gv kv fkf attf rho).
  Local Notation UP := (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj).

  Fixpoint evl (ts : list (term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
    : option (list (talg_term V Ty Sym Sk Att2 Obj)) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match EV u with
        | Some (inr w) => match evl us with Some ws => Some (w :: ws) | None => None end
        | _ => None
        end
    end.

  Lemma ev_sym_r : forall f args, EV (t_sym f args) =
    match evl args with Some ws => Some (inr (t_sym f ws)) | None => None end.
  Proof.
    intros f args. cbn [rsh_ev].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [evl]. rewrite <- IH. reflexivity.
  Qed.

  Lemma eval_up_gen_r : forall (u : talg_term V Ty Sym Sk Att2 Obj) s,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (eil_talg_pres SA A) ms)) [] u = Some s ->
    EV (UP u) = Some (inr u).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set (talg_gen Sk Att2) Obj (fun u => forall s,
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
          Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
          Obj_eq_dec Spec.base_talg.empty_set_eq_dec
          (Spec.base_saturate_correct.col_theory
             (Spec.pi_inst.pi_dec_collage (eil_talg_pres SA A) ms)) [] u = Some s ->
        EV (UP u) = Some (inr u))
      _ _ _ _ _ _ _).
    - intros x s H. discriminate H.
    - intros f args HF s Hs.
      unfold Spec.base_decide_sound.sort_of in Hs.
      apply ks_sym_iff in Hs as [ss [_ Hargs]].
      assert (Hup : UP (t_sym f args) = t_sym f (map UP args))
        by (unfold Spec.rel_delta_eq_eval.rde_up; cbn [Spec.eval_coeval_pres.ce_term_map]; f_equal).
      rewrite Hup, ev_sym_r.
      assert (Gq : forall args' : list (talg_term V Ty Sym Sk Att2 Obj),
        Forall (fun u => forall s, Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (eil_talg_pres SA A) ms)) [] u = Some s ->
          EV (UP u) = Some (inr u)) args' ->
        forall ss', Forall2 (fun u s0 => Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (eil_talg_pres SA A) ms)) [] u = Some s0) args' ss' ->
        evl (map UP args') = Some args').
      { induction args' as [|u us IH]; intros HF' ss' H2.
        - reflexivity.
        - destruct ss' as [|s0 ss']; [inversion H2|].
          inversion H2 as [|u0 s1 us0 ss0 Hu Hus]; subst.
          inversion HF' as [|u1 us1 Hu' Hus']; subst.
          cbn [map evl].
          rewrite (Hu' s0 Hu), (IH Hus' ss' Hus). reflexivity. }
      rewrite (Gq args HF ss Hargs). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros y s Hs.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      unfold Spec.rel_delta_eq_eval.rde_up. cbn [Spec.eval_coeval_pres.ce_term_map rsh_ev].
      rewrite Hkv. reflexivity.
    - intros o ty s Hs. reflexivity.
  Qed.
End EvalUp.

Theorem rdec_sh_eval_up_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_eval_up.
Proof.
  unfold rdec_sh_eval_up.
  intros V Ty En Sym Fk Att Sk Att2 Obj En2 En' Fk' R Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec SA A js gv kv fkf attf rho u ty Hkv H.
  unfold eil_talg_sort, eil_pres_sort, Spec.pi_universal.pu_sort_with,
    Spec.pi_universal.pu_th_with in H.
  exact (eval_up_gen_r V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec SA A _ gv kv fkf attf rho Hkv u _ H).
Qed.

Print Assumptions rdec_sh_eval_up_proof.
