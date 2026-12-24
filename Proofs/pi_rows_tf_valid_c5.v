(* Helper for pi-rows-tf-valid: clause C5 of pu_tf_valid.
   A transform into I that the check accepts (second pass on, I's decider
   built on I's collage with js0 declared) respects its source equations
   under pu_eq_with... IP js0, when I's decider answers rightly. The terms
   the check asked about may hold external values not in js0; the decider's
   rightness is used with those declared on top (pu_decider_right takes any
   accepted list), and the question is ok by check_sort_to_sort_of. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Spec.base_transform Spec.base_transform_check Spec.base_decide_sound
  Spec.sort_with_check_agree Spec.base_instance Spec.base_collage Spec.base_sig
  Spec.check_sort_to_sort_of.
From CqlCoq Require Proofs.declare_monotone Proofs.check_sort_to_sort_of
  Proofs.base_transform_check.
Set Warnings "-register-all".

Lemma pi_c5_generic
  (V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls : Type)
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
  (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
  (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
  (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
  (dI : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
          (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat)
  (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (js0 : list (Obj * Ty))
  (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj) :
  pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec dI ->
  Spec.base_transform.tf_dst T = IP ->
  Spec.base_transform_check.tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec
    Sk_eq_dec false (dI fuel (pi_dec_collage IP js0)) T
    = Spec.base_transform_check.tfc_ok ->
  Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
    (pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IP js0) T.
Proof.
  intros Hdr Hdst Hck e He.
  destruct (proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
              En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
              Gen_eq_dec Sk_eq_dec (dI fuel (pi_dec_collage IP js0)) T)) Hck e He)
    as (l & r & s & Himg & Hls & Hrs & _ & _ & Hask).
  exists l, r. split; [exact Himg|].
  assert (Hq : forall s' : Ty + En,
    s = Spec.sort_with_check_agree.sws_sort s' ->
    pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IP js0 l r).
  { intros s' Hs. subst s.
    unfold Spec.base_transform_check.tfc_ask in Hask.
    destruct (dI fuel (pi_dec_collage IP js0)) as [q|why] eqn:Eb;
      [|discriminate Hask].
    simpl in Hask.
    assert (Hsig : Spec.base_collage.col_sig (pi_dec_collage IP js0)
                   = Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)).
    { rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof. reflexivity. }
    assert (Hright := Hdr fuel (pi_dec_collage IP js0) q
      (pu_term_values java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
         [l; r]) Eb).
    rewrite Proofs.declare_monotone.declare_monotone_compose_proof in Hright.
    assert (Hacc : forall p, In p (pu_term_values java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
         [l; r]) ->
       pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (pi_dec_collage IP js0))) p = true).
    { intros p Hp. rewrite Hsig. unfold pu_term_values in Hp.
      apply filter_In in Hp. exact (proj2 Hp). }
    specialize (Hright Hacc).
    assert (Hs1 := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
      V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T js0
      [l; r] l s' (or_introl eq_refl) Hls).
    assert (Hs2 := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
      V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T js0
      [l; r] r s' (or_intror (or_introl eq_refl)) Hrs).
    rewrite Hdst in Hs1, Hs2.
    unfold pu_th_with in Hs1, Hs2.
    unfold pu_eq_with, pu_th_with.
    assert (Hqok : Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory
           (pi_dec_collage IP (js0 ++ pu_term_values java_tys obj_test Ty_eq_dec
              (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
              [l; r]))) [] l r).
    { split.
      - intros x t Hx. destruct Hx.
      - exists s'. split; [exact Hs1|exact Hs2]. }
    exact (proj1 (Hright [] l r Hqok) Hask). }
  destruct s as [ty|en].
  - exact (Hq (inl ty) eq_refl).
  - exact (Hq (inr en) eq_refl).
Qed.
