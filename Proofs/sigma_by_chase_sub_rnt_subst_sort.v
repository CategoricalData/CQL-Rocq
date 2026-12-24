(* Piece rnt_subst_sort of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase): putting w, of sort sv in c,
   for v gives the sort of the term in c with v first given sv.
   Induction on the term (Proofs.base_term.term_induction_proof), as
   rnt_sort_subst of Proofs/sigma_by_chase_sub_rules_of_no_triggers.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_decide_cong Spec.base_translate Proofs.base_term.
Set Warnings "-register-all,-notation-for-abbreviation".

Theorem rnt_subst_sort_proof : rnt_subst_sort.
Proof.
  unfold rnt_subst_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c v w sv Hw.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
            _ _ _ _ _ _ _ _).
  - intros y. cbn [Spec.base_translate.term_subst1].
    destruct (V_eq_dec v y) as [<-|Hne].
    + rewrite Hw. cbn. destruct (V_eq_dec v v) as [_|Hn]; [reflexivity|contradiction].
    + cbn. destruct (V_eq_dec y v) as [->|_]; [contradiction|reflexivity].
  - intros f args IH.
    cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort].
    destruct (Spec.base_decide_cong.sym_lookup _ _) as [[ss r]|]; [|reflexivity].
    match goal with
    | |- (if ?F1 _ ss then _ else _) = (if ?F2 _ ss then _ else _) =>
        assert (Hf : forall ss', F1 (map (Spec.base_translate.term_subst1 V_eq_dec v w) args) ss'
                                 = F2 args ss')
    end.
    { induction IH as [|a l Ha Hl IHl]; intros [|s' ss']; try reflexivity.
      cbn [map]. cbv beta fix. rewrite Ha.
      destruct (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                  syms ((v, sv) :: c) a); [|reflexivity].
      rewrite IHl. reflexivity. }
    rewrite Hf. reflexivity.
  - intros a u IH.
    cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort].
    rewrite IH. reflexivity.
  - intros k u IH.
    cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort].
    rewrite IH. reflexivity.
  - intros g. reflexivity.
  - intros s0. reflexivity.
  - intros o ty. reflexivity.
Qed.

Print Assumptions rnt_subst_sort_proof.
