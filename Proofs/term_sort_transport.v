(* Proof for piece term-sort-transport. Statement: Spec/term_sort_transport.v.
   Plan: term_type answers ok s exactly when has_sort (term_type_correct), so
   transport has_sort by induction on the term, inverting the rule under D1
   and rebuilding it under D2 from tst_kept. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type.
From CqlCoq Require Import Spec.term_sort_transport.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma tst_has_sort_transport
    (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
    (obj_test : Cls -> Obj -> obj_verdict)
    (D1 D2 : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (ctxt : list (V * Ty)) (ctxe : list (V * En))
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  forall s,
    tst_kept obj_test D1 D2 ctxt ctxe t ->
    has_sort obj_test D1 ctxt ctxe t s ->
    has_sort obj_test D2 ctxt ctxe t s.
Proof.
  revert t.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
            (fun t => forall s,
               tst_kept obj_test D1 D2 ctxt ctxe t ->
               has_sort obj_test D1 ctxt ctxe t s ->
               has_sort obj_test D2 ctxt ctxe t s)
            _ _ _ _ _ _ _).
  - (* variable *)
    intros x s [Kt Ke] H. inversion H; subst.
    + apply hs_var_ty; auto.
      apply (Kt ty); auto.
    + apply hs_var_en; auto.
      apply (Ke en); auto.
  - (* symbol *)
    intros f args HF s Hk H.
    inversion H; subst.
    destruct Hk as [Hf Hargs].
    destruct (Hf _ _ H2) as [Hm Hd].
    apply hs_sym with (dom := dom); auto.
    clear H H2 Hf Hm H5.
    revert HF Hargs.
    induction H3 as [|u d us ds Hu Hus IH]; intros HF Hargs; constructor.
    + inversion HF; subst. destruct Hargs as [Ha _].
      apply (H1 (s_ty d)); auto.
    + inversion HF; subst. destruct Hargs as [_ Hb].
      apply IH; auto.
  - (* attribute *)
    intros a arg IH s [Ha Harg] H. inversion H; subst.
    destruct (Ha _ _ H2) as [Hm Hd].
    eapply hs_att; eauto.
  - (* foreign key *)
    intros k arg IH s [Hk Harg] H. inversion H; subst.
    destruct (Hk _ _ H2) as [Hm Hd].
    eapply hs_fk; eauto.
  - (* generator *)
    intros g s Hk H. inversion H; subst.
    destruct (Hk _ ltac:(eassumption)) as [Hm Hd].
    apply hs_gen; auto.
  - (* labelled null *)
    intros x s Hk H. inversion H; subst.
    destruct (Hk _ ltac:(eassumption)) as [Hm Hd].
    apply hs_sk; auto.
  - (* external value *)
    intros o ty s [Ho Hd] H. inversion H; subst.
    destruct (Ho _ ltac:(eassumption) ltac:(eassumption)) as (c' & Hm & Ht).
    eapply hs_obj; eauto.
Qed.

Lemma term_sort_transport_proof : term_sort_transport.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls obj_test D1 D2 ctxt ctxe
    Vd Tyd End Symd Fkd Attd Gend Skd t s Hk H.
  apply (term_type_correct_proof V Ty En Sym Fk Att Gen Sk Obj Cls
           obj_test D2 ctxt ctxe Vd Tyd End Symd Fkd Attd Gend Skd t s).
  apply (tst_has_sort_transport V Ty En Sym Fk Att Gen Sk Obj Cls
           obj_test D1 D2 ctxt ctxe t s Hk).
  apply (term_type_correct_proof V Ty En Sym Fk Att Gen Sk Obj Cls
           obj_test D1 ctxt ctxe Vd Tyd End Symd Fkd Attd Gend Skd t s).
  exact H.
Qed.

Print Assumptions term_sort_transport_proof.
