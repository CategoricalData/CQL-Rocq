(* sbc5_litp_kit (piece sigma-by-chase):
   sbc2_litp is an equivalence containing the presentation's equations
   and closed under foreign keys.  The literal list is [] for the
   equations, refl and fk; symm and trans come from lit_bridge. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_collage.
From CqlCoq Require Proofs.sigma_by_chase_iface5 Proofs.lit_bridge.

Section Kit.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y}).

  Lemma lk_sort_nil (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj) c t :
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits th []) c t
    = Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t.
  Proof.
    unfold Spec.base_decide_sound.sort_of. cbn [Spec.sigma_pointwise.with_lits
      Spec.base_decide_free.kb_syms map]. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma lk_lit_sort (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    lok c t s :
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t = Some s ->
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c t s.
  Proof.
    intros H. exists []. split; [constructor|]. rewrite lk_sort_nil. exact H.
  Qed.

  Lemma lk_ax (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    lok a b s :
    In ([], a, b) (Spec.base_decide_free.kb_eqs th) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th [] a = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th [] b = Some s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok [] a b.
  Proof.
    intros Hin Ha Hb. exists []. split; [constructor|].
    eapply Spec.base_decide_sound.pv_ax with (s := s).
    - cbn [Spec.sigma_pointwise.with_lits Spec.base_decide_free.kb_eqs]. exact Hin.
    - intros x s0 [].
    - rewrite lk_sort_nil. exact Ha.
    - rewrite lk_sort_nil. exact Hb.
  Qed.
End Kit.

Theorem sbc5_litp_kit_proof : Proofs.sigma_by_chase_iface5.sbc5_litp_kit.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_litp_kit.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q.
  cbv zeta.
  repeat split.
  - intros a b srt Hin Ha Hb.
    refine (lk_ax V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec _ _ a b srt _ Ha Hb).
    cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
      Spec.base_decide_free.kb_eqs Spec.base_collage.inst_collage
      Spec.base_collage.col_eqs].
    apply in_map_iff. exists (Spec.base_collage.inst_eq_to_col (Build_inst_eq a b)).
    split; [reflexivity|].
    apply in_or_app. right. apply in_map. exact Hin.
  - intros a srt Ha.
    apply (Proofs.lit_bridge.lit_provable_refl_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec _ _ [] a srt).
    + intros x s0 [].
    + apply lk_lit_sort. exact Ha.
  - intros a b H.
    exact (Proofs.lit_bridge.lit_provable_sym_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec _ _ [] a b H).
  - intros a b c H1 H2.
    exact (Proofs.lit_bridge.lit_provable_trans_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec _ _ [] a b c H1 H2).
  - intros k a b srt H Ha Hb.
    exact (Proofs.lit_bridge.lit_provable_cong_fk_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec _ _ [] k a b srt H (lk_lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ srt Ha)).
Qed.

Print Assumptions sbc5_litp_kit_proof.
