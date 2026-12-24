(* Step ecl_s_fk_commute of eval-comp-law, part cells. The row eval_fk builds satisfies the hypothesis of
   ecl_fkc_subst: its cell at a generator g is r's value of g's image. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_transform.
From CqlCoq Require Import Proofs.eval_comp_law_loop Proofs.eval_inst_valid_fks
  Proofs.eval_comp_law_s_fk_commute_gen.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Lemma ecl_fkc_forall2_in_r {X Y : Type} (P : X -> Y -> Prop) :
  forall l l', Forall2 P l l' -> forall y, In y l' -> exists x, In x l /\ P x y.
Proof.
  intros l l' HF. induction HF as [|x y0 l l' Hp HF IH]; intros y Hy;
    [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity|exact Hp].
  - destruct (IH y Hy) as [x' [Hx' Hp']]. exists x'. split; [right; exact Hx'|exact Hp'].
Qed.

Lemma ecl_fkc_cells {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) T A k r z e e2 t :
  E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r = E.ev_ok z ->
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
  q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl t ->
  forall g u c,
    E.ev_mem V V_eq_dec g (map fst (inst_gens (tf_src t))) = true ->
    tf_gen_img V_eq_dec t g = Some u ->
    E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A z (t_gen g) = E.ev_ok c ->
    E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A r u = E.ev_ok c.
Proof.
  intros Hz Hk Et g u c Hm Hu Hc.
  destruct (evf_fk_decomp V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Sk_eq_dec Q T A k r z e e2 Hz Hk) as [t' [b2 [cells [Et' [_ [HF ->]]]]]].
  rewrite Et in Et'. injection Et' as <-.
  cbn [E.ev_trans2] in Hc. unfold E.ev_cell in Hc. cbn [E.er_cells] in Hc.
  destruct (assoc_lookup V_eq_dec g (rev cells)) as [c'|] eqn:El;
    cbn in Hc; [|discriminate Hc].
  injection Hc as <-.
  apply evf_assoc_in, in_rev in El.
  destruct (ecl_fkc_forall2_in_r _ _ _ HF _ El) as [v [_ [Hv [u' [Hu' Hr]]]]].
  cbn in Hv. subst v. rewrite Hm in Hu'.
  unfold tf_gen_img in Hu. rewrite Hu in Hu'. injection Hu' as <-. exact Hr.
Qed.

Print Assumptions ecl_fkc_cells.
