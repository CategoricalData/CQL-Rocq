(* rdec_sh_m_eqsplit (piece rel-delta-eq-eval): every equation of
   P is one of JA's (lifted) or a per-row equation. Method: unfold
   coeval_tables, pull coeval_pres = ce_ok P out of the checked result,
   then ce_all inversion twice. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.rel_query
  Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.

Lemma ce_all_in {A B E : Type} (f : A -> list B + E) (l : list A) :
  forall es,
  Spec.eval_coeval_pres.ce_all f l = inl es ->
  forall x, In x es -> exists a bs, In a l /\ f a = inl bs /\ In x bs.
Proof.
  induction l as [|a l IH]; cbn; intros es H x Hx.
  - injection H as <-. destruct Hx.
  - destruct (f a) as [bs|e] eqn:Hf; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e] eqn:Hl; [|discriminate].
    injection H as <-. apply in_app_or in Hx as [Hx|Hx].
    + exists a, bs. auto.
    + destruct (IH cs eq_refl x Hx) as (a' & bs' & H1 & H2 & H3).
      exists a', bs'. auto.
Qed.

Lemma rdec_sh_m_eqsplit_proof : rdec_sh_m_eqsplit.
Proof.
  unfold rdec_sh_m_eqsplit. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    eq Hin.
  unfold Spec.eval_coeval.coeval_tables in Hcoe.
  destruct (Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    XJ XQ (Spec.base_mapping.map_dst F) JT JA Q) as [h t | t h | [P | e]] eqn:HCK;
    try discriminate.
  cbn in Hcoe.
  repeat (match type of Hcoe with context [match ?x with _ => _ end] =>
            destruct x eqn:?; try discriminate Hcoe end).
  injection Hcoe as <-. cbn in Hin.
  unfold Spec.eval_coeval_check.coeval_checked in HCK.
  repeat (match type of HCK with context [match ?x with _ => _ end] =>
            destruct x eqn:?; try discriminate HCK end).
  unfold Spec.eval_coeval_pres.coeval_pres in HCK.
  repeat (match type of HCK with context [match ?x with _ => _ end] =>
            destruct x eqn:?; try discriminate HCK end).
  inversion HCK; subst. cbn in Hin.
  apply in_app_or in Hin as [Hin|Hin]; [left; exact Hin|right].
  unfold Spec.eval_coeval_pres.ce_per_row in Heqs2.
  destruct (ce_all_in _ _ _ Heqs2 _ Hin) as (t & bs & Ht & Hf & Hb).
  destruct (ce_all_in _ _ _ Hf _ Hb) as (j & bs' & Hj & Hf' & Hb').
  exists t, j, bs'. repeat split; auto.
Qed.

Print Assumptions rdec_sh_m_eqsplit_proof.
