(* Step ecl_cv_B_sort. The
   statement is Proofs/eval_comp_law_coeval_iface.v, ecl_cv_B_sort.
   Method: a generator (v, j, t) of P1 (cv_out_pres o1) is a copy of a FROM
   variable v of the block of t, at a row j of T2 (cv_out_tables o2). The
   sat_presents clause 1 (NoDup) and clause 2 (row representatives are terms of
   their entity) for P2 = cv_out_pres o2 give the representative r of row j, a
   term of entity t, so ecl_cv_B's arm is ecl_cv_tr r v, and ecl_cv_tr_sort
   (premise HTR) closes it. Helper cv_B_sort_ok_pres (copied from the sibling
   s_B_eqs file, its own name) turns coeval_tables = cv_ok into coeval_pres =
   ce_ok for o1 and o2. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check.
From CqlCoq Require Spec.base_saturate_correct.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres.
From CqlCoq Require Proofs.eval_coeval_sat_presents.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

Section CvOkPres.
  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_B_sort_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.
End CvOkPres.

Arguments cv_B_sort_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

(* Helpers for ecl_cv_B_sort. *)

Lemma cv_B_sort_qb {V E T : Type} (l : list (V * (E + T))) (v : V) (en : E) :
  In (v, en) (Spec.rel_query.qb_gens_of l) -> In (v, inl en) l.
Proof.
  induction l as [|[x [e|t]] l IH]; simpl; intro H.
  - contradiction.
  - destruct H as [H|H].
    + inversion H; subst. left; reflexivity.
    + right. apply IH. exact H.
  - right. apply IH. exact H.
Qed.

Lemma cv_B_sort_rows_mem {E T : Type}
    (dec : forall x y : E, {x = y} + {x <> y})
    (rows : list (nat * (E * T))) (t : E) (j : nat) :
  In j (map fst (map (fun r => (fst r, snd (snd r)))
           (filter (fun r => if dec (fst (snd r)) t then true else false) rows))) ->
  exists r, In (j, (t, r)) rows.
Proof.
  intro H. rewrite map_map in H. apply in_map_iff in H.
  destruct H as [x [Hx Hi]].
  apply filter_In in Hi as [Hin Hf].
  destruct x as [k [e r]]. simpl in Hx, Hf. subst k.
  destruct (dec e t) as [Ee|Ne] eqn:Hd.
  - subst e. exists r. exact Hin.
  - simpl in Hf. discriminate Hf.
Qed.

Lemma cv_B_sort_lookup {E T : Type} (rows : list (nat * (E * T))) (j : nat) (v : E * T) :
  NoDup (map fst rows) -> In (j, v) rows ->
  Spec.base_saturate.key_lookup Nat.eq_dec j rows = Some v.
Proof.
  induction rows as [|[k w] l IH]; intros Hnd Hin.
  - contradiction.
  - simpl in Hnd. inversion Hnd as [|k0 l0 Hk Hnd0]; subst. simpl.
    destruct (Nat.eq_dec j k) as [Ejk|Njk].
    + cbn. destruct Hin as [Heq|Hin].
      * injection Heq as Ej Evw. subst. reflexivity.
      * exfalso. apply Hk. rewrite in_map_iff.
        exists (j, v). split; [exact Ejk|exact Hin].
    + cbn. destruct Hin as [Heq|Hin].
      * exfalso. apply Njk. injection Heq as Ej _. exact (eq_sym Ej).
      * apply IH; assumption.
Qed.

Theorem ecl_cv_B_sort_proof : ecl_cv_B_sort.
Proof.
  intro HTR.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast
    dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (HTR TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast
    dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HT.
  unfold ecl_cv_ctx in Hctx.
  destruct Hctx as (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17).
  cbv zeta in HT |- *.
  intros g en Hin.
  pose proof (cv_B_sort_ok_pres o d1 fuel order1 reduction require fast
    XJ1 XQ1 (inst_sch (Spec.eval_coeval.cv_out_pres o2)) (Spec.eval_coeval.cv_out_tables o2)
    (Spec.eval_coeval.cv_out_talg o2) Q1 o1 H17) as HP1.
  pose proof (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _  HP1 g en Hin) as Hg.
  destruct Hg as (v & j & t & b & -> & Ht & Hj & Hb & Hv).
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in Hj.
  destruct (cv_B_sort_rows_mem En2_eq_dec
              (Spec.base_saturate.sat_rows (Spec.eval_coeval.cv_out_tables o2)) t j Hj)
    as [r Hrow].
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    H13 H16) as SP2.
  unfold Spec.base_saturate_correct.sat_presents in SP2.
  destruct SP2 as (Hnd & C2 & _).
  assert (Hrep : Spec.base_saturate.sat_repr (Spec.eval_coeval.cv_out_tables o2) j
                 = Some r).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (cv_B_sort_lookup _ _ _ Hnd Hrow). try reflexivity. }
  unfold ecl_cv_B.
  cbv beta iota zeta.
  rewrite Hrep.
  exact (HT t r b v en (C2 j t r Hrow) Hb (cv_B_sort_qb (qb_from b) _ _ Hv)).
Qed.

Print Assumptions ecl_cv_B_sort_proof.
