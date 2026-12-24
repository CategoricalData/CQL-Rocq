(* Step cwf_B_sort of eval-coeval-chain-wf (adapted from
   eval_comp_law_coeval_s_B_sort).
   Method: a generator (v, j, t) of P1 is a copy of a FROM variable v of
   the block of t at a row j of T2 (cv_out_tables o2). The sat_presents
   clauses for P2 (run o2, decider d2) give the representative r of row j, a
   term of entity t, so B's arm is TR r v, and cwf_tr_sort closes it.
   Differences from the ecl step: P1 is the statement's own inst_pres with
   its coeval_pres equation H20 (no run o1, no cv_ok lemma needed).

   The statement's premise cwf_tr_sort needs the four bridge facts
   cwf_dedup_in, cwf_q1_vars_perm, cwf_struct, cwf_gen_uniq as premises
   (cwf_tr_sort = bridge facts ->...). cwf_B_sort itself does not list them,
   so the step is proved in two parts:
     cwf_B_sort_given: the four bridge facts -> cwf_B_sort   (closed here)
     cwf_B_sort_proof: cwf_B_sort, = cwf_B_sort_given applied to the four
                        bridge proofs (see the end of this file). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check.
From CqlCoq Require Spec.base_saturate_correct.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres.
From CqlCoq Require Proofs.eval_coeval_sat_presents.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".

(* Helpers for cwf_B_sort. *)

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

Theorem cwf_B_sort_proof : cwf_B_sort.
Proof.
  unfold cwf_B_sort.
  intros HTR BG BD BQ BS.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  pose proof (HTR BD BQ BS BG TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HT.
  unfold cwf_ctx in Hctx.
  destruct Hctx as (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22).
  cbv zeta in HT |- *.
  intros g en Hin.
  pose proof (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H20 g en Hin) as Hg.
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
    H17 H18) as SP2.
  unfold Spec.base_saturate_correct.sat_presents in SP2.
  destruct SP2 as (Hnd & C2 & _).
  assert (Hrep : Spec.base_saturate.sat_repr (Spec.eval_coeval.cv_out_tables o2) j
                 = Some r).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (cv_B_sort_lookup _ _ _ Hnd Hrow). try reflexivity. }
  unfold Proofs.eval_comp_law_coeval_iface.ecl_cv_B.
  cbv beta iota zeta.
  rewrite Hrep.
  exact (HT t r b v en (C2 j t r Hrow) Hb (cv_B_sort_qb (qb_from b) _ _ Hv)).
Qed.

Print Assumptions cwf_B_sort_proof.
