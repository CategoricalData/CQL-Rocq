(* Step cwf_B_eqs of eval-coeval-chain-wf (adapted from
   eval_comp_law_coeval_s_B_eqs).
   Differences from the ecl step: no run o1. The P1 equations come from the
   statement's own H20 (coeval_pres over o2's presentation, Q1 = ce_ok P1);
   the P2 schema comes from H18 (coeval_tables o2 = cv_ok o2) and H1, H9.
   The premises are the statement's own premises, passed on in order. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".

Lemma cv_B_eqs_fks_from_key {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (en e : En) (fk : Fk) :
  In (fk, e) (fks_from En_eq_dec Fk_eq_dec sc en) ->
  key_lookup Fk_eq_dec fk (sch_fks sc) = Some (en, e).
Proof.
  intro Hf. unfold fks_from in Hf. apply in_map_iff in Hf.
  destruct Hf as [[k' [e1 e2]] [Heq Hin]]. simpl in Heq.
  injection Heq as Hk He. subst k' e2.
  apply filter_In in Hin. destruct Hin as [Hin Hf].
  revert Hf. simpl. destruct (En_eq_dec e1 en) as [E|N]; intro Hf.
  - subst e1. exact (Proofs.base_saturate.first_keys_key _ _ Fk_eq_dec (sch_fks sc) _ _ Hin).
  - simpl in Hf. discriminate Hf.
Qed.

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

  Lemma cv_B_eqs_ok_pres o d fuel order reduction require fast XJ XQ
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

Arguments cv_B_eqs_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

Theorem cwf_B_eqs_proof : cwf_B_eqs.
Proof.
  unfold cwf_B_eqs.
  intros Hw Hfk Hs2 Htrs Htw Hfi Htp Hja DD DN QP ST GU.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1
    Hctx.
  pose proof (Hw Htw Htrs Hfi DD DN QP ST GU
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HW.
  pose proof (Hfk Htp Htrs Htw Hfi DD DN QP ST GU
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HFK.
  pose proof (Hs2 Hja
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HS2.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22).
  pose proof (cv_B_eqs_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ H18) as HP2.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2) as Hsch2.
  rewrite H1 in Hsch2.
  assert (Hatt : sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres o2)) = []).
  { rewrite Hsch2. exact (proj2 H9). }
  intros eq Heq.
  destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H20 eq Heq)
    as [Ht|(t & j & es & Ht & Hj & Hrow & Hin)].
  - unfold Spec.eval_coeval_pres.ce_talg_eqs in Ht.
    rewrite (proj2 (proj2 HS2)) in Ht. destruct Ht.
  - unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hrow.
    destruct (q_block_of En2_eq_dec Q1 t) as [b|] eqn:Eb; [|discriminate Hrow].
    match type of Hrow with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hrow] end.
    match type of Hrow with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hrow] end.
    injection Hrow as <-.
    apply in_app_or in Hin as [Hin|Hin].
    + unfold Spec.eval_coeval_pres.ce_where_eqs in Hin.
      apply in_flat_map in Hin as [w [Hw' Hin]].
      unfold Spec.eval_coeval_pres.ce_eq_if in Hin.
      match type of Hin with In _ (if ?c then _ else _) => destruct c end;
        [destruct Hin|].
      destruct Hin as [<-|[]].
      exact (HW t b j w Eb Hj Hw').
    + apply in_app_or in Hin as [Hin|Hin].
      * destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ef eq Hin)
          as [[k tt] [bs [Hp [Hf Hb]]]].
        cbn [fst snd] in Hf.
        pose proof (cv_B_eqs_fks_from_key _ _ _ _ _ _ Hp) as Hkey.
        rewrite Hsch2 in Hkey.
        exact (HFK t tt k j bs eq Hkey Hj Hf Hb).
      * destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ea eq Hin)
          as [[a ty] [bs [Hp [Hf Hb]]]].
        unfold atts_from in Hp. rewrite Hatt in Hp. simpl in Hp. destruct Hp.
Qed.

Print Assumptions cwf_B_eqs_proof.
