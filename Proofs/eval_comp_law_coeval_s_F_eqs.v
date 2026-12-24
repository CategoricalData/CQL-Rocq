(* Step ecl_cv_F_eqs of eval-comp-law (co-eval half).
   Every equation of Pc is a WHERE copy of the composite block (W1, W2),
   a foreign key equation (FK); J's type algebra has no equations and
   there are no attributes. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.base_saturate.
Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

Section CvFEqsOkPres.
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

  Lemma cv_F_eqs_ok_pres o d fuel order reduction require fast XJ XQ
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
End CvFEqsOkPres.

Arguments cv_F_eqs_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

Theorem ecl_cv_F_eqs_proof : ecl_cv_F_eqs.
Proof.
  unfold ecl_cv_F_eqs.
  intros W1 W2 FK JAH FBG.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (JAH TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as [HJA1 HJA2].
  pose proof (W1 TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as W1'.
  pose proof (W2 FBG TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as W2'.
  pose proof (FK FBG TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as FK'.
  cbv zeta in W1', W2', FK'.
  cbv zeta.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
  pose proof (cv_F_eqs_ok_pres o dc fuel orderc reduction require fast XJc XQc
    (inst_sch IJ) JT JA Q oc Hcoc) as HP.
  intros eq Hin.
  destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ HP eq Hin)
    as [Ht | [t [j [es [Ht [Hj [Hr He]]]]]]].
  - unfold Spec.eval_coeval_pres.ce_talg_eqs in Ht. rewrite HJA2 in Ht.
    destruct Ht.
  - unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hr.
    destruct (q_block_of En3_eq_dec Q t) as [b|] eqn:Eb; [|discriminate Hr].
    match type of Hr with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr] end.
    match type of Hr with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr] end.
    injection Hr as <-.
    assert (Hatts : atts_from En3_eq_dec Att3_eq_dec (inst_sch IJ) t = []).
    { unfold atts_from. rewrite Hsch. destruct Hts3 as [_ HA]. rewrite HA.
      reflexivity. }
    rewrite Hatts in Ea. cbn in Ea. injection Ea as <-.
    apply in_app_or in He. destruct He as [He|He].
    + (* WHERE copies *)
      pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Q1 Q2 Q t b Hqc Eb) as Hd.
      unfold Spec.eval_query_comp.qc_block_decl in Hd.
      match type of Hd with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [b2|er2] eqn:G2; [|discriminate]
      end.
      match type of Hd with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [ps|er3] eqn:G3; [|discriminate]
      end.
      match type of Hd with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [w1|er4] eqn:G4; [|discriminate]
      end.
      match type of Hd with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [w2|er5] eqn:G5; [|discriminate]
      end.
      injection Hd as <-.
      unfold Spec.eval_query_comp.qc_q2_block in G2.
      match type of G2 with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [c|] eqn:Gq2; [|discriminate]
      end.
      injection G2 as <-.
      unfold Spec.eval_coeval_pres.ce_where_eqs in He.
      apply in_flat_map in He. destruct He as [w [Hw He]].
      unfold Spec.eval_coeval_pres.ce_eq_if in He.
      destruct (Spec.eval_coeval_pres.ce_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) in He;
        [destruct He|].
      destruct He as [<-|[]].
      cbn [qb_where] in Hw.
      apply in_app_or in Hw. destruct Hw as [Hw|Hw].
      * exact (W1' t c ps w1 w j Gq2 G3 G4 Hw Hj).
      * apply in_app_or in Hw. destruct Hw as [Hw|Hw].
        -- exact (W1' t c ps w1 w j Gq2 G3 G4 Hw Hj).
        -- exact (W2' t c ps w2 w j Gq2 G3 G5 Hw Hj).
    + apply in_app_or in He. destruct He as [He|[]].
      destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ef eq He)
        as [[k t2] [bs [Hp [Hf Hb]]]].
      cbn [fst snd] in Hf.
      unfold fks_from in Hp. apply in_map_iff in Hp.
      destruct Hp as [[k0 [t0 t2']] [Hpe Hp]]. cbn [fst snd] in Hpe.
      injection Hpe as <- <-.
      apply filter_In in Hp. destruct Hp as [Hp Hp2].
      cbn [fst snd] in Hp2.
      destruct (En3_eq_dec t0 t) as [<-|]; [|discriminate Hp2].
      pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hp) as Hk.
      rewrite Hsch in Hk.
      exact (FK' t0 t2' k0 j bs eq Hk Hj Hf Hb).
Qed.

Print Assumptions ecl_cv_F_eqs_proof.
