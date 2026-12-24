(* Step cwf_F_eqs of eval-coeval-chain-wf (adapted from
   eval_comp_law_coeval_s_F_eqs).
   Every equation of Pc is a WHERE copy of the composite block (W1, W2),
   a foreign key equation (FK); J's type algebra has no equations and
   there are no attributes. Differences from the ecl step: no run oc, dc,
   o1 (the statement's own presentations Pc, P1 and hypotheses H19 / H17 /
   H18 replace them), and the premises W1, W2, FK, JA, FB_gen and the
   bridge facts are the statement's own premises, passed on in order. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_coeval_chain_pres Proofs.eval_query_comp_decl
  Proofs.base_saturate.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_wf_iface.
Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

Theorem cwf_F_eqs_proof : cwf_F_eqs.
Proof.
  unfold cwf_F_eqs.
  intros W1 W2 FK JAH FBG DD DN QP ST GU.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  pose proof (JAH TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HJA.
  pose proof (W1 GU DD QP ST TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as W1'.
  pose proof (W2 FBG GU DD DN QP ST TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as W2'.
  pose proof (FK FBG GU DD DN QP ST TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA
    o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as FK'.
  cbv zeta in HJA, W1', W2', FK'.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22).
  destruct HJA as [HJA1 HJA2].
  intros eq Hin.
  destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ H19 eq Hin)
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
    { unfold atts_from. rewrite H11. destruct H10 as [_ HA]. rewrite HA.
      reflexivity. }
    rewrite Hatts in Ea. cbn in Ea. injection Ea as <-.
    apply in_app_or in He. destruct He as [He|He].
    + (* WHERE copies *)
      pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Q1 Q2 Q t b H5 Eb) as Hd.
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
      rewrite H11 in Hk.
      exact (FK' t0 t2' k0 j bs eq Hk Hj Hf Hb).
Qed.

Print Assumptions cwf_F_eqs_proof.
