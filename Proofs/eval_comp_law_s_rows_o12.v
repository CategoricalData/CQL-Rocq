(* Step ecl_s_rows_o12: rows of o12 via the block step. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop.
From CqlCoq Require Proofs.eval_query_comp_decl Proofs.eval_query_comp_core.
From CqlCoq Require Import Proofs.eval_comp_law_s_rows_o.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Theorem ecl_s_rows_o12_proof : ecl_s_rows_o12.
Proof.
  unfold ecl_s_rows_o12, ecl_l_rows_o12.
  intros Hblk Hwhere.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros Hsrc Hnm HQ1 HQ2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans
    Hrun Hrun1 Hread Hrun2.
  pose proof (Hwhere V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk
    Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12 Hsrc Hnm HQ1 HQ2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans
    Hrun Hrun1 Hread Hrun2) as HW.
  unfold ecl_rows_char. intros e He.
  (* the run of Q2 *)
  unfold E.eval_inst in Hrun2.
  apply ecl_bind_inv in Hrun2 as [ens [Hens Hrun2]]. cbn zeta beta in Hrun2.
  apply ecl_bind_inv in Hrun2 as [fks [_ Hrun2]]. cbn beta in Hrun2.
  apply ecl_bind_inv in Hrun2 as [atts [_ Hrun2]]. cbn beta in Hrun2.
  inversion Hrun2; subst.
  unfold E.ev_ens in Hens.
  destruct (ecl_map_all _ _ _ Hens e He) as [b0 [Hf0 Hb0]].
  pose proof (ro_ens_fst V_eq_dec En2_eq_dec En3_eq_dec T2 (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) Q2 e b0 Hf0)
    as Hfst0.
  destruct b0 as [e0 [vs rs]]. cbn in Hfst0. subst e0.
  (* the block of e and its run *)
  pose proof Hf0 as Hc. cbn beta in Hc.
  apply ecl_bind_inv in Hc as [bq0 [Hbq0 Hc]].
  destruct (q_block_of En3_eq_dec Q2 e) as [bq|] eqn:Eb; cbn in Hbq0;
    [|discriminate].
  injection Hbq0 as <-.
  cbn beta in Hc. apply ecl_bind_inv in Hc as [pr' [Hev Hc]]. cbn beta in Hc.
  inversion Hc; subst.
  (* the lookup of e in the output *)
  assert (Hkl : Spec.base_saturate.key_lookup En3_eq_dec e ens = Some (vs, rs)).
  { apply ro_kl_det; [exact Hb0|].
    intros k' v' Hi Hk. subst k'.
    destruct (ecl_map_in _ _ _ Hens (e, v') Hi) as [a [Ha Hfa]].
    pose proof (ro_ens_fst V_eq_dec En2_eq_dec En3_eq_dec T2 (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) Q2 a (e, v') Hfa)
      as Hfa'.
    cbn in Hfa'. subst a.
    cbn beta in Hfa. rewrite Eb in Hfa.
    apply ecl_bind_inv in Hfa as [bq1 [Hb1 Hc1]]. cbn in Hb1.
    injection Hb1 as Hb1e. subst bq1.
    cbn beta in Hc1. apply ecl_bind_inv in Hc1 as [pr1 [Hev1 Hc1]].
    cbn beta in Hc1. inversion Hc1; subst.
    congruence. }
  exists bq. split; [reflexivity|].
  cbn [Spec.eval_comp_law.ecl_out_view Spec.eval_comp_law.vw_rows
       Spec.eval_inst.evo_ens].
  rewrite Hkl. cbn [snd].
  
  assert (Hnd : NoDup (map fst (qb_from bq))).
  { destruct HQ2 as (_ & _ & _ & _ & _ & _ & Hn). exact (Hn e bq Eb). }
  (* the typing step gives the WHERE of the block *)
  intros r.
  refine (Hblk V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
    (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
    V_eq_dec En2_eq_dec T2 (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) e bq vs rs
    (fun l r' => (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) [] l r' = d_equal)
    Hev Hnd ?[Hp] r).
  intros Hne r0 Hfit.
  refine (ro_eqs_mono V_eq_dec T2 _ _ _ _ _ ?[Hm]
    (HW e bq Eb Hne r0 Hfit)).
  intros l r' _.
  split; [intro H; exact H|].
  intros Hn Hc2. rewrite Hn in Hc2. discriminate.
Qed.

Print Assumptions ecl_s_rows_o12_proof.
