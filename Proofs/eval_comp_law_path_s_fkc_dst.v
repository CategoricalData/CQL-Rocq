(* Step ecl_fkc_dst (see Proofs/eval_comp_law_path_iface.v).
   Plan. The target entity e' of a foreign key of Q2's target schema is
   an entity of that schema (sch_wf of q_dst Q2, from ecl_query_ok Q2).
   Then the step ecl_s_decl, already proved (Proofs/eval_comp_law_s_decl.v),
   gives for e' the composite block b, the Q2 block b2 and the pairs ps,
   and its FROM is qc_from_of ps. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Proofs.eval_comp_law_path_iface.
From CqlCoq Require Proofs.eval_comp_law_s_decl.
From CqlCoq Require Spec.base_saturate Spec.base_schema_check Spec.base_schema Spec.eval_comp_law Spec.rel_query.
Set Warnings "-register-all".

(* A value found by key_lookup is an entry of the list. *)
Lemma ecl_fkc_dst_key_in {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  Spec.base_saturate.key_lookup K_eq_dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros H.
  - discriminate H.
  - destruct (K_eq_dec k k') as [<-|Hne].
    + injection H as <-. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Theorem ecl_fkc_dst_proof : ecl_fkc_dst.
Proof.
  unfold ecl_fkc_dst.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hctx k e e' Hk.
  pose proof Hctx as Hctx0.
  unfold ecl_pth_ctx in Hctx0.
  destruct Hctx0 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  (* e' is an entity of q_dst Q2, by sch_wf of the target of Q2. *)
  pose proof H4 as H4w.
  unfold Spec.eval_comp_law.ecl_query_ok in H4w.
  destruct H4w as (_ & _ & Hw2 & _).
  unfold Spec.base_schema_check.sch_wf in Hw2.
  destruct Hw2 as (_ & _ & _ & _ & Hfk & _).
  assert (Hink : In (k, (e, e')) (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2))).
  { exact (ecl_fkc_dst_key_in Fk3_eq_dec k _ _ Hk). }
  destruct (Hfk _ _ _ Hink) as [Hin' _].
  destruct (Proofs.eval_comp_law_s_decl.ecl_s_decl_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e' Hin')
    as (b & b2 & ps & w1 & w2 & Hb & Hb2 & Hps & _ & _ & Hfrom & _).
  exists b, b2, ps.
  repeat split; assumption.
Qed.

Print Assumptions ecl_fkc_dst_proof.
