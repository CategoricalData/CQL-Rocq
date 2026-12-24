(* Step ecl_pth_side_value (Proofs/eval_comp_law_path_iface.v), part t2
. A path k1 (... (kn v)) read in a row rf
   over the read-back tables T2 whose cell at v is the number j0 of an
   o1 row R: ev_trans1 reads it as k1 (... (kn R)), eval_intoX takes
   that to the o1 row X at the end of the chain, and ev_trans2 over T2
   gives X's number. The two facts about o1 used (its foreign keys are
   eval_fk's, T2's are o1's renumbered) are section hypotheses here,
   discharged in the assembly by ecl_o12_o1_fks_proof and
   ecl_o12_t2_proof. Nothing is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.base_term_type Proofs.eval_comp_law_s_read
  Proofs.eval_comp_law_o12_s_t2 Proofs.eval_comp_law_o12_s_o1_fks.
From CqlCoq Require Import Proofs.eval_comp_law_s_w2_rhs
  Proofs.eval_comp_law_path_s_pth_side_value_shape.
Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section T2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation RID := (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
Local Abbreviation VIEW := (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

Context (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att1 Obj)
  (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
  (T2 : sat_tables V Ty En2 Sym Fk2 Att2 row (talg_gen Sk Att1) Obj)
  (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj).

Local Abbreviation INTOX := (eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A).

Hypothesis Hread : ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2).
Hypothesis Hfk : forall k a b Y,
  key_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (a, b) ->
  In a (sch_ens (q_dst Q1)) -> In Y (vw_rows (VIEW o1) a) ->
  exists z, vw_fk (VIEW o1) Y k = Some z /\ In z (vw_rows (VIEW o1) b)
    /\ eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A k Y = ev_ok z.
Hypothesis Ht2 : forall j (Y : row) k z,
  sat_repr T2 j = Some (t_gen Y) -> vw_fk (VIEW o1) Y k = Some z ->
  exists j', sat_fk Fk2_eq_dec T2 k j = Some j' /\ sat_repr T2 j' = Some (t_gen z).

(* A representative of T2 names the row with that number. *)
Lemma ecl_pth_side_value_repr_rid (z : row) j :
  sat_repr T2 j = Some (t_gen z) -> RID o1 z = Some j.
Proof.
  intro H. pose proof Hread as Hr. unfold ecl_read, ecl_tables in Hr.
  destruct (ecl_fks _ _ _ _ _ _ _ _ _ o1) as [fks|er]; [|discriminate].
  injection Hr as E _. rewrite <- E in H. unfold sat_repr in H. cbn [sat_rows] in H.
  apply Proofs.eval_comp_law_o12_s_t2.ecl_o12_t2_repr_in in H as [x Hin].
  apply in_map_iff in Hin as ([j' S] & E0 & Hin). cbn in E0.
  injection E0 as -> _ HS. subst S.
  unfold ecl_numbered in Hin.
  destruct (proj1 (Proofs.eval_comp_law_s_read.ecl_read_s_number_iff V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (ecl_rows o1) (ecl_rows o1) 0 j z) Hin) as (k & _ & _ & Hid).
  unfold ecl_row_id. exact Hid.
Qed.

Lemma ecl_pth_side_value_t2_chain (ks : list Fk2) :
  forall e0 en (R : row) j0
    (rf : eval_row V Ty En3 Sym Fk2 Att2 row (talg_gen Sk Att1) Obj) (v : V),
  ecl_pth_side_value_chain (sch_fks (q_dst Q1)) (sch_ens (q_dst Q1)) ks e0 en ->
  In R (vw_rows (VIEW o1) e0) -> RID o1 R = Some j0 ->
  assoc_lookup V_eq_dec v (er_cells rf) = Some (inl j0) ->
  exists X j,
    INTOX (w2_wrap ks (t_gen R)) = ev_ok X
    /\ In X (vw_rows (VIEW o1) en) /\ RID o1 X = Some j
    /\ ev_trans2 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 row (talg_gen Sk Att1) Obj
         V_eq_dec Fk2_eq_dec Att2_eq_dec (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
         T2 A2 rf (w2_wrap ks (t_gen v)) = ev_ok (inl j).
Proof.
  induction ks as [|k ks IH]; intros e0 en R j0 rf v Hc HR Hj Hv.
  - cbn in Hc. subst e0. exists R, j0. cbn [w2_wrap eval_intoX ev_trans2].
    split; [reflexivity|]. split; [exact HR|]. split; [exact Hj|].
    unfold ev_cell. rewrite Hv. reflexivity.
  - destruct Hc as (e1 & Hk & He1 & Hc).
    destruct (IH e0 e1 R j0 rf v Hc HR Hj Hv) as (Y & j & HY & HYin & HYj & HYt).
    pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hk) as Hlk.
    rewrite <- (Proofs.eval_comp_law_o12_s_o1_fks.o1fks_kl_assoc Fk2_eq_dec) in Hlk.
    destruct (Hfk k e1 en Y Hlk He1 HYin) as (z & Hz & Hzin & Hez).
    pose proof (w2_read_repr V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 T2 A2 Y j Hread HYj) as HrY.
    destruct (Ht2 j Y k z HrY Hz) as (j' & Hsf & Hrz).
    exists z, j'. cbn [w2_wrap eval_intoX ev_trans2].
    rewrite HY. cbn [ev_bind]. split; [exact Hez|].
    split; [exact Hzin|]. split; [exact (ecl_pth_side_value_repr_rid z j' Hrz)|].
    rewrite HYt. cbn [ev_bind]. rewrite Hsf. reflexivity.
Qed.

End T2.

Print Assumptions ecl_pth_side_value_t2_chain.
