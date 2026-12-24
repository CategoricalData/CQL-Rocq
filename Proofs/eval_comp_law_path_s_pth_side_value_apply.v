(* Step ecl_pth_side_value (Proofs/eval_comp_law_path_iface.v), part apply
. Along a chain of foreign keys ks from e0 to
   en, qc_compose of Q1 succeeds, and a path over en's FROM generators
   whose value in X = intoX (ks (R)) is c is carried by qc_apply to a
   path over e0's FROM generators whose value in R is c. The one fact
   about Q1's transforms used (each exists and sends each generator to a
   path) is the section hypothesis HK, discharged in the assembly from
   eqc_accepted_built. Nothing is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.rel_query Spec.eval_inst.
From CqlCoq Require Spec.eval_query_comp Proofs.base_term_type.
From CqlCoq Require Import Proofs.eval_comp_law_s_w2_rhs
  Proofs.eval_comp_law_s_fk_commute_gen Proofs.eval_comp_law_s_fk_commute_cells
  Proofs.eval_comp_law_path_s_pth_side_value_shape.
Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* tf_apply succeeds on a path whose generators all have images that are
   paths, and gives a path. *)
Lemma ecl_pth_side_value_tfap {V Ty En1 Sym Fk1 Att1 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (h : transform V Ty En1 Sym Fk1 Att1 V V V V Obj) (P P' : V -> Prop) :
  (forall g, P g -> exists u, tf_gen_img V_eq_dec h g = Some u /\ ecl_fkc_path P' u) ->
  forall t : q_term V Ty Sym Fk1 Att1 Obj, ecl_fkc_path P t ->
  exists t', tf_apply V_eq_dec V_eq_dec h t = inl t' /\ ecl_fkc_path P' t'.
Proof.
  intros Hg t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty];
    intros Hp; cbn in Hp; try contradiction.
  - destruct (IH Hp) as (a' & Ea & Hpa). exists (t_fk k a').
    cbn [tf_apply]. rewrite Ea. split; [reflexivity|exact Hpa].
  - destruct (Hg g Hp) as (u & Eu & Hu). exists u.
    cbn [tf_apply]. rewrite Eu. split; [reflexivity|exact Hu].
Qed.

Section Apply.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}).
Context (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
  (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att1 Obj).

Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation tr2 := (ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A).
Local Abbreviation INTOX := (eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A).
Local Abbreviation COMPOSE := (Spec.eval_query_comp.qc_compose V Ty En1 Sym Fk1 Att1
  En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls En2_eq_dec Fk2_eq_dec Q1).
Local Abbreviation APPLY := (Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1
  En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec).

(* g is a FROM generator of Q1's block of e. *)
Definition ecl_pth_side_value_gp (e : En2) (g : V) : Prop :=
  exists bb, q_block_of En2_eq_dec Q1 e = Some bb
    /\ In g (map fst (qb_gens_of (qb_from bb))).

Hypothesis HK : forall k e1 e2,
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
  exists Tk, q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl Tk
    /\ forall g, ecl_pth_side_value_gp e2 g ->
       ev_mem V V_eq_dec g (map fst (inst_gens (tf_src Tk))) = true
       /\ exists u, tf_gen_img V_eq_dec Tk g = Some u
          /\ ecl_fkc_path (ecl_pth_side_value_gp e1) u.

Lemma ecl_pth_side_value_compose (ks : list Fk2) :
  forall e0 en,
  ecl_pth_side_value_chain (sch_fks (q_dst Q1)) (sch_ens (q_dst Q1)) ks e0 en ->
  (exists bb, q_block_of En2_eq_dec Q1 e0 = Some bb) ->
  exists ts, COMPOSE ks en = inl ts.
Proof.
  induction ks as [|k ks IH]; intros e0 en Hc [bb Hbb].
  - cbn in Hc. subst e0. exists []. cbn. rewrite Hbb. reflexivity.
  - destruct Hc as (e1 & Hk & _ & Hc).
    destruct (IH e0 e1 Hc (ex_intro _ bb Hbb)) as [ts Hts].
    pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hk) as Hlk.
    destruct (HK k e1 en Hlk) as (Tk & HTk & _).
    exists ((k, Tk) :: ts). cbn [Spec.eval_query_comp.qc_compose].
    rewrite Hlk, Hts, HTk. reflexivity.
Qed.

Lemma ecl_pth_side_value_transport (ks : list Fk2) :
  forall e0 en (R X : row) ts,
  ecl_pth_side_value_chain (sch_fks (q_dst Q1)) (sch_ens (q_dst Q1)) ks e0 en ->
  INTOX (w2_wrap ks (t_gen R)) = ev_ok X ->
  COMPOSE ks en = inl ts ->
  forall w c, ecl_fkc_path (ecl_pth_side_value_gp en) w -> tr2 X w = ev_ok c ->
  exists w', APPLY ts w = inl w'
    /\ ecl_fkc_path (ecl_pth_side_value_gp e0) w' /\ tr2 R w' = ev_ok c.
Proof.
  induction ks as [|k ks IH]; intros e0 en R X ts Hc HX Hts w c Hw Hwc.
  - cbn in Hc. subst e0. cbn in HX. injection HX as <-.
    cbn [Spec.eval_query_comp.qc_compose] in Hts.
    destruct (q_block_of En2_eq_dec Q1 en); [|discriminate Hts].
    injection Hts as <-. exists w. cbn. split; [reflexivity|]. split; assumption.
  - destruct Hc as (e1 & Hk & _ & Hc).
    pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hk) as Hlk.
    cbn [w2_wrap eval_intoX] in HX.
    destruct (INTOX (w2_wrap ks (t_gen R))) as [Y|st] eqn:EY; cbn [ev_bind] in HX;
      [|discriminate HX].
    cbn [Spec.eval_query_comp.qc_compose] in Hts. rewrite Hlk in Hts.
    destruct (COMPOSE ks e1) as [ts'|er] eqn:Ets; [|discriminate Hts].
    destruct (HK k e1 en Hlk) as (Tk & HTk & Hg).
    rewrite HTk in Hts. injection Hts as <-.
    destruct (ecl_pth_side_value_tfap V_eq_dec Tk (ecl_pth_side_value_gp en)
      (ecl_pth_side_value_gp e1)
      (fun g Hp => proj2 (Hg g Hp)) w Hw) as (w1 & Ew1 & Hw1).
    assert (Hc1 : tr2 Y w1 = ev_ok c).
    { apply (ecl_fkc_subst V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A Tk
               (ecl_pth_side_value_gp en) X Y) with (t := w); try assumption.
      intros g u c0 Hp Hu Hz.
      exact (ecl_fkc_cells V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Sk_eq_dec Q1 T A k Y X e1 en Tk HX Hlk HTk g u c0
        (proj1 (Hg g Hp)) Hu Hz). }
    destruct (IH e0 e1 R Y ts' Hc EY Ets w1 c Hw1 Hc1) as (w' & Ew' & Hw' & Hc').
    exists w'. cbn [Spec.eval_query_comp.qc_apply]. rewrite Ew1.
    split; [exact Ew'|]. split; assumption.
Qed.

End Apply.

Print Assumptions ecl_pth_side_value_transport.
Print Assumptions ecl_pth_side_value_compose.
