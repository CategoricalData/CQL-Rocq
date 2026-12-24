(* Proof of rdec_step_gens_fun (piece rel-delta-eq-eval, co-eval half).
   A generator (v, j, t) of coeval_pres carries the FROM variable v of
   the block of t; the block built by to_coquery lists its entity-sorted
   variables as gen_name n for the distinct numbers n = 1000, 1001,...
   and gen_name is one to one, so v has one entity there. *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval Proofs.base_map_comp Proofs.rel_delta_eq_eval_cv_iface.
Import Spec.pi_coquery.

Lemma gf_numbered_fun {A : Type} (l : list A) : forall n k a b,
  In (k, a) (cq_numbered n l) -> In (k, b) (cq_numbered n l) -> a = b.
Proof.
  induction l as [| x l IH]; intros n k a b Ha Hb.
  - cbn in Ha. contradiction.
  - unfold cq_numbered in *. cbn [length seq combine] in Ha, Hb.
    destruct Ha as [Ha | Ha]; destruct Hb as [Hb | Hb].
    + congruence.
    + exfalso. injection Ha as <- _.
      apply (in_combine_l _ _ _ _) in Hb. apply in_seq in Hb. lia.
    + exfalso. injection Hb as <- _.
      apply (in_combine_l _ _ _ _) in Ha. apply in_seq in Ha. lia.
    + exact (IH _ _ _ _ Ha Hb).
Qed.

#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

Section GF.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Hypothesis Hinj : forall n m, gen_name n = gen_name m -> n = m.

Local Abbreviation ent_of := (cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M).

Lemma gf_entity e sk0 c :
  ent_of e sk0 = cq_ok c ->
  forall v en en',
    In (v, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))) ->
    In (v, en') (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))) ->
    en = en'.
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  intros v en en'. cbn [ce_block Spec.rel_query.qb_from].
  rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
  intros H1 H2.
  apply in_map_iff in H1 as [[k1 [r1 x1]] [E1 I1]].
  apply in_map_iff in H2 as [[k2 [r2 x2]] [E2 I2]].
  cbn in E1, E2. injection E1 as E1 F1. injection E2 as E2 F2.
  rewrite <- E2 in E1. apply Hinj in E1. subst k2.
  rewrite <- F1, <- F2.
  pose proof (gf_numbered_fun _ _ _ _ _ I1 I2) as Hx. congruence.
Qed.

Lemma gf_block t b Q :
  to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
  Spec.rel_query.q_block_of En2_eq_dec Q t = Some b ->
  forall v en en',
    In (v, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) ->
    In (v, en') (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) ->
    en = en'.
Proof.
  intros H Hb.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M Q H)
    as [cs [Hcs [Hq _]]].
  apply assoc_lookup_in in Hb. rewrite Hq in Hb.
  destruct (block_of_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name size dY fuel M
    t b cs
    (proj2 (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M _ _ _ Hcs)) Hb) as [c [e0 [sk [Hent [Hen Hbl]]]]].
  subst b. exact (gf_entity _ _ _ Hent).
Qed.
End GF.

Lemma rdec_step_gens_fun_proof : Proofs.rel_delta_eq_eval_cv_iface.rdec_step_gens_fun.
Proof.
  unfold rdec_step_gens_fun.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  intros Hsw Htw Hts Hnd Hmw Hmr Hsch Hiw Hex Hsat Hta Hg1 Hg2 Hg3 Hdy Hq Hcv Hd
    gg e e' H1 H2.
  pose proof (coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (Spec.base_mapping.map_dst F) JT JA Q) as Hok.
  cbv zeta in Hok.
  destruct (proj1 (Hok out) Hcv) as (P0 & C & T0 & A & R & Hout & HCHK & _).
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  rewrite Hout in H1, H2. cbn [Spec.eval_coeval.cv_out_pres] in H1, H2.
  destruct (cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP gg e H1)
    as [v [j [t [b [E1 [Ht [Hj [Hb Hv]]]]]]]].
  destruct (cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP gg e' H2)
    as [v' [j' [t' [b' [E2 [Ht' [Hj' [Hb' Hv']]]]]]]].
  rewrite E1 in E2. injection E2 as <- <- <-.
  rewrite Hb in Hb'. injection Hb' as <-.
  eapply (gf_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name _ dY fuelY F
    Hg1 t b Q Hq Hb v e e' Hv Hv').
Qed.

Print Assumptions rdec_step_gens_fun_proof.
