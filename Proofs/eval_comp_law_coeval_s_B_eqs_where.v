From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.base_transform Spec.eval_coeval_chain Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_query_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval_chain_tf Proofs.eval_coeval_sat_presents
  Proofs.eval_query_check Proofs.eval_comp_law_coeval_kit.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

(* Step ecl_cv_B_eqs_where (piece eval-comp-law). *)

(* A transform applied to a copy (ce_term_map) of a generator/foreign-key
   term is the substitution of the images A x into it. *)
Lemma cv_B_eqs_where_copy {V Ty En Sym Fk Att Obj G1 K1 G2 K2 : Type}
    (G1d : forall x y : G1, {x = y} + {x <> y})
    (K1d : forall x y : K1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att G1 K1 G2 K2 Obj)
    (g0 : V -> G1) (s0 : V -> K1)
    (A : V -> term V Ty Sym Fk Att G2 K2 Obj)
    (s : term V Ty Sym Fk Att V V Obj) :
  Proofs.eval_comp_law_coeval_kit.cv_kit_shape
    (fun x => Spec.base_transform.tf_apply G1d K1d T (t_gen (g0 x)) = inl (A x)) s ->
  Spec.base_transform.tf_apply G1d K1d T
    (Spec.eval_coeval_pres.ce_term_map (fun k => k) (fun a => a) g0 s0 s)
  = inl (ecl_cv_subst A s).
Proof.
  induction s as [x|f args|b u IH|k u IH|v|z|o ty];
    cbn [Proofs.eval_comp_law_coeval_kit.cv_kit_shape]; try contradiction.
  - intro H. rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_subst_fk.
    cbn [Spec.eval_coeval_pres.ce_term_map Spec.base_transform.tf_apply].
    rewrite (IH H). reflexivity.
  - intro H. cbn [Spec.eval_coeval_pres.ce_term_map].
    rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_subst_gen. exact H.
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

  Lemma cv_B_eqs_where_ok_pres o d fuel order reduction require fast XJ XQ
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
    exact (Proofs.eval_comp_law_coeval_kit.cv_kit_ok_pres o d fuel order
      reduction require fast XJ XQ JS JT JA Q out).
  Qed.
End CvOkPres.

Arguments cv_B_eqs_where_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
  RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel
  order reduction require fast XJ XQ JS JT JA Q out _.

Theorem ecl_cv_B_eqs_where_proof : ecl_cv_B_eqs_where.
Proof.
  unfold ecl_cv_B_eqs_where.
  intros Htw Htrs Hfi TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (Htw Htrs Hfi TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HTW. cbv zeta in HTW.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12
    & H13 & H14 & H15 & H16 & H17).
  pose proof (cv_B_eqs_where_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ H16) as HP2.
  pose proof (cv_B_eqs_where_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ H17) as HP1.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2) as Hsch2.
  rewrite H1 in Hsch2.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    H13 H16) as SP2.
  cbv zeta in SP2.
  destruct H3 as (_ & Hwf1s & Hwf1d & _ & Hchk & Hsk1 & Hnd1).
  pose (G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec).
  pose (K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec).
  pose (G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec K3D Att2_eq_dec).
  pose (Pc := Spec.eval_coeval.cv_out_pres oc).
  pose (P2 := Spec.eval_coeval.cv_out_pres o2).
  pose (P1 := Spec.eval_coeval.cv_out_pres o1).
  pose (T2 := Spec.eval_coeval.cv_out_tables o2).
  pose (TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2).
  pose (B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2).
  intros e2 b1 j2 w Eb Hj Hw.
  (* the row and its representative *)
  destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_sat_repr V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec P2 T2 SP2 j2 e2 Hj)
    as (rep & Hrepr & Hen2 & _ & _).
  (* the entity is a target entity of Q1 *)
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 qfuel
    fk_dv1 false Q1 (or_introl Hchk)) as (Htot & _).
  assert (Hs2P : In e2 (sch_ens (inst_sch P2))).
  { unfold P2. rewrite Hsch2.
    apply (proj1 (proj2 Htot)).
    apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup En2_eq_dec e2 (q_ens Q1))).
    exists b1. exact Eb. }
  (* the equation's sides *)
  destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_where_fsort java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk e2 b1 w (proj1 H6) Eb Hw)
    as (en & HL & HR).
  pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape Fk1_eq_dec
    En1_eq_dec V_eq_dec _ _ _ _ HL) as ShL.
  pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape Fk1_eq_dec
    En1_eq_dec V_eq_dec _ _ _ _ HR) as ShR.
  (* the image of each variable *)
  assert (HA : forall x, (exists e, assoc_lookup V_eq_dec x (qb_gens_of (qb_from b1)) = Some e) ->
    Spec.base_transform.tf_apply G2D K2D (Spec.eval_coeval_chain.ccc_transform P1 Pc B)
      (t_gen ((x, j2, e2) : Spec.eval_coeval_pres.ce_gen V En2)) = inl (TR rep x)).
  { intros x (e & He).
    apply Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in in He.
    assert (HB : B (x, j2, e2) = TR rep x).
    { unfold B, ecl_cv_B. cbv iota beta zeta. rewrite Hrepr. reflexivity. }
    pose proof (Proofs.eval_coeval_chain_tf.ccc_tf_apply_gen G2D K2D P1 Pc B
       (x, j2, e2) e
       (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 x j2 e2 b1 e
          Hs2P Hj Eb He)) as E.
    rewrite HB in E. exact E. }
  pose proof (HTW e2 rep b1 w Hen2 Eb Hw) as HPV.
  exists (ecl_cv_subst (TR rep) (ieq_lhs w)), (ecl_cv_subst (TR rep) (ieq_rhs w)).
  split; [|split; [|exact HPV]].
  - exact (cv_B_eqs_where_copy G2D K2D _ _ _ _ _
      (Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono _ _ _ HA ShL)).
  - exact (cv_B_eqs_where_copy G2D K2D _ _ _ _ _
      (Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono _ _ _ HA ShR)).
Qed.

Print Assumptions ecl_cv_B_eqs_where_proof.
