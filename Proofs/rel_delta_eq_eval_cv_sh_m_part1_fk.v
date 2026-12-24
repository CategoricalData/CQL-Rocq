(* Gap rdec_m1_fk of piece rdec_sh_m_part1 (piece rel-delta-eq-eval): v1's foreign keys are total on rows and land in the target
   entity. From delta_inst_fks_land_proof (Proofs/delta_inst_valid.v);
   the hypotheses W2 and F are built as in pf_do_fk
   (Proofs/rel_delta_eq_eval_cv_sh_p_fkgen_do.v). *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_schema_check
  Spec.base_mapping_check Spec.base_term_type Spec.delta_inst Spec.delta_inst_valid
  Spec.pi_coquery Spec.eval_coeval Spec.rel_query Spec.eval_id_law
  Spec.rel_delta_eq_eval.
From CqlCoq Require Proofs.eval_coeval Proofs.pi_coquery Proofs.delta_inst_valid
  Proofs.delta_comp_nested_finishes Proofs.base_saturate.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gaps.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma m1fk_row_lookup {En : Type} (dec : forall x y : En, {x = y} + {x <> y})
    {X : Type} (r : Spec.delta_inst.delta_row En) (l : list (Spec.delta_inst.delta_row En * X)) :
  Spec.eval_id_law.eil_row_lookup
    (fun r s => if Spec.delta_inst.delta_row_eq_dec dec r s then true else false) r l
  = key_lookup (Spec.delta_inst.delta_row_eq_dec dec) r l.
Proof.
  induction l as [|[r' x] l IH]; [reflexivity|].
  cbn. destruct (Spec.delta_inst.delta_row_eq_dec dec r r'); [reflexivity|exact IH].
Qed.

Lemma m1fk_lookup_first {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dK k l = Some v -> In (k, v) (first_keys dK l).
Proof.
  induction l as [|[k0 v0] l IH]; cbn; [discriminate|].
  destruct (dK k k0) as [e|n].
  - intros H. injection H as <-. left. rewrite e. reflexivity.
  - intros H. right. apply filter_In. split; [exact (IH H)|].
    cbn. destruct (dK k k0) as [E|_]; [exfalso; apply n; exact E|reflexivity].
Qed.

Lemma m1fk_car {En1 Fk1 Att1 : Type} (dec : forall x y : En1, {x = y} + {x <> y})
    (Fdec : forall x y : Fk1, {x = y} + {x <> y})
    (Adec : forall x y : Att1, {x = y} + {x <> y})
    {V Ty Sym Sk Att2 Obj : Type}
    (dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) e x :
  rsh_car (Spec.rel_delta_eq_eval.rde_delta_view dec Fdec Adec dl) e x
  <-> In (x, e) (Spec.delta_inst.dlo_rows dl).
Proof.
  unfold rsh_car, Spec.rel_delta_eq_eval.rde_delta_view. cbn. split.
  - intros [l [E H]]. injection E as <-. apply nodup_In in H.
    apply in_map_iff in H as [[x' e'] [Ex H]]. cbn in Ex. subst x'.
    apply filter_In in H as [H Hb]. cbn in Hb.
    destruct (dec e' e) as [<-|_]; [exact H|discriminate].
  - intro H. eexists. split; [reflexivity|]. apply nodup_In.
    apply in_map_iff. exists (x, e). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn. destruct (dec e e); [reflexivity|].
    exfalso; auto.
Qed.

Lemma rdec_m1_fk_proof : rdec_m1_fk.
Proof.
  unfold rdec_m1_fk. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl k e1 e2 x Hk Hx.
  (* P's schema is S *)
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hsc.
  cbv zeta in Hsc. specialize (Hsc Hcoe). rewrite Hqs in Hsc.
  rewrite Hsc in Hk.
  apply m1fk_car in Hx.
  assert (HS0 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                  (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in HJT. rewrite HIS in HJT. exact HJT. }
  assert (HW := Hmw). destruct HW as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  assert (HSs := HwfS). destruct HSs as (_ & _ & _ & _ & D5 & _).
  assert (W2 : forall k0 e e',
            In (k0, (e, e')) (first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F))).
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    exact (proj1 (D5 k0 e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0))). }
  assert (FF : forall k0 e e',
            In (k0, (e, e')) (first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1_eq_dec F e = Some f
              /\ Spec.base_mapping.map_en_img En1_eq_dec F e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1_eq_dec F k0 = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst F) f p = Some f').
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    assert (Hhk : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F)) k0)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k0
                (W9 k0 Hhk)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var F Hmw
      (Spec.base_mapping.map_dst F)
      (fun _ _ => iff_refl _) k0 e e' q p Hk0 Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  assert (Hfk : In (k, e2) (fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src F) e1)).
  { unfold fks_from. apply in_map_iff. exists (k, (e1, e2)). split; [reflexivity|].
    apply filter_In. split; [exact (m1fk_lookup_first _ _ _ _ Hk)|].
    cbn. destruct (En1_eq_dec e1 e1); [reflexivity|exfalso; auto]. }
  destruct (Proofs.delta_inst_valid.delta_inst_fks_land_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F dJ fuelJ (inst_collage IJ) JT JA dl x e1 e2 k HS0 HJA Hdl W2 FF Hx Hfk)
    as (fl & r'' & Hfl & Hr'' & Hin'').
  exists r''. split.
  - unfold Spec.rel_delta_eq_eval.rde_delta_view. cbn [Spec.eval_id_law.eil_fk].
    rewrite m1fk_row_lookup, Hfl. exact Hr''.
  - apply m1fk_car. exact Hin''.
Qed.

Print Assumptions rdec_m1_fk_proof.
