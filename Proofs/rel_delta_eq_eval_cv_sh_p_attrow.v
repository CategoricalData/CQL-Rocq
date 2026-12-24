(* rdec_sh_p_attrow (piece rel-delta-eq-eval): delta's attribute
   tables are total. From delta_inst_atts_proof: at a row of e, the
   attribute table has an entry for each attribute of S out of e. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.eval_id_law Spec.rel_delta_eq_eval Proofs.delta_inst_valid.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.

Lemma rdpa_row_lookup {R X : Type} (dec : forall x y : R, {x = y} + {x <> y})
    (r : R) (l : list (R * X)) :
  Spec.eval_id_law.eil_row_lookup
    (fun r s => if dec r s then true else false) r l
  = Spec.base_saturate.key_lookup dec r l.
Proof.
  induction l as [|[k v] l IH]; [reflexivity|].
  cbn [Spec.eval_id_law.eil_row_lookup Spec.base_saturate.key_lookup].
  destruct (dec r k); [reflexivity|exact IH].
Qed.

Lemma rdec_sh_p_attrow_proof : rdec_sh_p_attrow.
Proof.
  unfold rdec_sh_p_attrow. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl a e ty l r Hkey Hl Hr.
  cbn in Hl. injection Hl as <-.
  apply nodup_In in Hr. apply in_map_iff in Hr.
  destruct Hr as [[r' e'] [Er Hf]]. cbn in Er. subst r'.
  apply filter_In in Hf. destruct Hf as [Hrow Hb]. cbn in Hb.
  destruct (En1_eq_dec e' e) as [->|]; [|discriminate Hb].
  assert (Hsat2 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                    (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in HJT. rewrite HIS in HJT. exact HJT. }
  pose proof (Proofs.delta_inst_valid.atts_from_of_key En1_eq_dec Att1_eq_dec
    (Spec.base_mapping.map_src F) e a ty Hkey) as Haf.
  destruct (Proofs.delta_inst_valid.delta_inst_atts_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F dJ fuelJ (Spec.base_mapping.map_dst F) (inst_collage IJ) JT JA dl r e a ty
      Hsat2 HJA Hdl Hrow Haf) as (img & w & al & _ & _ & Hal & Hkl).
  exists w.
  cbn [Spec.rel_delta_eq_eval.rde_delta_view].
  unfold Spec.rel_delta_eq_eval.rde_delta_view, Spec.eval_id_law.eil_att.
  cbn [Spec.eval_id_law.eil_att].
  rewrite (rdpa_row_lookup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)).
  rewrite Hal. exact Hkl.
Qed.

Print Assumptions rdec_sh_p_attrow_proof.
