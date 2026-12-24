(* rdec_sh_vals: the accepted values of lifted terms in P are those of
   the terms in eil_talg_pres T JA. Pattern: Proofs/eval_id_law_c4_vals_up.v.
   rde_up is eil_up (same ce_term_map), so objects are kept; P's schema is S
   (coeval_tables_schema, to_coquery_schemas), and sch_ts S = sch_ts T. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.eval_id_law.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_schema_check
  Spec.pi_coquery Spec.eval_coeval Spec.rel_query Spec.pi_universal
  Spec.base_typeside Spec.rel_delta_eq_eval.
From CqlCoq Require Proofs.eval_coeval Proofs.pi_coquery Proofs.base_term.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.

Lemma rdv_up_sym {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type} (f : Sym)
    (args : list (talg_term V Ty Sym Sk Att2 Obj)) :
  @Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj (t_sym f args)
  = t_sym f (map (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj) args).
Proof.
  unfold Spec.rel_delta_eq_eval.rde_up.
  cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
Qed.

Lemma rdv_objs_up {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type} :
  forall u : talg_term V Ty Sym Sk Att2 Obj,
  term_objs (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj u)
  = term_objs u.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
    (talg_gen Sk Att2) Obj
    (fun u => term_objs (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj u)
              = term_objs u) _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros f args HF. rewrite rdv_up_sym. cbn [term_objs].
    induction args as [|u us IH]; [reflexivity|].
    inversion HF as [|u0 us0 Hu Hus]; subst. cbn [map flat_map].
    rewrite Hu, (IH Hus). reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

Lemma rdv_flat_objs {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type}
    (ts : list (talg_term V Ty Sym Sk Att2 Obj)) :
  flat_map term_objs (map (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj) ts)
  = flat_map term_objs ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [map flat_map]. rewrite rdv_objs_up, IH. reflexivity.
Qed.

Theorem rdec_sh_vals_proof : rdec_sh_vals.
Proof.
  unfold rdec_sh_vals. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd ts.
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
  cbv zeta in Hsc.
  specialize (Hsc Hcoe).
  assert (Hsorts : Spec.base_sig.sig_sorts
            (col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out)))
          = Spec.base_sig.sig_sorts
            (col_sig (inst_collage (Spec.eval_id_law.eil_talg_pres
               (Spec.base_mapping.map_dst F) JA)))).
  { assert (E1 : col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))
              = Spec.base_typeside.ts_sig
                  (Spec.base_schema.sch_ts (Spec.base_mapping.map_src F)))
      by (rewrite <- Hqs, <- Hsc; reflexivity).
    assert (E2 : col_sig (inst_collage (Spec.eval_id_law.eil_talg_pres
                    (Spec.base_mapping.map_dst F) JA))
              = Spec.base_typeside.ts_sig
                  (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F)))
      by reflexivity.
    rewrite E1, E2, HTS. reflexivity. }
  unfold Spec.pi_universal.pu_term_values.
  rewrite Hsorts.
  f_equal.
  apply rdv_flat_objs.
Qed.

Print Assumptions rdec_sh_vals_proof.
