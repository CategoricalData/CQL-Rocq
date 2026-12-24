(* Step rdec_step_delta_ok (piece rel-delta-eq-eval, co-eval half).
   Delta finishes under the hypotheses of rel_delta_coeval_iso. The proof is
   the delta side of rdef_assembly (Proofs/rel_delta_eq_eval_fin_asm.v):
   delta_inst_valid.delta_inst_finishes_proof with W1/W2/F/A1 from the
   well-formedness of S, T and the mapping, E1 from
   Proofs.rel_delta_eq_eval_fin_e1.rdef_step_e1_proof, and E2 from sch_wf T.
   No axioms; every step is proved. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_decide.
From CqlCoq Require Spec.base_schema_check Spec.base_instance_check
  Spec.base_mapping_check Spec.delta_inst Spec.delta_inst_valid
  Spec.rel_toquery Spec.rel_query Spec.eval_inst.
From CqlCoq Require Proofs.eval_id_law Proofs.delta_inst_valid
  Proofs.delta_comp_nested_finishes Proofs.sigma_types_iff_base
  Proofs.base_saturate Proofs.sd_tri_gap_unit_delta
  Proofs.rel_delta_eq_eval_fin_e1
  Proofs.rel_delta_eq_eval_cv_iface.

Set Warnings "-register-all".

Lemma rdec_step_delta_ok_proof : Proofs.rel_delta_eq_eval_cv_iface.rdec_step_delta_ok.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_iface.rdec_step_delta_ok.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name
    dY fuelY Q o d fuel order reduction rq fa XJ XQ out.
  cbv zeta.
  intros HSs HSt HSts HNd HW Hresp HIsch HIwf Hex Hsat Htalg
    _ _ _ _ _ _ _.
  (* The delta run finishes. *)
  assert (Hsat2 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                    (map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in Hsat. rewrite HIsch in Hsat. exact Hsat. }
  pose proof HW as HW'. destruct HW' as (_ & _ & _ & W4 & _ & W6 & W7 & _ & W9).
  pose proof HSt as HSd'. destruct HSd' as (_ & _ & _ & _ & D5 & D6).
  eapply (Proofs.delta_inst_valid.delta_inst_finishes_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F dJ fuelJ (inst_collage IJ) JT JA Hsat2 Htalg).
  - (* W1 *)
    intros en Hen.
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc En1_eq_dec _ en
      (W7 en Hen)) as [en2 He].
    exists en2. split; [exact He|].
    exact (proj1 (W4 en en2 (Proofs.delta_comp_nested_finishes.dcn_assoc_in _ _ _ _ He))).
  - (* W2 *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    exact (proj1 (D5 k e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk))).
  - (* F *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    assert (Hh : has_key (sch_fks (map_src F)) k)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k (W9 k Hh))
      as [[q0 p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var F HW (map_dst F)
      (fun _ _ => iff_refl _) k e e' q0 p Hk Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q0, f', q0, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe].
  - (* A1 *)
    exact (Proofs.delta_comp_nested_finishes.dcn_A1 En1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var F HW (map_dst F)
      (fun _ _ => iff_refl _) (fun _ _ => iff_refl _)).
  - (* E1 *)
    intros ce Hce.
    exact (Proofs.rel_delta_eq_eval_fin_e1.rdef_step_e1_proof
      V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls V_eq_dec java_tys obj_test
      (map_dst F) IJ HSt HIsch HIwf ce Hce).
  - (* E2 *)
    intros e He. destruct (D6 e He) as [_ [s0 [Hl Hr]]].
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in Hl, Hr.
    split; apply Proofs.sd_tri_gap_unit_delta.sdg1_ov_bool.
    + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hl).
    + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hr).
Qed.

Print Assumptions rdec_step_delta_ok_proof.
