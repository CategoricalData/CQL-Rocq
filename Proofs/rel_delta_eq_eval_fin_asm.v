(* Piece rel-delta-eq-eval, target rel_delta_eval_finish: the assembly.
   rdef_assembly derives Spec.rel_delta_eq_eval.rel_delta_eval_finish
   from the steps stated in Proofs/rel_delta_eq_eval_fin_iface.v:
     - both runs finish under the hypotheses, so the iff holds;
     - delta: Proofs.delta_inst_valid.delta_inst_finishes_proof, side
       conditions W1/W2/F/A1/E2 as in Proofs/sd_tri_gap_unit_delta.v,
       E1 = rdef_step_e1;
     - eval: given the finished delta run, rde_ev_ens gives the rows, and
       every eval_fk / eval_att finishes (rdef_step_fk_row,
       rdef_step_att_row with rdef_step_att_ok); the ev_map glue is
       Proofs.rel_delta_eq_eval_fin_evmap.rdef_ev_map_ok.
   No axioms, nothing admitted. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_decide.
From CqlCoq Require Spec.base_schema_check Spec.base_instance_check
  Spec.base_mapping_check Spec.delta_inst Spec.delta_inst_valid
  Spec.rel_toquery Spec.rel_query Spec.eval_inst Spec.rel_delta_eq_eval.
From CqlCoq Require Proofs.eval_id_law Proofs.delta_inst_valid
  Proofs.delta_comp_nested_finishes Proofs.sigma_types_iff_base
  Proofs.base_saturate Proofs.sd_tri_gap_unit_delta
  Proofs.rel_delta_eq_eval_iso
  Proofs.rel_delta_eq_eval_fin_iface Proofs.rel_delta_eq_eval_fin_evmap.

Set Warnings "-register-all".

Lemma rdef_assembly :
  Proofs.rel_delta_eq_eval_fin_iface.rdef_step_e1 ->
  Proofs.rel_delta_eq_eval_fin_iface.rdef_step_att_ok ->
  Proofs.rel_delta_eq_eval_fin_iface.rdef_step_fk_row ->
  Proofs.rel_delta_eq_eval_fin_iface.rdef_step_att_row ->
  Spec.rel_delta_eq_eval.rel_delta_eval_finish.
Proof.
  intros SE1 SAO SFK SAR.
  unfold Spec.rel_delta_eq_eval.rel_delta_eval_finish.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var v F IJ dJ fuelJ JT JA Q q.
  cbv zeta.
  intros HSs HSt HW HIsch HIwf Hsat Htalg HQ.
  assert (Hsat2 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                    (map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in Hsat. rewrite HIsch in Hsat. exact Hsat. }
  (* The delta run finishes. *)
  assert (Hdfin : exists d,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA = Spec.delta_inst.dl_ok d).
  { pose proof HW as HW'. destruct HW' as (_ & _ & _ & W4 & _ & W6 & W7 & _ & W9).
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
      exact (SE1 V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls V_eq_dec java_tys obj_test
        (map_dst F) IJ HSt HIsch HIwf ce Hce).
    - (* E2 *)
      intros e He. destruct (D6 e He) as [_ [s0 [Hl Hr]]].
      unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
        Spec.base_schema_check.eq_ctxe in Hl, Hr.
      split; apply Proofs.sd_tri_gap_unit_delta.sdg1_ov_bool.
      + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hl).
      + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hr). }
  split; [|intros _; exact Hdfin].
  (* The eval run finishes once the delta run has. *)
  intros [d Hd].
  destruct (Proofs.rel_delta_eq_eval_iso.rde_to_query V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec v F Q HQ) as (ens & atts & fks & Hens & Hatts & Hfks & HQe).
  subst Q.
  unfold Spec.eval_inst.eval_inst.
  rewrite (Proofs.rel_delta_eq_eval_iso.rde_ev_ens V_eq_dec En1_eq_dec En2_eq_dec JT v F
    ens atts fks q Hens).
  cbn [Spec.eval_inst.ev_bind].
  pose proof (Proofs.rel_delta_eq_eval_iso.rde_rows_in En1_eq_dec En2_eq_dec JT v F
                (sch_ens (map_src F))) as Hrin.
  match goal with
  | |- exists o, Spec.eval_inst.ev_bind (Spec.eval_inst.ev_map ?f ?rows) _ = _ =>
      destruct (Proofs.rel_delta_eq_eval_fin_evmap.rdef_ev_map_ok f rows) as [fks0 Hf0];
      [|rewrite Hf0; cbn [Spec.eval_inst.ev_bind]]
  end.
  { intros r Hr. apply Hrin in Hr. destruct Hr as (e & en2 & x & He & Hm & Hx & ->).
    apply Proofs.rel_delta_eq_eval_fin_evmap.rdef_ev_map_ok. intros k Hk.
    destruct (SFK V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v F JT JA d ens atts fks
      e en2 x k HSs Hens Hfks Hd He Hm Hx Hk) as [y Hy].
    rewrite Hy. eexists. reflexivity. }
  match goal with
  | |- exists o, Spec.eval_inst.ev_bind (Spec.eval_inst.ev_map ?f ?rows) _ = _ =>
      destruct (Proofs.rel_delta_eq_eval_fin_evmap.rdef_ev_map_ok f rows) as [atts0 Ha0];
      [|rewrite Ha0; cbn [Spec.eval_inst.ev_bind]]
  end.
  { intros r Hr. apply Hrin in Hr. destruct Hr as (e & en2 & x & He & Hm & Hx & ->).
    apply Proofs.rel_delta_eq_eval_fin_evmap.rdef_ev_map_ok. intros a Ha.
    destruct (SAR SAO V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var v F IJ dJ fuelJ
      JT JA d ens atts fks e en2 x a HSs HW HIsch Hsat Htalg Hatts Hd He Hm Hx Ha)
      as [w Hw].
    rewrite Hw. eexists. reflexivity. }
  eexists. reflexivity.
Qed.

Print Assumptions rdef_assembly.
