(* Piece rel-delta-eq-eval, step fk_row: the foreign-key branch of
   rel_delta_eval_iso_proof (Proofs/rel_delta_eq_eval_iso.v) without the
   view. Proves rdef_step_fk_row. The key lookup is taken from keys_agree
   of sch_wf (clause 2), not from the evaluation. No axioms, no proof gaps.
   *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.rel_query
  Spec.base_term_type Spec.base_schema_check Spec.base_instance_check
  Spec.base_mapping_check Spec.delta_inst Spec.delta_inst_valid
  Spec.rel_toquery Spec.eval_inst.
From CqlCoq Require Proofs.eval_id_law Proofs.base_term_type
  Proofs.base_saturate_correct Proofs.delta_inst_valid
  Proofs.rel_delta_eq_eval_iso Proofs.rel_delta_eq_eval_fin_iface.

Set Warnings "-register-all".

Lemma rdef_step_fk_row_proof : Proofs.rel_delta_eq_eval_fin_iface.rdef_step_fk_row.
Proof.
  unfold Proofs.rel_delta_eq_eval_fin_iface.rdef_step_fk_row.
  cbv zeta.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test v F JT JA d ens atts fks e en2 x k.
  intros HSs Hens Hfks Hd He Hm Hx Hk.
  destruct HSs as (_ & Hkfk & _ & _ & Hsf & _).
  (* the fk entry of k out of e, from the evaluation's list of fks *)
  unfold Spec.eval_inst.ev_fks_from in Hk.
  apply in_map_iff in Hk. destruct Hk as ([k' [e0 e']] & Hkeq & Hf).
  cbn [fst] in Hkeq. subst k'.
  apply filter_In in Hf. destruct Hf as [Hin Hb].
  cbn [fst snd] in Hb.
  destruct (En1_eq_dec e0 e) as [He0|N]; [subst e0|discriminate Hb].
  destruct (Hsf k e e' Hin) as [He' _].
  (* keys_agree: the entry is the one the lookup finds *)
  assert (Hal : Spec.base_term_type.assoc_lookup Fk1_eq_dec k
                  (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F)) = Some (e, e')).
  { apply (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fk1_eq_dec _ _ _)).
    apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Fk1_eq_dec _ _ _ Hkfk)).
    exact Hin. }
  assert (Hk0 : Spec.base_saturate.key_lookup Fk1_eq_dec k
                  (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F)) = Some (e, e')).
  { rewrite Proofs.eval_id_law.key_lookup_assoc. exact Hal. }
  assert (Hkf : In (k, e') (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src F) e)).
  { unfold Spec.base_saturate.fks_from. apply in_map_iff. exists (k, (e, e')).
    split; [reflexivity|]. apply filter_In.
    split; [exact (Proofs.base_saturate_correct.key_first _ _ _ _ _ _ Hk0)|].
    cbn [fst snd]. destruct (En1_eq_dec e e) as [_|N']; [reflexivity|contradiction N'; reflexivity]. }
  (* the row (e, x) is a row of the delta run *)
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F JT JA d (e, x) e Hd) as Hdr.
  assert (Hrow : In ((e, x), e) (Spec.delta_inst.dlo_rows d)).
  { apply Hdr. split; [exact He|]. exists en2, x. auto. }
  destruct (Proofs.delta_inst_valid.delta_inst_fks_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F JT JA d (e, x) e e' k Hd Hrow Hkf) as (q0 & p & y & fl & Hfk & Hp & _ & _).
  (* the blocks of e and e', and the clause of k in toQuery *)
  destruct (Proofs.rel_delta_eq_eval_iso.rde_tq_ens En1_eq_dec v F _ ens Hens e He)
    as [en2a [_ Hea]].
  destruct (Proofs.rel_delta_eq_eval_iso.rde_tq_ens En1_eq_dec v F _ ens Hens e' He')
    as [en2b [_ Heb]].
  destruct (Proofs.rel_delta_eq_eval_iso.rde_tq_fks Fk1_eq_dec v F _ fks Hfks k (e, e') Hin)
    as (q1 & path & Hfk' & Hc).
  rewrite Hfk in Hfk'. injection Hfk' as Hq1 Hpath. subst q1 path.
  exists (Proofs.eval_id_law.rowof v e' y).
  exact (Proofs.rel_delta_eq_eval_iso.rde_eval_fk V_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec
    Att2_eq_dec Sk_eq_dec JT JA v (Spec.base_mapping.map_src F) (Spec.base_mapping.map_dst F)
    ens atts fks k e e' en2a en2b p x y Hal Heb Hea Hc Hp).
Qed.

Print Assumptions rdef_step_fk_row_proof.
