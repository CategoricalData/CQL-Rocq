(* Step att_row of piece rel-delta-eq-eval (q-3 split).
   Proves rdef_step_att_row (Proofs/rel_delta_eq_eval_fin_iface.v) from the
   hypothesis rdef_step_att_ok: when delta_inst F J finished, the eval of
   toQuery F succeeds at every row {v -> x} of every entity e of S and
   every attribute a of S out of e.
   Modelled on the attribute branch of rel_delta_eval_iso_proof
   (Proofs/rel_delta_eq_eval_iso.v). No axioms, nothing admitted. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval.
From CqlCoq Require Proofs.eval_id_law Proofs.delta_inst_valid Proofs.delta_id_comp
  Proofs.talg_nf_sorts Proofs.base_term Proofs.base_saturate Proofs.base_saturate_correct
  Proofs.delta_comp_nested_finishes Proofs.sigma_types_iff_base
  Proofs.sd_tri_gap_unit_delta Proofs.sat_repr_total Proofs.rel_delta_eq_eval_iso.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_fin_iface.

Set Warnings "-register-all".

(* Helper: a key that occurs in an association list has a lookup. *)
Lemma rdfa_assoc_some {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (p : X) :
  In (k, p) l -> exists p', Spec.base_term_type.assoc_lookup dec k l = Some p'.
Proof.
  induction l as [|[k' p'] l IH]; intros Hin; [contradiction|].
  cbn [Spec.base_term_type.assoc_lookup].
  destruct (dec k k') as [Hk|Hk].
  - eexists. reflexivity.
  - destruct Hin as [Heq|Hin].
    + exfalso. apply Hk. congruence.
    + exact (IH Hin).
Qed.

(* Helper: under keys_agree, the first entry for k is the only value. *)
Lemma rdfa_key_of_agree {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  Spec.base_term_type.keys_agree l -> In (k, v) l ->
  Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hka Hin; [contradiction|].
  cbn [Spec.base_saturate.key_lookup].
  destruct (dec k k') as [Hk|Hk].
  - subst k'. destruct Hin as [Heq|Hin].
    + injection Heq as Hv. subst. reflexivity.
    + f_equal. exact (Hka k v' v (or_introl eq_refl) (or_intror Hin)).
  - destruct Hin as [Heq|Hin].
    + exfalso. apply Hk. congruence.
    + exact (IH (fun k0 v1 v2 H1 H2 => Hka k0 v1 v2 (or_intror H1) (or_intror H2)) Hin).
Qed.

Lemma rdef_step_att_row_proof : rdef_step_att_row.
Proof.
  unfold rdef_step_att_row.
  intros Hok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var v F IJ dJ fuelJ JT JA d ens atts fks e en2 x a.
  cbv zeta.
  intros HSs HW HIsch Hsat Htalg Hatts Hd He Hm Hx Hain.
  unfold rdef_step_att_ok in Hok.
  destruct HSs as (_ & _ & Hka & _).
  pose proof HW as HW'. destruct HW' as (_ & _ & _ & _ & _ & W6 & _ & _ & _).
  assert (HOV : forall a1 img, Spec.base_mapping.map_att_img Att1_eq_dec F a1 = Some img ->
     Spec.delta_inst_valid.only_var V_eq_dec (Spec.base_mapping.ai_var img)
       (Spec.base_mapping.ai_term img) = true).
  { intros a1 img Him. unfold Spec.base_mapping.map_att_img in Him.
    apply Proofs.delta_comp_nested_finishes.dcn_assoc_in in Him.
    destruct (W6 _ _ Him) as (en & ty & _ & _ & Hs0).
    unfold Spec.base_mapping_check.att_img_has_sort,
      Spec.base_mapping_check.dst_decls in Hs0.
    apply Proofs.sd_tri_gap_unit_delta.sdg1_ov_bool.
    exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hs0). }
  assert (Hsat2 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                    (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in Hsat. rewrite HIsch in Hsat. exact Hsat. }
  assert (Hrepr : forall i u, sat_repr JT i = Some u ->
                    talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some i).
  { intros i u H. exact (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En2 Sym Fk2
      Att2 Gen Sk Obj En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ JT i u Hsat H). }
  assert (Hxs : exists u0, sat_repr JT x = Some u0).
  { destruct (Proofs.sat_repr_total.sat_repr_total_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj
      En2_eq_dec JT en2 x Hx) as [u0 Hu0]. exists u0. exact Hu0. }
  pose proof (fun r en => Proofs.delta_inst_valid.delta_inst_rows_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F JT JA d r en Hd) as Hdr.
  assert (Hrow : In ((e, x), e) (Spec.delta_inst.dlo_rows d)).
  { apply (Hdr (e, x) e). split; [exact He|]. exists en2, x.
    split; [exact Hm|]. split; [exact Hx|reflexivity]. }
  (* The attribute a of S out of e, with its type ty. *)
  unfold Spec.eval_inst.ev_atts_from in Hain.
  cbn [Spec.rel_query.q_dst] in Hain.
  apply in_map_iff in Hain. destruct Hain as [[a0 [e0 ty]] [Ha0 Hf]].
  apply filter_In in Hf. destruct Hf as [Hs Hb].
  cbn [fst snd] in Ha0, Hb. subst a0.
  destruct (En1_eq_dec e0 e) as [He0|N]; [subst e0|discriminate Hb].
  assert (Hkey : Spec.base_saturate.key_lookup Att1_eq_dec a
                   (Spec.base_schema.sch_atts (Spec.base_mapping.map_src F)) = Some (e, ty)).
  { exact (rdfa_key_of_agree Att1_eq_dec _ a (e, ty) Hka Hs). }
  pose proof (Proofs.delta_inst_valid.atts_from_of_key En1_eq_dec Att1_eq_dec
                (Spec.base_mapping.map_src F) e a ty Hkey) as Haf.
  destruct (Proofs.delta_inst_valid.delta_inst_atts_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F dJ fuelJ (Spec.base_mapping.map_dst F) (inst_collage IJ) JT JA d (e, x) e a ty
      Hsat2 Htalg Hd Hrow Haf) as (img & w & al & Him & Hev & Hal & Hkl).
  cbn [snd] in Hev.
  destruct (Proofs.rel_delta_eq_eval_iso.rde_tq_atts V_eq_dec Att1_eq_dec v F _ atts Hatts
    a (e, ty) Hs) as [img' [Him' Hta]].
  rewrite Him in Him'. injection Him' as Him'. subst img'.
  assert (Hov : Spec.delta_inst_valid.only_var V_eq_dec (Spec.base_mapping.ai_var img)
                  (Spec.base_mapping.ai_term img) = true).
  { exact (HOV a img Him). }
  pose proof (Hok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA
    v (Spec.base_mapping.ai_var img) e x (Spec.base_mapping.ai_term img) w
    Hrepr Hxs Hov Hev) as K.
  destruct K as [u [Hu Hint]].
  exists w.
  unfold Spec.eval_inst.eval_att, Spec.rel_query.q_att_of.
  cbn [Spec.rel_query.q_atts Spec.rel_query.q_dst].
  rewrite Hta.
  destruct (rdfa_assoc_some Att1_eq_dec a (Spec.base_schema.sch_atts (Spec.base_mapping.map_src F))
              (e, ty) Hs) as [p' Hp'].
  rewrite Hp'.
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
  rewrite Hu.
  cbn [Spec.eval_inst.ev_bind].
  exact Hint.
Qed.

Print Assumptions rdef_step_att_row_proof.
