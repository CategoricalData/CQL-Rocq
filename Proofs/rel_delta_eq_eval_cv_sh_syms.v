(* Piece rdec_sh_syms of Proofs/rel_delta_eq_eval_cv_sh_iface.v. The
   symbol tables and sorts of JA's theory and P's correspond. Same proof as
   Proofs/eval_id_law_c4_hyps_syms.v, with S:= T and eil_up:= rde_up
   (rde_up is eil_up at T). *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Spec.base_collage Spec.base_diverge_guard.
From CqlCoq Require Spec.eval_coeval_id_presents Spec.base_inst_model_sound
  Spec.pi_universal Spec.pi_inst Spec.base_decide_sound
  Spec.base_decide_cong Spec.base_decide_free Spec.eval_coeval_pres
  Spec.eval_coeval Spec.base_saturate_correct Spec.base_sig
  Spec.base_schema_check Spec.base_instance_check Spec.sigma_check
  Spec.eval_coeval_check Spec.base_typeside Spec.rel_delta_eq_eval.
From CqlCoq Require Import Proofs.eval_id_law_c4.
From CqlCoq Require Proofs.eval_coeval_id_presents_two
  Proofs.eval_id_law_c4_hyps_syms Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.pi_coquery Proofs.eval_coeval.
Import Proofs.eval_id_law_c4_hyps_syms.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.


Set Warnings "-register-all".
Set Warnings "-notation-for-abbreviation".
Set Warnings "-deprecated".


Section PresSks.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma sks_shape JS JT JA Q P :
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok P ->
    exists ss, inst_sks P =
      map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2, snd p))
          (talg_sks JA) ++ ss.
  Proof.
    unfold Spec.eval_coeval_pres.coeval_pres.
    repeat (match goal with |- context [match ?x with _ => _ end] =>
              destruct x; try (intro H; discriminate H) end).
    intro H. inversion H; subst. cbn. eexists. reflexivity.
  Qed.
End PresSks.

Lemma rup_objs {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type}
    (t : talg_term V Ty Sym Sk Att2 Obj) :
  term_objs (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj t)
  = term_objs t.
Proof.
  unfold Spec.rel_delta_eq_eval.rde_up.
  induction t as [x|f args IH|a u IH|k u IH|g|s|o ty] using term_ind_gen;
    try reflexivity.
  - revert IH. induction args as [|a args IHa]; intro IH; [reflexivity|].
    inversion IH as [|? ? Ha Hr]; subst.
    specialize (IHa Hr).
    cbn [Spec.eval_coeval_pres.ce_term_map term_objs flat_map] in IHa |- *.
    rewrite Ha, IHa. reflexivity.
  - destruct a.
  - destruct k.
Qed.

Lemma rups_objs {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type}
    (ts : list (talg_term V Ty Sym Sk Att2 Obj)) :
  flat_map term_objs (map (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2 Sk Att2 Obj) ts)
  = flat_map term_objs ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [map flat_map]. rewrite rup_objs, IH. reflexivity.
Qed.

Section Core2.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj.
  Variable l : list (Obj * Ty).
  Hypothesis HsP : Spec.base_schema.sch_ts (inst_sch P) = Spec.base_schema.sch_ts S.
  Variable ss0 : list (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 * Ty).
  Hypothesis HkP : inst_sks P
    = map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2, snd p))
          (talg_sks JA) ++ ss0.
  Hypothesis Hincl : incl (Spec.base_inst_model_sound.ims_col_values
                             (eil_talg_pres S JA)) l.

  Local Notation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Notation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                          Sk_eq_dec Att2_eq_dec).
  Local Notation EP := (eil_talg_pres S JA).
  Local Notation thA := (Spec.base_saturate_correct.col_theory
                           (Spec.pi_inst.pi_dec_collage EP l)).
  Local Notation thP := (Spec.base_saturate_correct.col_theory
                           (Spec.pi_inst.pi_dec_collage P l)).
  Local Notation LKA h L := (Spec.base_decide_cong.sym_lookup Ty Empty_set Sym
                Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec h L).
  Local Notation LKP h L := (Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec h L).

  Lemma srt_up_map_inl (a : list Ty) :
    map (@c4_srt_up Ty En1) (map inl a) = map inl a.
  Proof. rewrite map_map. reflexivity. Qed.

  Lemma core_sig : col_sig (inst_collage P) = Spec.base_typeside.ts_sig (sch_ts S).
  Proof. exact (f_equal Spec.base_typeside.ts_sig HsP). Qed.

  Lemma ysym (L : list (Sym * (list Ty * Ty))) f ss r :
    LKA (h_sym f) (map (fun p : Sym * (list Ty * Ty) =>
        (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p))))) L)
      = Some (ss, r) ->
    exists a b, ss = map inl a /\ r = inl b /\
    LKP (h_sym f) (map (fun p : Sym * (list Ty * Ty) =>
        (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p))))) L)
      = Some (map inl a, inl b).
  Proof.
    induction L as [|[g [a b]] L IH]; intro H; [discriminate|].
    cbn [map Spec.base_decide_cong.sym_lookup fst snd] in H |- *.
    unfold Spec.base_decide_cong.head_eqb in H |- *.
    destruct (Sym_eq_dec f g) as [E|N].
    - injection H as <- <-. exists a, b. repeat split; reflexivity.
    - exact (IH H).
  Qed.

  Lemma ysk (R : list (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 * Ty))
      (L : list (talg_gen Sk Att2 * Ty)) y ss r :
    LKA (h_sk y) (map (fun p : talg_gen Sk Att2 * Ty =>
        (h_sk (fst p), ([], inl (snd p)))) L) = Some (ss, r) ->
    LKP (h_sk (inr y)) (map (fun p : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 * Ty =>
        (h_sk (fst p), ([], inl (snd p))))
        (map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2, snd p)) L
         ++ R))
      = Some (map (@c4_srt_up Ty En1) ss, c4_srt_up r).
  Proof.
    induction L as [|[z ty] L IH]; intro H; [discriminate|].
    cbn [map app Spec.base_decide_cong.sym_lookup fst snd] in H |- *.
    unfold Spec.base_decide_cong.head_eqb in H |- *.
    destruct (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec y z) as [E|N];
      destruct (KD (inr y) (inr z)) as [E'|N'].
    - injection H as <- <-. reflexivity.
    - exfalso. apply N'. congruence.
    - exfalso. apply N. congruence.
    - exact (IH H).
  Qed.

  Lemma core :
    ((forall f ss r, LKA (h_sym f) (Spec.base_decide_free.kb_syms thA) = Some (ss, r) ->
        LKP (h_sym f) (Spec.base_decide_free.kb_syms thP)
        = Some (map (@c4_srt_up Ty En1) ss, c4_srt_up r))
     /\ (forall y ss r, LKA (h_sk y) (Spec.base_decide_free.kb_syms thA) = Some (ss, r) ->
           LKP (h_sk (inr y)) (Spec.base_decide_free.kb_syms thP)
           = Some (map (@c4_srt_up Ty En1) ss, c4_srt_up r))
     /\ (forall o ty ss r, LKA (h_obj o ty) (Spec.base_decide_free.kb_syms thA)
           = Some (ss, r) ->
           LKP (h_obj o ty) (Spec.base_decide_free.kb_syms thP)
           = Some (map (@c4_srt_up Ty En1) ss, c4_srt_up r)))
    /\ (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
          In (@c4_srt_up Ty En1 s) (Spec.base_decide_free.kb_tys thP)).
  Proof.
    split; [split; [|split]|].
    - intros f ss r H.
      rewrite syms_lk_sym in H |- *.
      unfold kb_sym_entries in H |- *. rewrite core_sig.
      change (col_sig (inst_collage EP)) with (Spec.base_typeside.ts_sig (sch_ts S)) in H.
      destruct (ysym _ _ _ _ H) as (a & b & -> & -> & H2).
      rewrite H2, srt_up_map_inl. reflexivity.
    - intros y ss r H.
      rewrite syms_lk_sk in H |- *.
      unfold kb_sk_entries in H |- *.
      change (col_sks (inst_collage EP)) with (talg_sks JA) in H.
      change (col_sks (inst_collage P)) with (inst_sks P). rewrite HkP.
      exact (ysk _ _ _ _ _ H).
    - intros o ty ss r H.
      rewrite syms_lk_obj in H |- *.
      unfold kb_obj_entries in H |- *.
      destruct (obj_lk1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [E Hin]. injection E as H1 H2; subst ss r.
      destruct (pdc_objs _ _ _ _ _ _ _ _ _ _ _ _ Hin) as [Hi|Hi].
      + assert (Hl := Hincl _ Hi).
        exact (obj_lk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (pdc_objs_conv _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)).
      + exact (obj_lk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (pdc_objs_conv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi)).
    - intros s Hs. destruct s as [ty|e]; [|destruct e].
      cbn [Spec.base_decide_free.kb_tys Spec.base_saturate_correct.col_theory
           col_to_kb kb_tys_of] in Hs |- *.
      apply in_app_iff in Hs. destruct Hs as [Hs|Hs].
      + apply in_or_app. left. apply in_map_iff in Hs.
        destruct Hs as [ty' [E Hin]]. injection E as <-.
        apply in_map_iff. exists ty'. split; [reflexivity|].
        rewrite pdc_sig, core_sig. cbn in Hin |- *. rewrite pdc_sig in Hin.
        exact Hin.
      + apply in_map_iff in Hs. destruct Hs as [x [E _]]. discriminate E.
  Qed.
End Core2.


Theorem rdec_sh_syms_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_syms.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_syms. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls
      java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfT Hts Hnd HwfF Hresp HsIJ HwfI Hex HJ HA H1 H2 H3 Hy
    HQ Hcv Hd Hincl ts.
  pose proof (Proofs.eval_id_law_c4_hyps_syms.c4hs_cv_ok_pres o d fuel order
    reduction require fast XJ XQ _ _ _ _ out Hcv) as HP.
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
  cbv zeta in Hsc. specialize (Hsc Hcv).
  rewrite Hqs in Hsc.
  destruct (sks_shape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ HP) as [ss0 HK].
  assert (Hsig : col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))
    = col_sig (inst_collage (eil_talg_pres (Spec.base_mapping.map_dst F) JA))).
  { unfold col_sig. cbn. rewrite Hsc. exact (f_equal Spec.base_typeside.ts_sig Hts). }
  unfold Spec.pi_universal.pu_th_with. rewrite Hsig.
  unfold Spec.pi_universal.pu_term_values.
  rewrite rups_objs.
  eapply core; try eassumption.
  - cbn. rewrite Hsc. exact Hts.
  - intros x Hx. apply in_or_app. left. apply Hincl, Hx.
Qed.

Print Assumptions rdec_sh_syms_proof.
