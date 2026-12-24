(* Proved here.
   - dga_att_same_proof: dga_att_same  -- PROVED, Qed, Print Assumptions
     "Closed under the global context".
   - dga_talg_sch_proof: dga_talg_sch  -- PROVED, Qed, Print Assumptions
     "Closed under the global context".  Route: dpo_sch_eqs_in +
     dpo_teq_in give e, xm, qm; dpse_row_on_row gives x; dpo_b at
     (e, pfc_shift ks qm, x) gives D's proof; a2_sch (term induction on
     the schema side) shows h's image of the y(tm) side is the y(t) side;
     the case ea = eb of dpo_DO is ruled out by a2_emb_inj (delta_embed
     injective) and trans_eq dropping trivial pairs; values via a2_tfobjs
     and the declare_monotone bridge of gap_att3.g3_talg_col.
   - No Admitted / admit / Axiom in this file. *)
(* Steps dga_att_same and dga_talg_sch of piece delta-pres-shift-eqs
, named in
   Proofs/delta_pres_shift_eqs_gap_att.v.
   - dga_att_same: M's attribute term evaluated at xm in y(tm) and at
     x = dpse_row xm in y(t) gives values that differ only in their
     nulls (ym, a) vs (y, a), y = dpse_row ym (att_x commutes with
     dpse_row by st_step); dpse_tf sends the null (ym, a) to (y, a);
     reprT then intoY is the identity on attY's values (sdua_roundtrip).
   - dga_talg_sch: see the second part. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_repr Spec.base_transform Spec.delta_inst.
From CqlCoq Require Spec.delta_pres_shift_eqs Spec.pi_fk_path_comp Spec.pi_inst
  Spec.base_term_type Spec.base_mapping Spec.talg_nf_sorts
  Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_gap_att
  Proofs.delta_pres_shift_eqs_gap_fk Proofs.delta_pres_shift_eqs_gap_nf
  Proofs.delta_pres_shift_eqs_reduce Proofs.delta_inst_valid
  Proofs.sd_univ_gap_sdus_att Proofs.talg_nf_sorts Proofs.pi_repr
  Proofs.base_term Proofs.delta_pres_obs_eqs Proofs.declare_monotone
  Proofs.delta_pres_shift_eqs_row.

Set Warnings "-register-all".

Module YB := Proofs.ytab_nf_compose_b.
Module DIV := Proofs.delta_inst_valid.

(* ------------------------------------------------------------------ *)
(* pfc_omap and assoc_lookup.                                          *)
(* ------------------------------------------------------------------ *)

Lemma a2_omap {A K Z : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (f : A -> option (K * Z)) (k : K) (z : Z) :
  forall l ss, Spec.pi_fk_path_comp.pfc_omap f l = Some ss ->
  Spec.base_term_type.assoc_lookup kd k ss = Some z ->
  exists a, In a l /\ f a = Some (k, z).
Proof.
  induction l as [|a l IH]; intros ss Hs Hl.
  - cbn in Hs. injection Hs as <-. cbn in Hl. discriminate Hl.
  - cbn [Spec.pi_fk_path_comp.pfc_omap] in Hs.
    destruct (f a) as [[k' v]|] eqn:Ea; [|discriminate Hs].
    destruct (Spec.pi_fk_path_comp.pfc_omap f l) as [bs|] eqn:Eb; [|discriminate Hs].
    injection Hs as <-. cbn in Hl.
    destruct (kd k k') as [->|N].
    + injection Hl as ->. exists a. split; [left; reflexivity|exact Ea].
    + destruct (IH bs eq_refl Hl) as [a' [Ha' Hf]].
      exists a'. split; [right; exact Ha'|exact Hf].
Qed.

Lemma a2_sat_en_r {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x tx :
  In (x, (en, tx)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. apply in_map_iff.
  exists (x, tx). split; [reflexivity|].
  apply in_map_iff. exists (x, (en, tx)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. simpl.
  destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma a2_objs_sym {V Ty Sym Fk Att Gen Sk Obj : Type} f
    (xs : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.base_collage.term_objs (t_sym f xs) = flat_map Spec.base_collage.term_objs xs.
Proof. reflexivity. Qed.

(* Delta's presentation is over M's source schema (as gap_att3.g3_sch). *)
Lemma a2_dsch {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) J A
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = dl_ok out ->
  Spec.base_instance.inst_sch (dlo_pres out) = Spec.base_mapping.map_src M.
Proof.
  intro H. unfold delta_inst, dl_bind in H.
  destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w]; [|discriminate].
  destruct (dl_map _ rows) as [data|w]; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H as <-. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 1: dga_att_same.                                               *)
(* ------------------------------------------------------------------ *)

Section Att.

Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2, {x = y} + {x <> y}.

Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation row := (delta_row En1).
Local Abbreviation ygen := (talg_gen Empty_set Att2).
Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 row ygen Obj).
Local Abbreviation stm2 := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TAB := (sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Local Abbreviation TA := (talg V Ty Sym Empty_set Att2 Obj).
Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set
                             Obj Fk2_eq_dec).
Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set
                             Obj Fk2_eq_dec Att2_eq_dec ed).
Local Abbreviation demb := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
Local Abbreviation tfa := (tf_apply rd yd).
Local Abbreviation TF := (transform V Ty En1 Sym Fk1 Att1 row ygen row ygen Obj).

Variable d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
               (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variables (S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj) (t tm : En2)
          (YT YTm : TAB) (ks : list Fk2) (YA YAm : TA)
          (Dm D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row ygen Obj).

Hypothesis HTm : repr_tables En2_eq_dec Fk2_eq_dec ud d fuel S tt tm = rr_ok YTm.
Hypothesis SP : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud
  empty_set_eq_dec Obj_eq_dec En2_eq_dec
  (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj S tt t) YT.
Hypothesis SPm : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud
  empty_set_eq_dec Obj_eq_dec En2_eq_dec
  (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj S tt tm) YTm.
Hypothesis Hks : fk_path_end En2_eq_dec Fk2_eq_dec S t ks = Some tm.

Local Abbreviation dprow := (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks).

Lemma a2_attx (s : stm2) :
  forall xm ym x, ATX YTm s xm = dl_ok ym -> dprow xm = Some x ->
  exists y, ATX YT s x = dl_ok y /\ dprow ym = Some y.
Proof.
  induction s as [v|f args|a arg IH|k arg IH|g|s0|o ty]; intros xm ym x H Hx;
    try (cbn in H; discriminate H).
  - cbn in H. injection H as <-. exists x. split; [reflexivity|exact Hx].
  - cbn [delta_att_x] in H.
    destruct (DIV.dl_bind_ok _ _ _ H) as [zm [Ez H1]].
    apply DIV.dl_of_option_ok in H1.
    destruct (IH xm zm x Ez Hx) as [z [Ez' Hz]].
    destruct (Proofs.delta_pres_shift_eqs_gap_fk.st_step V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec d fuel S t tm YT YTm ks HTm SP SPm Hks k zm ym z H1 Hz)
      as [y [Hy Hr]].
    exists y. cbn [delta_att_x]. rewrite Ez'. cbn [dl_bind]. rewrite Hy.
    split; [reflexivity|exact Hr].
  - destruct g.
Qed.

Local Abbreviation dtf := (Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks Dm D).

Lemma a2_tfsk h (Htf : dtf = Some h) ym a z :
  Spec.base_term_type.assoc_lookup yd (inr (ym, a)) (tf_sks h) = Some z ->
  exists y, dprow ym = Some y /\ z = t_sk (inr (y, a)).
Proof.
  intro H. unfold Spec.delta_pres_shift_eqs.dpse_tf in Htf.
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (Spec.base_instance.inst_gens Dm))
    as [gs|]; [|discriminate Htf].
  destruct (Spec.pi_fk_path_comp.pfc_omap
              (Spec.delta_pres_shift_eqs.dpse_sk_img Fk2_eq_dec YT YTm ks)
              (Spec.base_instance.inst_sks Dm)) as [ss|] eqn:Ess; [|discriminate Htf].
  injection Htf as <-. cbn [tf_sks] in H.
  destruct (a2_omap yd _ _ _ _ _ Ess H) as [[g ty] [_ Hg]].
  unfold Spec.delta_pres_shift_eqs.dpse_sk_img in Hg. cbn [fst] in Hg.
  destruct g as [e|[xm att]]; [destruct e|].
  cbn [fst] in Hg.
  destruct (dprow xm) as [y|] eqn:Ey; [|discriminate Hg].
  injection Hg as Ex Ea Ez. subst. exists y. split; [exact Ey|reflexivity].
Qed.

(* tf_apply on a list of arguments. *)
Fixpoint a2_tfl (h : TF) (xs : list tmD) : sum (list tmD) (tf_missing row ygen) :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match tfa h x with
      | inr e => inr e
      | inl y =>
          match a2_tfl h xs' with
          | inl ys => inl (y :: ys)
          | inr e => inr e
          end
      end
  end.

Lemma a2_tfa_sym (h : TF) f (xs : list tmD) :
  tfa h (t_sym f xs) = match a2_tfl h xs with
                       | inl ys => inl (t_sym f ys)
                       | inr e => inr e
                       end.
Proof.
  cbn [tf_apply].
  lazymatch goal with |- match ?X with _ => _ end = _ =>
    replace X with (a2_tfl h xs) end; [reflexivity|].
  induction xs as [|a xs IH]; [reflexivity|cbn; rewrite IH; reflexivity].
Qed.

Lemma a2_K h (Htf : dtf = Some h) :
  forall (s : stm2) xm x wm w em em' e,
    ATY YAm YTm s xm = dl_ok wm -> ATY YA YT s x = dl_ok w -> dprow xm = Some x ->
    demb wm = dl_ok em -> tfa h em = inl em' -> demb w = dl_ok e -> em' = e.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros v xm x wm w em em' e H. cbn in H. discriminate H.
  - intros f args HF xm x wm w em em' e Hwm Hw Hx Hem Htfa He.
    rewrite DIV.ATY_sym in Hwm, Hw.
    destruct (DIV.dl_bind_ok _ _ _ Hwm) as [wms [Ewm H1]]. cbn in H1. injection H1 as <-.
    destruct (DIV.dl_bind_ok _ _ _ Hw) as [ws [Ew H1]]. cbn in H1. injection H1 as <-.
    rewrite DIV.EMB_sym in Hem, He.
    destruct (DIV.dl_bind_ok _ _ _ Hem) as [ems [Eem H1]]. cbn in H1. injection H1 as <-.
    destruct (DIV.dl_bind_ok _ _ _ He) as [es [Ee H1]]. cbn in H1. injection H1 as <-.
    rewrite a2_tfa_sym in Htfa.
    destruct (a2_tfl h ems) as [ems'|w0] eqn:Etl; [|discriminate Htfa].
    injection Htfa as <-. f_equal.
    clear Hwm Hw Hem He.
    revert wms ws ems ems' es Ewm Ew Eem Etl Ee.
    induction HF as [|u us Hu HF IH]; intros wms ws ems ems' es Ewm Ew Eem Etl Ee.
    + cbn in Ewm. injection Ewm as <-. cbn in Ew. injection Ew as <-.
      cbn in Eem. injection Eem as <-. cbn in Ee. injection Ee as <-.
      cbn in Etl. injection Etl as <-. reflexivity.
    + rewrite DIV.goA_cons in Ewm, Ew.
      destruct (DIV.dl_bind_ok _ _ _ Ewm) as [wm1 [Ewm1 H1]].
      destruct (DIV.dl_bind_ok _ _ _ H1) as [wms1 [Ewms1 H2]].
      cbn in H2. injection H2 as <-.
      destruct (DIV.dl_bind_ok _ _ _ Ew) as [w1 [Ew1 H1']].
      destruct (DIV.dl_bind_ok _ _ _ H1') as [ws1 [Ews1 H2']].
      cbn in H2'. injection H2' as <-.
      rewrite DIV.goEm_cons in Eem, Ee.
      destruct (DIV.dl_bind_ok _ _ _ Eem) as [em1 [Eem1 H3]].
      destruct (DIV.dl_bind_ok _ _ _ H3) as [ems1 [Eems1 H4]].
      cbn in H4. injection H4 as <-.
      destruct (DIV.dl_bind_ok _ _ _ Ee) as [e1 [Ee1 H3']].
      destruct (DIV.dl_bind_ok _ _ _ H3') as [es1 [Ees1 H4']].
      cbn in H4'. injection H4' as <-.
      cbn [a2_tfl] in Etl.
      destruct (tfa h em1) as [b|w0] eqn:Eb; [|discriminate Etl].
      destruct (a2_tfl h ems1) as [bs|w0] eqn:Ebs; [|discriminate Etl].
      injection Etl as <-. f_equal.
      * exact (Hu xm x wm1 w1 em1 b e1 Ewm1 Ew1 Hx Eem1 Eb Ee1).
      * exact (IH wms1 ws1 ems1 bs es1 Ewms1 Ews1 Eems1 Ebs Ees1).
  - intros a arg _ xm x wm w em em' e Hwm Hw Hx Hem Htfa He.
    cbn [delta_att_y] in Hwm, Hw.
    destruct (DIV.dl_bind_ok _ _ _ Hwm) as [ym [Eym H1]].
    apply DIV.dl_of_option_ok in H1.
    unfold talg_att_value in H1.
    destruct (talg_gen_mem _ _ (inr (ym, a)) (talg_sks YAm)); [|discriminate H1].
    injection H1 as <-.
    destruct (DIV.dl_bind_ok _ _ _ Hw) as [y' [Ey' H1]].
    apply DIV.dl_of_option_ok in H1.
    unfold talg_att_value in H1.
    destruct (talg_gen_mem _ _ (inr (y', a)) (talg_sks YA)); [|discriminate H1].
    injection H1 as <-.
    destruct (a2_attx arg xm ym x Eym Hx) as [y [Ey Hy]].
    rewrite Ey in Ey'. injection Ey' as <-.
    cbn in Hem. injection Hem as <-. cbn in He. injection He as <-.
    cbn [tf_apply] in Htfa. unfold tf_sk_img in Htfa.
    destruct (Spec.base_term_type.assoc_lookup yd (inr (ym, a)) (tf_sks h))
      as [z|] eqn:Ez; [|discriminate Htfa].
    injection Htfa as <-.
    destruct (a2_tfsk h Htf ym a z Ez) as [y0 [Hy0 ->]].
    rewrite Hy in Hy0. injection Hy0 as <-. reflexivity.
  - intros k arg _ xm x wm w em em' e H. cbn in H. discriminate H.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty xm x wm w em em' e Hwm Hw Hx Hem Htfa He.
    cbn in Hwm. injection Hwm as <-. cbn in Hw. injection Hw as <-.
    cbn in Hem. injection Hem as <-. cbn in He. injection He as <-.
    cbn in Htfa. injection Htfa as <-. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2 helpers: dga_talg_sch.                                       *)
(* ------------------------------------------------------------------ *)

Hypothesis HT : repr_tables En2_eq_dec Fk2_eq_dec ud d fuel S tt t = rr_ok YT.

Local Abbreviation tmY := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
Local Abbreviation TTA := (talg_term V Ty Sym Empty_set Att2 Obj).
Local Abbreviation shift := (Spec.pi_fk_path_comp.pfc_shift ks).

(* The row of an entity side with v:= qm on y(tm), and with
   v:= shift qm on y(t), agree up to dprow. *)
Lemma a2_nf v (qm : tmY) (s : stm2) :
  forall y, talg_nf Fk2_eq_dec ud YTm (subst1 V_eq_dec v qm (Spec.base_collage.col_sch_lift s)) = Some y ->
  exists x, dprow y = Some x /\
    talg_nf Fk2_eq_dec ud YT (subst1 V_eq_dec v (shift qm) (Spec.base_collage.col_sch_lift s)) = Some x.
Proof.
  induction s as [v'|f args|a arg IH|k arg IH|g|s0|o ty]; intros y Hy.
  - cbn [Spec.base_collage.col_sch_lift subst1] in Hy |- *.
    destruct (V_eq_dec v' v) as [_|_].
    + exact (Proofs.delta_pres_shift_eqs_gap_nf.gnf_main V Ty En2 Sym Fk2 Att2 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               En2_eq_dec d fuel S t tm YT YTm ks HT HTm SP SPm Hks qm y Hy).
    + cbn in Hy. discriminate Hy.
  - cbn in Hy. discriminate Hy.
  - cbn in Hy. discriminate Hy.
  - cbn [Spec.base_collage.col_sch_lift subst1 talg_nf] in Hy |- *.
    lazymatch type of Hy with
    | match ?Y with _ => _ end = _ => destruct Y as [zm|] eqn:Ezm; [|discriminate Hy]
    end.
    destruct (IH zm eq_refl) as [z [Hz Ez]].
    destruct (Proofs.delta_pres_shift_eqs_gap_fk.st_step V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec d fuel S t tm YT YTm ks HTm SP SPm Hks k zm y z Hy Hz)
      as [x [Hx Hr]].
    exists x. rewrite Ez. split; [exact Hr|exact Hx].
  - destruct g.
  - destruct s0.
  - cbn in Hy. discriminate Hy.
Qed.

(* trans_x on a list of arguments. *)
Fixpoint a2_txl (T : TAB) (xs : list tmY)
    : ta_run V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (list TTA) :=
  match xs with
  | [] => ta_ok []
  | x :: xs' =>
      match trans_x Fk2_eq_dec ud T x with
      | ta_stop w => ta_stop w
      | ta_ok y =>
          match a2_txl T xs' with
          | ta_stop w => ta_stop w
          | ta_ok ys => ta_ok (y :: ys)
          end
      end
  end.

Lemma a2_tx_sym (T : TAB) f (xs : list tmY) :
  trans_x Fk2_eq_dec ud T (t_sym f xs)
  = match a2_txl T xs with
    | ta_stop w => ta_stop w
    | ta_ok ys => ta_ok (t_sym f ys)
    end.
Proof.
  cbn [trans_x].
  lazymatch goal with |- match ?X with _ => _ end = _ =>
    replace X with (a2_txl T xs) end; [reflexivity|].
  induction xs as [|a xs IH]; [reflexivity|cbn; rewrite IH; reflexivity].
Qed.

Ltac a2_fold :=
  try (change (term V Ty Sym Empty_set Empty_set Empty_set (talg_gen Empty_set Att2) Obj)
         with TTA in *).

Lemma a2_emb_sym_inv f (args : list TTA) e :
  demb (t_sym f args) = dl_ok e -> exists es, e = t_sym f es.
Proof.
  intro H. rewrite DIV.EMB_sym in H.
  destruct (DIV.dl_bind_ok _ _ _ H) as [es [_ H1]]. cbn in H1. injection H1 as <-.
  exists es. reflexivity.
Qed.

(* delta_embed is injective on its successes. *)
Lemma a2_emb_inj : forall (a b : TTA) e, demb a = dl_ok e -> demb b = dl_ok e -> a = b.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros v b e H. cbn in H. discriminate H.
  - intros f args HF b e Ha Hb.
    rewrite DIV.EMB_sym in Ha.
    destruct (DIV.dl_bind_ok _ _ _ Ha) as [es [Ees H1]]. cbn in H1. injection H1 as <-.
    destruct b as [v|f' args'|a' arg'|k' arg'|g'|s'|o' ty'].
    + cbn in Hb. discriminate Hb.
    + rewrite DIV.EMB_sym in Hb.
      destruct (DIV.dl_bind_ok _ _ _ Hb) as [es' [Ees' H1]]. cbn in H1.
      injection H1 as Ef Ee. subst f' es'. f_equal.
      clear Ha Hb. revert args' es Ees Ees'.
      induction HF as [|u us Hu HF IH]; intros args' es Ees Ees'.
      * cbn in Ees. injection Ees as <-. destruct args' as [|u' us']; [reflexivity|].
        a2_fold. rewrite (@DIV.goEm_cons V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj u' us') in Ees'.
        destruct (DIV.dl_bind_ok _ _ _ Ees') as [e1 [_ H2]].
        destruct (DIV.dl_bind_ok _ _ _ H2) as [es1 [_ H3]].
        cbn in H3. discriminate H3.
      * a2_fold. rewrite (@DIV.goEm_cons V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj u us) in Ees.
        destruct (DIV.dl_bind_ok _ _ _ Ees) as [e1 [Ee1 H2]].
        destruct (DIV.dl_bind_ok _ _ _ H2) as [es1 [Ees1 H3]].
        cbn in H3. injection H3 as <-.
        destruct args' as [|u' us'].
        -- cbn in Ees'. discriminate Ees'.
        -- a2_fold. rewrite (@DIV.goEm_cons V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj u' us') in Ees'.
           destruct (DIV.dl_bind_ok _ _ _ Ees') as [e1' [Ee1' H2']].
           destruct (DIV.dl_bind_ok _ _ _ H2') as [es1' [Ees1' H3']].
           cbn in H3'. injection H3' as <- <-.
           f_equal; [exact (Hu u' e1' Ee1 Ee1')|exact (IH us' es1' Ees1 Ees1')].
    + destruct a'.
    + destruct k'.
    + destruct g'.
    + cbn in Hb. discriminate Hb.
    + cbn in Hb. discriminate Hb.
  - intros a0 arg _. destruct a0.
  - intros k0 arg _. destruct k0.
  - intros g. destruct g.
  - intros s b e Ha Hb. cbn in Ha. injection Ha as <-.
    destruct b as [v|f' args'|a' arg'|k' arg'|g'|s'|o' ty'].
    + cbn in Hb. discriminate Hb.
    + destruct (a2_emb_sym_inv _ _ _ Hb) as [es' E]. discriminate E.
    + destruct a'.
    + destruct k'.
    + destruct g'.
    + cbn in Hb. injection Hb as ->. reflexivity.
    + cbn in Hb. discriminate Hb.
  - intros o ty b e Ha Hb. cbn in Ha. injection Ha as <-.
    destruct b as [v|f' args'|a' arg'|k' arg'|g'|s'|o' ty'].
    + cbn in Hb. discriminate Hb.
    + destruct (a2_emb_sym_inv _ _ _ Hb) as [es' E]. discriminate E.
    + destruct a'.
    + destruct k'.
    + destruct g'.
    + cbn in Hb. discriminate Hb.
    + cbn in Hb. injection Hb as -> ->. reflexivity.
Qed.

(* dpse_tf adds no external value. *)
Lemma a2_tfobjs h (Htf : dtf = Some h) :
  forall (a : TTA) em em', demb a = dl_ok em -> tfa h em = inl em' ->
  forall p, In p (Spec.base_collage.term_objs em') -> In p (Spec.base_collage.term_objs em).
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros v em em' H. cbn in H. discriminate H.
  - intros f args HF em em' Hem Htfa p Hp.
    rewrite DIV.EMB_sym in Hem.
    destruct (DIV.dl_bind_ok _ _ _ Hem) as [ems [Eem H1]]. cbn in H1. injection H1 as <-.
    rewrite a2_tfa_sym in Htfa.
    destruct (a2_tfl h ems) as [ems'|w0] eqn:Etl; [|discriminate Htfa].
    injection Htfa as <-.
    rewrite a2_objs_sym in Hp |- *.
    clear Hem. revert ems ems' Eem Etl Hp.
    induction HF as [|u us Hu HF IH]; intros ems ems' Eem Etl Hp.
    + cbn in Eem. injection Eem as <-. cbn in Etl. injection Etl as <-. destruct Hp.
    + a2_fold. rewrite DIV.goEm_cons in Eem.
      destruct (DIV.dl_bind_ok _ _ _ Eem) as [em1 [Eem1 H3]].
      destruct (DIV.dl_bind_ok _ _ _ H3) as [ems1 [Eems1 H4]].
      cbn in H4. injection H4 as <-.
      cbn [a2_tfl] in Etl.
      destruct (tfa h em1) as [b|w0] eqn:Eb; [|discriminate Etl].
      destruct (a2_tfl h ems1) as [bs|w0] eqn:Ebs; [|discriminate Etl].
      injection Etl as <-.
      cbn [flat_map] in Hp |- *. apply in_app_or in Hp. apply in_or_app.
      destruct Hp as [Hp|Hp].
      * left. exact (Hu em1 b Eem1 Eb p Hp).
      * right. exact (IH ems1 bs Eems1 Ebs Hp).
  - intros a0 arg _. destruct a0.
  - intros k0 arg _. destruct k0.
  - intros g. destruct g.
  - intros s em em' Hem Htfa p Hp. cbn in Hem. injection Hem as <-.
    destruct s as [e0|[ym a0]]; [destruct e0|].
    cbn [tf_apply] in Htfa. unfold tf_sk_img in Htfa.
    destruct (Spec.base_term_type.assoc_lookup yd (inr (ym, a0)) (tf_sks h))
      as [z|] eqn:Ez; [|discriminate Htfa].
    injection Htfa as <-.
    destruct (a2_tfsk h Htf ym a0 z Ez) as [y0 [_ ->]].
    cbn in Hp. destruct Hp.
  - intros o ty em em' Hem Htfa p Hp. cbn in Hem. injection Hem as <-.
    cbn in Htfa. injection Htfa as <-. exact Hp.
Qed.

(* The schema side at qm on y(tm), embedded and sent by h, is the
   schema side at shift qm on y(t), embedded. *)
Lemma a2_sch h (Htf : dtf = Some h) v (qm : tmY)
    (Hq : forall l, trans_x Fk2_eq_dec ud YTm qm <> ta_ok l) :
  forall (s : stm2) (u u' : TTA) em em' e,
    trans_x Fk2_eq_dec ud YTm (subst1 V_eq_dec v qm (Spec.base_collage.col_sch_lift s)) = ta_ok u ->
    trans_x Fk2_eq_dec ud YT (subst1 V_eq_dec v (shift qm) (Spec.base_collage.col_sch_lift s)) = ta_ok u' ->
    demb u = dl_ok em -> tfa h em = inl em' -> demb u' = dl_ok e -> em' = e.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros v' u u' em em' e Hu Hu' Hem Htfa He.
    cbn [Spec.base_collage.col_sch_lift subst1] in Hu, Hu'.
    destruct (V_eq_dec v' v) as [_|_].
    + exfalso. exact (Hq u Hu).
    + cbn in Hu. injection Hu as <-. cbn in Hem. discriminate Hem.
  - intros f args HF u u' em em' e Hu Hu' Hem Htfa He.
    cbn [Spec.base_collage.col_sch_lift subst1] in Hu, Hu'.
    rewrite a2_tx_sym in Hu, Hu'.
    lazymatch type of Hu with
    | match ?Y with _ => _ end = _ => destruct Y as [us|w0] eqn:Eus; [|discriminate Hu]
    end.
    injection Hu as <-.
    lazymatch type of Hu' with
    | match ?Y with _ => _ end = _ => destruct Y as [us'|w0] eqn:Eus'; [|discriminate Hu']
    end.
    injection Hu' as <-.
    rewrite DIV.EMB_sym in Hem, He.
    destruct (DIV.dl_bind_ok _ _ _ Hem) as [ems [Eem H1]]. cbn in H1. injection H1 as <-.
    destruct (DIV.dl_bind_ok _ _ _ He) as [es [Ee H1]]. cbn in H1. injection H1 as <-.
    rewrite a2_tfa_sym in Htfa.
    destruct (a2_tfl h ems) as [ems'|w0] eqn:Etl; [|discriminate Htfa].
    injection Htfa as <-. f_equal.
    clear Hem He.
    revert us us' ems ems' es Eus Eus' Eem Etl Ee.
    induction HF as [|s0 ss Hs0 HF IH]; intros us us' ems ems' es Eus Eus' Eem Etl Ee.
    + cbn in Eus. injection Eus as <-. cbn in Eus'. injection Eus' as <-.
      cbn in Eem. injection Eem as <-. cbn in Ee. injection Ee as <-.
      cbn in Etl. injection Etl as <-. reflexivity.
    + cbn [map a2_txl] in Eus, Eus'.
      lazymatch type of Eus with
      | match ?Y with _ => _ end = _ => destruct Y as [u1|w0] eqn:Eu1; [|discriminate Eus]
      end.
      lazymatch type of Eus with
      | match ?Y with _ => _ end = _ => destruct Y as [us1|w0] eqn:Eus1; [|discriminate Eus]
      end.
      injection Eus as <-.
      lazymatch type of Eus' with
      | match ?Y with _ => _ end = _ => destruct Y as [u1'|w0] eqn:Eu1'; [|discriminate Eus']
      end.
      lazymatch type of Eus' with
      | match ?Y with _ => _ end = _ => destruct Y as [us1'|w0] eqn:Eus1'; [|discriminate Eus']
      end.
      injection Eus' as <-.
      a2_fold. rewrite DIV.goEm_cons in Eem, Ee.
      destruct (DIV.dl_bind_ok _ _ _ Eem) as [em1 [Eem1 H3]].
      destruct (DIV.dl_bind_ok _ _ _ H3) as [ems1 [Eems1 H4]].
      cbn in H4. injection H4 as <-.
      destruct (DIV.dl_bind_ok _ _ _ Ee) as [e1 [Ee1 H3']].
      destruct (DIV.dl_bind_ok _ _ _ H3') as [es1 [Ees1 H4']].
      cbn in H4'. injection H4' as <-.
      cbn [a2_tfl] in Etl.
      destruct (tfa h em1) as [b|w0] eqn:Eb; [|discriminate Etl].
      destruct (a2_tfl h ems1) as [bs|w0] eqn:Ebs; [|discriminate Etl].
      injection Etl as <-. f_equal.
      * exact (Hs0 u1 u1' em1 b e1 ltac:(first [exact Eu1 | reflexivity]) ltac:(first [exact Eu1' | reflexivity]) Eem1 Eb Ee1).
      * exact (IH us1 us1' ems1 bs es1 ltac:(first [exact Eus1 | reflexivity]) ltac:(first [exact Eus1' | reflexivity]) Eems1 Ebs Ees1).
  - intros a arg _ u u' em em' e Hu Hu' Hem Htfa He.
    cbn [Spec.base_collage.col_sch_lift subst1 trans_x] in Hu, Hu'.
    lazymatch type of Hu with
    | match ?Y with _ => _ end = _ => destruct Y as [ym|] eqn:Eym; [|discriminate Hu]
    end.
    injection Hu as <-.
    destruct (a2_nf v qm arg ym Eym) as [y [Hy Ey]].
    rewrite Ey in Hu'. injection Hu' as <-.
    cbn in Hem. injection Hem as <-. cbn in He. injection He as <-.
    cbn [tf_apply] in Htfa. unfold tf_sk_img in Htfa.
    destruct (Spec.base_term_type.assoc_lookup yd (inr (ym, a)) (tf_sks h))
      as [z|] eqn:Ez; [|discriminate Htfa].
    injection Htfa as <-.
    destruct (a2_tfsk h Htf ym a z Ez) as [y0 [Hy0 ->]].
    rewrite Hy in Hy0. injection Hy0 as <-. reflexivity.
  - intros k arg _ u u' em em' e Hu.
    cbn [Spec.base_collage.col_sch_lift subst1 trans_x] in Hu. discriminate Hu.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty u u' em em' e Hu Hu' Hem Htfa He.
    cbn in Hu. injection Hu as <-. cbn in Hu'. injection Hu' as <-.
    cbn in Hem. injection Hem as <-. cbn in He. injection He as <-.
    cbn in Htfa. injection Htfa as <-. reflexivity.
Qed.

End Att.

Lemma dga_att_same_proof : Proofs.delta_pres_shift_eqs_gap_att.dga_att_same.
Proof.
  unfold Proofs.delta_pres_shift_eqs_gap_att.dga_att_same,
    Proofs.delta_pres_shift_eqs_gap_att.dga_att_same_at,
    Proofs.delta_pres_shift_eqs_reduce.dpse_hyps.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm
    (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks)
    h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He.
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ t YT HT Hans) as SP.
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ tm YTm HTm Hansm) as SPm.
  rewrite YB.yb_pend in Hks.
  assert (Hrt : forall J e0, repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  dY fuel (Spec.base_mapping.map_dst M) tt e0 = rr_ok J ->
            forall x0 r0, sat_repr J x0 = Some r0 ->
            talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec J r0 = Some x0).
  { intros J e0 HJ x0 r0 H0.
    exact (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2 unit
             Empty_set Obj En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
             _ J x0 r0 (proj2 (Proofs.pi_repr.pr_ok_sat _ _ _ _ _ _ _ _ _ HJ)) H0). }
  unfold delta_att in Hvm, Hv.
  destruct (DIV.dl_bind_ok _ _ _ Hvm) as [img [Eimg Hvm1]].
  destruct (DIV.dl_bind_ok _ _ _ Hv) as [img' [Eimg' Hv1]].
  apply DIV.dl_of_option_ok in Eimg, Eimg'.
  rewrite Eimg in Eimg'. injection Eimg' as <-.
  destruct (DIV.dl_bind_ok _ _ _ Hvm1) as [retm [Eretm Hvm2]].
  destruct (DIV.dl_bind_ok _ _ _ Hvm2) as [um [Eum Hvm3]].
  destruct (DIV.dl_bind_ok _ _ _ Hv1) as [ret [Eret Hv2]].
  destruct (DIV.dl_bind_ok _ _ _ Hv2) as [u [Eu Hv3]].
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_roundtrip (Hrt YTm tm HTm)
                retm um vm Eum Hvm3) as E1.
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_roundtrip (Hrt YT t HT)
                ret u v Eu Hv3) as E2.
  subst vm v.
  exact (a2_K V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel _ t tm
           YT YTm ks YA YAm _ _ HTm SP SPm Hks h Htf _ (snd r) x retm ret em em' e
           Eretm Eret Hx Hem Hem' He).
Qed.

Print Assumptions dga_att_same_proof.

From CqlCoq Require Import Spec.base_schema Spec.base_instance Spec.base_collage.

Lemma dga_talg_sch_proof : Proofs.delta_pres_shift_eqs_gap_att.dga_talg_sch.
Proof.
  unfold Proofs.delta_pres_shift_eqs_gap_att.dga_talg_sch,
    Proofs.delta_pres_shift_eqs_gap_att.dga_talg_sch_at.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm Hh h Htf e2 a b ea eb ea' eb' E2 Hin Ha Hb _ Ha' Hb'.
  pose proof Hh as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ t YT HT Hans) as SP.
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ tm YTm HTm Hansm) as SPm.
  rewrite YB.yb_pend in Hks.
  assert (Hrt : forall J e0, repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  dY fuel (Spec.base_mapping.map_dst M) tt e0 = rr_ok J ->
            forall x0 r0, sat_repr J x0 = Some r0 ->
            talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec J r0 = Some x0).
  { intros J e0 HJ x0 r0 H0.
    exact (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2 unit
             Empty_set Obj En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
             _ J x0 r0 (proj2 (Proofs.pi_repr.pr_ok_sat _ _ _ _ _ _ _ _ _ HJ)) H0). }
  (* the equation comes from a schema equation e at a row xm of y(tm) *)
  destruct (proj1 (Proofs.delta_pres_obs_eqs.dpo_sch_eqs_in _ _ _ _ _ _ _ _ _ YTm _ _ E2)
              _ Hin) as (e & xm & qm & k' & He & Hn & Hxm & Hqm & Ek & Hp).
  destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
    as (l' & r' & El & Er & Epq).
  injection Epq as Ea_ Eb_. subst l' r'.
  (* a and b differ: trans_eq drops trivial equations *)
  assert (Hab : a <> b).
  { intro E. subst b. unfold Spec.base_talg.trans_eq in Ek. rewrite El, Er in Ek.
    lazymatch type of Ek with
    | (if ?c then _ else _) = _ => destruct c eqn:Eb
    end.
    - injection Ek as <-. destruct Hp.
    - unfold talg_term_eqb in Eb.
      rewrite (proj2 (Proofs.base_term.term_eqb_correct_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a) eq_refl) in Eb.
      discriminate Eb. }
  pose proof (Hrt YTm tm HTm xm qm Hqm) as Hqx.
  assert (Hq : forall l0, trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YTm qm <> ta_ok l0).
  { intros l0 E. destruct qm; cbn in Hqx, E; discriminate. }
  (* the row x of y(t) that xm goes to *)
  destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en En2_eq_dec YTm _ _ Hxm) as (txm & Hrow).
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_row_on_row V Ty En2 Sym Fk2 Att2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
              dY fuel _ t tm YT YTm ks xm _ _ HT HTm SP SPm Hks Hrow)
    as (p0 & x & r0 & _ & _ & _ & Hdx & Hrowx & _).
  unfold Spec.delta_pres_shift_eqs.dpse_row in Hdx. rewrite Hqm in Hdx.
  pose proof (a2_sat_en_r En2_eq_dec _ _ _ _ Hrowx) as Hx.
  (* D proves the equation e at x *)
  destruct (Proofs.delta_pres_obs_eqs.dpo_b java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec dY fuel M t YT YA DO Hwf Hts HT HA HD e _ x He Hn Hdx Hx)
    as (l & r & Elw & Erw & (a0 & b0 & Ea0 & Eb0 & Hpe)).
  pose proof (a2_sch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel _ t tm
                YT YTm ks _ _ HTm SP SPm Hks HT h Htf (sch_eq_var e) qm Hq
                (sch_eq_lhs e) a l ea ea' a0 El Elw Ha Ha' Ea0) as Ea.
  pose proof (a2_sch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel _ t tm
                YT YTm ks _ _ HTm SP SPm Hks HT h Htf (sch_eq_var e) qm Hq
                (sch_eq_rhs e) b r eb eb' b0 Er Erw Hb Hb' Eb0) as Eb.
  subst a0 b0.
  (* (a, b) is an equation of y(tm)'s type algebra, so (ea, eb) one of Dm *)
  assert (HinA : In (a, b) (talg_eqs YAm)).
  { destruct (Proofs.delta_pres_shift_eqs_gap_att.dga_talg_of_eqs
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAm)
      as (e1' & e2' & _ & E2' & Eq).
    rewrite Eq. apply in_or_app. right.
    rewrite E2 in E2'. injection E2' as <-. exact Hin. }
  destruct (Proofs.delta_pres_obs_eqs.dpo_DO V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
              M YTm YAm DOm HDm) as (_ & _ & _ & HDO).
  destruct (HDO a b HinA) as (a1 & b1 & Ea1 & Eb1 & Hab1).
  rewrite Ha in Ea1. injection Ea1 as <-. rewrite Hb in Eb1. injection Eb1 as <-.
  assert (HinDm : In (Build_inst_eq ea eb) (inst_eqs (Spec.delta_inst.dlo_pres DOm))).
  { destruct Hab1 as [Eab|H]; [|exact H].
    subst eb. exfalso. exact (Hab (a2_emb_inj _ _ _ _ _ _ _ _ _ _ a b ea Ha Hb)). }
  clear Hab1.
  (* from the values of the two sides to Dm's values *)
  pose proof Proofs.declare_monotone.declare_monotone_dec_collage_proof as DC.
  unfold Spec.declare_monotone.declare_monotone_dec_collage in DC.
  pose proof Proofs.declare_monotone.declare_monotone_provable_proof as DP.
  unfold Spec.declare_monotone.declare_monotone_provable in DP.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_eqD,
    Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst.
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hpe.
  rewrite DC in Hpe |- *.
  eapply DP; [|exact Hpe].
  assert (Esig : col_sig (inst_collage (Spec.delta_inst.dlo_pres DO))
                 = col_sig (inst_collage (Spec.delta_inst.dlo_pres DOm))).
  { cbn [inst_collage col_sig sch_collage].
    rewrite (a2_dsch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD),
            (a2_dsch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDm).
    reflexivity. }
  clear Hp. intros p Hp. cbn [app] in Hp.
  unfold Spec.pi_universal.pu_term_values in Hp.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_dm,
    Spec.delta_pres_shift_eqs.dpse_dm_values, Spec.pi_universal.pu_term_values.
  apply filter_In in Hp. destruct Hp as [Hp1 Hp2].
  apply filter_In. split; [|rewrite <- Esig; exact Hp2].
  apply in_flat_map in Hp1. destruct Hp1 as (z & Hz & Hpz).
  assert (Hz' : exists z', In z' [ea; eb] /\ In p (Spec.base_collage.term_objs z')).
  { destruct Hz as [<-|[<-|[]]].
    - exists ea. split; [left; reflexivity|].
      exact (a2_tfobjs _ _ _ _ _ _ _ _ _ _ En1_eq_dec Fk2_eq_dec Att2_eq_dec
               YT YTm ks _ _ h Htf a ea _ Ha Ha' p Hpz).
    - exists eb. split; [right; left; reflexivity|].
      exact (a2_tfobjs _ _ _ _ _ _ _ _ _ _ En1_eq_dec Fk2_eq_dec Att2_eq_dec
               YT YTm ks _ _ h Htf b eb _ Hb Hb' p Hpz). }
  destruct Hz' as (z' & Hz' & Hpz').
  apply in_flat_map. exists z'. split; [|exact Hpz'].
  apply in_flat_map. exists (inst_eq_to_col (Build_inst_eq ea eb)).
  split; [|exact Hz'].
  unfold inst_collage. cbv zeta. cbn [col_eqs].
  apply in_or_app. right. apply in_map. exact HinDm.
Qed.

Print Assumptions dga_talg_sch_proof.
