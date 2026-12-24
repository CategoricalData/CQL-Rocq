(* Gaps D2 (dpse_gap_att) and D3 (dpse_gap_talg) of piece
   delta-pres-shift-eqs.

   This file reduces D2 and D3 to four steps (the named Props below).
   Nothing is admitted; every lemma here ends in Qed and is closed under
   the global context.

   Proved here (Qed):
   - dga_talg_of_eqs: talg_of's equations = collage part ++ schema part.
   - dga_nf_shift (Step A): for a path p of y(tm) to entity e,
       talg_nf YTm (fk_path p gen) = Some y ->
       talg_nf YT (fk_path (ks ++ p) gen) = dpse_row YT YTm ks y.
     (SPm's T-part, prov_eq_transform_cong with yb_tf, SP's T-part and
     row distinctness; route of yb_main.)
   - dga_att_from / dga_gap_att_from_steps:
       dga_att_same -> dga_att_sorted -> dpse_gap_att   (pv_refl)
   - dga_talg_from / dga_gap_talg_from_steps:
       dga_talg_col -> dga_talg_sch -> dpse_gap_talg    (split of talg_eqs)

   The four steps (same hypotheses as D2 / D3) are proved in other files:
   dga_att_same and dga_talg_sch in Proofs/delta_pres_shift_eqs_gap_att2.v,
   dga_talg_col in Proofs/delta_pres_shift_eqs_gap_att3.v, dga_att_sorted
   (from dga_att_same) in Proofs/delta_pres_shift_eqs_gap_att4.v.
   Proofs/delta_pres_shift_eqs.v puts them together. Sketches:
   - dga_att_same: em' = e syntactically. By induction on M's
     attribute term; needs Step B (general nf commutation
       talg_nf YTm u = Some y -> talg_nf YT (pfc_shift ks u) = dpse_row y,
     by induction on u from dga_nf_shift plus the FI invariant "every
     sat_fks entry's fks leave the row's entity", cf. sat_f in
     Proofs/delta_pres_shift_eqs_gap_fk.v), hence
       sat_fk YTm k y1 = Some y2 -> dpse_row y1 = Some x1 ->
       sat_fk YT k x1 = dpse_row y2,
     and talg_att_value is t_sk (inr (x, a)) (no normalisation), which
     dpse_sk_img sends inr (ym, a) to inr (dpse_row ym, a).
   - dga_att_sorted: e has a sort in pcd_th_dst D dpse_dm. e is the rhs
     of D's equation att(gen (fst r, x)) = e (so its values are
     declared); its labelled nulls are talg_sks YA = inst_sks D with the
     attribute's type; its shape matches em, sorted in Dm (SRT hyp).
   - dga_talg_col: (a, b) a ground typeside equation (dpo_col_eqs_in);
     no nulls, so h is the identity; the typeside equation is itself in
     D's collage (D's schema has typeside sch_ts TS); pv_ax, with sorts
     carried from Dm (gen/null-free terms, same signature).
   - dga_talg_sch: dpo_sch_eqs_in, commute trans_x with pfc_shift
     (Step B), Proofs.delta_pres_obs_eqs.dpo_b at w:= pfc_shift ks q_m,
     then Proofs/declare_monotone.v to reach pcd_eq with dpse_dm. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_talg Proofs.delta_pres_shift_eqs_reduce.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_repr Spec.base_transform.
From CqlCoq Require Spec.delta_pres_shift_eqs Spec.pi_fk_path_comp
  Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_row
  Proofs.prov_eq_transform_cong.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Step A: dpse_row on the normal form of a path term of y(tm).        *)
(* ------------------------------------------------------------------ *)

Section DgaNf.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
               (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj).
Variable fuel : nat.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Lemma dga_nf_shift (S : SCH) (t tm : En) (YT YTm : TAB) (ks p : list Fk)
    (e : En) (y : nat) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tm = rr_ok YTm ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En_eq_dec
    (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En_eq_dec
    (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm) YTm ->
  fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm ->
  fk_path_end En_eq_dec Fk_eq_dec S tm p = Some e ->
  talg_nf Fk_eq_dec ud YTm (fk_path p gen) = Some y ->
  talg_nf Fk_eq_dec ud YT (fk_path (ks ++ p) gen)
  = Spec.delta_pres_shift_eqs.dpse_row Fk_eq_dec YT YTm ks y.
Proof.
  intros HT HTm SP SPm Hks Hp Hny.
  pose proof SPm as SPm'. destruct SPm' as [_ [_ [Tm _]]].
  destruct (Tm e (fk_path p gen)
              (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj
                 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Obj_eq_dec En_eq_dec S tm p e Hp))
    as [y' [rep [Hy' [Hin Hpr]]]].
  rewrite <- Proofs.ytab_nf_compose_b.yb_nf, Hny in Hy'.
  injection Hy' as <-.
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_row_on_row V Ty En Sym Fk Att Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
              En_eq_dec d fuel S t tm YT YTm ks y e rep HT HTm SP SPm Hks Hin)
    as [p' [x [r [Hrep [Hp' [Er [Hrow [Hinx Hprx]]]]]]]].
  subst rep.
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En Sym
              Fk Att unit Empty_set unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec ud empty_set_eq_dec ud empty_set_eq_dec
              Obj_eq_dec En_eq_dec
              (Proofs.ytab_nf_compose_b.yb_tf V Ty En Sym Fk Att Obj S t tm ks)
              eq_refl
              (Proofs.ytab_nf_compose_b.yb_tf_valid V Ty En Sym Fk Att Obj
                 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                 En_eq_dec S t tm ks Hks)
              _ _ Hpr) as [u [u' [Hu [Hu' Huu]]]].
  rewrite Proofs.ytab_nf_compose_b.yb_tf_apply in Hu, Hu'.
  injection Hu as <-. injection Hu' as <-.
  cbn [Proofs.ytab_nf_compose_b.yb_tf tf_dst] in Huu.
  assert (HL : fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ p) = Some e).
  { rewrite (Proofs.ytab_nf_compose_b.yb_fpe_app V Ty En Sym Fk Att Obj
               Fk_eq_dec En_eq_dec), Hks. exact Hp. }
  destruct SP as [_ [_ [Tt [Dist _]]]].
  destruct (Tt e _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj
                      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Obj_eq_dec En_eq_dec S t (ks ++ p) e HL))
    as [x1 [r1 [Hx1 [Hin1 Hp1]]]].
  assert (E1 : x1 = x).
  { apply (Dist x1 x e e r1 r Hin1 Hinx).
    unfold pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact Hp1|].
    eapply Spec.base_decide_sound.pv_trans; [exact Huu|exact Hprx]. }
  rewrite <- Proofs.ytab_nf_compose_b.yb_nf in Hx1.
  rewrite Hx1, Hrow, E1. reflexivity.
Qed.

End DgaNf.

Print Assumptions dga_nf_shift.

Lemma dga_talg_of_eqs
    (V Ty En Sym Fk Att Gen Sk Obj : Type)
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec sc C T
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj) :
  @Spec.base_talg.talg_of V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    sc C T = Spec.base_talg.ta_ok A ->
  exists e1 e2,
    @Spec.base_talg.talg_col_eqs V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec T (Spec.base_collage.col_eqs C) = Spec.base_talg.ta_ok e1
    /\ @Spec.base_talg.talg_sch_eqs V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
      Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T (Spec.base_schema.sch_eqs sc)
      = Spec.base_talg.ta_ok e2
    /\ Spec.base_talg.talg_eqs A = e1 ++ e2.
Proof.
  unfold Spec.base_talg.talg_of.
  destruct (Spec.base_talg.talg_col_eqs _ _ _ _ _ _ _ _ _ _)
    as [e1|w]; [|discriminate].
  destruct (Spec.base_talg.talg_sch_eqs _ _ _ _ _ _ _ _ _ _ _)
    as [e2|w]; [|discriminate].
  intro E. injection E as <-. exists e1, e2. split; [reflexivity|split; reflexivity].
Qed.

Print Assumptions dga_talg_of_eqs.

(* ------------------------------------------------------------------ *)
(* The reduction of D2 and D3 to named steps.                          *)
(* ------------------------------------------------------------------ *)

Section DgaSetting.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables t tm : En2.
  Variable ks : list Fk2.
  Variables YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variables YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variables DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
  Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
  Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
  Local Abbreviation TS := (Spec.base_mapping.map_dst M).
  Local Abbreviation D := (Spec.delta_inst.dlo_pres DO).
  Local Abbreviation Dm := (Spec.delta_inst.dlo_pres DOm).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation tmD := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation reprP := (fun e : En2 =>
    @Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt e).
  Local Abbreviation dprow := (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks).
  Local Abbreviation dtf := (Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks Dm D).
  Local Abbreviation tfa := (Spec.base_transform.tf_apply rd yd).
  Local Abbreviation datt := (Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj Att1_eq_dec Fk2_eq_dec Att2_eq_dec ud ed M).
  Local Abbreviation demb := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               unit Empty_set Obj).
  Local Abbreviation HYPS := (@Proofs.delta_pres_shift_eqs_reduce.dpse_hyps
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm).
  Local Abbreviation EQD := (@Proofs.delta_pres_shift_eqs_reduce.dpse_eqD
    V Ty Sym En1 Fk1 Att1 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Obj_eq_dec DO DOm).
  Local Abbreviation SRT := (@Proofs.delta_pres_shift_eqs_reduce.dpse_src_sorted
    V Ty Sym En1 Fk1 Att1 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Obj_eq_dec DOm).
  Local Abbreviation DM := (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test
    Ty_eq_dec Dm).
  Local Abbreviation sortD := (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec rd yd Obj_eq_dec En1_eq_dec
    (Spec.prov_eq_cong_declared.pcd_th_dst D DM)).

  (* D2, step 1: the image under h of Dm's attribute value at r is,
     syntactically, D's attribute value at (fst r, x). *)
  Definition dga_att_same_at : Prop :=
    HYPS ->
    forall h, dtf = Some h ->
    forall (r : row) (en : En1) (att : Att1) (ty : Ty) (x : nat)
           (vm v : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (em em' e : tmD),
      In (r, en) (Spec.delta_inst.dlo_rows DOm) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      dprow (snd r) = Some x ->
      datt YTm YAm att r = Spec.delta_inst.dl_ok vm ->
      demb vm = Spec.delta_inst.dl_ok em ->
      SRT (Spec.base_term.t_att att (Spec.base_term.t_gen r)) em ->
      tfa h em = inl em' ->
      datt YT YA att (fst r, x) = Spec.delta_inst.dl_ok v ->
      demb v = Spec.delta_inst.dl_ok e ->
      em' = e.

  (* D2, step 2: D's attribute value at (fst r, x) has a sort in D's
     theory with Dm's values declared. *)
  Definition dga_att_sorted_at : Prop :=
    HYPS ->
    forall h, dtf = Some h ->
    forall (r : row) (en : En1) (att : Att1) (ty : Ty) (x : nat)
           (vm v : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (em em' e : tmD),
      In (r, en) (Spec.delta_inst.dlo_rows DOm) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      dprow (snd r) = Some x ->
      datt YTm YAm att r = Spec.delta_inst.dl_ok vm ->
      demb vm = Spec.delta_inst.dl_ok em ->
      SRT (Spec.base_term.t_att att (Spec.base_term.t_gen r)) em ->
      tfa h em = inl em' ->
      datt YT YA att (fst r, x) = Spec.delta_inst.dl_ok v ->
      demb v = Spec.delta_inst.dl_ok e ->
      exists s, sortD e = Some s.

  (* D3, the collage part of y(tm)'s type-algebra equations. *)
  Definition dga_talg_col_at : Prop :=
    HYPS ->
    forall h, dtf = Some h ->
    forall e1 (a b : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (ea eb ea' eb' : tmD),
      Spec.base_talg.talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec ud ed Obj_eq_dec YTm
        (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage (reprP tm)))
      = Spec.base_talg.ta_ok e1 ->
      In (a, b) e1 ->
      demb a = Spec.delta_inst.dl_ok ea ->
      demb b = Spec.delta_inst.dl_ok eb ->
      SRT ea eb ->
      tfa h ea = inl ea' ->
      tfa h eb = inl eb' ->
      EQD ea' eb'.

  (* D3, the schema (observation equation) part. *)
  Definition dga_talg_sch_at : Prop :=
    HYPS ->
    forall h, dtf = Some h ->
    forall e2 (a b : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
           (ea eb ea' eb' : tmD),
      Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec YTm (Spec.base_schema.sch_eqs TS)
      = Spec.base_talg.ta_ok e2 ->
      In (a, b) e2 ->
      demb a = Spec.delta_inst.dl_ok ea ->
      demb b = Spec.delta_inst.dl_ok eb ->
      SRT ea eb ->
      tfa h ea = inl ea' ->
      tfa h eb = inl eb' ->
      EQD ea' eb'.

  Lemma dga_att_from :
    dga_att_same_at -> dga_att_sorted_at ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_att_at
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.
  Proof.
    intros Hsame Hsorted Hh h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He.
    pose proof (Hsame Hh h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He)
      as E.
    destruct (Hsorted Hh h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He)
      as [s Hse].
    subst em'.
    unfold Proofs.delta_pres_shift_eqs_reduce.dpse_eqD,
      Spec.prov_eq_cong_declared.pcd_eq.
    eapply Spec.base_decide_sound.pv_refl.
    - intros z sz Hz. destruct Hz.
    - exact Hse.
  Qed.

  Lemma dga_talg_from :
    dga_talg_col_at -> dga_talg_sch_at ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_talg_at
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.
  Proof.
    intros Hcol Hsch Hh h Htf a b ea eb ea' eb' Hin Ha Hb Hs Ha' Hb'.
    pose proof Hh as Hh'.
    destruct Hh' as [_ [_ [_ [_ [_ [_ [HAm _]]]]]]].
    destruct (dga_talg_of_eqs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAm)
      as [e1 [e2 [E1 [E2 Eq]]]].
    rewrite Eq in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - exact (Hcol Hh h Htf e1 a b ea eb ea' eb' E1 Hin Ha Hb Hs Ha' Hb').
    - exact (Hsch Hh h Htf e2 a b ea eb ea' eb' E2 Hin Ha Hb Hs Ha' Hb').
  Qed.

End DgaSetting.

(* ------------------------------------------------------------------ *)
(* The unfinished steps, as named Props over every setting.            *)
(* ------------------------------------------------------------------ *)

Definition dga_att_same : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dga_att_same_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

Definition dga_att_sorted : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dga_att_sorted_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

Definition dga_talg_col : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dga_talg_col_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

Definition dga_talg_sch : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @dga_talg_sch_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.

(* The reductions (Qed): the named steps give D2 and D3. *)
Lemma dga_gap_att_from_steps :
  dga_att_same -> dga_att_sorted ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_att.
Proof.
  intros Hs Ho. unfold Proofs.delta_pres_shift_eqs_reduce.dpse_gap_att. intros.
  apply dga_att_from; [apply Hs|apply Ho].
Qed.

Lemma dga_gap_talg_from_steps :
  dga_talg_col -> dga_talg_sch ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_talg.
Proof.
  intros Hc Hs. unfold Proofs.delta_pres_shift_eqs_reduce.dpse_gap_talg. intros.
  apply dga_talg_from; [apply Hc|apply Hs].
Qed.

Print Assumptions dga_gap_att_from_steps.
Print Assumptions dga_gap_talg_from_steps.
