(* Piece sd-valid: proof of the step
   sdvur_step_ty_cover of Proofs.sd_valid_uresp_iface.  A value of the
   type-algebra image of a type-sorted side comes from the side itself
   (kept by tf_apply) or from M's attribute image, which is a value of one
   of K's attribute equations. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural
  Spec.pi_inst Spec.pi_universal Spec.sigma_types_iff Spec.declare_monotone.
From CqlCoq Require Import Proofs.prov_eq_transform_cong
  Proofs.map_trans_respects_tables.
From CqlCoq Require Spec.delta_trans Spec.sd_natural_lits
  Proofs.declare_monotone Proofs.sd_univ_lits_entity
  Proofs.sigma_pointwise_types_lpa Proofs.lit_bridge_b2
  Proofs.base_decide_sound Proofs.check_sort_to_sort_of
  Proofs.sd_univ_gap_sdus_att Proofs.sd_valid_deqs_att Proofs.delta_null_types
  Proofs.sd_unit Proofs.delta_inst_valid Proofs.base_talg Proofs.sd_nat_lits_gaps
  Proofs.sigma_sat_presents Proofs.sigma_tables Proofs.sigma_pres
  Proofs.sigma_pw_trans_sort Proofs.base_term_type Proofs.sd_base
  Proofs.base_saturate_roundtrip Spec.map_respects_lits.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
From CqlCoq Require Proofs.sd_valid_uresp_iface Proofs.sd_valid_uresp_ennf Spec.sd_valid.

Section G5B.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
Variable Tyd  : forall x y : Ty,   {x = y} + {x <> y}.
Variable Symd : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1d : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1d : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
Variable En2d : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2d : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
Variable Gend : forall x y : Gen,  {x = y} + {x <> y}.
Variable Skd  : forall x y : Sk,   {x = y} + {x <> y}.
Variable Objd : forall x y : Obj,  {x = y} + {x <> y}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> obj_verdict.
Variable fk_var : V.
Variable dv : diverge_opts.
Variable d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
               (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
Variable fuel : nat.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable u : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Hypothesis Hmok : sdn_mapping_ok java_tys obj_test fk_var M.
Hypothesis Hinst : sdn_inst_on java_tys obj_test (map_src M) I.
Hypothesis Hdec : sdn_decider_right Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d d.
Hypothesis Hsdu : sd_unit Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd
                    Objd dv d fuel M I = sdu_ok u.

Local Abbreviation SG := (sdu_out_sigma u).
Local Abbreviation DO := (sdu_out_delta u).
Local Abbreviation KP := (dlo_pres (sdu_out_delta u)).
Local Abbreviation JT := (sgt_out_tables (sdu_out_sigma u)).
Local Abbreviation JA := (sgt_out_talg (sdu_out_sigma u)).
Local Abbreviation CS := (sgt_out_col (sdu_out_sigma u)).
Local Abbreviation rowd := (delta_row_eq_dec En1d).
Local Abbreviation ygd := (talg_gen_eq_dec Att2d Skd).
Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation tmM := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation tmK := (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj).
Local Abbreviation TF := (tf_apply Gend Skd (sdu_out_trans u)).
Local Abbreviation MT := (map_trans_term Vd Fk1d Att1d M).
Local Abbreviation IY := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                            Fk2d Att2d Gend Skd JA JT).
Local Abbreviation DC := (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj).
Local Abbreviation KE :=
  (flat_map (fun q => term_objs (ceq_lhs q) ++ term_objs (ceq_rhs q))
            (col_eqs (inst_collage KP))).

Lemma sdvurc_st :
  sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
    dv d fuel M I = sgt_ok SG
  /\ delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M JT JA
     = dl_ok DO.
Proof.
  clear - Hsdu. unfold sd_unit in Hsdu.
  destruct (sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend
              Skd Objd dv d fuel M I) as [so|w] eqn:E1; [|discriminate].
  cbv beta iota zeta in Hsdu.
  destruct (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
              (sgt_out_tables so) (sgt_out_talg so)) as [K|w] eqn:E2;
    [|discriminate].
  repeat match type of Hsdu with
         | context [match ?x with _ => _ end] => destruct x
         end; try discriminate.
  injection Hsdu as <-. cbn [sdu_out_sigma sdu_out_delta].
  split; [first [reflexivity|exact E1]|exact E2].
Qed.

Lemma sdvurc_sp : Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I
               = Spec.sigma_pres.sp_ok (sgt_out_pres SG).
Proof.
  pose proof (proj1 sdvurc_st) as Hsgt. clear - Hsgt.
  unfold Spec.sigma_tables.sigma_tables in Hsgt.
  destruct (Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I) as [J|w];
    [|discriminate].
  repeat match type of Hsgt with
         | context [match ?x with _ => _ end] => destruct x
         end; try discriminate.
  injection Hsgt as <-. reflexivity.
Qed.

Lemma sdvurc_tabs :
  CS = sigma_collage (sgt_out_pres SG)
  /\ saturate En2d Fk2d Gend d fuel (map_dst M) CS = run_ok JT
  /\ talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd (map_dst M) CS JT = ta_ok JA.
Proof.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I SG) (proj1 sdvurc_st)) as (_ & H2 & _ & H4 & H5).
  split; [exact H2|]. split; [exact H4|exact H5].
Qed.

Lemma sdvurc_HRT : forall y a w, talg_att_value Att2d Skd JA y a = Some w ->
  exists r, sat_repr JT y = Some r /\ talg_nf Fk2d Gend JT r = Some y.
Proof.
  destruct sdvurc_tabs as (_ & HS & HA).
  intros y a w Hv. unfold talg_att_value in Hv.
  destruct (talg_gen_mem Att2d Skd (inr (y, a)) (talg_sks JA)) eqn:Em;
    [|discriminate Hv].
  apply Proofs.base_talg.talg_gen_mem_iff in Em. destruct Em as [ty0 Em].
  rewrite (Proofs.delta_inst_valid.talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Em.
  destruct (Proofs.delta_inst_valid.talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en2 Hy].
  exact (Proofs.base_saturate_roundtrip.sat_en_repr En2d Fk2d Gend _ d fuel _ _ HS y en2 Hy).
Qed.

Lemma sdvurc_row : forall u0 s t',
  kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
    (kb_syms (col_to_kb (inst_collage I))) [] u0 = Some (inr s) ->
  In s (sch_ens (map_src M)) ->
  map_trans_term Vd Fk1d Att1d M u0 = tr_ok t' ->
  exists x, talg_nf Fk2d Gend JT t' = Some x
    /\ In ((s, x), s) (dlo_rows DO).
Proof.
  pose proof Hmok as (_ & _ & _ & Hwf).
  destruct Hinst as [HsI _].
  destruct sdvurc_st as [Hsgt Hdi].
  destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I SG Hdec Hsgt)
    as (_ & _ & EvJ & _).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M JT JA DO) as Hrows.
  intros u0 s t' Hk Hs Htr.
  pose proof Hwf as (_ & _ & _ & _ & _ & _ & W7 & _).
  destruct (Proofs.base_term_type.has_key_lookup En1d _ _ (W7 s Hs)) as [s2 Hs2].
  destruct (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_pres_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var M I (sgt_out_pres SG)
              Hwf HsI sdvurc_sp s s2 u0 Hs2 Hk) as [u' [Htr' Hpe']].
  rewrite Htr in Htr'. injection Htr' as <-.
  destruct (EvJ s2 t' Hpe') as (x & r & Hnf & Hin & _).
  exists x. split.
  - rewrite Proofs.sd_base.sdb_talg_nf_sat_nf. exact Hnf.
  - apply (proj2 (Hrows (s, x) s Hdi)). split; [exact Hs|].
    exists s2, x. split; [exact Hs2|].
    split; [exact (Proofs.sd_nat_lits_gaps.sdng4_in_sat_en En2d _ _ _ _ Hin)|reflexivity].
Qed.

(* The attribute case: a value of the image of an attribute term is a
   value of one of K's attribute equations. *)
Lemma sdvurc_att : forall a (arg : tmI) en ty,
  pres_en_term Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I en arg ->
  assoc_lookup Att1d a (sch_atts (inst_sch I)) = Some (en, ty) ->
  forall t' v, MT (t_att a arg) = tr_ok t' -> IY t' = dl_ok v ->
  forall p, In p (term_objs (DC v)) -> In p KE.
Proof.
  intros a arg en ty Hpe Ha t'' v Hmt Hiy p Hp.
  destruct (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I u en arg Hmok Hinst Hdec Hsdu Hpe)
    as (w0 & t0 & x & Hw0 & Ht0 & Hn0 & Hpv0).
  pose proof Hmok as (Hsw & _ & _ & Hwf).
  pose proof Hsw as (_ & _ & HKA & W4 & _).
  pose proof Hwf as (_ & _ & _ & _ & _ & W6 & _).
  destruct Hinst as [HsI _].
  destruct sdvurc_tabs as (_ & HS & HA).
  destruct sdvurc_st as [_ Hdi].
  rewrite HsI in Ha.
  pose proof Ha as Ham. apply (Proofs.base_term_type.lk_some Att1d) in Ham.
  apply Proofs.base_term_type.maps_to_in in Ham.
  pose proof (proj2 (W4 a en ty Ham)) as Hen.
  destruct (sdvurc_row arg en t0 Hpe Hen Ht0) as (x' & Hn' & Hr).
  rewrite Hn0 in Hn'. injection Hn' as <-.
  destruct (Proofs.sd_nat_lits_gaps.sdng4_delta_pres Vd Tyd Symd En1d Fk1d Att1d
              En2d Fk2d Att2d Gend Skd Objd M _ _ _ Hdi) as (HsP & HgP & Hdata).
  destruct (Hdata (en, x) en Hr) as (dd & Hdd & Hsub).
  assert (Hatin : In (a, ty) (atts_from En1d Att1d (map_src M) en)).
  { unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
    split; [reflexivity|]. apply filter_In.
    split; [exact (Proofs.sd_nat_lits_g5_aux.g5_lk_first Att1d _ a (en, ty) Ha)|]. cbn.
    destruct (En1d en en) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
  destruct (Proofs.sd_univ_gap_sdus_att.sdua_row_att Vd Tyd Symd En1d Fk1d Att1d
              Fk2d Att2d Gend Skd Objd M JT JA (en, x) en dd a ty Hdd Hatin)
    as (val & em & Hval & Hem & Hq).
  unfold delta_att in Hval.
  destruct (map_att_img Att1d M a) as [img|] eqn:Eimg;
    [|cbn in Hval; discriminate Hval].
  cbn [dl_of_option dl_bind] in Hval.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval) as [ret [Ey Hv3]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv3) as [tt [Et Hv4]].
  destruct (Proofs.delta_inst_valid.ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Fk2d Att2d Gend Skd JT JA sdvurc_HRT (snd (en, x)) _ _ Ey) as [_ RT].
  pose proof (RT tt Et) as Hv5. rewrite Hv4 in Hv5. injection Hv5 as Hvr.
  subst val. cbn [snd] in Ey.
  pose proof Eimg as Eimg'. unfold map_att_img in Eimg'.
  apply (Proofs.base_term_type.lk_some Att1d) in Eimg'.
  apply Proofs.base_term_type.maps_to_in in Eimg'.
  destruct (W6 a img Eimg') as (en' & ty' & Hm1 & Hm2 & Hhs).
  pose proof (Proofs.sd_nat_lits_g5_aux.g5f_atty Vd Fk2d Att2d Gend Skd obj_test _ JT JA
                (ai_var img) (ai_en img)
                t0 x Hn0 (ai_term img) _ Hhs ret Ey) as HIY.
  cbn [map_trans_term] in Hmt. rewrite Ht0, Eimg in Hmt. injection Hmt as <-.
  rewrite HIY in Hiy. injection Hiy as <-.
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_embed_dc _ _ Hem) as Hdc.
  rewrite Hdc in Hp.
  apply in_flat_map.
  exists (inst_eq_to_col (Build_inst_eq (t_att a (t_gen (en, x))) em)).
  split.
  - unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
    apply in_map. exact (Hsub _ Hq).
  - apply in_or_app. right. exact Hp.
Qed.

(* ---- the list fixpoints and the symbol case ---- *)

Fixpoint sdvurc_iy_list (ts : list tmM) : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list ttm) :=
  match ts with
  | [] => dl_ok []
  | u0 :: us => dl_bind (IY u0) (fun u' => dl_bind (sdvurc_iy_list us) (fun us' => dl_ok (u' :: us')))
  end.

Fixpoint sdvurc_mt_list (l : list tmI) : sum (list tmM) (trans_error Fk1 Att1) :=
  match l with
  | [] => inl []
  | x :: l' =>
      match MT x with
      | tr_err e => inr e
      | tr_ok r => match sdvurc_mt_list l' with inr e => inr e | inl rs => inl (r :: rs) end
      end
  end.

Fixpoint sdvurc_tf_list (xs : list tmI) : sum (list tmK) (tf_missing Gen Sk) :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match TF x with
      | inr e => inr e
      | inl y => match sdvurc_tf_list xs' with inl ys => inl (y :: ys) | inr e => inr e end
      end
  end.

Lemma sdvurc_iy_sym f (args : list tmM) :
  IY (t_sym f args) = dl_bind (sdvurc_iy_list args) (fun a => dl_ok (t_sym f a)).
Proof.
  cbn [delta_intoY].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma sdvurc_dc_sym f (args : list ttm) : DC (t_sym f args) = t_sym f (map DC args).
Proof.
  cbn [Spec.delta_trans.dt_convert].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma sdvurc_mt_sym_ok f (args : list tmI) rs :
  sdvurc_mt_list args = inl rs -> MT (t_sym f args) = tr_ok (t_sym f rs).
Proof.
  intro Hr. cbn [map_trans_term].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (sdvurc_mt_list args); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma sdvurc_mt_sym_err f (args : list tmI) e :
  sdvurc_mt_list args = inr e -> MT (t_sym f args) = tr_err e.
Proof.
  intro Hr. cbn [map_trans_term].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (sdvurc_mt_list args); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma sdvurc_tf_sym_ok f (us : list tmI) ws :
  sdvurc_tf_list us = inl ws -> TF (t_sym f us) = inl (t_sym f ws).
Proof.
  intro Hr. cbn [tf_apply].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (sdvurc_tf_list us); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction us as [|a us IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma sdvurc_tf_sym_err f (us : list tmI) e :
  sdvurc_tf_list us = inr e -> TF (t_sym f us) = inr e.
Proof.
  intro Hr. cbn [tf_apply].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (sdvurc_tf_list us); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction us as [|a us IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Definition sdvurc_Q (t : tmI) : Prop :=
  forall ty, has_sort obj_test (ic_decls java_tys I) [] [] t (s_ty ty) ->
  forall w t' v, TF t = inl w -> MT t = tr_ok t' -> IY t' = dl_ok v ->
  forall p, In p (term_objs (DC v)) -> In p (term_objs w) \/ In p KE.

Lemma sdvurc_list : forall (args : list tmI), Forall sdvurc_Q args ->
  forall dom, Forall2 (fun u0 d0 => has_sort obj_test (ic_decls java_tys I) [] [] u0 (s_ty d0)) args dom ->
  forall ws ts vs, sdvurc_tf_list args = inl ws -> sdvurc_mt_list args = inl ts ->
  sdvurc_iy_list ts = dl_ok vs ->
  forall p, In p (flat_map term_objs (map DC vs)) -> In p (flat_map term_objs ws) \/ In p KE.
Proof.
  induction args as [|a args IH]; intros HF dom H2 ws ts vs Htf Hmt Hiy p Hp.
  - cbn in Htf, Hmt, Hiy. injection Htf as <-. injection Hmt as <-.
    injection Hiy as <-. cbn in Hp. destruct Hp.
  - inversion HF as [|a' l' Hq HFt]; subst.
    inversion H2 as [|a' d0 l' dom' Hhs H2t]; subst.
    cbn [sdvurc_tf_list] in Htf.
    destruct (TF a) as [y|e] eqn:Ey; [|discriminate Htf].
    destruct (sdvurc_tf_list args) as [ys|e] eqn:Eys; [|discriminate Htf].
    injection Htf as <-.
    cbn [sdvurc_mt_list] in Hmt.
    destruct (MT a) as [r|e] eqn:Er; [|discriminate Hmt].
    destruct (sdvurc_mt_list args) as [rs|e] eqn:Ers; [|discriminate Hmt].
    injection Hmt as <-.
    cbn [sdvurc_iy_list] in Hiy.
    destruct (IY r) as [r'|e] eqn:Eyr; cbn [dl_bind] in Hiy; [|discriminate Hiy].
    destruct (sdvurc_iy_list rs) as [vs'|e] eqn:Eyl; cbn [dl_bind] in Hiy;
      [|discriminate Hiy].
    injection Hiy as <-.
    cbn [map flat_map] in Hp |- *.
    apply in_app_iff in Hp as [Hp|Hp].
    + destruct (Hq d0 Hhs y r r' Ey Er Eyr p Hp) as [H|H];
        [left; apply in_app_iff; left; exact H|right; exact H].
    + destruct (IH HFt dom' H2t ys rs vs' eq_refl eq_refl Eyl p Hp) as [H|H];
        [left; apply in_app_iff; right; exact H|right; exact H].
Qed.

Lemma sdvurc_main : forall t : tmI, sdvurc_Q t.
Proof.
  intro t.
  induction t as [x|f args IH|a arg IH|k arg IH|g|s0|o ty0] using term_ind';
    intros ty Hs w t' v Htf Hmt Hiy p Hp.
  - inversion Hs; subst.
    match goal with H : maps_to [] _ _ |- _ =>
      destruct H as (l1 & l2 & E & _); destruct l1; discriminate E end.
  - inversion Hs; subst.
    match goal with HF : Forall2 _ args _ |- _ => rename HF into HF2 end.
    destruct (sdvurc_tf_list args) as [ws|e] eqn:Etf.
    + rewrite (sdvurc_tf_sym_ok f args ws Etf) in Htf. injection Htf as <-.
      destruct (sdvurc_mt_list args) as [ts|e] eqn:Emt.
      * rewrite (sdvurc_mt_sym_ok f args ts Emt) in Hmt. injection Hmt as <-.
        rewrite sdvurc_iy_sym in Hiy.
        destruct (sdvurc_iy_list ts) as [vs|e] eqn:Eiy; cbn [dl_bind] in Hiy;
          [|discriminate Hiy].
        injection Hiy as <-.
        rewrite sdvurc_dc_sym in Hp. cbn [term_objs] in Hp |- *.
        exact (sdvurc_list args IH _ HF2 ws ts vs Etf Emt Eiy p Hp).
      * rewrite (sdvurc_mt_sym_err f args e Emt) in Hmt. discriminate Hmt.
    + rewrite (sdvurc_tf_sym_err f args e Etf) in Htf. discriminate Htf.
  - inversion Hs; subst.
    match goal with
    | Hm : maps_to (td_atts _) a (?en, ?ty1), Hsa : has_sort _ _ _ _ arg (s_en ?en) |- _ =>
      right;
      apply (sdvurc_att a arg en ty1
               (Proofs.sd_valid_uresp_ennf.sdvurn_en_sort_proof
                  V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
                  Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I arg en Hsa)) with (t' := t') (v := v);
      [ apply (Proofs.base_term_type.maps_to_lookup Att1d) in Hm;
        unfold ic_decls in Hm; cbn [td_atts] in Hm; exact Hm
      | exact Hmt | exact Hiy | exact Hp ]
    end.
  - inversion Hs.
  - inversion Hs.
  - cbn [map_trans_term] in Hmt. injection Hmt as <-.
    cbn [delta_intoY] in Hiy. unfold talg_sk_value in Hiy.
    destruct (talg_gen_mem Att2d Skd (inl s0) (talg_sks JA)); cbn in Hiy;
      [|discriminate Hiy].
    injection Hiy as <-. cbn in Hp. destruct Hp.
  - cbn [tf_apply] in Htf. injection Htf as <-.
    cbn [map_trans_term] in Hmt. injection Hmt as <-.
    cbn [delta_intoY] in Hiy. injection Hiy as <-.
    cbn [Spec.delta_trans.dt_convert term_objs] in Hp |- *. left. exact Hp.
Qed.

End G5B.

Lemma sdvur_step_ty_cover_proof : Proofs.sd_valid_uresp_iface.sdvur_step_ty_cover.
Proof.
  unfold Proofs.sd_valid_uresp_iface.sdvur_step_ty_cover.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o e Hmok Hmrl HsI Hiwf Hdec Hsdu Hin
    ty t1 t2 v1 v2 w1 w2 Hs1 Hs2 Htf1 Htf2 Hmt1 Hmt2 Hiy1 Hiy2 p Hp.
  pose proof (sdvurc_main Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var dv d fuel M I o Hmok (conj HsI Hiwf) Hdec Hsdu)
    as Hm.
  unfold Spec.declare_monotone.dm_declared, pu_term_values in Hp.
  cbn [app] in Hp. apply filter_In in Hp as [Hin1 Hacc].
  cbn [flat_map] in Hin1. rewrite app_nil_r in Hin1.
  assert (Hback : In p (term_objs w1 ++ term_objs w2) ->
    In p (Spec.declare_monotone.dm_declared java_tys obj_test Tyd
            (dlo_pres (sdu_out_delta o)) [] [w1; w2])).
  { intros Hq. unfold Spec.declare_monotone.dm_declared, pu_term_values.
    cbn [app]. apply filter_In. split; [|exact Hacc].
    cbn [flat_map]. rewrite app_nil_r. exact Hq. }
  apply in_app_iff in Hin1 as [H|H].
  - destruct (Hm _ ty Hs1 w1 t1 v1 Htf1 Hmt1 Hiy1 p H) as [H1|H1];
      [right; apply Hback; apply in_app_iff; left; exact H1|left; exact H1].
  - destruct (Hm _ ty Hs2 w2 t2 v2 Htf2 Hmt2 Hiy2 p H) as [H1|H1];
      [right; apply Hback; apply in_app_iff; right; exact H1|left; exact H1].
Qed.

Print Assumptions sdvur_step_ty_cover_proof.
