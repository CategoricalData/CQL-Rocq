(* Proofs for piece sigma-types-iff, the "if" half: gap G6 of
   Proofs/sigma_types_if.v.
     gap_commute_proof: Proofs.sigma_types_if.gap_commute   (G6)
   Method, for a closed term t of I's collage of type tau read (in TI)
   to s:
     - sort_tr: t translates to u, of type tau in Sigma_M I's collage
       (coreL of Proofs/sigma_pointwise_types_lpa.v in the with_lits
       form, moved to and from with_vals by vl_syms / lv_syms of
       Proofs/sigma_types_if_g7.v and ks_wv_restrict);
     - g_tot (Proofs/sigma_types_if_g124.v) on Sigma_M I: u reads in TJ
       to some w of type tau in AJ;
     - commute: the unit on s is that same w (induction on t, as
       reduce_main of Proofs/sigma_types_commute_reduce.v; the attribute
       case from row_of_presents, sigma_pw_trans_sort_pres_proof,
       sigma_pw_trans_prov's main, nf_eq_of_presents and
       trans_x_subst_ok, as row_fact_of / fact_tr_of of the
       sigma-types-commute row, here for any I);
     - w is provably equal to itself (pv_refl).
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables Spec.sigma_pointwise
  Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.sigma_pres
  Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_types_if_g7 Proofs.sigma_types_if_g124.
From CqlCoq Require Proofs.sigma_types_if Proofs.sigma_types_iff_base
  Proofs.sigma_types_commute_rows Proofs.sigma_types_commute_presents
  Proofs.sigma_types_commute_helpers Proofs.sigma_types_commute_glue
  Proofs.sigma_types_commute_shape Proofs.sigma_types_commute_vals
  Proofs.sigma_pw_trans_prov Proofs.sigma_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Section G6.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Syd  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable E1d  : forall x y : En1,  {x = y} + {x <> y}.
  Variable F1d  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable A1d  : forall x y : Att1, {x = y} + {x <> y}.
  Variable E2d  : forall x y : En2,  {x = y} + {x <> y}.
  Variable F2d  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable A2d  : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gd   : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Od   : forall x y : Obj,  {x = y} + {x <> y}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable AI : talg V Ty Sym Sk Att1 Obj.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Local Abbreviation J := (sgt_out_pres o).
  Local Abbreviation TJ := (sgt_out_tables o).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M).
  Local Abbreviation rd1 := (trans_x F1d Gd TI).
  Local Abbreviation rd2 := (trans_x F2d Gd TJ).
  Local Abbreviation ut := (unit_t_term Vd F1d A1d F2d Gd M TI TJ).
  Local Abbreviation CI := (inst_collage I).
  Local Abbreviation CJ := (inst_collage J).
  Local Abbreviation ETI := (pres_en_term Vd Tyd Syd F1d A1d Gd Skd Od E1d I).
  Local Abbreviation ETJ := (pres_en_term Vd Tyd Syd F2d A2d Gd Skd Od E2d J).
  Local Abbreviation PVJ := (pres_provable Vd Tyd Syd F2d A2d Gd Skd Od E2d J).

  Variable Hwf : map_wf java_tys obj_test fk_var M.
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hre : map_respects_eqs Vd E1d F1d A1d
                   (target_equal Vd Tyd Syd E2d F2d A2d Od M) M.
  Variable Hsch : inst_sch I = map_src M.
  Variable Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                 = Spec.sigma_pres.sp_ok J.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hsk : inst_sks J = inst_sks I.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img E1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd F1d A1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd F1d A1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).
  Variable HAI : talg_of Vd Tyd E1d Syd F1d A1d Gd Skd Od (inst_sch I) CI TI
                 = ta_ok AI.
  Variable PI : sat_presents Vd Tyd Syd F1d A1d Gd Skd Od E1d I TI.
  Variable PJ : sat_presents Vd Tyd Syd F2d A2d Gd Skd Od E2d J TJ.
  Variable HEns1 : forall a e ty, In (a, (e, ty)) (sch_atts (inst_sch I)) ->
                     In e (sch_ens (inst_sch I)).

  (* ---------------------------------------------------------------- *)
  (* Translation keeps the sort, with_vals form.                      *)
  (* ---------------------------------------------------------------- *)

  Lemma sort_tr : forall (t : tm1) tau,
    vals_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d CI [] t = Some (inl tau) ->
    exists u, tr t = tr_ok u /\
      vals_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d CJ [] u = Some (inl tau).
  Proof.
    intros t tau H. unfold vals_sort, sort_of in H.
    set (L1 := term_objs t) in *.
    assert (H1 : ks1 (kb_syms (with_lits (col_to_kb CI) L1)) [] t = Some (inl tau)).
    { eapply ksort_mono; [|exact H].
      exact (vl_syms CI L1 L1 (incl_refl L1)). }
    set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
    set (L2 := L1 ++ col_objs CI ++ AO).
    assert (HL : forall p, In p (col_objs CI) \/ In p L1 -> In p L2).
    { intros p [Hp|Hp]; unfold L2; apply in_or_app;
        [right; apply in_or_app; left|left]; exact Hp. }
    assert (HA : forall a img p, In (a, img) (map_atts M) ->
              In p (term_objs (ai_term img)) -> In p L2).
    { intros a img p Q1 Q2. unfold L2. apply in_or_app. right. apply in_or_app. right.
      unfold AO. apply in_flat_map. exists (a, img). split; assumption. }
    destruct (coreL (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
                (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
                (Skd := Skd) (Objd := Od)
                java_tys obj_test fk_var M I J Hwf Hts Hsch HJ Hsk Hg L1 L2 HL HA
                t (inl tau) H1) as [u [s2 [Htr [Hs2 Hk]]]].
    cbn in Hs2. injection Hs2 as <-.
    exists u. split; [exact Htr|].
    unfold vals_sort, sort_of.
    eapply ks_wv_restrict with (l1 := L2).
    - eapply ksort_mono; [|exact Hk]. exact (lv_syms CJ L2).
    - intros q Hq. right. exact Hq.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The argument of a sorted attribute term.                         *)
  (* ---------------------------------------------------------------- *)

  Lemma ent_of_att : forall L a (p : tm1) s0,
    ks1 (kb_syms (col_to_kb (with_vals CI L))) [] (@t_att V Ty Sym Fk1 Att1 Gen Sk Obj a p)
      = Some s0 ->
    exists e e2, ETI e p /\ map_en_img E1d M e = Some e2 /\
      forall img, map_att_img A1d M a = Some img -> ai_en img = e2.
  Proof.
    intros L a p s0 H.
    apply ksort_att_inv in H. destruct H as [s1 [Hk Hp]].
    rewrite lk_nonobj_wv in Hk by (intros; reflexivity).
    rewrite g_lk_att in Hk.
    destruct (assoc_lookup A1d a (col_atts CI)) as [[en ty]|] eqn:Ea;
      [|discriminate].
    injection Hk as <- _.
    assert (Het : ETI en p).
    { assert (Hv : vals_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d CI [] p = Some (inr en)).
      { unfold vals_sort, sort_of.
        eapply ks_wv_restrict; [exact Hp|]. intros q Hq. right. exact Hq. }
      exact (g_tot Vd Tyd Syd F1d A1d Gd Skd Od E1d (inst_sch I) I eq_refl
               CI TI AI HAI eq_refl PI HEns1 p (inr en) Hv). }
    pose proof Hwf as W.
    destruct W as (_ & _ & _ & _ & _ & Hatt & _ & Hkey & _).
    change (assoc_lookup A1d a (sch_atts (inst_sch I)) = Some (en, ty)) in Ea.
    rewrite Hsch in Ea.
    apply (lk_some A1d) in Ea.
    assert (HIn : In (a, (en, ty)) (sch_atts (map_src M))).
    { destruct Ea as (l1 & l2 & E & _). rewrite E.
      apply in_or_app. right. left. reflexivity. }
    destruct (has_key_lookup A1d (map_atts M) a
                (Hkey a (ex_intro (fun w => In (a, w) _) (en, ty) HIn))) as [img0 Hl].
    pose proof (lk_some A1d _ _ _ Hl) as Hm.
    assert (HIn2 : In (a, img0) (map_atts M)).
    { destruct Hm as (l1 & l2 & E & _). rewrite E.
      apply in_or_app. right. left. reflexivity. }
    destruct (Hatt a img0 HIn2) as (en' & ty' & Ha' & He' & _).
    pose proof (maps_to_fun _ _ _ _ Ea Ha') as Eq.
    injection Eq as <- <-.
    exists en, (ai_en img0). split; [exact Het|]. split.
    - exact (maps_to_lookup E1d _ _ _ He').
    - intros img Himg. unfold map_att_img in Himg. rewrite Hl in Himg.
      injection Himg as <-. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The unit on a reading is the reading of the translation.         *)
  (* ---------------------------------------------------------------- *)

  Definition CommP (t : tm1) : Prop :=
    forall L s0 u s,
      ks1 (kb_syms (col_to_kb (with_vals CI L))) [] t = Some s0 ->
      tr t = tr_ok u -> rd1 t = ta_ok s ->
      forall w, rd2 u = ta_ok w -> ut s = ut_ok w.

  Lemma comm_att : forall a p, CommP (@t_att V Ty Sym Fk1 Att1 Gen Sk Obj a p).
  Proof.
    intros a p L s0 u s Hso Ht Hr w Hw.
    destruct (ent_of_att L a p s0 Hso) as [e [e2 [Het [He2 Hdom]]]].
    cbn [map_trans_term] in Ht.
    destruct (map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M p) as [r|err] eqn:Ep;
      [|discriminate].
    destruct (map_att_img A1d M a) as [img|] eqn:Ei; [|discriminate].
    injection Ht as <-.
    cbn [trans_x] in Hr.
    destruct (talg_nf F1d Gd TI p) as [x|] eqn:Ex; [|discriminate].
    injection Hr as <-.
    destruct (Proofs.sigma_types_commute_rows.row_of_presents Vd Tyd Syd F1d A1d
                Gd Skd Od E1d I TI e p PI Het)
      as [x' [r0 [Hnf [Hrep [Her Hpv]]]]].
    rewrite Ex in Hnf. injection Hnf as <-.
    destruct (sigma_pw_trans_sort_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
                java_tys obj_test fk_var M I J Hwf Hsch Hsp e e2 r0 He2 Her)
      as [F0 [HF0 HE0]].
    destruct (sigma_pw_trans_sort_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
                java_tys obj_test fk_var M I J Hwf Hsch Hsp e e2 p He2 Het)
      as [r' [Hr' HEr]].
    rewrite Ep in Hr'. injection Hr' as <-.
    assert (Hpv2 : PVJ r F0).
    { unfold pres_provable, pres_en_term, col_theory, sort_of in Hpv, Het |- *.
      exact (Proofs.sigma_pw_trans_prov.main java_tys obj_test fk_var M I J Hwf
               Hsch HJ Hg Heqs
               (Proofs.sigma_types_commute_vals.sch_caseV M J HJ I Hsch Hre)
               [] p r0 Hpv e Het r F0 Ep HF0). }
    pose proof (Proofs.sigma_types_commute_rows.nf_eq_of_presents Vd Tyd Syd F2d
                  A2d Gd Skd Od E2d J TJ e2 e2 r F0 PJ HEr HE0 Hpv2) as Hnf2.
    destruct (Proofs.sigma_types_commute_shape.att_shape_of_wf (Gen := Gen) (Sk := Sk)
                A1d java_tys obj_test fk_var M Hwf a img Ei) as [Hov Hty].
    rewrite Proofs.sigma_types_commute_glue.term_subst1_subst1 in Hw.
    pose proof (Proofs.sigma_types_commute_helpers.trans_x_subst_ok Vd F2d Gd TJ
                  (ai_var img) r F0 Hnf2 _ Hov Hty w Hw) as Hw0.
    cbn [unit_t_term unit_t_gen]. rewrite Hrep. cbn [map_trans_term].
    rewrite HF0, Ei.
    rewrite Proofs.sigma_types_commute_glue.term_subst1_subst1, Hw0. reflexivity.
  Qed.

  Lemma commute : forall t, CommP t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj CommP).
    - intros x L s0 u s Hso. cbn in Hso. discriminate.
    - intros f args IH L s0 u s Hso Ht Hr w Hw.
      apply ksort_sym_inv in Hso. destruct Hso as [ss0 [_ Hsa]].
      rewrite Proofs.sigma_types_iff_base.map_trans_sym in Ht.
      destruct (Proofs.sigma_types_iff_base.mtrs Vd F1d A1d M args) as [rs|err] eqn:Em;
        [|discriminate]. injection Ht as <-.
      rewrite Proofs.sigma_types_iff_base.trans_x_sym in Hr.
      destruct (Proofs.sigma_types_iff_base.trans_xs F1d Gd TI args) as [ss|err] eqn:Ex;
        [|discriminate]. injection Hr as <-.
      rewrite Proofs.sigma_types_iff_base.trans_x_sym in Hw.
      destruct (Proofs.sigma_types_iff_base.trans_xs F2d Gd TJ rs) as [ws|err] eqn:Ey;
        [|discriminate]. injection Hw as <-.
      rewrite Proofs.sigma_types_iff_base.unit_t_sym.
      enough (Hu : Proofs.sigma_types_iff_base.uterms Vd F1d A1d F2d Gd M TI TJ ss = ut_ok ws)
        by (rewrite Hu; reflexivity).
      clear f. revert ss0 Hsa rs ss ws Em Ex Ey.
      induction IH as [|a l Ha Hl IHl]; intros ss0 Hsa rs ss ws Em Ex Ey.
      + cbn in Em. injection Em as <-. cbn in Ex. injection Ex as <-.
        cbn in Ey. injection Ey as <-. reflexivity.
      + inversion Hsa as [|a' sa l' ss1 Hsa1 Hsa2]; subst.
        cbn [Proofs.sigma_types_iff_base.mtrs] in Em.
        destruct (map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M a) as [r|err] eqn:Ea;
          [|discriminate].
        destruct (Proofs.sigma_types_iff_base.mtrs Vd F1d A1d M l) as [rs'|err] eqn:El;
          [|discriminate]. injection Em as <-.
        cbn [Proofs.sigma_types_iff_base.trans_xs] in Ex.
        destruct (trans_x F1d Gd TI a) as [s1|err] eqn:Es1; [|discriminate].
        destruct (Proofs.sigma_types_iff_base.trans_xs F1d Gd TI l) as [ss'|err] eqn:Es2;
          [|discriminate]. injection Ex as <-.
        cbn [Proofs.sigma_types_iff_base.trans_xs] in Ey.
        destruct (trans_x F2d Gd TJ r) as [w1|err] eqn:Ew1; [|discriminate].
        destruct (Proofs.sigma_types_iff_base.trans_xs F2d Gd TJ rs') as [ws'|err] eqn:Ew2;
          [|discriminate]. injection Ey as <-.
        cbn [Proofs.sigma_types_iff_base.uterms].
        rewrite (Ha L sa r s1 Hsa1 Ea Es1 w1 Ew1).
        rewrite (IHl ss1 Hsa2 rs' ss' ws' eq_refl eq_refl Ew2).
        reflexivity.
    - intros a p _. exact (comm_att a p).
    - intros k p _ L s0 u s _ _ Hr. cbn in Hr. discriminate.
    - intros g L s0 u s _ _ Hr. cbn in Hr. discriminate.
    - intros k L s0 u s _ Ht Hr w Hw. cbn in Ht. injection Ht as <-.
      cbn in Hr. injection Hr as <-. cbn in Hw. injection Hw as <-.
      reflexivity.
    - intros ob ty L s0 u s _ Ht Hr w Hw. cbn in Ht. injection Ht as <-.
      cbn in Hr. injection Hr as <-. cbn in Hw. injection Hw as <-.
      reflexivity.
  Qed.
End G6.

(* ------------------------------------------------------------------ *)
(* G6.                                                                 *)
(* ------------------------------------------------------------------ *)

Lemma gap_commute_proof : Proofs.sigma_types_if.gap_commute.
Proof.
  unfold Proofs.sigma_types_if.gap_commute.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv dI dJ M I fuelI fuelJ TI AI o Hset Hiwf Hsch Hrun.
  destruct Hset as (Hws1 & Hws2 & Hwf & Hre & Hts & HdI & HdJ).
  destruct Hrun as (Hsat & HAI & Hsgt).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Syd F1d A1d Gd Skd Od E1d dI fuelI _ TI HdI Hsat) as PI.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                HdJ Hsgt) as PJ.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HAJ).
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  assert (HCs : col_sks (sgt_out_col o) = col_sks (inst_collage (sgt_out_pres o))).
  { rewrite Hcol. reflexivity. }
  assert (HEns1 : forall a e ty, In (a, (e, ty)) (sch_atts (inst_sch I)) ->
                    In e (sch_ens (inst_sch I))).
  { rewrite Hsch. intros a e ty H. destruct Hws1 as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  assert (HEns2 : forall a e ty, In (a, (e, ty)) (sch_atts (map_dst M)) ->
                    In e (sch_ens (map_dst M))).
  { intros a e ty H. destruct Hws2 as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  unfold Proofs.sigma_types_if.gap_commute_at. cbv zeta.
  intros t tau s Ht Hr.
  destruct (sort_tr Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test
              fk_var M I o Hwf Hts Hsch HJ Hsk Hg t tau Ht) as [u [Hu Hus]].
  destruct (g_tot Vd Tyd Syd F2d A2d Gd Skd Od E2d (map_dst M) (sgt_out_pres o) HJ
              (sgt_out_col o) (sgt_out_tables o) (sgt_out_talg o) HAJ HCs PJ HEns2
              u (inl tau) Hus) as [w [Hw Hsw]].
  exists u, w, w. split; [exact Hu|]. split; [exact Hus|]. split.
  - unfold vals_sort, sort_of in Ht.
    exact (commute Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test
             fk_var M I TI AI o Hwf Hre Hsch Hsp HJ Hg Heqs HAI PI PJ HEns1
             t _ _ u s Ht Hu Hr w Hw).
  - split; [exact Hsw|]. split; [exact Hw|].
    exists (term_objs w).
    apply pv_refl with (s := inl tau); [intros x0 s0 Hin; destruct Hin|].
    exact Hsw.
Qed.

Print Assumptions gap_commute_proof.
