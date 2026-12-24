(* Gap sdus_att of Proofs/sd_univ_gap_fds_sk.v (piece sd-universal): the attribute case of the labelled-null round trip.

   For an attribute a of S applied to a D-term u (D = delta_M(J)):
   - u is provably a row (en, x0) of D, and M's image of u, sent
     through the counit, has x0 as normal form in J's tables
     (sd_univ_gap_fds_eval_sk's sdue_main);
   - M's image of a(u) is M's term for a with u's image put in for
     its variable; the counit and then J's intoY read it as exactly
     what delta's attY reads M's term at row x0 (sdua_attx, sdua_atty);
   - delta's value of a at (en, x0) is intoY(reprT(attY...)), which is
     the attY value again (sdua_roundtrip);
   - D has the equation a((en, x0)) = that value (sdua_row_att), so
     pv_att and pv_ax finish;
   - the sort of that value in D is the type of a: the lemma sdua_sort.
   Helpers carry the prefix sdua_. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural
  Spec.sd_counit Spec.sigma_trans.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Spec.base_transform_id_comp Spec.delta_trans
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.sd_univ_gap_fd_same Proofs.sd_nat_gap_unit_en
  Proofs.delta_inst_valid Proofs.sd_base Proofs.sd_counit Proofs.sigma_trans
  Proofs.base_transform_id_comp Proofs.base_saturate_roundtrip
  Proofs.sd_natural Proofs.sigma_pointwise Proofs.base_decide_sound
  Proofs.base_saturate_correct Proofs.base_talg Proofs.base_saturate
  Proofs.sd_univ_gap_fds_eval_sk Proofs.sd_nat_gap_counit_ty
  Proofs.sd_univ_gap_fds_sk Proofs.base_term Proofs.sort_with_check_agree
  Proofs.delta_null_types Proofs.check_sort_to_sort_of Proofs.base_collage.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Evaluation: M's term for an attribute, with a row term put in for   *)
(* its variable, read through the counit and J's intoY, is delta's     *)
(* attY at that row.                                                   *)
(* ------------------------------------------------------------------ *)

Section Eval.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {GenJd : forall x y : GenJ, {x = y} + {x <> y}}.
  Context {SkJd : forall x y : SkJ, {x = y} + {x <> y}}.
  Context {JT : sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj}.
  Context {JA : talg V Ty Sym SkJ Att2 Obj}.
  Context {kk : transform V Ty En2 Sym Fk2 Att2 (delta_row En1)
                  (talg_gen SkJ Att2) GenJ SkJ Obj}.

  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tmD2 := (term V Ty Sym Fk2 Att2 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation KA :=
    (tf_apply (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) kk).
  Local Abbreviation IY :=
    (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2d Att2d GenJd SkJd JA JT).
  Local Abbreviation ATX :=
    (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2d JT).
  Local Abbreviation ATY :=
    (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2d Att2d SkJd JA JT).
  Local Abbreviation RPT :=
    (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT).
  Local Abbreviation EMB :=
    (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation DC :=
    (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj).
  Local Abbreviation NF := (talg_nf Fk2d GenJd JT).

  Variable xv : V.
  Variable t0 : tmD2.
  Variable w0 : tm2.
  Variable x0 : nat.
  Variable Hk0 : KA t0 = inl w0.
  Variable Hn0 : NF w0 = Some x0.

  Local Abbreviation SB :=
    (fun T : stm2 => term_subst1 Vd xv t0 (sch_term_lift T)).

  (* The argument of an attribute: attX. *)
  Lemma sdua_attx : forall (arg : stm2) b y y',
    KA (SB arg) = inl b -> NF b = Some y -> ATX arg x0 = dl_ok y' -> y = y'.
  Proof.
    induction arg as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros b y y' Hb Hy Hx;
      try (cbn in Hx; discriminate Hx).
    - cbn [sch_term_lift term_subst1] in Hb. cbn in Hx. injection Hx as <-.
      destruct (Vd xv v) as [_|_].
      + rewrite Hk0 in Hb. injection Hb as <-. rewrite Hn0 in Hy.
        injection Hy as <-. reflexivity.
      + cbn in Hb. injection Hb as <-. cbn in Hy. discriminate Hy.
    - cbn [sch_term_lift term_subst1 tf_apply] in Hb.
      destruct (KA (term_subst1 Vd xv t0 (sch_term_lift arg))) as [b'|e] eqn:Eb;
        [|discriminate Hb].
      injection Hb as <-.
      cbn [talg_nf] in Hy.
      destruct (NF b') as [z|] eqn:Ez; [|discriminate Hy].
      cbn [delta_att_x] in Hx.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [z' [Ez' H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      rewrite <- (IH b' z z' eq_refl Ez Ez') in H1.
      rewrite Hy in H1. injection H1 as <-. reflexivity.
    - destruct g.
  Qed.

  (* M's term: attY. *)
  Lemma sdua_atty : forall (T : stm2) bt v ret,
    KA (SB T) = inl bt -> IY bt = dl_ok v -> ATY T x0 = dl_ok ret -> v = ret.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x bt v ret _ _ H. cbn in H. discriminate H.
    - intros f args HF bt v ret Hb Hv Hr.
      cbn [sch_term_lift term_subst1] in Hb.
      destruct (Proofs.sd_univ_gap_fds_sk.sdus_tf_sym _ _ _ Hb) as [bs [Hbs ->]].
      rewrite Proofs.delta_inst_valid.ITY_sym in Hv.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv) as [vs [Hvs Hv1]].
      cbn in Hv1. injection Hv1 as <-.
      rewrite Proofs.delta_inst_valid.ATY_sym in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [ws [Hws Hr1]].
      cbn in Hr1. injection Hr1 as <-.
      f_equal. clear Hb Hv Hr.
      revert bs vs ws Hbs Hvs Hws.
      induction HF as [|u us Hu HF IH]; intros bs vs ws Hbs Hvs Hws.
      + cbn in Hbs. injection Hbs as <-. cbn in Hvs. injection Hvs as <-.
        cbn in Hws. injection Hws as <-. reflexivity.
      + cbn [map Proofs.sd_univ_gap_fds_sk.sdus_tf_list] in Hbs.
        destruct (KA (term_subst1 Vd xv t0 (sch_term_lift u))) as [b|e] eqn:Eb;
          [|discriminate Hbs].
        lazymatch type of Hbs with context [match ?X with _ => _ end] =>
          destruct X as [bs'|e] eqn:Ebs; [|discriminate Hbs] end.
        injection Hbs as <-.
        rewrite Proofs.delta_inst_valid.goY_cons in Hvs.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hvs) as [v1 [Ev1 Hvs1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hvs1) as [vs1 [Evs1 Hvs2]].
        cbn in Hvs2. injection Hvs2 as <-.
        rewrite Proofs.delta_inst_valid.goA_cons in Hws.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws) as [w1 [Ew1 Hws1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws1) as [ws1 [Ews1 Hws2]].
        cbn in Hws2. injection Hws2 as <-.
        f_equal.
        * exact (Hu b v1 w1 eq_refl Ev1 Ew1).
        * exact (IH bs' vs1 ws1 eq_refl Evs1 Ews1).
    - intros a arg _ bt v ret Hb Hv Hr.
      cbn [sch_term_lift term_subst1 tf_apply] in Hb.
      destruct (KA (term_subst1 Vd xv t0 (sch_term_lift arg))) as [b|e] eqn:Eb;
        [|discriminate Hb].
      injection Hb as <-.
      cbn [delta_intoY] in Hv.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv) as [y [Ey Hv1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ey.
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hv1.
      cbn [delta_att_y] in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [y' [Ey' Hr1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hr1.
      rewrite (sdua_attx arg b y y' Eb Ey Ey') in Hv1.
      rewrite Hv1 in Hr1. injection Hr1 as <-. reflexivity.
    - intros k arg _ bt v ret _ _ H. cbn in H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty bt v ret Hb Hv Hr.
      cbn in Hb. injection Hb as <-. cbn in Hv. injection Hv as <-.
      cbn in Hr. injection Hr as <-. reflexivity.
  Qed.

  (* J's representative of a value of J's type algebra reads back as
     that value. *)
  Variable Hrt : forall x r, sat_repr JT x = Some r -> NF r = Some x.

  Lemma sdua_roundtrip : forall (ret : ttm) t val,
    RPT ret = dl_ok t -> IY t = dl_ok val -> val = ret.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x t val H _. cbn in H. discriminate H.
    - intros f args HF t val Hr Hv.
      rewrite Proofs.delta_inst_valid.RPT_sym in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [ts [Hts Hr1]].
      cbn in Hr1. injection Hr1 as <-.
      rewrite Proofs.delta_inst_valid.ITY_sym in Hv.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv) as [vs [Hvs Hv1]].
      cbn in Hv1. injection Hv1 as <-.
      f_equal. clear Hr Hv.
      revert ts vs Hts Hvs.
      induction HF as [|u us Hu HF IH]; intros ts vs Hts Hvs.
      + cbn in Hts. injection Hts as <-. cbn in Hvs. injection Hvs as <-.
        reflexivity.
      + rewrite Proofs.delta_inst_valid.goR_cons in Hts.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hts) as [t1 [Et1 Hts1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hts1) as [ts1 [Ets1 Hts2]].
        cbn in Hts2. injection Hts2 as <-.
        rewrite Proofs.delta_inst_valid.goY_cons in Hvs.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hvs) as [v1 [Ev1 Hvs1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hvs1) as [vs1 [Evs1 Hvs2]].
        cbn in Hvs2. injection Hvs2 as <-.
        f_equal.
        * exact (Hu t1 v1 Et1 Ev1).
        * exact (IH ts1 vs1 Ets1 Evs1).
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros [s|[x a]] t val Hr Hv.
      + cbn in Hr. injection Hr as <-.
        cbn [delta_intoY] in Hv.
        apply Proofs.delta_inst_valid.dl_of_option_ok in Hv.
        unfold talg_sk_value in Hv.
        destruct (talg_gen_mem Att2d SkJd (inl s) (talg_sks JA));
          [|discriminate Hv].
        injection Hv as <-. reflexivity.
      + cbn [delta_reprT] in Hr.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [r [Er Hr1]].
        apply Proofs.delta_inst_valid.dl_of_option_ok in Er.
        cbn in Hr1. injection Hr1 as <-.
        cbn [delta_intoY] in Hv.
        rewrite (Hrt x r Er) in Hv. cbn [dl_of_option dl_bind] in Hv.
        apply Proofs.delta_inst_valid.dl_of_option_ok in Hv.
        unfold talg_att_value in Hv.
        destruct (talg_gen_mem Att2d SkJd (inr (x, a)) (talg_sks JA));
          [|discriminate Hv].
        injection Hv as <-. reflexivity.
    - intros o ty t val Hr Hv. cbn in Hr. injection Hr as <-.
      cbn in Hv. injection Hv as <-. reflexivity.
  Qed.

  (* delta's embedding of a value is the cast dt_convert. *)
  Lemma sdua_embed_dc : forall (val : ttm) e, EMB val = dl_ok e -> DC val = e.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x e H. cbn in H. discriminate H.
    - intros f args HF e He.
      rewrite Proofs.delta_inst_valid.EMB_sym in He.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ He) as [es [Hes He1]].
      cbn in He1. injection He1 as <-.
      rewrite Proofs.sd_univ_gap_fds_sk.sdus_dc_sym.
      f_equal. clear He.
      revert es Hes.
      induction HF as [|u us Hu HF IH]; intros es Hes.
      + cbn in Hes. injection Hes as <-. reflexivity.
      + lazymatch type of Hes with ?G (u :: us) = _ =>
          change (G (u :: us)) with
            (dl_bind (EMB u) (fun u' => dl_bind (G us)
               (fun us' => dl_ok (u' :: us')))) in Hes end.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hes) as [e1 [Ee1 Hes1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hes1) as [es1 [Ees1 Hes2]].
        cbn in Hes2. injection Hes2 as <-.
        cbn [map]. f_equal.
        * exact (Hu e1 Ee1).
        * exact (IH es1 Ees1).
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s e H. cbn in H. injection H as <-. reflexivity.
    - intros o ty e H. cbn in H. injection H as <-. reflexivity.
  Qed.

End Eval.

(* ------------------------------------------------------------------ *)
(* The equation delta_inst writes for an attribute of a row.           *)
(* ------------------------------------------------------------------ *)

Section RowAtt.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att2 Obj.

  (* An attribute applied to a row is never the embedded value itself,
     so the equation is always written. *)
  Lemma sdua_eq_if a (g : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj)
      (val : talg_term V Ty Sym Sk Att2 Obj) e :
    delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj val = dl_ok e ->
    delta_eq_if V Ty Sym En1 Fk1 Att1 Att2 Sk Obj Vd Tyd Symd En1d Fk1d Att1d
      Att2d Skd Objd (t_att a g) e
    = [Build_inst_eq (t_att a g) e].
  Proof.
    intro H. apply sdua_embed_dc in H. subst e.
    unfold delta_eq_if, delta_term_eqb.
    destruct val as [x|f args|a0 arg|k arg|g0|s|o ty];
      try (rewrite Proofs.sd_univ_gap_fds_sk.sdus_dc_sym); try reflexivity.
    - destruct a0.
    - destruct k.
    - destruct g0.
  Qed.

  Lemma sdua_row_att r en dd a ty :
    delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Vd Tyd Symd En1d Fk1d Att1d Fk2d Att2d Gend Skd Objd M J A r en
      = dl_ok dd ->
    In (a, ty) (atts_from En1d Att1d (map_src M) en) ->
    exists val e,
      delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Att1d Fk2d Att2d Gend Skd M J A a r = dl_ok val
      /\ delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj val = dl_ok e
      /\ In (Build_inst_eq (t_att a (t_gen r)) e) (snd dd).
  Proof.
    intros H Hin. unfold delta_row_data in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [fks [Hf H1]].
    cbn beta in H1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [atts [Ha H2]].
    cbn beta zeta in H2. injection H2 as <-. cbn [snd].
    destruct (Proofs.sd_nat_gap_unit_en.sdng4_dl_map_in _ _ _ (a, ty) Ha Hin)
      as [p [Hp Hpin]].
    cbn beta in Hp. cbn [fst] in Hp.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hp) as [val [Hval Hp1]].
    cbn beta in Hp1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hp1) as [e [He Hp2]].
    cbn beta in Hp2. injection Hp2 as <-.
    exists val, e. split; [exact Hval|]. split; [exact He|].
    apply in_or_app. right. apply in_flat_map. exists ((a, val), e).
    split; [exact Hpin|].
    cbn [fst snd]. rewrite (sdua_eq_if a (t_gen r) val e He).
    left. reflexivity.
  Qed.

End RowAtt.

(* ------------------------------------------------------------------ *)
(* Sorts: attY's value, cast to a D-term, has the sort M's term has.   *)
(* The three facts about J's tables and D's symbol table that the      *)
(* induction needs are section variables; sdua_sort gives them.        *)
(* ------------------------------------------------------------------ *)

Section Sort.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable SkJd : forall x y : SkJ, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Dd : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JA : talg V Ty Sym SkJ Att2 Obj.
  Variable syms : list (head Ty Sym Fk1 Att1 (delta_row En1) (talg_gen SkJ Att2) Obj
                        * (list (Ty + En1) * (Ty + En1))).
  Variable xv : V.
  Variable e0 : En2.
  Variable x0 : nat.
  Variable Hx0 : In x0 (sat_en En2d JT e0).

  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation ATX :=
    (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2d JT).
  Local Abbreviation ATY :=
    (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2d Att2d SkJd JA JT).
  Local Abbreviation DC :=
    (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj).
  Local Abbreviation KS :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d).
  Local Abbreviation AOK :=
    (Proofs.sort_with_check_agree.swc_args_ok Vd Tyd En1d Symd Fk1d Att1d
       (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) Objd).

  Variable Hfkstep : forall x e k e1,
    In x (sat_en En2d JT e) -> maps_to (td_fks Dd) k (e, e1) ->
    exists z, sat_fk Fk2d JT k x = Some z /\ In z (sat_en En2d JT e1).
  Variable Hsymt : forall f dom cod (args : list tmD),
    maps_to (sig_syms (td_sig Dd)) f (dom, cod) ->
    AOK syms [] args (map inl dom) = true ->
    KS syms [] (t_sym f args) = Some (inl cod).
  Variable Hnull : forall en y a ty,
    maps_to (td_atts Dd) a (en, ty) -> In en (td_ens Dd) ->
    In y (sat_en En2d JT en) ->
    KS syms [] (t_sk (inr (y, a))) = Some (inl ty).

  Lemma sdua_srt_refl (s : Ty + En1) : srt_eqb Tyd En1d s s = true.
  Proof.
    destruct s as [a|a]; cbn;
      [destruct (Tyd a a) as [_|N]|destruct (En1d a a) as [_|N]];
      first [reflexivity|contradiction N; reflexivity].
  Qed.

  Lemma sdua_hs_en_decl (t : stm2) e :
    has_sort obj_test Dd [] [(xv, e0)] t (s_en e) -> In e (td_ens Dd).
  Proof.
    intro H. inversion H; subst;
      match goal with Hd : sort_declared _ (s_en _) |- _ => exact Hd end.
  Qed.

  (* attX stays among J's rows, at the entity the term has. *)
  Lemma sdua_attx_row : forall (arg : stm2) e' y,
    has_sort obj_test Dd [] [(xv, e0)] arg (s_en e') ->
    ATX arg x0 = dl_ok y -> In y (sat_en En2d JT e').
  Proof.
    induction arg as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros e' y Hs Hx;
      try (cbn in Hx; discriminate Hx).
    - destruct (my_hs_var1 obj_test Dd xv e0 v _ Hs) as [_ E].
      injection E as ->. cbn in Hx. injection Hx as <-. exact Hx0.
    - destruct (my_hs_fk_inv obj_test Dd _ _ k arg _ Hs)
        as (en1 & en2 & E & Hm & Harg).
      injection E as ->.
      cbn [delta_att_x] in Hx.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [z [Ez H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      destruct (Hfkstep z en1 k en2 (IH en1 z Harg Ez) Hm) as (z' & Ez' & Hz').
      rewrite H1 in Ez'. injection Ez' as <-. exact Hz'.
    - destruct g.
  Qed.

  (* attY's value has the type of the term. *)
  Lemma sdua_atty_sort : forall (T : stm2) ty ret,
    has_sort obj_test Dd [] [(xv, e0)] T (s_ty ty) ->
    ATY T x0 = dl_ok ret ->
    (forall o ty', In (o, ty') (term_objs (DC ret)) ->
       KS syms [] (t_obj o ty') = Some (inl ty')) ->
    KS syms [] (DC ret) = Some (inl ty).
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x ty ret _ H. cbn in H. discriminate H.
    - intros f args HF ty ret Hs Hr Ho.
      inversion Hs as [| | |f' args' dom cod Hm HF2 Hd| | | |]; subst.
      rewrite Proofs.delta_inst_valid.ATY_sym in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [ws [Hws Hr1]].
      cbn in Hr1. injection Hr1 as <-.
      rewrite Proofs.sd_univ_gap_fds_sk.sdus_dc_sym.
      rewrite Proofs.sd_univ_gap_fds_sk.sdus_dc_sym in Ho.
      apply (Hsymt f dom _ _ Hm).
      assert (Ho' : forall o ty', In (o, ty') (flat_map term_objs (map DC ws)) ->
                KS syms [] (t_obj o ty') = Some (inl ty')) by exact Ho.
      clear Ho Hr Hs Hm Hd.
      revert dom ws HF2 Hws Ho'.
      induction HF as [|u us Hu HF IH]; intros dom ws HF2 Hws Ho.
      + inversion HF2; subst. cbn in Hws. injection Hws as <-. reflexivity.
      + inversion HF2 as [|u' d us' dom' Hud HF2']; subst.
        rewrite Proofs.delta_inst_valid.goA_cons in Hws.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws) as [w1 [Ew1 Hws1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws1) as [ws1 [Ews1 Hws2]].
        cbn in Hws2. injection Hws2 as <-.
        cbn [map Proofs.sort_with_check_agree.swc_args_ok].
        rewrite (Hu d w1 Hud Ew1
                   (fun o t (H : In (o, t) (term_objs (DC w1))) =>
                      Ho o t (in_or_app _ _ _ (or_introl H)))).
        rewrite sdua_srt_refl. cbn [andb].
        exact (IH dom' ws1 HF2' Ews1
                 (fun o t (H : In (o, t) (flat_map term_objs (map DC ws1))) =>
                    Ho o t (in_or_app _ _ _ (or_intror H)))).
    - intros a arg _ ty ret Hs Hr Ho.
      inversion Hs as [| | | |a' arg' en ty' Hm Harg Hd| | |]; subst.
      cbn [delta_att_y] in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [y [Ey Hr1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hr1.
      unfold talg_att_value in Hr1.
      destruct (talg_gen_mem Att2d SkJd (inr (y, a)) (talg_sks JA));
        [|discriminate Hr1].
      injection Hr1 as <-.
      exact (Hnull en y a _ Hm (sdua_hs_en_decl arg en Harg)
               (sdua_attx_row arg en y Harg Ey)).
    - intros k arg _ ty ret _ H. cbn in H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty ty0 ret Hs Hr Ho.
      inversion Hs; subst.
      cbn in Hr. injection Hr as <-.
      exact (Ho _ _ (or_introl eq_refl)).
  Qed.

End Sort.

(* ------------------------------------------------------------------ *)
(* The sort of the value delta gives an attribute at a row: in         *)
(* D = delta_M(J), attY's value of M's term for a, cast to a D-term,   *)
(* has the type of a.                                                  *)
(* ------------------------------------------------------------------ *)

Definition sdua_sort_stmt : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (dJ : decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (fuelJ : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JA : talg V Ty Sym SkJ Att2 Obj)
         (D : delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj),
    sdn_mapping_ok java_tys obj_test fk_var M ->
    sdn_inst_on java_tys obj_test (map_dst M) J ->
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ J = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec (inst_sch J) (inst_collage J) JT
    = ta_ok JA ->
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = dl_ok D ->
    forall a en ty x0 img ret,
      In ((en, x0), en) (dlo_rows D) ->
      assoc_lookup Att1_eq_dec a (sch_atts (map_src M)) = Some (en, ty) ->
      map_att_img Att1_eq_dec M a = Some img ->
      delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Fk2_eq_dec Att2_eq_dec SkJ_eq_dec JA JT (ai_term img) x0 = dl_ok ret ->
      In (Build_inst_eq (t_att a (t_gen (en, x0)))
            (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj ret))
         (inst_eqs (dlo_pres D)) ->
      kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec En1_eq_dec
        (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) []
        (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj ret)
      = Some (inl ty).

Lemma sdua_sort : sdua_sort_stmt.
Proof.
  unfold sdua_sort_stmt.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test
    fk_var dJ fuelJ M J JT JA D HM HJ HdJ HT HA HD
    a en ty x0 img ret Hr Ea Eimg Hret Hin.
  destruct HM as (_ & _ & Hts & Hwf).
  destruct HJ as [HschJ _].
  pose proof Hwf as (_ & _ & _ & _ & _ & W6 & _).
  (* M's image of a *)
  unfold map_att_img in Eimg.
  apply (lk_some Att1_eq_dec) in Eimg. apply maps_to_in in Eimg.
  destruct (W6 a img Eimg) as (en' & ty' & Hm1 & Hm2 & Hhs).
  pose proof (maps_to_lookup Att1_eq_dec _ _ _ Hm1) as Ea'.
  rewrite Ea in Ea'. injection Ea' as <- <-.
  unfold att_img_has_sort in Hhs.
  (* the row *)
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec M JT JA D (en, x0) en HD) Hr)
    as [_ (en2 & x & Hen2 & Hx & Er)].
  injection Er as <-.
  unfold map_en_img in Hen2.
  rewrite (maps_to_lookup En1_eq_dec _ _ _ Hm2) in Hen2. injection Hen2 as <-.
  (* J's tables *)
  assert (HS : saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                 (map_dst M) (inst_collage J) = run_ok JT).
  { rewrite <- HschJ. exact HT. }
  destruct (Proofs.delta_null_types.delta_null_types_gen_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M (inst_sch J) (inst_collage J) JT JA D HA HD)
    as (HsP & Hn2 & _).
  apply (sdua_atty_sort V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
           Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec SkJ_eq_dec Obj_eq_dec
           obj_test (dst_decls java_tys M) JT JA
           (kb_syms (col_to_kb (inst_collage (dlo_pres D))))
           (ai_var img) (ai_en img) x0 Hx) with (T := ai_term img).
  - (* foreign key steps stay among J's rows *)
    intros z e k e1 Hz Hmk.
    apply (Proofs.delta_inst_valid.sat_fk_step En2_eq_dec Fk2_eq_dec GenJ_eq_dec
             (map_dst M) dJ fuelJ (inst_collage J) JT HS z e k e1 Hz).
    rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc.
    exact (maps_to_lookup Fk2_eq_dec _ _ _ Hmk).
  - (* typeside symbols *)
    intros f dom cod args Hmf Hargs.
    rewrite Proofs.sort_with_check_agree.swc_ks_sym.
    cbn [col_to_kb kb_syms].
    rewrite Proofs.sort_with_check_agree.swc_lk_sym.
    change (col_sig (inst_collage (dlo_pres D)))
      with (ts_sig (sch_ts (inst_sch (dlo_pres D)))).
    rewrite HsP, Hts.
    pose proof (Proofs.check_sort_to_sort_of.csso_sig_lookup Sym_eq_dec
                  (sig_syms (ts_sig (sch_ts (map_dst M)))) f (dom, cod) Hmf) as E.
    rewrite E. cbn [option_map fst snd].
    cbn [col_to_kb kb_syms] in Hargs. rewrite Hargs. reflexivity.
  - (* the nulls x.a *)
    intros e y a2 ty2 Hma Hen Hy.
    assert (Hen' : In e (sch_ens (inst_sch J))) by (rewrite HschJ; exact Hen).
    assert (Hat : In (a2, ty2) (atts_from En2_eq_dec Att2_eq_dec (inst_sch J) e)).
    { rewrite HschJ. unfold atts_from. apply in_map_iff. exists (a2, (e, ty2)).
      split; [reflexivity|]. apply filter_In. split.
      - apply (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Att2_eq_dec _ a2 (e, ty2)).
        exact (maps_to_lookup Att2_eq_dec _ _ _ Hma).
      - cbn.
        destruct (En2_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (Hn2 e y a2 ty2 Hen' Hy Hat) as [_ Hd].
    pose proof (proj2 (Hd (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec))) as Hl.
    cbn [kb_sort col_to_kb kb_syms].
    rewrite Proofs.sort_with_check_agree.swc_lk_sk.
    change (col_sks (inst_collage (dlo_pres D))) with (inst_sks (dlo_pres D)).
    rewrite Hl. reflexivity.
  - exact Hhs.
  - exact Hret.
  - (* external values of the equation are declared *)
    intros o ty' Hobj.
    assert (Hin2 : In (h_obj Ty Sym Fk1 Att1 (delta_row En1) (talg_gen SkJ Att2)
                         Obj o ty', ([], inl ty'))
                     (kb_syms (col_to_kb (inst_collage (dlo_pres D))))).
    { apply (Proofs.base_collage.col_to_kb_objs_declared_proof _ _ _ _ _ _ _ _ _
               (inst_collage (dlo_pres D))
               (inst_eq_to_col (Build_inst_eq (t_att a (t_gen (en, x0)))
                  (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj ret)))).
      - unfold inst_collage. cbn zeta. cbn [col_eqs].
        apply in_or_app. right. apply in_map. exact Hin.
      - apply in_or_app. right. exact Hobj. }
    cbn [col_to_kb kb_syms] in Hin2.
    destruct (Proofs.check_sort_to_sort_of.csso_lk_in Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec (delta_row_eq_dec En1_eq_dec)
                (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec _ _ _ Hin2)
      as (e' & He').
    pose proof He' as He2.
    apply Proofs.sort_with_check_agree.swc_lk_obj in He2.
    destruct He2 as [-> _].
    cbn [kb_sort col_to_kb kb_syms]. rewrite He'. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The attribute case, from the sort lemma.                            *)
(* ------------------------------------------------------------------ *)

Lemma sdus_att_from : sdua_sort_stmt -> Proofs.sd_univ_gap_fds_sk.sdus_att.
Proof.
  intro Hsort.
  unfold Proofs.sd_univ_gap_fds_sk.sdus_att.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg.
  pose proof (Hsort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test
    fk_var dJ fuelJ M J JT JA D HM HJ HdJ HT HA HD) as Hsrt.
  clear Hsort.
  destruct HM as (_ & _ & _ & Hwf).
  pose proof HJ as [HschJ _].
  (* ---- D ---- *)
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M _ _ _ HD) as (HsP & HgP & Hdata).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec M JT JA D) as Hrows.
  assert (Hfst : forall r en, In (r, en) (dlo_rows D) -> fst r = en).
  { intros r en Hr. apply (proj1 (Hrows r en HD)) in Hr.
    destruct Hr as [_ (en2 & x & _ & _ & ->)]. reflexivity. }
  (* ---- J's tables ---- *)
  assert (HS : saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                 (map_dst M) (inst_collage J) = run_ok JT).
  { rewrite <- HschJ. exact HT. }
  assert (Hrt : forall x r, sat_repr JT x = Some r ->
                  talg_nf Fk2_eq_dec GenJ_eq_dec JT r = Some x).
  { intros x r Hrep. unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec x (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
  (* ---- the counit ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1)) as [HnK HsK].
  assert (Himg : forall y ty, In (y, ty) (inst_sks (dlo_pres D)) ->
    exists t,
      delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT
        (t_sk y) = dl_ok t /\
      tf_sk_img (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) (sdo_trans k) y
        = Some t).
  { intros y ty Hy. rewrite <- HsK in Hy.
    exact (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
             oB dB fuelB M J JT JA k y ty Hk Hy). }
  assert (Hgen : forall r en, In (r, en) (dlo_rows D) ->
    exists t, tf_gen_img (delta_row_eq_dec En1_eq_dec) (sdo_trans k) r = Some t
      /\ talg_nf Fk2_eq_dec GenJ_eq_dec JT t = Some (snd r)).
  { intros r en Hr.
    assert (Hr' : In r (map fst (inst_gens
                    (sgt_out_pres (sdo_sigma k))))).
    { rewrite HnK, HgP. apply in_map_iff. exists (r, en). split; [reflexivity|exact Hr]. }
    apply in_map_iff in Hr'. destruct Hr' as [[r2 e2] [Er Hr2]].
    cbn [fst] in Er. subst r2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                oB dB fuelB M _ _ _ k r e2 Hk Hr2) as [t [Hrep Himg']].
    exists t. split; [exact Himg'|]. exact (Hrt _ _ Hrep). }
  (* ---- the foreign key steps ---- *)
  assert (Hfk : forall a x k0 b,
    In ((a, x), a) (dlo_rows D) ->
    assoc_lookup Fk1_eq_dec k0 (sch_fks (map_src M)) = Some (a, b) ->
    exists st path y, map_fk_img Fk1_eq_dec M k0 = Some (st, path)
      /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec JT
           path x = dl_ok y
      /\ In (Build_inst_eq (t_fk k0 (t_gen (a, x))) (t_gen (b, y)))
            (inst_eqs (dlo_pres D))
      /\ In ((b, y), b) (dlo_rows D)).
  { intros a0 x k0 b0 Hr E.
    destruct (Hdata (a0, x) a0 Hr) as (dd & Hdd & Hsub).
    assert (Hkin : In (k0, b0) (fks_from En1_eq_dec Fk1_eq_dec (map_src M) a0)).
    { unfold fks_from. apply in_map_iff. exists (k0, (a0, b0)).
      split; [reflexivity|]. apply filter_In.
      split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Fk1_eq_dec _ k0 (a0, b0) E)|].
      cbn.
      destruct (En1_eq_dec a0 a0) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (Proofs.sd_nat_gap_unit_en.sdng4_row_fk V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M _ _ (a0, x) a0 dd k0 b0 Hdd Hkin) as [y0 [Hy0 Hin]].
    unfold delta_fk in Hy0.
    destruct (map_fk_img Fk1_eq_dec M k0) as [[st path]|] eqn:Hm; [|discriminate].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hy0) as [y [Hp H1]].
    rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc, E in H1.
    injection H1 as <-.
    exists st, path, y. split; [reflexivity|]. split; [exact Hp|].
    split; [exact (Hsub _ Hin)|].
    destruct (fk_step' (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec)
                java_tys obj_test fk_var M Hwf k0 a0 b0 E)
      as (st' & path' & t2 & Himg' & Ha & Hb2 & Hs).
    rewrite Hm in Himg'. injection Himg' as <- <-.
    destruct (proj1 (Hrows (a0, x) a0 HD) Hr)
      as [_ (en2 & x' & Hen2 & Hx & Er)].
    injection Er as <-.
    rewrite Ha in Hen2. injection Hen2 as <-.
    destruct (pathA obj_test _ path (t_var fk_var) [(fk_var, st)] t2 Hs)
      as [e1 [Hv0 Hpt]].
    destruct (my_hs_var1 obj_test _ fk_var st fk_var (s_en e1) Hv0) as [_ Ee].
    injection Ee as ->.
    pose proof (Proofs.sd_univ_gap_fds_eval_sk.sdue_path_end En2_eq_dec
                  Fk2_eq_dec (map_dst M) path st t2 Hpt) as Hpe.
    destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
                GenJ_eq_dec (map_dst M) dJ fuelJ (inst_collage J) JT HS
                path st t2 x Hx Hpe) as [y' [Hy' Hin']].
    rewrite (Proofs.delta_inst_valid.delta_path_tables Fk2_eq_dec JT path x y Hp)
      in Hy'.
    injection Hy' as <-.
    apply (proj2 (Hrows (b0, y) b0 HD)). split.
    - unfold map_en_img in Hb2. apply (lk_some En1_eq_dec) in Hb2.
      apply maps_to_in in Hb2.
      pose proof Hwf as (_ & _ & _ & W4 & _).
      exact (proj2 (W4 b0 t2 Hb2)).
    - exists t2, y. split; [exact Hb2|]. split; [exact Hin'|reflexivity]. }
  (* ---- the attribute case ---- *)
  intros a au s t2 bt v Hs Hmt Hb Hv.
  destruct (ksort_att_inv _ _ _ _ _ Hs) as [s0 [Hlk Hsu]].
  pose proof Hlk as Hlk0.
  cbn [col_to_kb kb_syms] in Hlk.
  rewrite Proofs.sort_with_check_agree.swc_lk_att in Hlk.
  change (col_atts (inst_collage (dlo_pres D)))
    with (sch_atts (inst_sch (dlo_pres D))) in Hlk.
  rewrite HsP in Hlk.
  destruct (assoc_lookup Att1_eq_dec a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
    [|discriminate Hlk].
  cbn [option_map fst snd] in Hlk.
  injection Hlk as Es0 Es. subst s0 s.
  (* u is provably a row *)
  destruct (Proofs.sd_univ_gap_fds_eval_sk.sdue_main
              (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk au en Hsu)
    as (t0 & w0 & x0 & Ht0 & Hw0 & Hn0 & Hr0 & Hpv0).
  cbn [map_trans_term] in Hmt. rewrite Ht0 in Hmt.
  destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Eimg; [|discriminate Hmt].
  injection Hmt as <-.
  (* D's equation for a at the row *)
  destruct (Hdata (en, x0) en Hr0) as (dd & Hdd & Hsub).
  assert (Hain : In (a, ty) (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)).
  { unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
    split; [reflexivity|]. apply filter_In.
    split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Att1_eq_dec _ a (en, ty) Ea)|].
    cbn.
    destruct (En1_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
  destruct (sdua_row_att V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M _ _ (en, x0) en dd a ty Hdd Hain)
    as (val & e & Hval & He & Hine).
  pose proof (sdua_embed_dc _ _ He) as Edc.
  unfold delta_att in Hval. rewrite Eimg in Hval.
  cbn [dl_of_option dl_bind snd] in Hval.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval) as [ret [Hret Hval1]].
  cbn beta in Hval1.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval1) as [tr [Htr Hiy]].
  cbn beta in Hiy.
  pose proof (sdua_roundtrip Hrt ret tr val Htr Hiy) as Eval.
  subst val.
  pose proof (sdua_atty (ai_var img) t0 w0 x0 Hw0 Hn0 (ai_term img) bt v ret
                Hb Hv Hret) as Ev.
  subst v.
  apply Hsub in Hine. rewrite <- Edc in Hine.
  pose proof (Hsrt a en ty x0 img ret Hr0 Ea Eimg Hret Hine) as Hsr.
  assert (Hsl : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec)
                  (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) []
                  (t_att a (t_gen (en, x0))) = Some (inl ty)).
  { eapply ksort_att_intro; [exact Hlk0|].
    exact (Proofs.sd_univ_gap_fds_eval_sk.sdue_gen_sort HgP Hfst _ _ Hr0). }
  unfold pres_provable.
  apply pv_trans with (t' := t_att a (t_gen (en, x0))).
  - apply pv_att with (s := inl ty).
    + exact Hpv0.
    + exact Hs.
    + exact Hsl.
  - apply pv_ax with (s := inl ty).
    + unfold col_theory, col_to_kb. cbn [kb_eqs].
      apply in_map_iff.
      exists (inst_eq_to_col (Build_inst_eq (t_att a (t_gen (en, x0)))
                (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj ret))).
      split; [reflexivity|].
      unfold inst_collage. cbn zeta. cbn [col_eqs].
      apply in_or_app. right. apply in_map. exact Hine.
    + intros ? ? [].
    + exact Hsl.
    + exact Hsr.
Qed.

(* ------------------------------------------------------------------ *)
(* The attribute case.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma sdus_att_proof : Proofs.sd_univ_gap_fds_sk.sdus_att.
Proof. exact (sdus_att_from sdua_sort). Qed.
