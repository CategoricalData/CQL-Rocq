(* Piece sd-valid: the attribute case of the
   delta equations' sortedness (sdes_cls, att branch).

   Proved here:
   1. sdes_first_keys_sub, sdes_atts_maps, sdes_att_lhs: the
      left-hand side t_att att (t_gen r) has sort s_ty ty.
   2. sdea_atty_hs: the right-hand side: attY's value of M's term at a row,
      embedded, has the sort of the term over the output's declarations.
   3. sdes_att_case: the closed lemma. Hypotheses:
        HS saturate En2d Fk2d Gend dd fuel (map_dst M) C = run_ok J
        HA talg_of... (map_dst M) C J = ta_ok A
        HD DI M J A = dl_ok out
        HM sdv_mapping_ok java_tys obj_test fk_var M
        keys_agree (sch_atts (map_src M))
        In (r, en) (dlo_rows out)
        In (att, ty) (atts_from En1d Att1d (map_src M) en)
        DATT M J A att r = dl_ok v, EMB v = dl_ok em
      Conclusion: exists s, has_sort over ic_decls java_tys (dlo_pres out)
      of t_att att (t_gen r) and of em, both at s. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_saturate Spec.base_talg Spec.base_schema Spec.base_mapping.
From CqlCoq Require Proofs.base_term_type.
From CqlCoq Require Spec.base_instance Spec.base_instance_check Spec.base_typeside.
From CqlCoq Require Import Spec.delta_inst Spec.base_saturate Spec.base_mapping_check.
From CqlCoq Require Spec.sd_valid.
From CqlCoq Require Proofs.sd_univ_gap_sdus_att Proofs.delta_inst_valid Proofs.base_term
  Proofs.sd_valid_delta_eqs_sorted Proofs.delta_null_types Proofs.base_saturate_roundtrip
  Proofs.base_saturate Proofs.sd_nat_gap_unit_en.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* A first_keys entry is an entry of the list. *)
Lemma sdes_first_keys_sub {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (Spec.base_saturate.first_keys dec l) -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; cbn; intro H.
  - contradiction.
  - destruct H as [H|H].
    + left. exact H.
    + right. apply IH. exact (proj1 (proj1 (filter_In _ _ _) H)).
Qed.

(* The left-hand side's attribute lookup: an entry of atts_from is a
   maps_to entry of the schema's attributes, under keys_agree. *)
Lemma sdes_atts_maps {En1 Att1 Ty : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (L : list (Att1 * (En1 * Ty))) (en : En1) (att : Att1) (ty : Ty) :
  Spec.base_term_type.keys_agree L ->
  In (att, ty) (map (fun p => (fst p, snd (snd p)))
     (filter (fun p => if En1_eq_dec (fst (snd p)) en then true else false)
        (Spec.base_saturate.first_keys Att1_eq_dec L))) ->
  Spec.base_term_type.maps_to L att (en, ty).
Proof.
  intros HK H.
  apply in_map_iff in H. destruct H as [[a [en' ty']] [Heq Hf]].
  cbn in Heq. injection Heq as -> ->.
  apply filter_In in Hf. destruct Hf as [Hf Hen].
  cbn in Hen. destruct (En1_eq_dec en' en) as [->|N]; [|discriminate Hen].
  apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Att1_eq_dec _ _ _ HK)).
  exact (sdes_first_keys_sub Att1_eq_dec L _ _ Hf).
Qed.

(* The left-hand side of the att case: hs_att for t_att att (t_gen r) at
   the entity en of the row, with the attribute's type declared in S. *)
Lemma sdes_att_lhs {V Ty Sym En Fk Att Gen Sk Obj Cls : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (en : En) (att : Att) (ty : Ty) (r : Gen) :
  Spec.base_instance.inst_sch I = S ->
  Spec.base_term_type.keys_agree (Spec.base_schema.sch_atts S) ->
  Spec.base_sig.sig_has_sort (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)) ty ->
  In (att, ty) (Spec.base_talg.atts_from En_eq_dec Att_eq_dec S en) ->
  has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys I) [] []
    (t_gen r) (s_en en) ->
  has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys I) [] []
    (t_att att (t_gen r)) (s_ty ty).
Proof.
  intros HI HK Hsig Hatt Hg.
  assert (Hm : Spec.base_term_type.maps_to
                 (Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I)) att (en, ty)).
  { rewrite HI.
    exact (sdes_atts_maps En_eq_dec Att_eq_dec (Spec.base_schema.sch_atts S) en att ty HK Hatt). }
  eapply hs_att.
  - exact Hm.
  - exact Hg.
  - change (Spec.base_sig.sig_has_sort (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts
              (Spec.base_instance.inst_sch I))) ty).
    rewrite HI. exact Hsig.
Qed.


(* The right-hand side: the value attY gives M's term T at row x0, once
   embedded, has the sort of T, over the output's declarations Dp. *)
Section AttHs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable SkJd : forall x y : SkJ, {x = y} + {x <> y}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Dd : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls.
  Variable Dp : term_decls Ty En1 Sym Fk1 Att1 (delta_row En1)
                  (Spec.base_talg.talg_gen SkJ Att2) Cls.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
  Variable xv : V.
  Variable e0 : En2.
  Variable x0 : nat.
  Variable Hx0 : In x0 (sat_en En2d JT e0).
  Variable Hsig : td_sig Dp = td_sig Dd.
  Variable Hjt : td_java_tys Dp = td_java_tys Dd.
  Variable Hfkstep : forall x e k e1,
    In x (sat_en En2d JT e) -> maps_to (td_fks Dd) k (e, e1) ->
    exists z, sat_fk Fk2d JT k x = Some z /\ In z (sat_en En2d JT e1).
  Variable Hnull : forall en y a ty,
    maps_to (td_atts Dd) a (en, ty) -> In en (td_ens Dd) ->
    In y (sat_en En2d JT en) ->
    maps_to (td_sks Dp) (inr (y, a)) ty.

  Lemma sdea_atty_hs : forall (T : sch_term V Ty Sym Fk2 Att2 Obj) ty ret em,
    has_sort obj_test Dd [] [(xv, e0)] T (s_ty ty) ->
    delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2d Att2d SkJd JA JT T x0 = dl_ok ret ->
    delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj ret = dl_ok em ->
    has_sort obj_test Dp [] [] em (s_ty ty).
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x ty ret em _ H. cbn in H. discriminate H.
    - intros f args HF ty ret em Hs Hr He.
      inversion Hs as [| | |f' args' dom cod Hm HF2 Hd| | | |]; subst.
      rewrite Proofs.delta_inst_valid.ATY_sym in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [ws [Hws Hr1]].
      cbn in Hr1. injection Hr1 as <-.
      rewrite Proofs.delta_inst_valid.EMB_sym in He.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ He) as [es [Hes He1]].
      cbn in He1. injection He1 as <-.
      eapply hs_sym.
      + rewrite Hsig. exact Hm.
      + clear Hr He Hs Hd Hm.
        revert dom ws es HF2 Hws Hes.
        induction HF as [|u us Hu HF IH]; intros dom ws es HF2 Hws Hes.
        * inversion HF2; subst. cbn in Hws. injection Hws as <-.
          cbn in Hes. injection Hes as <-. constructor.
        * inversion HF2 as [|u' d us' dom' Hud HF2']; subst.
          rewrite Proofs.delta_inst_valid.goA_cons in Hws.
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws) as [w1 [Ew1 Hws1]].
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hws1) as [ws1 [Ews1 Hws2]].
          cbn in Hws2. injection Hws2 as <-.
          rewrite Proofs.delta_inst_valid.goEm_cons in Hes.
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hes) as [e1 [Ee1 Hes1]].
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hes1) as [es1 [Ees1 Hes2]].
          cbn in Hes2. injection Hes2 as <-.
          constructor.
          -- exact (Hu d w1 e1 Hud Ew1 Ee1).
          -- exact (IH dom' ws1 es1 HF2' Ews1 Ees1).
      + cbn in Hd |- *. rewrite Hsig. exact Hd.
    - intros a arg _ ty ret em Hs Hr He.
      inversion Hs as [| | | |a' arg' en ty' Hm Harg Hd| | |]; subst.
      cbn [delta_att_y] in Hr.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hr) as [y [Ey Hr1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hr1.
      unfold Spec.base_talg.talg_att_value in Hr1.
      destruct (Spec.base_talg.talg_gen_mem Att2d SkJd (inr (y, a))
                  (Spec.base_talg.talg_sks JA)); [|discriminate Hr1].
      injection Hr1 as <-.
      cbn in He. injection He as <-.
      assert (Hen : In en (td_ens Dd)).
      { inversion Harg; subst;
          match goal with Hd2 : sort_declared _ (s_en _) |- _ => exact Hd2 end. }
      eapply hs_sk.
      + exact (Hnull en y a ty Hm Hen
          (Proofs.sd_univ_gap_sdus_att.sdua_attx_row En2d Fk2d obj_test Dd JT xv e0 x0 Hx0 Hfkstep arg en y Harg Ey)).
      + cbn in Hd |- *. rewrite Hsig. exact Hd.
    - intros k arg _ ty ret em _ H. cbn in H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty ty0 ret em Hs Hr He.
      inversion Hs as [| |o' ty' c Hj Hv Hd| | | | |]; subst.
      cbn in Hr. injection Hr as <-.
      cbn in He. injection He as <-.
      eapply hs_obj.
      + rewrite Hjt. exact Hj.
      + exact Hv.
      + cbn in Hd |- *. rewrite Hsig. exact Hd.
  Qed.
End AttHs.


Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation DATT := (delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma sdes_att_case {Cls : Type} (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V)
      dd fuel C M J A out r en att ty v em :
    saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel (map_dst M) C = run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (map_dst M) C J = Spec.base_talg.ta_ok A ->
    DI M J A = dl_ok out ->
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    keys_agree (Spec.base_schema.sch_atts (map_src M)) ->
    In (r, en) (dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec (map_src M) en) ->
    DATT M J A att r = dl_ok v ->
    EMB v = dl_ok em ->
    exists s,
      has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
        [] [] (t_att att (t_gen r)) s
      /\ has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
        [] [] em s.
  Proof.
    intros HS HA HD HM HKA Hin Hatt HDATT HEMB.
    destruct HM as (_ & _ & Hts & Hwf).
    pose proof Hwf as (_ & _ & _ & _ & _ & W6 & _).
    destruct (Proofs.delta_null_types.delta_null_types_gen_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                M (map_dst M) C J A out HA HD) as (HsP & Hn2 & _).
    (* M's image of att *)
    pose proof (sdes_atts_maps En1_eq_dec Att1_eq_dec _ en att ty HKA Hatt) as Hm0.
    unfold delta_att in HDATT.
    destruct (map_att_img Att1_eq_dec M att) as [img|] eqn:Eimg;
      [|cbn in HDATT; discriminate HDATT].
    cbn [dl_of_option dl_bind] in HDATT.
    unfold map_att_img in Eimg.
    apply (Proofs.base_term_type.lk_some Att1_eq_dec) in Eimg.
    apply Proofs.base_term_type.maps_to_in in Eimg.
    destruct (W6 att img Eimg) as (en' & ty' & Hm1 & Hm2 & Hhs).
    pose proof (Proofs.base_term_type.maps_to_lookup Att1_eq_dec _ _ _ Hm1) as E1.
    pose proof (Proofs.base_term_type.maps_to_lookup Att1_eq_dec _ _ _ Hm0) as E0.
    rewrite E1 in E0. injection E0 as -> ->.
    unfold att_img_has_sort in Hhs.
    assert (Hsig : Spec.base_sig.sig_has_sort
              (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (map_src M))) ty).
    { rewrite Hts.
      inversion Hhs; subst;
        match goal with Hd : sort_declared _ (s_ty _) |- _ => exact Hd end. }
    (* the row *)
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec M J A out r en HD) Hin)
      as [_ (en2 & x & Hen2 & Hx & Er)].
    subst r.
    unfold map_en_img in Hen2.
    rewrite (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm2) in Hen2.
    injection Hen2 as <-.
    exists (s_ty ty). split.
    - apply (sdes_att_lhs En1_eq_dec Att1_eq_dec java_tys obj_test _ (map_src M) en att ty (en, x)).
      + exact HsP.
      + exact HKA.
      + exact Hsig.
      + exact Hatt.
      + exact (Proofs.sd_valid_delta_eqs_sorted.sdes_rows_gen V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec java_tys obj_test M J A out (en, x) en HD Hin).
    - destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HDATT) as [ret [Hret H1]].
      cbn beta in H1.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [tr [Htr Hiy]].
      cbn beta in Hiy.
      assert (Hrt : forall x1 r1, sat_repr J x1 = Some r1 ->
                Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec J r1 = Some x1).
      { intros x1 r1 Hrep. unfold sat_repr in Hrep.
        destruct (key_lookup Nat.eq_dec x1 (sat_rows J)) as [[e t1]|] eqn:EL;
          [|discriminate].
        injection Hrep as <-.
        apply Proofs.base_saturate.key_lookup_in in EL.
        exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
      pose proof (Proofs.sd_univ_gap_sdus_att.sdua_roundtrip Hrt ret tr v Htr Hiy) as Ev.
      subst v.
      cbn [snd] in Hret |- *.
      eapply (sdea_atty_hs En2_eq_dec Fk2_eq_dec Att2_eq_dec _ obj_test
                (dst_decls java_tys M) (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
                J A (ai_var img) (ai_en img) x Hx).
      + cbn. rewrite HsP, Hts. reflexivity.
      + cbn. reflexivity.
      + intros z e k e1 Hz Hmk.
        apply (Proofs.delta_inst_valid.sat_fk_step En2_eq_dec Fk2_eq_dec Gen_eq_dec
                 (map_dst M) dd fuel C J HS z e k e1 Hz).
        rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc.
        exact (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hmk).
      + intros e0 y a2 ty2 Hma Hen Hy.
        assert (Hat : In (a2, ty2) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec (map_dst M) e0)).
        { unfold Spec.base_talg.atts_from. apply in_map_iff. exists (a2, (e0, ty2)).
          split; [reflexivity|]. apply filter_In. split.
          - apply (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Att2_eq_dec _ a2 (e0, ty2)).
            exact (Proofs.base_term_type.maps_to_lookup Att2_eq_dec _ _ _ Hma).
          - cbn.
            destruct (En2_eq_dec e0 e0) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
        exact (proj1 (Hn2 e0 y a2 ty2 Hen Hy Hat)).
      + exact Hhs.
      + exact Hret.
      + exact HEMB.
  Qed.
End Main.

Print Assumptions sdes_att_case.
