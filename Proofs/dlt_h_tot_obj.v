(* dlt-h-tot, helper: the object case of TOT (the hypothesis Hobj of
   Proofs/dlt_h_tot_inst.v). Every external value on an equation of y(t)'s
   declared collage is on an equation of the goal's collage
   (pi_dec_collage D LD), so it has its type there. Prefix tho_. No axioms. *)
From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.base_typeside_check Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.delta_inst Spec.pi_repr Spec.pi_inst.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.talg_nf_sorts.
From CqlCoq Require Spec.base_decide_cong Spec.sort_with_check_agree Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.pi_universal Spec.dlt_model Spec.dpf_l_transfer
  Spec.delta_pres_decider_faithful.
From CqlCoq Require Proofs.delta_inst_valid Proofs.pi_repr Proofs.delta_pres_obs_eqs
  Proofs.sort_with_check_agree Proofs.delta_pres_shift_eqs_gap_vals
  Proofs.dpf_l_sort_a Proofs.map_trans_respects_tables Proofs.base_saturate.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Gen.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma tho_fold_objs (p : list Fk) : forall (u : tm),
    term_objs (fold_left (fun h k => t_fk k h) p u) = term_objs u.
  Proof.
    induction p as [|k p IH]; intro u; [reflexivity|].
    cbn [fold_left]. rewrite IH. reflexivity.
  Qed.

  Lemma tho_subst_objs (V_eq_dec : forall x y : V, {x = y} + {x <> y}) v (r : tm) :
    forall (u : tm) p, In p (term_objs (subst1 V_eq_dec v r u)) ->
      In p (term_objs r) \/ In p (term_objs u).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun u => forall p, In p (term_objs (subst1 V_eq_dec v r u)) ->
         In p (term_objs r) \/ In p (term_objs u)) _ _ _ _ _ _ _).
    - intros y p H. cbn [subst1] in H. destruct (V_eq_dec y v); [left; exact H|destruct H].
    - intros f args IH p H. cbn [subst1 term_objs] in H |- *.
      apply in_flat_map in H. destruct H as (a & Ha & Hp).
      apply in_map_iff in Ha. destruct Ha as (a0 & <- & Ha0).
      rewrite Forall_forall in IH.
      destruct (IH a0 Ha0 p Hp) as [H|H]; [left; exact H|].
      right. apply in_flat_map. exists a0. split; assumption.
    - intros a arg IH p H. exact (IH p H).
    - intros k arg IH p H. exact (IH p H).
    - intros g p H. right. exact H.
    - intros s p H. right. exact H.
    - intros o ty p H. right. exact H.
  Qed.

  (* A well-sorted term: an entity-sorted one holds no external value;
     every external value of it lies outside attributes and keys. *)
  Lemma tho_nobjs (D : term_decls Ty En Sym Fk Att Gen Sk Cls) ctxt ctxe :
    forall (u : tm) srt,
      has_sort obj_test D ctxt ctxe u srt ->
      (forall e, srt = s_en e -> term_objs u = []) /\
      incl (term_objs u) (Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs u).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun u => forall srt, has_sort obj_test D ctxt ctxe u srt ->
        (forall e, srt = s_en e -> term_objs u = []) /\
        incl (term_objs u) (Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs u))
      _ _ _ _ _ _ _).
    - intros x srt _. split; [intros; reflexivity|intros p []].
    - intros f args IH srt H. inversion H; subst.
      match goal with HF : Forall2 _ args _ |- _ => rename HF into HF0 end.
      split; [intros e E; discriminate E|].
      cbn [term_objs Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs].
      intros p Hp. apply in_flat_map in Hp. destruct Hp as (a & Ha & Hpa).
      apply in_flat_map. exists a. split; [exact Ha|].
      destruct (Proofs.sort_with_check_agree.swc_forall2_in _ _ _ _ HF0 Ha) as (d & Hd).
      rewrite Forall_forall in IH. exact (proj2 (IH a Ha _ Hd) p Hpa).
    - intros a arg IH srt H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ => rename Ha into Ha0 end.
      split; [intros e E; discriminate E|].
      cbn [term_objs]. rewrite (proj1 (IH _ Ha0) _ eq_refl). intros p [].
    - intros k arg IH srt H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ => rename Ha into Ha0 end.
      cbn [term_objs]. rewrite (proj1 (IH _ Ha0) _ eq_refl).
      split; [intros; reflexivity|intros p []].
    - intros g srt _. split; [intros; reflexivity|intros p []].
    - intros s srt _. split; [intros; reflexivity|intros p []].
    - intros o ty srt H. split.
      + intros e ->. inversion H.
      + intros p Hp. exact Hp.
  Qed.

  Lemma tho_pdc_objs (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) L p :
    In p (Proofs.map_trans_respects_tables.col_objs (inst_collage P)) ->
    In p (Proofs.map_trans_respects_tables.col_objs (pi_dec_collage P L)).
  Proof.
    intro H. destruct L as [|q L]; [exact H|].
    unfold Proofs.map_trans_respects_tables.col_objs in *.
    cbn [pi_dec_collage pi_declare col_eqs]. rewrite flat_map_app.
    apply in_or_app. left. exact H.
  Qed.
End Gen.

Section Obj.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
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
  Variable fk_var : V.
  Variable dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variable YA : talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.
  Variable HS : sch_wf java_tys obj_test (map_src M).
  Variable HT : sch_wf java_tys obj_test (map_dst M).
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable HM : map_wf java_tys obj_test fk_var M.
  Variable HR : repr_tables En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel
                    (map_dst M) tt t = rr_ok YT.
  Variable HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
      (inst_collage (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                       (map_dst M) tt t)) YT = ta_ok YA.
  Variable HD : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
      M YT YA = dl_ok DO.

  Local Abbreviation YP :=
    (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (map_dst M) tt t).
  Local Abbreviation Yc := (inst_collage YP).
  Local Abbreviation YD := (ic_decls java_tys YP).
  Local Abbreviation DD := (ic_decls java_tys (dlo_pres DO)).
  Local Abbreviation tm1 :=
    (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation run X :=
    (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj X).
  Local Abbreviation tr :=
    (delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec M YT).
  Local Abbreviation cobjs := Proofs.map_trans_respects_tables.col_objs.

  Definition tho_tgo : list tm1 -> run (list tm2) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (tr u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma tho_tr_sym f args :
    tr (t_sym f args) = dl_bind (tho_tgo args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma tho_HS : saturate En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) Yc
                 = run_ok YT.
  Proof.
    exact (Proofs.delta_pres_obs_eqs.dpo_HS (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
      En2_eq_dec Fk2_eq_dec dY fuel M t YT HR).
  Qed.

  (* A representative of a row of YT holds no external value. *)
  Lemma tho_repr_objs x (u : tm2) : sat_repr YT x = Some u -> term_objs u = [].
  Proof.
    intro Hr. unfold sat_repr in Hr.
    destruct (key_lookup Nat.eq_dec x (sat_rows YT)) as [[e' u']|] eqn:Ek;
      [|discriminate].
    injection Hr as <-.
    pose proof (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Ek) as Hin.
    destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT
                x e' u' HR Hin) as (p & -> & _).
    unfold fk_path. rewrite tho_fold_objs. reflexivity.
  Qed.

  (* A closed entity-sorted term of y(t): its entity has a row in YT. *)
  Lemma tho_yrow : forall (u : tm2) e,
    has_sort obj_test YD [] [] u (s_en e) -> exists x, In x (sat_en En2_eq_dec YT e).
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 unit Empty_set Obj
      (fun u => forall e, has_sort obj_test YD [] [] u (s_en e) ->
                exists x, In x (sat_en En2_eq_dec YT e)) _ _ _ _ _ _ _).
    - intros x e H. inversion H; subst. exfalso; eapply tns_maps_nil; eassumption.
    - intros f args _ e H. inversion H.
    - intros a arg _ e H. inversion H.
    - intros k arg IH e H. inversion H; subst.
      match goal with H8 : maps_to _ k _ |- _ => rename H8 into HMk end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      destruct (IH _ Ha) as (x0 & Hx0).
      destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en En2_eq_dec YT _ x0 Hx0)
        as (tx & Hrow).
      destruct (Proofs.base_saturate.saturate_fk_total_proof _ _ _ _ _ _ _ _ _
        En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) Yc YT x0 _ _ tx k
        tho_HS Hrow (Proofs.talg_nf_sorts.tns_maps_first Fk2_eq_dec _ _ _ HMk))
        as (y & ty & _ & Hy).
      exists y. exact (Proofs.delta_pres_obs_eqs.dpo_in_sat_en_r En2_eq_dec YT _ _ _ Hy).
    - intros [] e H. inversion H; subst.
      match goal with H8 : maps_to _ tt _ |- _ => rename H8 into HMg end.
      destruct (Proofs.delta_pres_obs_eqs.dpo_maps_single _ _ _ _ HMg) as [_ ->].
      destruct (Proofs.pi_repr.repr_gen_has_row_proof _ _ _ _ _ _ _ _ _
        En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT HR)
        as (x & tg & _ & Hrow).
      exists x. exact (Proofs.delta_pres_obs_eqs.dpo_in_sat_en_r En2_eq_dec YT _ _ _ Hrow).
    - intros [] e H.
    - intros o ty e H. inversion H.
  Qed.

  Lemma tho_img_in a img :
    map_att_img Att1_eq_dec M a = Some img -> In (a, img) (map_atts M).
  Proof.
    intro E. unfold map_att_img in E.
    exact (maps_to_in _ _ _ (lk_some _ _ _ _ E)).
  Qed.

  (* A row of YT at the image of an attribute's entity is a row of D. *)
  Lemma tho_drow a en ty img x :
    maps_to (sch_atts (map_src M)) a (en, ty) ->
    map_att_img Att1_eq_dec M a = Some img ->
    In x (sat_en En2_eq_dec YT (ai_en img)) ->
    In ((en, x), en) (dlo_rows DO).
  Proof.
    intros Ha Ei Hx.
    pose proof HM as (_ & _ & _ & _ & _ & Hatt & _).
    destruct (Hatt a img (tho_img_in a img Ei)) as (en' & ty' & Ha' & Hen & _).
    pose proof (maps_to_fun _ _ _ _ Ha Ha') as Eq. injection Eq as <- <-.
    apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (en, x) en HD)).
    split.
    - destruct HS as (_ & _ & _ & Hatts & _).
      exact (proj2 (Hatts a en ty (maps_to_in _ _ _ Ha))).
    - exists (ai_en img), x. split; [|split; [exact Hx|reflexivity]].
      unfold map_en_img. exact (maps_to_lookup En1_eq_dec _ _ _ Hen).
  Qed.

  (* The external values of a translation: those of the term, or on an
     equation of D. *)
  Lemma tho_tr (u : tm1) : forall srt u',
    has_sort obj_test DD [] [] u srt -> tr u = dl_ok u' ->
    forall p, In p (term_objs u') ->
      In p (term_objs u) \/ In p (cobjs (inst_collage (dlo_pres DO))).
  Proof.
    destruct (Proofs.dpf_l_sort_a.dls_D_facts V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      M YT YA DO HD) as (Esch & _ & _).
    revert u.
    refine (term_induction_proof V Ty Sym Fk1 Att1 (delta_row En1)
      (talg_gen Empty_set Att2) Obj
      (fun u => forall srt u', has_sort obj_test DD [] [] u srt -> tr u = dl_ok u' ->
         forall p, In p (term_objs u') ->
           In p (term_objs u) \/ In p (cobjs (inst_collage (dlo_pres DO))))
      _ _ _ _ _ _ _).
    - intros x srt u' H. inversion H; subst; exfalso; eapply tns_maps_nil; eassumption.
    - intros f args IH srt u' H E. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      rewrite tho_tr_sym in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [bs [Eb E1]].
      injection E1 as <-.
      cbn [term_objs]. intros p Hp.
      clear - IH HF Eb Hp. revert dom bs HF Eb Hp.
      induction IH as [|a0 as0 Pa Pas IHas]; intros dom0 bs HF0 Eb Hp.
      + cbn in Eb. injection Eb as <-. destruct Hp.
      + inversion HF0 as [|? dd ? ds Hu Hus]; subst.
        cbn [tho_tgo] in Eb.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eb) as [b [Eu Eb1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eb1) as [bs' [Eus Eb2]].
        injection Eb2 as <-.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
        * destruct (Pa _ _ Hu Eu p Hp) as [H1|H1];
            [left; apply in_or_app; left; exact H1|right; exact H1].
        * destruct (IHas _ _ Hus Eus Hp) as [H1|H1];
            [left; apply in_or_app; right; exact H1|right; exact H1].
    - intros a arg IH srt u' H E. inversion H; subst.
      match goal with H8 : maps_to _ a _ |- _ => rename H8 into HMa end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      assert (HMa' : maps_to (sch_atts (map_src M)) a (en, ty))
        by (rewrite <- Esch; exact HMa).
      cbn [delta_translate] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [img [Ei E1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [a' [Ea E2]].
      injection E2 as <-.
      intros p Hp. apply tho_subst_objs in Hp. destruct Hp as [Hp|Hp].
      + destruct (IH _ _ Ha Ea p Hp) as [H1|H1]; [left; exact H1|right; exact H1].
      + right. rewrite Proofs.sort_with_check_agree.swc_sch_lift_objs in Hp.
        pose proof HM as (_ & _ & _ & _ & _ & Hatt & _).
        destruct (Hatt a img (tho_img_in a img Ei)) as (en' & ty' & HMa2 & Hen & Hs).
        pose proof (maps_to_fun _ _ _ _ HMa' HMa2) as Eq. injection Eq as <- <-.
        pose proof (Proofs.dpf_l_sort_a.dls_tr_sort java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
          Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HT Hts HM HR HA HD
          arg _ a' Ha Ea) as Ha'.
        cbn [Proofs.dpf_l_sort_a.dls_smap] in Ha'. unfold map_en_img in Ha'.
        rewrite (maps_to_lookup En1_eq_dec _ _ _ Hen) in Ha'.
        destruct (tho_yrow _ _ Ha') as (x & Hx).
        pose proof (tho_drow a en ty img x HMa' Ei Hx) as Hr.
        pose proof (proj2 (tho_nobjs obj_test _ _ _ _ _ Hs) p Hp) as Hn.
        assert (Hat : In (a, ty) (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)).
        { unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
          split; [reflexivity|]. apply filter_In.
          split; [exact (tns_maps_first Att1_eq_dec _ _ _ HMa')|]. cbn [fst snd].
          destruct (En1_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_back V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec M YT YA DO (en, x) en a ty img p
          HD Hr Hat Ei Hn) as (ie & Hie & Hpie).
        unfold Proofs.map_trans_respects_tables.col_objs. apply in_flat_map.
        exists (inst_eq_to_col ie). split.
        * unfold inst_collage, sch_collage. cbn [col_eqs].
          repeat rewrite in_app_iff. right. apply in_map. exact Hie.
        * exact Hpie.
    - intros k arg IH srt u' H E. inversion H; subst.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      cbn [delta_translate] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [img [Ei E1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [a' [Ea E2]].
      injection E2 as <-.
      intros p Hp. rewrite tho_fold_objs in Hp.
      destruct (IH _ _ Ha Ea p Hp) as [H1|H1]; [left; exact H1|right; exact H1].
    - intros r srt u' H E. cbn [delta_translate] in E.
      apply Proofs.delta_inst_valid.dl_of_option_ok in E.
      intros p Hp. rewrite (tho_repr_objs _ _ E) in Hp. destruct Hp.
    - intros y srt u' H E.
      destruct y as [e0|[x a]]; [destruct e0|].
      cbn [delta_translate delta_reprT] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [r0 [Er E1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Er.
      injection E1 as <-.
      intros p Hp. cbn [term_objs] in Hp. rewrite (tho_repr_objs _ _ Er) in Hp.
      destruct Hp.
    - intros o ty srt u' H E. cbn [delta_translate] in E. injection E as <-.
      intros p Hp. left. exact Hp.
  Qed.

  Local Abbreviation dyv := (Spec.delta_pres_decider_faithful.dpf_y_values
       java_tys obj_test Ty_eq_dec M t).

  (* An external value on an equation of y(t)'s collage is one of
     dpf_y_values. *)
  Lemma tho_yc_vals p :
    In p (Proofs.sort_with_check_agree.swc_eq_objs (col_eqs Yc)) -> In p dyv.
  Proof.
    intro Hp.
    assert (HI : inst_wf java_tys obj_test YP).
    { split; [|split; [|split; [|split]]].
      - intros k v1 v2 [E1|[]] [E2|[]].
        injection E1 as _ <-. injection E2 as _ <-. reflexivity.
      - intros k v1 v2 [].
      - intros g en [E|[]]. injection E as _ <-.
        exact (proj1 (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
                 En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT HR)).
      - intros k ty [].
      - intros e []. }
    destruct (Proofs.sort_with_check_agree.swc_inst_objs java_tys obj_test YP p HT HI Hp)
      as (c & Hc & Hok & Hd).
    unfold Spec.delta_pres_decider_faithful.dpf_y_values,
      Spec.pi_universal.pu_term_values.
    apply filter_In. split.
    - unfold Proofs.sort_with_check_agree.swc_eq_objs in Hp.
      apply in_flat_map in Hp. destruct Hp as (q & Hq & Hpq).
      apply in_flat_map. apply in_app_or in Hpq. destruct Hpq as [H1|H1];
        [exists (ceq_lhs q)|exists (ceq_rhs q)]; (split; [|exact H1]);
        apply in_flat_map; exists q; (split; [exact Hq|cbn; auto]).
    - destruct p as [o ty]. unfold Spec.pi_universal.pu_obj_accepted.
      cbn [fst snd] in *.
      destruct (mem_dec Ty_eq_dec ty _) eqn:Em;
        [|apply mem_false in Em; exfalso; apply Em; exact Hd].
      rewrite (maps_to_lookup Ty_eq_dec _ _ _ Hc), Hok. reflexivity.
  Qed.

  Variables g s : tm1.
  Variables g' s' : tm2.
  Hypothesis Hq : Spec.dpf_l_transfer.dlt_qok_D V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec DO g s.
  Hypothesis Hg : tr g = dl_ok g'.
  Hypothesis Hs : tr s = dl_ok s'.

  Local Abbreviation js := (Spec.dpf_l_transfer.dlt_js java_tys obj_test
                              Ty_eq_dec M t g' s').
  Local Abbreviation LD := (dyv
     ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (sig_sorts (col_sig (inst_collage (dlo_pres DO)))) [g; s]).

  Lemma tho_main p :
    In p (Proofs.sort_with_check_agree.swc_eq_objs (col_eqs (pi_declare Yc js))) ->
    In p (cobjs (pi_dec_collage (dlo_pres DO) LD)).
  Proof.
    destruct (Proofs.dpf_l_sort_a.dls_D_facts V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      M YT YA DO HD) as (Esch & _ & _).
    intro Hp. apply Proofs.sort_with_check_agree.swc_declare_objs in Hp.
    destruct Hp as [Hp|Hp].
    - apply tho_yc_vals in Hp. destruct p as [o ty].
      apply (Proofs.delta_pres_obs_eqs.dpo_decl_objs _ _ (o, ty)).
      apply in_or_app. left. exact Hp.
    - unfold Spec.dpf_l_transfer.dlt_js, Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. destruct Hp as [Hp Hacc].
      destruct Hq as (_ & sg & Eg & Es).
      unfold Spec.base_decide_sound.sort_of in Eg, Es.
      change (Spec.base_decide_free.kb_syms
                (Spec.base_saturate_correct.col_theory (inst_collage (dlo_pres DO))))
        with (kb_syms_of (inst_collage (dlo_pres DO))) in Eg, Es.
      pose proof (Proofs.sort_with_check_agree.swc_kb_sound obj_test V_eq_dec Ty_eq_dec
                    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
                    (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec _ _
                    (Proofs.dpf_l_sort_a.dls_tblD java_tys obj_test V_eq_dec Ty_eq_dec
                       Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                       Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
                       HS HT Hts HM HR HA HD)) as Snd.
      assert (ES : col_sig (inst_collage (dlo_pres DO)) = col_sig Yc).
      { cbn [col_sig inst_collage sch_collage repr_pres inst_sch].
        rewrite Esch, Hts. reflexivity. }
      assert (K : forall u u', In u [g; s] -> tr u = dl_ok u' ->
                    (exists su, has_sort obj_test DD [] [] u su) ->
                    In p (term_objs u') -> In p (cobjs (pi_dec_collage (dlo_pres DO) LD))).
      { intros u u' Hu Eu (su & Hsu) Hpu.
        destruct (tho_tr u su u' Hsu Eu p Hpu) as [H1|H1].
        - destruct p as [o ty].
          apply (Proofs.delta_pres_obs_eqs.dpo_decl_objs _ _ (o, ty)).
          apply in_or_app. right. unfold Spec.pi_universal.pu_term_values.
          apply filter_In. split.
          + apply in_flat_map. exists u. split; [exact Hu|exact H1].
          + rewrite ES. exact Hacc.
        - apply tho_pdc_objs. exact H1. }
      cbn [flat_map] in Hp. rewrite app_nil_r in Hp. apply in_app_or in Hp.
      destruct Hp as [Hp|Hp].
      + apply (K g g'); [left; reflexivity|exact Hg|exists (Spec.sort_with_check_agree.sws_sort sg); exact (Snd g sg Eg)|exact Hp].
      + apply (K s s'); [right; left; reflexivity|exact Hs|exists (Spec.sort_with_check_agree.sws_sort sg); exact (Snd s sg Es)|exact Hp].
  Qed.

  Lemma tho_obj o ty :
    In (o, ty) (Proofs.sort_with_check_agree.swc_eq_objs (col_eqs (pi_declare Yc js))) ->
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (kb_syms_of (pi_dec_collage (dlo_pres DO) LD)) [] (t_obj o ty) = Some (inl ty).
  Proof.
    intro H. apply Proofs.map_trans_respects_tables.ksort_obj_intro.
    exact (Proofs.map_trans_respects_tables.lk_obj_in _ _ _ (tho_main _ H)).
  Qed.
End Obj.
