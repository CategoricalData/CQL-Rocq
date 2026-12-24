(* Helper lemmas for piece dpf-l-sort.
   Translation side: delta_translate sends a term of sort s in D's
   declarations (empty contexts) to a term of sort dls_smap s in y(t)'s
   declarations. Used by Proofs/dpf_l_sort.v. Prefix dls_. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.base_typeside_check Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.delta_inst Spec.pi_repr Spec.pi_inst.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.talg_nf_sorts.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.pi_universal Spec.sort_with_check_agree.
From CqlCoq Require Proofs.delta_inst_valid Proofs.delta_ynames_distinct
  Proofs.pi_repr Proofs.delta_pres_obs_eqs Proofs.talg_gens_exact
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of
  Proofs.delta_pres_shift_eqs_gap_vals.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma dls_nobjs_sub {V Ty Sym Fk Att Gen Sk Obj : Type}
    (u : term V Ty Sym Fk Att Gen Sk Obj) :
  forall p, In p (Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs u) ->
            In p (Spec.base_collage.term_objs u).
Proof.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    (fun u => forall p, In p (Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs u) ->
            In p (Spec.base_collage.term_objs u)) _ _ _ _ _ _ _ u); clear u.
  - intros x p [].
  - intros f args IH p Hp. cbn [Proofs.delta_pres_shift_eqs_gap_vals.dgv_nobjs] in Hp.
    cbn [Spec.base_collage.term_objs].
    apply in_flat_map in Hp. destruct Hp as (a & Ha & Hpa).
    apply in_flat_map. exists a. split; [exact Ha|].
    rewrite Forall_forall in IH. exact (IH a Ha p Hpa).
  - intros a arg _ p [].
  - intros k arg _ p [].
  - intros g p [].
  - intros k p [].
  - intros o ty p Hp. exact Hp.
Qed.

Lemma dls_pi_declare_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.pi_inst.pi_declare C [] = C.
Proof.
  destruct C. unfold Spec.pi_inst.pi_declare. cbn [map Spec.base_collage.col_eqs
    Spec.base_collage.col_sig Spec.base_collage.col_ens Spec.base_collage.col_atts
    Spec.base_collage.col_fks Spec.base_collage.col_gens Spec.base_collage.col_sks].
  rewrite app_nil_r. reflexivity.
Qed.

Section Tr.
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

  (* ---------------------------------------------------------------- *)
  (* D's presentation.                                                 *)
  (* ---------------------------------------------------------------- *)

  Lemma dls_D_facts :
    inst_sch (dlo_pres DO) = map_src M
    /\ inst_gens (dlo_pres DO) = dlo_rows DO
    /\ inst_sks (dlo_pres DO) = talg_sks YA.
  Proof.
    pose proof HD as H.
    unfold delta_inst, dl_bind in H.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection H as H. rewrite <- H. cbn [dlo_pres dlo_rows inst_sch inst_gens inst_sks].
    split; [reflexivity|split; reflexivity].
  Qed.

  Lemma dls_DD_sig : td_sig DD = ts_sig (sch_ts (map_dst M)).
  Proof.
    destruct dls_D_facts as (E & _ & _). cbn [ic_decls td_sig]. rewrite E, Hts.
    reflexivity.
  Qed.
  Lemma dls_DD_sig_src : td_sig DD = ts_sig (sch_ts (map_src M)).
  Proof.
    destruct dls_D_facts as (E & _ & _). cbn [ic_decls td_sig]. rewrite E. reflexivity.
  Qed.
  Lemma dls_DD_atts : td_atts DD = sch_atts (map_src M).
  Proof. destruct dls_D_facts as (E & _ & _). cbn [ic_decls td_atts]. rewrite E. reflexivity. Qed.
  Lemma dls_DD_fks : td_fks DD = sch_fks (map_src M).
  Proof. destruct dls_D_facts as (E & _ & _). cbn [ic_decls td_fks]. rewrite E. reflexivity. Qed.
  Lemma dls_DD_ens : td_ens DD = sch_ens (map_src M).
  Proof. destruct dls_D_facts as (E & _ & _). cbn [ic_decls td_ens]. rewrite E. reflexivity. Qed.
  Lemma dls_DD_gens : td_gens DD = dlo_rows DO.
  Proof. destruct dls_D_facts as (_ & E & _). cbn [ic_decls td_gens]. rewrite E. reflexivity. Qed.
  Lemma dls_DD_sks : td_sks DD = talg_sks YA.
  Proof. destruct dls_D_facts as (_ & _ & E). cbn [ic_decls td_sks]. rewrite E. reflexivity. Qed.

  (* ---------------------------------------------------------------- *)
  (* y(t)'s rows have their entity's sort.                             *)
  (* ---------------------------------------------------------------- *)

  Lemma dls_path (p : list Fk2) : forall (u : tm2) en e,
    has_sort obj_test YD [] [] u (s_en en) ->
    fk_path_end En2_eq_dec Fk2_eq_dec (map_dst M) en p = Some e ->
    has_sort obj_test YD [] [] (fk_path p u) (s_en e).
  Proof.
    unfold fk_path.
    induction p as [|k p IH]; intros u en e Hu Hp.
    - cbn in Hp. injection Hp as <-. exact Hu.
    - cbn [fk_path_end] in Hp.
      destruct (key_lookup Fk2_eq_dec k (sch_fks (map_dst M))) as [[src tgt]|] eqn:Ek;
        [|discriminate].
      destruct (En2_eq_dec src en) as [<-|_]; [|discriminate].
      cbn [fold_left].
      apply (IH _ tgt); [|exact Hp].
      apply hs_fk with (en1 := src).
      + apply (lk_some Fk2_eq_dec). rewrite <- tns_kl_al. exact Ek.
      + exact Hu.
      + destruct HT as (_ & _ & _ & _ & Hfks & _).
        exact (proj1 (Hfks k src tgt (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Ek))).
  Qed.

  Lemma dls_repr x e (u : tm2) :
    In (x, (e, u)) (sat_rows YT) -> has_sort obj_test YD [] [] u (s_en e).
  Proof.
    intro Hin.
    destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT
                x e u HR Hin) as (p & -> & Hp).
    apply (dls_path p _ t e); [|exact Hp].
    apply hs_gen.
    - exists [], []. split; [reflexivity|intros v []].
    - exact (proj1 (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
                      En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT HR)).
  Qed.

  Lemma dls_gen_sort x en2 (u : tm2) :
    In x (sat_en En2_eq_dec YT en2) -> sat_repr YT x = Some u ->
    has_sort obj_test YD [] [] u (s_en en2).
  Proof.
    intros Hx Hr. unfold sat_repr in Hr.
    destruct (key_lookup Nat.eq_dec x (sat_rows YT)) as [[e' u']|] eqn:Ek; [|discriminate].
    injection Hr as <-.
    pose proof (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Ek) as Hin.
    destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en En2_eq_dec YT en2 x Hx) as [tx Htx].
    pose proof (Proofs.delta_ynames_distinct.dyd_repr_nodup _ _ _ _ _ _ _ _ _ HR) as ND.
    pose proof (Proofs.delta_ynames_distinct.dyd_map_fst_inj _ ND _ _ Hin Htx eq_refl) as E.
    injection E as E1 E2. subst e'.
    exact (dls_repr x en2 u' Hin).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Substitution into M's terms.                                      *)
  (* ---------------------------------------------------------------- *)

  Lemma dls_subst (v : V) (e : En2) (w : tm2)
      (Hw : has_sort obj_test YD [] [] w (s_en e)) :
    forall (s : sch_term V Ty Sym Fk2 Att2 Obj) srt,
    has_sort obj_test (sch_decls java_tys (map_dst M)) [] [(v, e)] s srt ->
    has_sort obj_test YD [] []
      (subst1 V_eq_dec v w (col_sch_lift (Gen := unit) (Sk := Empty_set) s)) srt.
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun s => forall srt,
         has_sort obj_test (sch_decls java_tys (map_dst M)) [] [(v, e)] s srt ->
         has_sort obj_test YD [] []
           (subst1 V_eq_dec v w (col_sch_lift (Gen := unit) (Sk := Empty_set) s)) srt)
      _ _ _ _ _ _ _).
    - intros y srt H. inversion H; subst.
      + exfalso. eapply tns_maps_nil. eassumption.
      + match goal with HM0 : maps_to [(v, e)] y _ |- _ =>
          destruct (Proofs.delta_pres_obs_eqs.dpo_maps_single _ _ _ _ HM0) as [-> ->] end.
        cbn [col_sch_lift subst1].
        destruct (V_eq_dec v v) as [_|N]; [exact Hw|contradiction N; reflexivity].
    - intros f args IH srt H. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HMf end.
      match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HDc end.
      cbn [col_sch_lift subst1].
      apply hs_sym with (dom := dom); [exact HMf| |exact HDc].
      clear H HMf HDc. revert dom HF.
      induction IH as [|u us Pu Pus IHus]; intros dom0 HF0.
      + inversion HF0; subst. constructor.
      + inversion HF0 as [|? dd ? ds Hu Hus]; subst.
        cbn [map]. constructor; [exact (Pu _ Hu)|exact (IHus ds Hus)].
    - intros a arg IH srt H. inversion H; subst.
      match goal with H8 : maps_to _ a _ |- _ => rename H8 into HMa end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      match goal with H6 : sort_declared _ (s_ty _) |- _ => rename H6 into HDc end.
      cbn [col_sch_lift subst1].
      eapply hs_att; [exact HMa|exact (IH _ Ha)|exact HDc].
    - intros k arg IH srt H. inversion H; subst.
      match goal with H8 : maps_to _ k _ |- _ => rename H8 into HMk end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      match goal with H6 : sort_declared _ (s_en _) |- _ => rename H6 into HDc end.
      cbn [col_sch_lift subst1].
      eapply hs_fk; [exact HMk|exact (IH _ Ha)|exact HDc].
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty srt H. inversion H; subst.
      cbn [col_sch_lift subst1].
      eapply hs_obj; eassumption.
  Qed.

  Lemma dls_fk_subst (v : V) (w : tm2) (p : list Fk2) :
    forall (u : sch_term V Ty Sym Fk2 Att2 Obj),
    subst1 V_eq_dec v w (col_sch_lift (Gen := unit) (Sk := Empty_set) (fk_path_term p u))
    = fold_left (fun h k => t_fk k h) p
        (subst1 V_eq_dec v w (col_sch_lift (Gen := unit) (Sk := Empty_set) u)).
  Proof.
    induction p as [|k p IH]; intro u; [reflexivity|].
    cbn [fk_path_term fold_left]. rewrite IH. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The translation.                                                  *)
  (* ---------------------------------------------------------------- *)

  Definition dls_smap (s : sort Ty En1) : sort Ty En2 :=
    match s with
    | s_ty ty => s_ty ty
    | s_en en =>
        match map_en_img En1_eq_dec M en with
        | Some e2 => s_en e2
        | None => s_en t
        end
    end.

  Definition dls_tgo : list tm1 -> run (list tm2) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (tr u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma dls_tr_sym f args :
    tr (t_sym f args) = dl_bind (dls_tgo args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma dls_img_in a img :
    map_att_img Att1_eq_dec M a = Some img -> In (a, img) (map_atts M).
  Proof.
    intro E. unfold map_att_img in E.
    exact (maps_to_in _ _ _ (lk_some _ _ _ _ E)).
  Qed.

  Lemma dls_fimg_in k img :
    map_fk_img Fk1_eq_dec M k = Some img -> In (k, img) (map_fks M).
  Proof.
    intro E. unfold map_fk_img in E.
    exact (maps_to_in _ _ _ (lk_some _ _ _ _ E)).
  Qed.

  Lemma dls_tr_sort (g : tm1) : forall s g',
    has_sort obj_test DD [] [] g s -> tr g = dl_ok g' ->
    has_sort obj_test YD [] [] g' (dls_smap s).
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 (delta_row En1)
      (talg_gen Empty_set Att2) Obj
      (fun g => forall s g', has_sort obj_test DD [] [] g s -> tr g = dl_ok g' ->
         has_sort obj_test YD [] [] g' (dls_smap s))
      _ _ _ _ _ _ _ g).
    - intros x s g' H. inversion H; subst; exfalso; eapply tns_maps_nil; eassumption.
    - intros f args IH s g' H E. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HMf end.
      match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HDc end.
      rewrite dls_tr_sym in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [bs [Eb E1]].
      injection E1 as <-. cbn [dls_smap].
      apply hs_sym with (dom := dom).
      + rewrite dls_DD_sig in HMf. exact HMf.
      + clear H E HMf HDc. revert dom bs HF Eb.
        induction IH as [|u us Pu Pus IHus]; intros dom0 bs HF0 Eb.
        * inversion HF0; subst. cbn in Eb. injection Eb as <-. constructor.
        * inversion HF0 as [|? dd ? ds Hu Hus]; subst.
          cbn [dls_tgo] in Eb.
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eb) as [u' [Eu Eb1]].
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eb1) as [us' [Eus Eb2]].
          injection Eb2 as <-.
          constructor; [exact (Pu _ _ Hu Eu)|exact (IHus _ _ Hus Eus)].
      + unfold sort_declared in HDc |- *. rewrite dls_DD_sig in HDc. exact HDc.
    - intros a arg IH s g' H E. inversion H; subst.
      match goal with H8 : maps_to _ a _ |- _ => rename H8 into HMa end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      rewrite dls_DD_atts in HMa.
      cbn [delta_translate] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [img [Ei E1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [a' [Ea E2]].
      injection E2 as <-.
      destruct HM as (_ & _ & _ & _ & _ & Hatt & _).
      destruct (Hatt a img (dls_img_in a img Ei)) as (en' & ty' & HMa' & Hen & Hs).
      pose proof (maps_to_fun _ _ _ _ HMa HMa') as Eq. injection Eq as <- <-.
      pose proof (IH _ _ Ha Ea) as IHa. cbn [dls_smap] in IHa |- *.
      unfold map_en_img in IHa; rewrite (maps_to_lookup En1_eq_dec _ _ _ Hen) in IHa.
      exact (dls_subst _ _ _ IHa _ _ Hs).
    - intros k arg IH s g' H E. inversion H; subst.
      match goal with H8 : maps_to _ k _ |- _ => rename H8 into HMk end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      rewrite dls_DD_fks in HMk.
      cbn [delta_translate] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [img [Ei E1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [a' [Ea E2]].
      injection E2 as <-.
      destruct img as [st path]. cbn [snd].
      destruct HM as (_ & _ & _ & _ & Hfk & _).
      destruct (Hfk k st path (dls_fimg_in k _ Ei))
        as (s1 & t1 & t2 & HMk' & Hs1 & Ht1 & Hs).
      pose proof (maps_to_fun _ _ _ _ HMk HMk') as Eq. injection Eq as <- <-.
      pose proof (IH _ _ Ha Ea) as IHa. cbn [dls_smap] in IHa |- *.
      unfold map_en_img in IHa; rewrite (maps_to_lookup En1_eq_dec _ _ _ Hs1) in IHa.
      unfold map_en_img; rewrite (maps_to_lookup En1_eq_dec _ _ _ Ht1).
      pose proof (dls_subst _ _ _ IHa _ _ Hs) as G.
      rewrite dls_fk_subst in G. cbn [col_sch_lift subst1] in G.
      destruct (V_eq_dec fk_var fk_var) as [_|N]; [exact G|contradiction N; reflexivity].
    - intros r s g' H E. inversion H; subst.
      match goal with H8 : maps_to _ r _ |- _ => rename H8 into HMg end.
      rewrite dls_DD_gens in HMg.
      destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                         _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                         r _ HD) (maps_to_in _ _ _ HMg))
        as (_ & en2 & x & Een & Hx & ->).
      cbn [delta_translate snd] in E.
      apply Proofs.delta_inst_valid.dl_of_option_ok in E.
      cbn [dls_smap]. rewrite Een.
      exact (dls_gen_sort x en2 g' Hx E).
    - intros y s g' H E. inversion H; subst.
      match goal with H8 : maps_to _ y _ |- _ => rename H8 into HMs end.
      rewrite dls_DD_sks in HMs.
      destruct y as [e0|[x a]]; [destruct e0|].
      cbn [delta_translate delta_reprT] in E.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [r0 [Er E1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Er.
      injection E1 as <-.
      pose proof (proj1 (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA)
                    _ _ (maps_to_in _ _ _ HMs)) as Hdecl.
      cbn in Hdecl. destruct Hdecl as (en & Hen & Hx & _ & Hk).
      cbn [dls_smap].
      apply hs_att with (en := en).
      + apply (lk_some Att2_eq_dec). rewrite <- tns_kl_al. exact Hk.
      + exact (dls_gen_sort x en r0 Hx Er).
      + destruct HT as (_ & _ & _ & Hatts & _).
        exact (proj1 (Hatts a en _ (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk))).
    - intros o ty s g' H E. inversion H; subst.
      cbn [delta_translate] in E. injection E as <-.
      cbn [dls_smap].
      match goal with H8 : maps_to _ ty ?c |- _ => apply hs_obj with (c := c); [exact H8| |] end.
      + assumption.
      + match goal with H6 : sort_declared _ (s_ty _) |- _ => rename H6 into HDc end.
        unfold sort_declared in HDc |- *. rewrite dls_DD_sig in HDc. exact HDc.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* D's symbol table is sound for D's declarations.                   *)
  (* ---------------------------------------------------------------- *)

  Lemma dls_tblD :
    Proofs.sort_with_check_agree.swc_tbl_ok obj_test Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
      Obj_eq_dec (kb_syms_of (inst_collage (dlo_pres DO))) DD.
  Proof.
    destruct dls_D_facts as (Esch & Egen & Esk).
    assert (Esig : col_sig (inst_collage (dlo_pres DO)) = ts_sig (sch_ts (map_src M)))
      by (rewrite <- Esch; reflexivity).
    assert (Eatts : col_atts (inst_collage (dlo_pres DO)) = sch_atts (map_src M))
      by (rewrite <- Esch; reflexivity).
    assert (Efks : col_fks (inst_collage (dlo_pres DO)) = sch_fks (map_src M))
      by (rewrite <- Esch; reflexivity).
    assert (Egens : col_gens (inst_collage (dlo_pres DO)) = dlo_rows DO)
      by (rewrite <- Egen; reflexivity).
    assert (Esks : col_sks (inst_collage (dlo_pres DO)) = talg_sks YA)
      by (rewrite <- Esk; reflexivity).
    pose proof HS as (((_ & Hsig) & _) & _ & _ & Hatts & Hfks & _).
    split; [|split; [|split; [|split; [|split]]]].
    - intros f e E. rewrite Proofs.sort_with_check_agree.swc_lk_sym, Esig in E.
      destruct (Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f _) as [[dom cod]|] eqn:E2;
        [|discriminate E].
      injection E as <-. apply Proofs.sort_with_check_agree.swc_sig_lookup_maps in E2.
      exists dom, cod. rewrite dls_DD_sig_src. split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hsig f dom cod (maps_to_in _ _ _ E2))).
    - intros a e E. rewrite Proofs.sort_with_check_agree.swc_lk_att, Eatts in E.
      destruct (assoc_lookup Att1_eq_dec a _) as [[en ty]|] eqn:E2; [|discriminate E].
      injection E as <-. apply (lk_some Att1_eq_dec) in E2.
      exists en, ty. rewrite dls_DD_atts, dls_DD_sig_src.
      split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hatts a en ty (maps_to_in _ _ _ E2))).
    - intros k e E. rewrite Proofs.sort_with_check_agree.swc_lk_fk, Efks in E.
      destruct (assoc_lookup Fk1_eq_dec k _) as [[en1 en2]|] eqn:E2; [|discriminate E].
      injection E as <-. apply (lk_some Fk1_eq_dec) in E2.
      exists en1, en2. rewrite dls_DD_fks, dls_DD_ens.
      split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hfks k en1 en2 (maps_to_in _ _ _ E2))).
    - intros g e E. rewrite Proofs.sort_with_check_agree.swc_lk_gen, Egens in E.
      destruct (assoc_lookup (pi_row_eq_dec En1_eq_dec) g _) as [en|] eqn:E2;
        [|discriminate E].
      injection E as <-. apply (lk_some (pi_row_eq_dec En1_eq_dec)) in E2.
      exists en. rewrite dls_DD_gens, dls_DD_ens.
      split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                         _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                         g _ HD) (maps_to_in _ _ _ E2))).
    - intros k e E. rewrite Proofs.sort_with_check_agree.swc_lk_sk, Esks in E.
      destruct (assoc_lookup (pi_ygen_eq_dec Att2_eq_dec) k _) as [ty|] eqn:E2;
        [|discriminate E].
      injection E as <-. apply (lk_some (pi_ygen_eq_dec Att2_eq_dec)) in E2.
      exists ty. rewrite dls_DD_sks, dls_DD_sig_src.
      split; [exact E2|]. split; [reflexivity|].
      pose proof (proj1 (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA)
                    _ _ (maps_to_in _ _ _ E2)) as Hdecl.
      destruct k as [e0|[x a]]; [destruct e0|].
      cbn in Hdecl. destruct Hdecl as (en & Hen & Hx & _ & Hk).
      destruct HT as (_ & _ & _ & Hatts2 & _).
      rewrite Hts.
      exact (proj1 (Hatts2 a en _ (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk))).
    - intros o ty e E. apply Proofs.sort_with_check_agree.swc_lk_obj in E.
      destruct E as [-> Hin]. split; [reflexivity|].
      rewrite dls_DD_sig_src. cbn [ic_decls td_java_tys].
      apply in_flat_map in Hin. destruct Hin as (q & Hq & Hp).
      unfold inst_collage, sch_collage in Hq. cbv zeta in Hq.
      cbn [col_eqs] in Hq. rewrite Esch in Hq.
      repeat rewrite in_app_iff in Hq.
      pose proof HS as ((_ & Htse) & _ & _ & _ & _ & Hse).
      destruct Hq as [[Hq|Hq]|Hq]; apply in_map_iff in Hq; destruct Hq as (e & <- & He).
      + destruct (Hse e He) as (_ & s & Hl & Hr).
        unfold sch_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
        rewrite !Proofs.sort_with_check_agree.swc_sch_lift_objs in Hp.
        apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        * exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hl (o, ty) Hp).
        * exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hr (o, ty) Hp).
      + destruct (Htse e He) as (_ & _ & ty1 & Hl & Hr).
        unfold ts_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
        rewrite !Proofs.sort_with_check_agree.swc_ts_lift_objs in Hp.
        apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        * exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hl (o, ty) Hp).
        * exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hr (o, ty) Hp).
      + unfold inst_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_cls
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD He Hp)
          as [(l & r & Hlr & Hplr) | (r & en & att & ty0 & img & Hr & Hat & Hi & Hpn)].
        * destruct (Proofs.delta_pres_obs_eqs.dpo_ty java_tys obj_test V_eq_dec Ty_eq_dec
                      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t
                      YT YA HT HR HA l r Hlr) as [ty1 [Hl Hr]].
          rewrite Hts.
          apply in_app_iff in Hplr. destruct Hplr as [Hp1|Hp1].
          -- exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hl (o, ty) Hp1).
          -- exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hr (o, ty) Hp1).
        * destruct HM as (_ & _ & _ & _ & _ & Hatt & _).
          destruct (Hatt att img (dls_img_in att img Hi)) as (en' & ty' & _ & _ & Hs).
          rewrite Hts.
          exact (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hs (o, ty)
                   (dls_nobjs_sub _ _ Hpn)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The main lemma.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma dls_main (g s : tm1) (g' s' : tm2) :
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
      (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage (dlo_pres DO))) nil g s ->
    tr g = dl_ok g' -> tr s = dl_ok s' ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_declare (inst_collage YP)
            (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (col_sig (inst_collage YP))) [g'; s'])))
      nil g' s'.
  Proof.
    intros (_ & sg & Eg & Es) Hg Hs.
    unfold Spec.base_decide_sound.sort_of in Eg, Es.
    change (Spec.base_decide_free.kb_syms
              (Spec.base_saturate_correct.col_theory (inst_collage (dlo_pres DO))))
      with (kb_syms_of (inst_collage (dlo_pres DO))) in Eg, Es.
    pose proof (Proofs.sort_with_check_agree.swc_kb_sound obj_test V_eq_dec Ty_eq_dec
                  En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
                  (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec _ _ dls_tblD) as Snd.
    pose proof (dls_tr_sort g _ g' (Snd g sg Eg) Hg) as Hg2.
    pose proof (dls_tr_sort s _ s' (Snd s sg Es) Hs) as Hs2.
    set (J := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (col_sig (inst_collage YP))) [g'; s']).
    assert (EC : Spec.pi_inst.pi_declare (inst_collage YP) J
                 = Spec.pi_inst.pi_dec_collage YP J).
    { destruct J as [|j J']; [apply dls_pi_declare_nil|reflexivity]. }
    rewrite EC.
    assert (Hincl : forall u, In u [g'; s'] -> forall srt,
               has_sort obj_test YD [] [] u srt ->
               incl (Spec.base_collage.term_objs u) J).
    { intros u Hu srt Hsu [o ty] Hp. subst J.
      unfold Spec.pi_universal.pu_term_values. apply filter_In. split.
      + apply in_flat_map. exists u. split; [exact Hu|exact Hp].
      + destruct (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ u _ Hsu (o, ty) Hp)
          as (c & Hc & Hok & Hd).
        unfold Spec.pi_universal.pu_obj_accepted. simpl in Hc, Hok, Hd |- *.
        destruct (mem_dec Ty_eq_dec ty _) eqn:Em;
          [|apply mem_false in Em; contradiction].
        rewrite (maps_to_lookup Ty_eq_dec _ _ _ Hc), Hok.
        reflexivity. }
    split.
    - intros x srt [].
    - exists (Proofs.check_sort_to_sort_of.csso_osw (dls_smap (Spec.sort_with_check_agree.sws_sort sg))).
      unfold Spec.base_decide_sound.sort_of.
      change (Spec.base_decide_free.kb_syms
                (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage YP J)))
        with (kb_syms_of (Spec.pi_inst.pi_dec_collage YP J)).
      split.
      + apply (Proofs.check_sort_to_sort_of.csso_complete obj_test V_eq_dec Ty_eq_dec
                 En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec
                 empty_set_eq_dec Obj_eq_dec _ YD J).
        * apply Proofs.check_sort_to_sort_of.csso_tbl_inst.
        * exact Hg2.
        * exact (Hincl g' (or_introl eq_refl) _ Hg2).
      + apply (Proofs.check_sort_to_sort_of.csso_complete obj_test V_eq_dec Ty_eq_dec
                 En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec
                 empty_set_eq_dec Obj_eq_dec _ YD J).
        * apply Proofs.check_sort_to_sort_of.csso_tbl_inst.
        * exact Hs2.
        * exact (Hincl s' (or_intror (or_introl eq_refl)) _ Hs2).
  Qed.
End Tr.
