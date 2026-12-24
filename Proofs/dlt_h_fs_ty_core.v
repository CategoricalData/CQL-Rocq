(* dlt-h-fs-ty helper: the core readback
   induction over closed D-terms, in D's own collage theory. *)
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
  Spec.base_decide_free Spec.pi_universal Spec.sort_with_check_agree
  Spec.dlt_model Spec.delta_inst_valid.
From CqlCoq Require Proofs.base_saturate_correct Proofs.base_decide_sound Proofs.delta_inst_valid Proofs.delta_ynames_distinct
  Proofs.pi_repr Proofs.delta_pres_obs_eqs Proofs.talg_gens_exact
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of
  Proofs.dpf_l_sort_a Proofs.delta_pres_shift_eqs_gap_eqs
  Proofs.dlt_h_fs_ty_read Proofs.dlt_h_fs_ty_en Proofs.map_trans_respects_tables
  Proofs.base_talg Proofs.base_saturate_roundtrip Proofs.sigma_types_iff_base.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma core_sort_en_decl {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls) c1 c2 (u : term V Ty Sym Fk Att Gen Sk Obj) en :
  has_sort obj_test D c1 c2 u (s_en en) -> In en (td_ens D).
Proof. intro H. inversion H; subst; assumption. Qed.

Lemma core_only_var {V Ty En Sym Fk Att Obj Cls : Type}
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (obj_test : Cls -> Obj -> obj_verdict)
      (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls) (y : V) (e : En) :
  forall (b : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) s,
    has_sort obj_test D [] [(y, e)] b s ->
    Spec.delta_inst_valid.only_var V_eq_dec y b = true.
Proof.
  intro b.
  apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
           (fun b => forall s, has_sort obj_test D [] [(y, e)] b s ->
                       Spec.delta_inst_valid.only_var V_eq_dec y b = true)).
  - intros x s H. inversion H; subst.
    + exfalso. eapply Proofs.sigma_types_iff_base.maps_to_nil. eassumption.
    + match goal with Hm : maps_to [(y, e)] x _ |- _ =>
        rewrite (Proofs.sigma_types_iff_base.maps_to_single y e x _ Hm) end.
      cbn. destruct (V_eq_dec y y); congruence.
  - intros f args IH s H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    match goal with H2 : Forall2 _ args ?d |- _ => clear -IH H2; revert d H2 end.
    induction IH as [|a l Ha Hl IHl]; intros dm HF2; [reflexivity|].
    inversion HF2; subst. cbn [forallb]. apply andb_true_intro.
    split; [eapply Ha; eassumption|eapply IHl; eassumption].
  - intros a arg IH s H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    eapply IH. eassumption.
  - intros k arg IH s H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    eapply IH. eassumption.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty s H. reflexivity.
Qed.

Section Core.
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
  Local Abbreviation tr :=
    (delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec M YT).
  Local Abbreviation SYMS := (kb_syms_of (inst_collage (dlo_pres DO))).
  Local Abbreviation KS :=
    (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
       SYMS []).
  Local Abbreviation NF := (talg_nf Fk2_eq_dec pi_unit_eq_dec YT).

  Lemma core_sat : saturate_inst En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel YP
                   = run_ok YT.
  Proof.
    exact (proj2 (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
                      En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT HR)).
  Qed.

  Lemma core_snd (u : tm1) s : KS u = Some s ->
    has_sort obj_test DD [] [] u (Spec.sort_with_check_agree.sws_sort s).
  Proof.
    exact (Proofs.sort_with_check_agree.swc_kb_sound obj_test V_eq_dec Ty_eq_dec
                  En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
                  (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec _ _
                  (Proofs.dpf_l_sort_a.dls_tblD java_tys obj_test V_eq_dec Ty_eq_dec
                     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HS HT Hts HM HR HA HD)
                  u s).
  Qed.

  Lemma core_row_of (u : tm1) en u' x :
    KS u = Some (inr en) -> tr u = dl_ok u' -> NF u' = Some x ->
    In ((en, x), en) (dlo_rows DO).
  Proof.
    intros Hk Ht Hn.
    pose proof (core_snd u _ Hk) as Hs. cbn in Hs.
    pose proof (Proofs.dpf_l_sort_a.dls_tr_sort java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HT Hts HM HR HA HD
                  u _ u' Hs Ht) as Hs2.
    pose proof (core_sort_en_decl _ _ _ _ _ _ Hs) as Hen.
    rewrite (Proofs.dpf_l_sort_a.dls_DD_ens java_tys V_eq_dec Ty_eq_dec
               Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec M YT YA DO HD) in Hen.
    pose proof HM as (_ & _ & _ & _ & _ & _ & Hk7 & _).
    destruct (has_key_lookup En1_eq_dec _ _ (Hk7 en Hen)) as [e2 Ee2].
    cbn [Proofs.dpf_l_sort_a.dls_smap] in Hs2.
    change (assoc_lookup En1_eq_dec en (map_ens M)) with (map_en_img En1_eq_dec M en) in Ee2.
    rewrite Ee2 in Hs2.
    destruct (tns_row_of_term java_tys obj_test En2_eq_dec Fk2_eq_dec pi_unit_eq_dec
                dY fuel YP YT core_sat u' e2 x Hs2 Hn) as [tx Htx].
    pose proof (tns_in_sat_en En2_eq_dec YT e2 x tx Htx) as Hx.
    apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (en, x) en HD)).
    split; [exact Hen|]. exists e2, x. split; [exact Ee2|split; [exact Hx|reflexivity]].
  Qed.

  Lemma core_DF : inst_sch (dlo_pres DO) = map_src M
    /\ inst_gens (dlo_pres DO) = dlo_rows DO
    /\ inst_sks (dlo_pres DO) = talg_sks YA.
  Proof.
    exact (Proofs.dpf_l_sort_a.dls_D_facts V_eq_dec Ty_eq_dec
               Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec M YT YA DO HD).
  Qed.

  Lemma core_gens : col_gens (inst_collage (dlo_pres DO)) = dlo_rows DO.
  Proof. destruct core_DF as (_ & E & _). rewrite <- E. reflexivity. Qed.

  Lemma core_rows_fst r en : In (r, en) (dlo_rows DO) -> fst r = en.
  Proof.
    intro H.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    r en HD) H) as (_ & e2 & x & _ & _ & ->).
    reflexivity.
  Qed.

  Lemma core_ks_gen r s : KS (t_gen r) = Some s ->
    exists en, s = inr en /\ In (r, en) (dlo_rows DO).
  Proof.
    intro H. cbn [Spec.base_decide_cong.kb_sort] in H.
    rewrite Proofs.sort_with_check_agree.swc_lk_gen in H.
    destruct (assoc_lookup (pi_row_eq_dec En1_eq_dec) r
                (col_gens (inst_collage (dlo_pres DO)))) as [en|] eqn:E;
      cbn in H; [|discriminate H].
    injection H as <-. exists en. split; [reflexivity|].
    rewrite core_gens in E. exact (maps_to_in _ _ _ (lk_some _ _ _ _ E)).
  Qed.

  Lemma core_ks_row en x : In ((en, x), en) (dlo_rows DO) ->
    KS (t_gen (en, x)) = Some (inr en).
  Proof.
    intro Hin. cbn [Spec.base_decide_cong.kb_sort].
    rewrite Proofs.sort_with_check_agree.swc_lk_gen, core_gens.
    destruct (has_key_lookup (pi_row_eq_dec En1_eq_dec) _ (en, x) (ex_intro _ en Hin))
      as [e' Ee']. rewrite Ee'. cbn.
    pose proof (core_rows_fst _ _ (maps_to_in _ _ _ (lk_some _ _ _ _ Ee'))) as F.
    cbn in F. subst e'. reflexivity.
  Qed.

  Lemma core_nf_path (p : list Fk2) : forall (a : tm2) x y,
    NF a = Some x -> Spec.delta_inst_valid.tables_path Fk2_eq_dec YT p x = Some y ->
    NF (fold_left (fun h k => t_fk k h) p a) = Some y.
  Proof.
    induction p as [|k p IH]; intros a x y Ha Hp; cbn in Hp |- *.
    - injection Hp as <-. exact Ha.
    - destruct (sat_fk Fk2_eq_dec YT k x) as [z|] eqn:Ez; [|discriminate Hp].
      apply (IH _ z y); [|exact Hp]. cbn. rewrite Ha. exact Ez.
  Qed.

  Lemma core_gen_case r s u' : KS (t_gen r) = Some s -> tr (t_gen r) = dl_ok u' ->
    exists en x, s = inr en /\ r = (en, x) /\ NF u' = Some x.
  Proof.
    intros Hk Ht. destruct (core_ks_gen r s Hk) as (en & -> & Hin).
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    r en HD) Hin) as (_ & e2 & x & _ & _ & ->).
    cbn [delta_translate snd] in Ht.
    apply Proofs.delta_inst_valid.dl_of_option_ok in Ht.
    exists en, x. split; [reflexivity|split; [reflexivity|]].
    exact (talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
             En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel YP YT x u' core_sat Ht).
  Qed.

  Local Abbreviation TH0 :=
    (Spec.base_saturate_correct.col_theory (inst_collage (dlo_pres DO))).
  Local Abbreviation PV0 :=
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec TH0 []).

  Lemma core_so (u : tm1) :
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec TH0 [] u = KS u.
  Proof. reflexivity. Qed.

  Lemma core_ws (a b : tm1) : PV0 a b -> exists s, KS a = Some s /\ KS b = Some s.
  Proof.
    intro H.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
                En1_eq_dec TH0 [] a b H) as (_ & s & Ha & Hb).
    exists s. split; assumption.
  Qed.

  Lemma core_eq_in (a b : tm1) :
    In (Build_inst_eq a b) (inst_eqs (dlo_pres DO)) -> In ([], a, b) (Spec.base_decide_free.kb_eqs TH0).
  Proof.
    intro Hin.
    cbn [Spec.base_saturate_correct.col_theory col_to_kb Spec.base_decide_free.kb_eqs]. apply in_map_iff.
    exists (Build_col_eq [] a b). split; [reflexivity|].
    cbn [inst_collage col_eqs]. apply in_or_app. right.
    apply in_map_iff. exists (Build_inst_eq a b). split; [reflexivity|exact Hin].
  Qed.

  Lemma core_srt (a b : Ty + En1) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec a b = true -> a = b.
  Proof.
    destruct a as [a|a], b as [b|b]; cbn; try discriminate;
      [destruct (Ty_eq_dec a b)|destruct (En1_eq_dec a b)]; congruence.
  Qed.

  Lemma core_tbl :
    Proofs.sort_with_check_agree.swc_tbl_ok obj_test Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
      Obj_eq_dec SYMS DD.
  Proof.
    exact (Proofs.dpf_l_sort_a.dls_tblD java_tys obj_test V_eq_dec Ty_eq_dec
                     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO HS HT Hts HM HR HA HD).
  Qed.

  Lemma core_fks_from k e1 e2 :
    key_lookup Fk1_eq_dec k (sch_fks (map_src M)) = Some (e1, e2) ->
    In (k, e2) (fks_from En1_eq_dec Fk1_eq_dec (map_src M) e1).
  Proof.
    intro H. apply Proofs.base_saturate_correct.key_first in H. unfold fks_from.
    apply in_map_iff.
    exists (k, (e1, e2)). split; [reflexivity|]. apply filter_In. split; [exact H|].
    cbn. destruct (En1_eq_dec e1 e1); [reflexivity|contradiction].
  Qed.

  Lemma core_ks_fk_cong k (a b : tm1) : KS a = KS b -> KS (t_fk k a) = KS (t_fk k b).
  Proof. intro H. cbn [Spec.base_decide_cong.kb_sort]. rewrite H. reflexivity. Qed.
  Lemma core_ks_att_cong k (a b : tm1) : KS a = KS b -> KS (t_att k a) = KS (t_att k b).
  Proof. intro H. cbn [Spec.base_decide_cong.kb_sort]. rewrite H. reflexivity. Qed.

  Variable E : V -> (nat + tm1)%type.
  Local Abbreviation DI :=
    (Spec.dlt_model.dm_interp (sat_fk Fk2_eq_dec YT)
       (sat_gen Fk2_eq_dec pi_unit_eq_dec YT)
       (fun e : Empty_set => match e return option (nat + tm1) with end)
       (Proofs.dlt_h_fs_ty_read.rd_AT (V := V) (Ty := Ty) (Sym := Sym) (En1 := En1)
          (Fk1 := Fk1) (Att1 := Att1) (Sk := Empty_set) (Obj := Obj)) E).

  Definition core_Q (s : Ty + En1) (u : tm1) (u' : tm2) : Prop :=
    match s with
    | inr en => exists x, NF u' = Some x /\ PV0 u (t_gen (en, x))
    | inl ty => exists R, DI u' = Some (inr R) /\ PV0 u R
    end.

  Lemma core_fk_case k v s u'
      (IH : forall s' v', KS v = Some s' -> tr v = dl_ok v' -> core_Q s' v v') :
    KS (t_fk k v) = Some s -> tr (t_fk k v) = dl_ok u' -> core_Q s (t_fk k v) u'.
  Proof.
    intros Hk0 Ht0. pose proof Hk0 as Hk. pose proof Ht0 as Ht.
    pose proof core_tbl as (_ & _ & Hfk & _).
    cbn [Spec.base_decide_cong.kb_sort] in Hk.
    match type of Hk with
    | (match ?L with _ => _ end) = _ => destruct L as [e|] eqn:El; [|discriminate Hk]
    end.
    destruct (Hfk k e El) as (en1 & en2 & Hm & -> & _).
    destruct (KS v) as [s'|] eqn:Ev in Hk; [|discriminate Hk].
    destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec (inr en1) s') eqn:Eq;
      [|discriminate Hk].
    apply core_srt in Eq. subst s'. injection Hk as <-.
    cbn [delta_translate] in Ht.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [img [Ei E1]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [v' [Ev' E2]].
    injection E2 as <-. destruct img as [q p]. cbn [snd].
    destruct (IH _ _ Ev Ev') as (x & Hx & Hpv).
    pose proof (core_row_of v en1 v' x Ev Ev' Hx) as Hrow1.
    rewrite (Proofs.dpf_l_sort_a.dls_DD_fks java_tys V_eq_dec Ty_eq_dec
               Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec M YT YA DO HD) in Hm.
    assert (Hkl : key_lookup Fk1_eq_dec k (sch_fks (map_src M)) = Some (en1, en2)).
    { rewrite tns_kl_al. exact (maps_to_lookup Fk1_eq_dec _ _ _ Hm). }
    pose proof (core_fks_from k en1 en2 Hkl) as Hff.
    destruct (Proofs.delta_inst_valid.delta_inst_fks_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (en1, x) en1 en2 k HD Hrow1 Hff) as (q' & p' & y & fl & Ei' & Hp & _).
    rewrite Ei in Ei'. injection Ei' as <- <-. cbn [snd] in Hp.
    pose proof (core_nf_path p v' x y Hx Hp) as Hy.
    exists y. split; [exact Hy|].
    pose proof (core_row_of (t_fk k v) en2 _ y Hk0 Ht0 Hy) as Hrow2.
    assert (Hdfk : delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
                     Fk1_eq_dec Fk2_eq_dec M YT k (en1, x) = dl_ok (en2, y)).
    { unfold delta_fk. rewrite Ei. cbn [snd].
      rewrite (Proofs.delta_inst_valid.tables_delta_path Fk2_eq_dec YT p x y Hp).
      cbn [dl_bind]. rewrite Hkl. reflexivity. }
    pose proof (Proofs.delta_pres_shift_eqs_gap_eqs.ge_fk_fwd
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                  M YT YA DO (en1, x) en1 k en2 (en2, y) HD Hrow1 Hff Hdfk) as Hin.
    assert (Sl : KS (t_fk k (t_gen (en1, x))) = Some (inr en2)).
    { exact (eq_trans (core_ks_fk_cong k _ v (eq_trans (core_ks_row en1 x Hrow1) (eq_sym Ev)))
               Hk0). }
    apply Spec.base_decide_sound.pv_trans with (t' := t_fk k (t_gen (en1, x))).
    - apply Spec.base_decide_sound.pv_fk with (s := inr en2).
      + exact Hpv.
      + rewrite core_so. exact Hk0.
      + rewrite core_so. exact Sl.
    - apply Spec.base_decide_sound.pv_ax with (s := inr en2).
      + exact (core_eq_in _ _ Hin).
      + intros z sz [].
      + rewrite core_so. exact Sl.
      + rewrite core_so. exact (core_ks_row en2 y Hrow2).
  Qed.
  Lemma core_HRT : forall y a w,
    talg_att_value Att2_eq_dec empty_set_eq_dec YA y a = Some w ->
    exists r, sat_repr YT y = Some r /\ NF r = Some y.
  Proof.
    intros y a w Hv. unfold talg_att_value in Hv.
    destruct (talg_gen_mem Att2_eq_dec empty_set_eq_dec (inr (y, a)) (talg_sks YA)) eqn:Em;
      [|discriminate Hv].
    apply Proofs.base_talg.talg_gen_mem_iff in Em. destruct Em as [ty0 Em].
    rewrite (Proofs.delta_inst_valid.talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Em.
    destruct (Proofs.delta_inst_valid.talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en2 Hy].
    exact (Proofs.base_saturate_roundtrip.sat_en_repr En2_eq_dec Fk2_eq_dec pi_unit_eq_dec
             (map_dst M) dY fuel _ YT
             (Proofs.delta_pres_obs_eqs.dpo_HS En2_eq_dec Fk2_eq_dec dY fuel M t YT HR)
             y en2 Hy).
  Qed.

  Lemma core_e_sort (l : talg_term V Ty Sym Empty_set Att2 Obj) ty (e : tm1) :
    has_sort obj_test (Spec.pi_types.pi_types_decls (sch_ts (map_dst M)) java_tys YA)
      [] [] l (s_ty ty) ->
    delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj l = dl_ok e ->
    (forall p, In p (term_objs e) ->
       In p (Proofs.map_trans_respects_tables.col_objs (inst_collage (dlo_pres DO)))) ->
    KS e = Some (inl ty).
  Proof.
    intros Hl He Ho.
    destruct core_DF as (Hsch & _ & Hsks).
    unfold Spec.pi_types.pi_types_decls in Hl. rewrite <- Hts in Hl.
    apply (Proofs.delta_pres_obs_eqs.dpo_emb_sort (En2 := En2) (Fk2 := Fk2) java_tys obj_test
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
             Obj_eq_dec (ts_sig (sch_ts (map_src M))) (talg_sks YA) SYMS)
      with (l := l).
    - intros f dom cod Hm. rewrite Proofs.sort_with_check_agree.swc_lk_sym.
      cbn [inst_collage sch_collage col_sig]. rewrite Hsch.
      rewrite (Proofs.delta_pres_obs_eqs.dpo_sym_lookup _ _ _ _ Hm). reflexivity.
    - intros g ty0 Hm. rewrite Proofs.sort_with_check_agree.swc_lk_sk.
      cbn [inst_collage sch_collage col_sks app]. rewrite Hsks.
      rewrite (proj2 (assoc_lookup_correct_proof _ _ (pi_ygen_eq_dec Att2_eq_dec) _ _ _) Hm).
      reflexivity.
    - exact Hl.
    - exact He.
    - intros [o oty] Hp. exact (Proofs.map_trans_respects_tables.lk_obj_in _ o oty (Ho _ Hp)).
  Qed.

  Lemma core_objs_rhs (a b : tm1) :
    In (Build_inst_eq a b) (inst_eqs (dlo_pres DO)) -> forall p, In p (term_objs b) ->
    In p (Proofs.map_trans_respects_tables.col_objs (inst_collage (dlo_pres DO))).
  Proof.
    intros Hin p Hp. unfold Proofs.map_trans_respects_tables.col_objs. apply in_flat_map.
    exists (Build_col_eq [] a b). split.
    - cbn [inst_collage col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists (Build_inst_eq a b). split; [reflexivity|exact Hin].
    - cbn [ceq_lhs ceq_rhs]. apply in_or_app. right. exact Hp.
  Qed.

  Lemma core_att_case k v s u'
      (IH : forall s' v', KS v = Some s' -> tr v = dl_ok v' -> core_Q s' v v') :
    KS (t_att k v) = Some s -> tr (t_att k v) = dl_ok u' -> core_Q s (t_att k v) u'.
  Proof.
    intros Hk0 Ht0. pose proof Hk0 as Hk. pose proof Ht0 as Ht.
    pose proof core_tbl as (_ & Hatt & _).
    cbn [Spec.base_decide_cong.kb_sort] in Hk.
    match type of Hk with
    | (match ?L with _ => _ end) = _ => destruct L as [e|] eqn:El; [|discriminate Hk]
    end.
    destruct (Hatt k e El) as (en1 & ty & Hm & -> & _).
    destruct (KS v) as [s'|] eqn:Ev in Hk; [|discriminate Hk].
    destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec (inr en1) s') eqn:Eq;
      [|discriminate Hk].
    apply core_srt in Eq. subst s'. injection Hk as <-.
    cbn [delta_translate] in Ht.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [img [Ei E1]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [v' [Ev' E2]].
    injection E2 as <-.
    destruct (IH _ _ Ev Ev') as (x & Hx & Hpv).
    pose proof (core_row_of v en1 v' x Ev Ev' Hx) as Hrow1.
    rewrite (Proofs.dpf_l_sort_a.dls_DD_atts java_tys V_eq_dec Ty_eq_dec
               Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Obj_eq_dec M YT YA DO HD) in Hm.
    assert (Hkl : key_lookup Att1_eq_dec k (sch_atts (map_src M)) = Some (en1, ty)).
    { rewrite tns_kl_al. exact (maps_to_lookup Att1_eq_dec _ _ _ Hm). }
    pose proof (Proofs.delta_inst_valid.atts_from_of_key En1_eq_dec Att1_eq_dec _ en1 k ty Hkl)
      as Haf.
    destruct (Proofs.delta_pres_shift_eqs_gap_eqs.ge_att_fwd
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                  M YT YA DO (en1, x) en1 k ty HD Hrow1 Haf) as (v0 & e & Hv & He & Hor).
    unfold delta_att in Hv.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv) as [img' [Ei' Hv2]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in Ei'.
    rewrite Ei in Ei'. injection Ei' as <-.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv2) as [ret [Ey Hv3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv3) as [tt0 [Et Hv4]].
    destruct (Proofs.delta_inst_valid.ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
                Empty_set Obj Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec YT YA
                core_HRT _ _ _ Ey) as [Te RT].
    pose proof (RT tt0 Et) as Hv5. rewrite Hv4 in Hv5. injection Hv5 as ->.
    cbn [snd] in Te.
    pose proof HM as (_ & _ & _ & _ & _ & HMatt & _).
    assert (Himg : In (k, img) (map_atts M)).
    { unfold map_att_img in Ei. exact (maps_to_in _ _ _ (lk_some _ _ _ _ Ei)). }
    destruct (HMatt k img Himg) as (en' & ty' & HMa' & Hen & Hs).
    pose proof (maps_to_fun _ _ _ _ Hm HMa') as Eq2. injection Eq2 as <- <-.
    pose proof (core_only_var V_eq_dec obj_test _ _ _ _ _ Hs) as Hov.
    pose proof (Proofs.dlt_h_fs_ty_en.nf_read Fk2_eq_dec pi_unit_eq_dec YT
                  (fun e : Empty_set => match e return option (nat + tm1) with end)
                  (Proofs.dlt_h_fs_ty_read.rd_AT (V := V) (Ty := Ty) (Sym := Sym) (En1 := En1)
                     (Fk1 := Fk1) (Att1 := Att1) (Sk := Empty_set) (Obj := Obj)) E v' x Hx)
      as Hxr.
    pose proof (proj2 (Proofs.dlt_h_fs_ty_read.rd_subst V_eq_dec Fk2_eq_dec Att2_eq_dec
                  empty_set_eq_dec YT YA _ _ (ai_var img) E v' x Hxr (ai_term img) Hov)
                  ret e Te He) as Hread.
    exists e. split; [exact Hread|].
    assert (Sl : KS (t_att k (t_gen (en1, x))) = Some (inl ty)).
    { exact (eq_trans (core_ks_att_cong k _ v (eq_trans (core_ks_row en1 x Hrow1) (eq_sym Ev)))
               Hk0). }
    apply Spec.base_decide_sound.pv_trans with (t' := t_att k (t_gen (en1, x))).
    - apply Spec.base_decide_sound.pv_att with (s := inl ty).
      + exact Hpv.
      + rewrite core_so. exact Hk0.
      + rewrite core_so. exact Sl.
    - destruct Hor as [Heq|Hin].
      + rewrite <- Heq. apply Spec.base_decide_sound.pv_refl with (s := inl ty).
        * intros z sz [].
        * rewrite core_so. exact Sl.
      + (* the sort of e *)
        destruct (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (en1, x) en1 HD) as [Hr1 _].
        destruct (Hr1 Hrow1) as (_ & e2 & x2 & Ee2 & Hxs & Er).
        injection Er as Ex2. subst x2.
        try unfold map_en_img in Ee2.
        rewrite (maps_to_lookup En1_eq_dec _ _ _ Hen) in Ee2. injection Ee2 as <-.
        pose proof (Proofs.delta_pres_obs_eqs.dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec
                      En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec
                      empty_set_eq_dec Obj_eq_dec dY fuel (map_dst M) _ YT YA
                      (Proofs.delta_pres_obs_eqs.dpo_HS En2_eq_dec Fk2_eq_dec dY fuel M t YT HR)
                      HA (ai_var img) (ai_en img) v' x Hx Hxs (ai_term img) (s_ty ty) Hs) as Tl.
        cbn [Proofs.delta_pres_obs_eqs.dpo_tcp] in Tl. destruct Tl as (l & Elt & Hl).
        rewrite (proj2 (Proofs.dlt_h_fs_ty_read.rd_subst_nf V_eq_dec Fk2_eq_dec Att2_eq_dec
                   empty_set_eq_dec YT YA pi_unit_eq_dec (ai_var img) v' x Hx (ai_term img) Hov)
                   ret Te) in Elt.
        injection Elt as <-.
        apply Spec.base_decide_sound.pv_ax with (s := inl ty).
        * exact (core_eq_in _ _ Hin).
        * intros z sz [].
        * rewrite core_so. exact Sl.
        * rewrite core_so. exact (core_e_sort ret ty e Hl He (core_objs_rhs _ _ Hin)).
  Qed.

  Lemma core_sk_case y s u' :
    KS (t_sk y) = Some s -> tr (t_sk y) = dl_ok u' -> core_Q s (t_sk y) u'.
  Proof.
    intros Hk0 Ht. pose proof core_tbl as (_ & _ & _ & _ & Hsk & _).
    pose proof Hk0 as Hk. cbn [Spec.base_decide_cong.kb_sort] in Hk.
    match type of Hk with
    | (match ?L with _ => _ end) = _ => destruct L as [e|] eqn:El; [|discriminate Hk]
    end.
    destruct (Hsk y e El) as (ty & _ & -> & _). injection Hk as <-.
    destruct y as [z|[x a]]; [destruct z|].
    cbn [delta_translate delta_reprT] in Ht.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [r [Er E2]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in Er. injection E2 as <-.
    exists (t_sk (inr (x, a))). split.
    - cbn [Spec.dlt_model.dm_interp].
      rewrite (Proofs.dlt_h_fs_ty_en.sat_repr_read En2_eq_dec Fk2_eq_dec dY fuel (map_dst M)
                 t YT _ _ E HR x r Er).
      reflexivity.
    - apply Spec.base_decide_sound.pv_refl with (s := inl ty);
        [intros z sz []|rewrite core_so; exact Hk0].
  Qed.

  Lemma core_obj_case o ty s u' :
    KS (t_obj o ty) = Some s -> tr (t_obj o ty) = dl_ok u' -> core_Q s (t_obj o ty) u'.
  Proof.
    intros Hk0 Ht. pose proof core_tbl as (_ & _ & _ & _ & _ & Hob).
    pose proof Hk0 as Hk. cbn [Spec.base_decide_cong.kb_sort] in Hk.
    match type of Hk with
    | (match ?L with _ => _ end) = _ => destruct L as [e|] eqn:El; [|discriminate Hk]
    end.
    destruct (Hob o ty e El) as [-> _]. injection Hk as <-.
    cbn [delta_translate] in Ht. injection Ht as <-.
    exists (t_obj o ty). split; [reflexivity|].
    apply Spec.base_decide_sound.pv_refl with (s := inl ty);
      [intros z sz []|rewrite core_so; exact Hk0].
  Qed.

  Definition core_goT : list tm1 -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj (list tm2) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (tr u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.

  Lemma core_tr_sym f args :
    tr (t_sym f args) = dl_bind (core_goT args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Local Abbreviation GD :=
    (Proofs.dlt_h_fs_ty_read.rd_goD Fk2_eq_dec YT (sat_gen Fk2_eq_dec pi_unit_eq_dec YT)
       (fun e : Empty_set => match e return option (nat + tm1) with end) E).
  Local Abbreviation SA :=
    (Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
       Obj_eq_dec SYMS []).
  Local Abbreviation PA :=
    (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec TH0 []).

  Lemma core_goD_cons (u : tm2) us :
    GD (u :: us) = match DI u, GD us with
                   | Some (inr a), Some r => Some (a :: r) | _, _ => None end.
  Proof. reflexivity. Qed.

  Lemma core_srt_refl (d : Ty) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec (inl d) (inl d) = true.
  Proof. cbn. destruct (Ty_eq_dec d d); [reflexivity|contradiction]. Qed.

  Lemma core_args (args : list tm1)
      (IHs : Forall (fun v => forall s' v', KS v = Some s' -> tr v = dl_ok v' ->
                                core_Q s' v v') args) :
    forall dom args', SA args (map inl dom) = true -> core_goT args = dl_ok args' ->
    exists Rs, GD args' = Some Rs /\ PA args Rs /\ SA Rs (map inl dom) = true.
  Proof.
    induction IHs as [|u us Hu Hus IHus]; intros dom args' Hsa Hg.
    - destruct dom as [|d dom]; [|discriminate Hsa].
      cbn [core_goT] in Hg. injection Hg as <-.
      exists []. split; [reflexivity|split; [apply Spec.base_decide_sound.pa_nil|reflexivity]].
    - destruct dom as [|d dom]; [discriminate Hsa|].
      cbn [Proofs.sort_with_check_agree.swc_args_ok map] in Hsa.
      destruct (KS u) as [s'|] eqn:Eu in Hsa; [|discriminate Hsa].
      apply andb_true_iff in Hsa. destruct Hsa as [Hs1 Hs2].
      apply core_srt in Hs1. subst s'.
      cbn [core_goT] in Hg.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hg) as [u' [Eu' G1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ G1) as [us' [Eus' G2]].
      injection G2 as <-.
      destruct (Hu _ _ Eu Eu') as (R & HR' & HpR).
      destruct (IHus dom us' Hs2 Eus') as (Rs & HRs & Hpa & Hsa').
      exists (R :: Rs). split; [|split].
      + rewrite core_goD_cons, HR', HRs. reflexivity.
      + apply Spec.base_decide_sound.pa_cons; assumption.
      + cbn [Proofs.sort_with_check_agree.swc_args_ok map].
        destruct (core_ws _ _ HpR) as (s2 & Hs2a & Hs2b).
        rewrite Eu in Hs2a. injection Hs2a as <-.
        rewrite Hs2b, core_srt_refl, Hsa'. reflexivity.
  Qed.

  Lemma core_sym_case f args s u'
      (IHs : Forall (fun v => forall s' v', KS v = Some s' -> tr v = dl_ok v' ->
                                core_Q s' v v') args) :
    KS (t_sym f args) = Some s -> tr (t_sym f args) = dl_ok u' -> core_Q s (t_sym f args) u'.
  Proof.
    intros Hk0 Ht. pose proof core_tbl as (Hsym & _).
    pose proof Hk0 as Hk. rewrite Proofs.sort_with_check_agree.swc_ks_sym in Hk.
    match type of Hk with
    | (match ?L with _ => _ end) = _ => destruct L as [e|] eqn:El; [|discriminate Hk]
    end.
    destruct (Hsym f e El) as (dom & cod & _ & -> & _).
    destruct (SA args (map inl dom)) eqn:Ea; [|discriminate Hk]. injection Hk as <-.
    rewrite core_tr_sym in Ht.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [args' [Eg G1]].
    injection G1 as <-.
    destruct (core_args args IHs dom args' Ea Eg) as (Rs & Hd & Hpa & Hsa').
    exists (t_sym f Rs). split.
    - rewrite (Proofs.dlt_h_fs_ty_read.rd_DI_sym Fk2_eq_dec YT _ _ E f args'), Hd.
      reflexivity.
    - apply Spec.base_decide_sound.pv_sym with (s := inl cod).
      + intros z sz [].
      + exact Hpa.
      + rewrite core_so. exact Hk0.
      + rewrite core_so, Proofs.sort_with_check_agree.swc_ks_sym, El, Hsa'. reflexivity.
  Qed.

  Lemma core_main (u : tm1) : forall s u', KS u = Some s -> tr u = dl_ok u' -> core_Q s u u'.
  Proof.
    revert u.
    apply (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 (delta_row En1)
             (talg_gen Empty_set Att2) Obj
             (fun u => forall s u', KS u = Some s -> tr u = dl_ok u' -> core_Q s u u')).
    - intros x s u' H. cbn in H. discriminate H.
    - intros f args IH s u'. exact (core_sym_case f args s u' IH).
    - intros a arg IH s u'. exact (core_att_case a arg s u' IH).
    - intros k arg IH s u'. exact (core_fk_case k arg s u' IH).
    - intros g s u' Hk Ht.
      destruct (core_gen_case g s u' Hk Ht) as (en & x & -> & -> & Hx).
      exists x. split; [exact Hx|].
      apply Spec.base_decide_sound.pv_refl with (s := inr en);
        [intros z sz []|rewrite core_so; exact Hk].
    - intros y s u'. exact (core_sk_case y s u').
    - intros o ty s u'. exact (core_obj_case o ty s u').
  Qed.

End Core.
