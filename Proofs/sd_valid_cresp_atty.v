(* Piece sd-valid: the step
   Proofs.sd_valid_cresp_iface.sdvcr_step_att_y. Helpers carry the prefix
   sdvcry_. Nothing assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_decide_free
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_cresp_iface Proofs.sd_valid_counit_shape
  Proofs.sd_counit Proofs.sigma_tables Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.sd_nat_gap_counit_ty Proofs.sd_nat_lits_bridge
  Proofs.map_trans_respects_tables Proofs.sigma_pw_trans_sort
  Proofs.sigma_pointwise Proofs.base_saturate
  Proofs.base_saturate_correct Proofs.base_saturate_roundtrip
  Proofs.declare_monotone Proofs.sort_with_check_agree
  Proofs.pi_values_complete_lemmas Proofs.sd_valid_uresp_sorts
  Proofs.base_decide_sound Proofs.base_term Proofs.base_term_type
  Proofs.sd_valid_deqs_att Proofs.delta_pres_obs_eqs Proofs.base_instance_check.
From CqlCoq Require Spec.base_decide_sound Spec.sd_valid Spec.map_respects_lits
  Spec.pi_universal Spec.delta_inst_valid Spec.base_mapping_check
  Spec.base_schema_check Spec.pi_inst Spec.sort_with_check_agree.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.


(* ------------------------------------------------------------------ *)
(* Transforms commute with substituting a generator into a schema term. *)
(* ------------------------------------------------------------------ *)

Section Commute.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Context (Vd : forall x y : V, {x = y} + {x <> y})
          (Gd : forall x y : Gen1, {x = y} + {x <> y})
          (Sd : forall x y : Sk1, {x = y} + {x <> y}).
  Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variables (x : V) (g : Gen1) (w : term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Hypothesis Hg : tf_gen_img Gd T g = Some w.

  Lemma sdvcry_tf_subst (u : sch_term V Ty Sym Fk Att Obj) :
    tf_apply Gd Sd T (term_subst1 Vd x (t_gen g) (sch_term_lift u))
    = inl (term_subst1 Vd x w (sch_term_lift u)).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun u => tf_apply Gd Sd T (term_subst1 Vd x (t_gen g) (sch_term_lift u))
        = inl (term_subst1 Vd x w (sch_term_lift u))) _ _ _ _ _ _ _ u); clear u.
    - intros y. cbn [sch_term_lift term_subst1].
      destruct (Vd x y); cbn [tf_apply]; [rewrite Hg|]; reflexivity.
    - intros f args IH. cbn [sch_term_lift term_subst1].
      rewrite Proofs.sort_with_check_agree.swc_apply_sym.
      assert (Hgo : Proofs.sort_with_check_agree.swc_go Gd Sd T
                (map (term_subst1 Vd x (t_gen g)) (map sch_term_lift args))
              = inl (map (term_subst1 Vd x w) (map sch_term_lift args))).
      { induction IH as [|a l Ha _ IHl]; [reflexivity|].
        cbn [map Proofs.sort_with_check_agree.swc_go]. rewrite Ha, IHl. reflexivity. }
      rewrite Hgo. reflexivity.
    - intros a arg IH. cbn [sch_term_lift term_subst1 tf_apply]. rewrite IH. reflexivity.
    - intros k arg IH. cbn [sch_term_lift term_subst1 tf_apply]. rewrite IH. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o ty. reflexivity.
  Qed.
End Commute.

(* ------------------------------------------------------------------ *)
(* Substituting a closed entity term into a schema term keeps sorts.   *)
(* ------------------------------------------------------------------ *)

Section HsSubst.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable DS : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.
  Variable D2 : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Hypothesis Esig : td_sig D2 = td_sig DS.
  Hypothesis Ejava : td_java_tys D2 = td_java_tys DS.
  Hypothesis Eens : td_ens D2 = td_ens DS.
  Hypothesis Eatts : td_atts D2 = td_atts DS.
  Hypothesis Efks : td_fks D2 = td_fks DS.

  Lemma sdvcry_decl s : sort_declared DS s -> sort_declared D2 s.
  Proof. destruct s; cbn; [rewrite Esig|rewrite Eens]; exact (fun H => H). Qed.

  Lemma sdvcry_hs_subst (x : V) (e : En) (w : term V Ty Sym Fk Att Gen Sk Obj) :
    has_sort obj_test D2 [] [] w (s_en e) ->
    forall (u : sch_term V Ty Sym Fk Att Obj) s,
      has_sort obj_test DS [] [(x, e)] u s ->
      has_sort obj_test D2 [] [] (term_subst1 Vd x w (sch_term_lift u)) s.
  Proof.
    intro Hw.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun u => forall s, has_sort obj_test DS [] [(x, e)] u s ->
         has_sort obj_test D2 [] [] (term_subst1 Vd x w (sch_term_lift u)) s)
      _ _ _ _ _ _ _).
    - intros y s H. inversion H; subst.
      + exfalso. eapply Proofs.sort_with_check_agree.swc_maps_nil. eassumption.
      + match goal with HM0 : maps_to [(x, e)] y _ |- _ =>
          destruct (Proofs.delta_pres_obs_eqs.dpo_maps_single _ _ _ _ HM0) as [-> ->] end.
        cbn [sch_term_lift term_subst1].
        destruct (Vd x x) as [_|N]; [exact Hw|contradiction N; reflexivity].
    - intros f args IH s H.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [sch_term_lift term_subst1].
      apply hs_sym with (dom := dom); [rewrite Esig; exact Hm| |exact (sdvcry_decl _ Hd)].
      clear H Hm Hd. revert dom HF.
      induction IH as [|u us Pu Pus IHus]; intros dom0 HF0.
      + inversion HF0; subst. constructor.
      + inversion HF0 as [|? dd ? ds Hu Hus]; subst.
        cbn [map]. constructor; [exact (Pu _ Hu)|exact (IHus ds Hus)].
    - intros a arg IH s H.
      inversion H as [| | | |a' arg' en ty Hm Ha Hd| | |]; subst.
      cbn [sch_term_lift term_subst1].
      eapply hs_att; [rewrite Eatts; exact Hm|exact (IH _ Ha)|exact (sdvcry_decl _ Hd)].
    - intros k arg IH s H.
      inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      cbn [sch_term_lift term_subst1].
      eapply hs_fk; [rewrite Efks; exact Hm|exact (IH _ Ha)|exact (sdvcry_decl _ Hd)].
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s H.
      inversion H as [| |o' ty' c Hm Ht Hd| | | | |]; subst.
      cbn [sch_term_lift term_subst1].
      eapply hs_obj; [rewrite Ejava; exact Hm|exact Ht|exact (sdvcry_decl _ Hd)].
  Qed.
End HsSubst.

(* ------------------------------------------------------------------ *)
(* A foreign key of the instance's schema keeps entity sorts.          *)
(* ------------------------------------------------------------------ *)

Section FkSort.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Context (Vd : forall x y : V, {x = y} + {x <> y})
          (Tyd : forall x y : Ty, {x = y} + {x <> y})
          (Symd : forall x y : Sym, {x = y} + {x <> y})
          (Fkd : forall x y : Fk, {x = y} + {x <> y})
          (Attd : forall x y : Att, {x = y} + {x <> y})
          (Gend : forall x y : Gen, {x = y} + {x <> y})
          (Skd : forall x y : Sk, {x = y} + {x <> y})
          (Objd : forall x y : Obj, {x = y} + {x <> y})
          (End : forall x y : En, {x = y} + {x <> y}).

  Local Abbreviation PE := (pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma sdvcry_fk_sort
      (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) k u a b :
    maps_to (sch_fks (inst_sch I)) k (a, b) ->
    PE I a u -> PE I b (t_fk k u).
  Proof.
    intros E H.
    unfold pres_en_term, Spec.base_decide_sound.sort_of, col_theory in *.
    eapply Proofs.map_trans_respects_tables.ksort_fk_intro; [|exact H].
    rewrite Proofs.sigma_pw_trans_sort.ks_fk.
    change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite (Proofs.base_term_type.maps_to_lookup Fkd _ _ _ E). reflexivity.
  Qed.
End FkSort.


(* ------------------------------------------------------------------ *)
(* One row of J: the attribute term evaluated there is provable equal  *)
(* to the substituted image.                                           *)
(* ------------------------------------------------------------------ *)

Section Row.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (Vd : forall x y : V, {x = y} + {x <> y})
          (Tyd : forall x y : Ty, {x = y} + {x <> y})
          (Symd : forall x y : Sym, {x = y} + {x <> y})
          (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
          (Att2d : forall x y : Att2, {x = y} + {x <> y})
          (Gend : forall x y : Gen, {x = y} + {x <> y})
          (Skd : forall x y : Sk, {x = y} + {x <> y})
          (Objd : forall x y : Obj, {x = y} + {x <> y})
          (En2d : forall x y : En2, {x = y} + {x <> y}).
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict).
  Context (JP : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
          (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
          (JA : talg V Ty Sym Sk Att2 Obj).
  Hypothesis Hsat : sat_presents Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP JT.
  Context (v : V) (e0 : En2) (x : nat) (w : term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Hypothesis Hrow : In (x, (e0, w)) (sat_rows JT).
  Context (Th : Spec.base_decide_free.kb_theory V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

  Local Abbreviation PP := (pres_provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP).
  Local Abbreviation PE := (pres_en_term Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP).
  Local Abbreviation PV := (fun th => Spec.base_decide_sound.provable
     Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th []).
  Local Abbreviation SO := (fun th => Spec.base_decide_sound.sort_of
     Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th []).
  Local Abbreviation DS := (Spec.base_schema_check.sch_decls java_tys (inst_sch JP)).
  Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d JT).
  Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                               Fk2d Att2d Skd JA JT).
  Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT).
  Local Abbreviation SUB u := (term_subst1 Vd v w (sch_term_lift u)).

  Lemma sdvcry_ws_r (th : Spec.base_decide_free.kb_theory V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      a b s : PV th a b -> SO th a = Some s -> SO th b = Some s.
  Proof.
    intros H Hs.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th [] a b H)
      as (_ & s0 & E1 & E2).
    cbn beta in Hs. rewrite E1 in Hs. injection Hs as ->. exact E2.
  Qed.

  Lemma sdvcry_ws_l (th : Spec.base_decide_free.kb_theory V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      a b s : PV th a b -> SO th b = Some s -> SO th a = Some s.
  Proof.
    intros H Hs.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th [] a b H)
      as (_ & s0 & E1 & E2).
    cbn beta in Hs. rewrite E2 in Hs. injection Hs as ->. exact E1.
  Qed.

  Lemma sdvcry_ent : forall (u : sch_term V Ty Sym Fk2 Att2 Obj) e y,
    has_sort obj_test DS [] [(v, e0)] u (s_en e) ->
    ATX u x = dl_ok y ->
    exists rep, In (y, (e, rep)) (sat_rows JT) /\ PP (SUB u) rep.
  Proof.
    pose proof Hsat as (Hnd & Hrep & _ & _ & Hfkc & _).
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun u => forall e y, has_sort obj_test DS [] [(v, e0)] u (s_en e) ->
         ATX u x = dl_ok y ->
         exists rep, In (y, (e, rep)) (sat_rows JT) /\ PP (SUB u) rep)
      _ _ _ _ _ _ _).
    - intros y0 e y H Hx. cbn [delta_att_x] in Hx. injection Hx as <-.
      inversion H; subst.
      + match goal with HM0 : maps_to [(v, e0)] y0 _ |- _ =>
          destruct (Proofs.delta_pres_obs_eqs.dpo_maps_single _ _ _ _ HM0) as [-> ->] end.
        exists w. split; [exact Hrow|].
        cbn [sch_term_lift term_subst1].
        destruct (Vd v v) as [_|N]; [|contradiction N; reflexivity].
        unfold pres_provable.
        eapply Spec.base_decide_sound.pv_refl; [|exact (Hrep _ _ _ Hrow)].
        intros x0 s1 Hx0. destruct Hx0.
    - intros f args _ e y H Hx. cbn [delta_att_x] in Hx. discriminate Hx.
    - intros a arg _ e y H Hx. cbn [delta_att_x] in Hx. discriminate Hx.
    - intros k arg IH e y H Hx. cbn [delta_att_x] in Hx.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [y1 [Ey1 H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      destruct (IH en1 y1 Ha Ey1) as (rep1 & Hin1 & Hpp1).
      pose proof (Hrep _ _ _ Hin1) as Hs1.
      destruct (Hfkc y1 en1 _ rep1 k Hin1
                  (sdvcry_fk_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP k rep1 _ _
                     Hm Hs1))
        as (y2 & r2 & Efk & Hin2 & Hpp2).
      rewrite Efk in H1. injection H1 as <-.
      exists r2. split; [exact Hin2|].
      cbn [sch_term_lift term_subst1].
      assert (Hs0 : PE en1 (SUB arg)) by exact (sdvcry_ws_l _ _ _ _ Hpp1 Hs1).
      unfold pres_provable in *.
      eapply Spec.base_decide_sound.pv_trans; [|exact Hpp2].
      eapply Spec.base_decide_sound.pv_fk; [exact Hpp1| |].
      + exact (sdvcry_fk_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP k _ _ _ Hm Hs0).
      + exact (sdvcry_fk_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP k _ _ _ Hm Hs1).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty e y H Hx. cbn [delta_att_x] in Hx. discriminate Hx.
  Qed.

  Hypothesis HTh : forall a b, PP a b -> PV Th a b.

  Lemma sdvcry_main : forall (u : sch_term V Ty Sym Fk2 Att2 Obj) s ret tT s',
    has_sort obj_test DS [] [(v, e0)] u s ->
    ATY u x = dl_ok ret -> RPT ret = dl_ok tT ->
    SO Th (SUB u) = Some s' -> PV Th (SUB u) tT.
  Proof.
    pose proof Hsat as (Hnd & _).
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun u => forall s ret tT s',
         has_sort obj_test DS [] [(v, e0)] u s ->
         ATY u x = dl_ok ret -> RPT ret = dl_ok tT ->
         SO Th (SUB u) = Some s' -> PV Th (SUB u) tT)
      _ _ _ _ _ _ _).
    - intros y0 s ret tT s' _ Ha. cbn [delta_att_y] in Ha. discriminate Ha.
    - intros f args IH s ret tT s' H Ha Ht Hs.
      rewrite Proofs.delta_inst_valid.ATY_sym in Ha.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [rets [Erets H1]].
      cbn in H1. injection H1 as <-.
      rewrite Proofs.delta_inst_valid.RPT_sym in Ht.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [tTs [EtTs H2]].
      cbn in H2. injection H2 as <-.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [sch_term_lift term_subst1] in Hs |- *.
      cbn beta in Hs |- *.
      unfold Spec.base_decide_sound.sort_of in Hs.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ Hs)
        as (ss & Hlk & HF2).
      assert (Hargs :
        Spec.base_decide_sound.provable_args Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
          Th [] (map (term_subst1 Vd v w) (map sch_term_lift args)) tTs /\
        Forall2 (fun a s0 => SO Th a = Some s0) tTs ss).
      { clear H Hm Hd Hs Hlk Ha Ht. revert dom rets tTs ss HF Erets EtTs HF2.
        induction IH as [|u us Pu Pus IHus]; intros dom0 rets0 tTs0 ss0 HF0 E1 E2 HF3.
        - unfold Proofs.delta_inst_valid.goA in E1. cbn in E1. injection E1 as <-.
          unfold Proofs.delta_inst_valid.goR in E2. cbn in E2. injection E2 as <-.
          cbn [map] in HF3. inversion HF3; subst. split; constructor.
        - rewrite Proofs.delta_inst_valid.goA_cons in E1.
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [r1 [Er1 E1']].
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1') as [rs [Ers E1'']].
          cbn in E1''. injection E1'' as <-.
          rewrite Proofs.delta_inst_valid.goR_cons in E2.
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E2) as [t1 [Et1 E2']].
          destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E2') as [ts [Ets E2'']].
          cbn in E2''. injection E2'' as <-.
          inversion HF0 as [|? d1 ? ds Hu Hus]; subst.
          cbn [map] in HF3. inversion HF3 as [|? s1 ? ss1 Hs1 Hss]; subst.
          destruct (IHus ds rs ts ss1 Hus Ers Ets Hss) as [Pa Fa].
          assert (P1 : PV Th (SUB u) t1) by exact (Pu _ _ _ _ Hu Er1 Et1 Hs1).
          split.
          + constructor; [exact P1|exact Pa].
          + constructor; [exact (sdvcry_ws_r _ _ _ _ P1 Hs1)|exact Fa]. }
      destruct Hargs as [Pa Fa].
      eapply Spec.base_decide_sound.pv_sym with (s := s').
      + intros x0 s1 Hx0. destruct Hx0.
      + exact Pa.
      + exact Hs.
      + unfold Spec.base_decide_sound.sort_of.
        eapply Proofs.map_trans_respects_tables.ksort_sym_intro; [exact Hlk|exact Fa].
    - intros a arg _ s ret tT s' H Ha Ht Hs.
      cbn [delta_att_y] in Ha.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [y [Ey H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      unfold talg_att_value in H1.
      match type of H1 with (if ?c then _ else _) = _ => destruct c end;
        [injection H1 as <-|discriminate H1].
      cbn [delta_reprT] in Ht.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ht) as [r0 [Er0 H2]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Er0.
      cbn in H2. injection H2 as <-.
      inversion H as [| | | |a' arg' en1 ty1 Hm Harg Hd| | |]; subst.
      destruct (sdvcry_ent arg en1 y Harg Ey) as (rep & Hin & Hpp).
      rewrite (Proofs.sigma_pointwise.pw_repr_of_row JT y en1 rep Hnd Hin) in Er0.
      injection Er0 as <-.
      cbn [sch_term_lift term_subst1] in Hs |- *.
      cbn beta in Hs |- *.
      pose proof (HTh _ _ Hpp) as Hpv.
      unfold Spec.base_decide_sound.sort_of in Hs.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ Hs)
        as (s0 & Hlk & Hs0).
      eapply Spec.base_decide_sound.pv_att with (s := s'); [exact Hpv|exact Hs|].
      unfold Spec.base_decide_sound.sort_of.
      eapply Proofs.map_trans_respects_tables.ksort_att_intro;
        [exact Hlk|exact (sdvcry_ws_r _ _ _ _ Hpv Hs0)].
    - intros k arg _ s ret tT s' _ Ha. cbn [delta_att_y] in Ha. discriminate Ha.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s ret tT s' _ Ha Ht Hs.
      cbn [delta_att_y] in Ha. injection Ha as <-.
      cbn [delta_reprT] in Ht. injection Ht as <-.
      cbn [sch_term_lift term_subst1] in Hs |- *.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.

End Row.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma sdvcr_step_att_y_proof : Proofs.sd_valid_cresp_iface.sdvcr_step_att_y.
Proof.
  unfold Proofs.sd_valid_cresp_iface.sdvcr_step_att_y.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    HM _ HsJ HIJ HdJ _ _ JT JA HJT HJA Hk HD r en att ty v em Hin Hatt _ _
    img ret t Em Eret Et _ a b l rr Ta _ El _.
  pose proof (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run JP HJT) as HS0.
  pose proof (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ fuelJ JP JT HdJ HS0)
    as Hsat0.
  destruct HM as (HSs & HSd & _ & HW).
  destruct HSs as (_ & _ & HKA & _).
  destruct HW as (_ & _ & _ & _ & _ & W6 & _).
  (* the image of att *)
  pose proof (Proofs.sd_valid_deqs_att.sdes_atts_maps En1d Att1d _ en att ty HKA Hatt)
    as Hm0.
  pose proof Em as Em'.
  unfold Spec.base_mapping.map_att_img in Em'.
  apply (Proofs.base_term_type.lk_some Att1d) in Em'.
  apply Proofs.base_term_type.maps_to_in in Em'.
  destruct (W6 att img Em') as (en' & ty' & Hm1 & Hm2 & Hhs).
  pose proof (Proofs.base_term_type.maps_to_lookup Att1d _ _ _ Hm1) as E1.
  pose proof (Proofs.base_term_type.maps_to_lookup Att1d _ _ _ Hm0) as E0.
  rewrite E1 in E0. injection E0 as -> ->.
  unfold Spec.base_mapping_check.att_img_has_sort,
    Spec.base_mapping_check.dst_decls in Hhs.
  rewrite <- HsJ in Hhs.
  (* the row *)
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    M JT JA (Spec.sd_counit.sdo_delta o)) as HR.
  destruct (proj1 (HR r en HD) Hin) as (_ & en2 & x & Hen2 & Hx & Er).
  unfold Spec.base_mapping.map_en_img in Hen2.
  rewrite (Proofs.base_term_type.maps_to_lookup En1d _ _ _ Hm2) in Hen2.
  injection Hen2 as <-.
  subst r. cbn [snd] in Eret.
  (* generators *)
  destruct (Proofs.sd_counit.sd_counit_inv Hk) as (_ & Hs & HFg & _).
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ Vd En1d Fk1d Att1d M
              (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))
              (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma o))) Hsp)
    as (_ & _ & HGen & _).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d
              Att2d Gend Skd Objd M _ _ (Spec.sd_counit.sdo_delta o) HD)
    as [HgP _].
  assert (Hgen : forall rr0 e0,
      In (rr0, e0) (Spec.delta_inst.dlo_rows (Spec.sd_counit.sdo_delta o)) ->
      exists t,
        Spec.base_saturate.sat_repr JT (snd rr0) = Some t /\
        Spec.base_transform.tf_gen_img
          (Spec.delta_inst.delta_row_eq_dec En1d) (Spec.sd_counit.sdo_trans o) rr0
          = Some t).
  { intros rr0 e0 Hi.
    assert (Hi' : In (rr0, e0) (Spec.base_instance.inst_gens
                     (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))))
      by (rewrite HgP; exact Hi).
    destruct (Proofs.sd_counit.F2_in_l _ _ _ _ _ HGen _ Hi')
      as [[g' e'] [Hg' [Hfst Hmap]]].
    cbn in Hfst, Hmap. subst g'.
    exact (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M JP JT JA o rr0 e' Hk Hg'). }
  destruct (Hgen _ _ Hin) as (t1 & Hr1 & Hg1).
  cbn [snd] in Hr1.
  pose proof Hsat0 as Hsat.
  destruct Hsat as (Hnd & Hrrow & _).
  destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in En2d JT _ x) Hx)
    as (t0 & Hrow).
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row JT x _ t0 Hnd Hrow) as Hr0.
  rewrite Hr0 in Hr1. injection Hr1 as <-.
  (* the left side *)
  cbn [Spec.base_translate.map_trans_term] in Ta.
  rewrite Em in Ta. injection Ta as <-.
  rewrite (sdvcry_tf_subst Vd _ _ _ _ _ _ Hg1) in El.
  injection El as <-.
  (* sorts *)
  assert (Hw : has_sort obj_test (ic_decls java_tys JP) [] [] t0
                 (s_en (Spec.base_mapping.ai_en img))).
  { assert (HSw : Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch JP))
      by (rewrite HsJ; exact HSd).
    exact (Proofs.sort_with_check_agree.swc_sort_with_has_sort java_tys obj_test
             Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd JP [] t0
             (inr (Spec.base_mapping.ai_en img)) HSw HIJ
             (fun p Hp => match Hp with end)
             (Proofs.sd_nat_lits_bridge.sdnl_sort_with_of_plain java_tys obj_test
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP t0
                (inr (Spec.base_mapping.ai_en img)) (Hrrow _ _ _ Hrow))). }
  pose proof (sdvcry_hs_subst obj_test Vd
                (Spec.base_schema_check.sch_decls java_tys (inst_sch JP))
                (ic_decls java_tys JP) eq_refl eq_refl eq_refl eq_refl eq_refl
                _ _ t0 Hw _ _ Hhs) as Hl.
  assert (HsoL : forall L : term V Ty Sym Fk2 Att2 Gen Sk Obj,
    has_sort obj_test (ic_decls java_tys JP) [] [] L (s_ty ty) ->
    Spec.base_decide_sound.sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
      (Spec.pi_universal.pu_th_with java_tys obj_test Tyd JP [] [L; rr]) [] L
    = Some (Proofs.pi_values_complete_lemmas.pvc_unsort (s_ty ty))).
  { intros L HL.
    unfold Spec.pi_universal.pu_th_with. cbn [app].
    set (J := Spec.pi_universal.pu_term_values java_tys obj_test Tyd
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
         (Spec.base_collage.inst_collage JP))) [L; rr]).
    refine (Proofs.pi_values_complete_lemmas.pvc_hs_so java_tys obj_test
      Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd JP J L (s_ty ty) HL _).
    intros p Hp. apply Proofs.pi_values_complete_lemmas.pvc_pdc_objs.
    subst J. unfold Spec.pi_universal.pu_term_values. apply filter_In.
    split.
    - apply in_flat_map. exists L. split; [left; reflexivity|exact Hp].
    - exact (Proofs.sd_valid_uresp_sorts.sdvurs_accepted java_tys obj_test Tyd JP L _
               HL p Hp). }
  assert (HTh : forall L a0 b0,
    pres_provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP a0 b0 ->
    Spec.base_decide_sound.provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
      (Spec.pi_universal.pu_th_with java_tys obj_test Tyd JP [] [L; rr]) [] a0 b0).
  { intros L a0 b0 H.
    exact (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
             V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
             Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP [] [] [] [L; rr] [] a0 b0
             (incl_nil_l _) H). }
  exact (sdvcry_main Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d java_tys obj_test
           JP JT JA Hsat0 _ _ x t0 Hrow _ (HTh _) _ (s_ty ty) ret t _
           Hhs Eret Et (HsoL _ Hl)).
Qed.

Print Assumptions sdvcr_step_att_y_proof.
