(* Piece sigma-types-iff, gap G7 of Proofs/sigma_types_if.v
   (gap_trans_eq): translation along M keeps closed provable equality
   with external values declared (vals_eq) from I's collage to the
   collage of Sigma_M I's presentation.
   The proof is p_main of Proofs/sigma_pointwise_types_pres.v (the
   with_lits form, any context, any sort), fed from sigma_types_setting
   and runs_finished instead of pw_setting:
     - sigma_tables = sgt_ok o (runs_finished) gives sigma_pres's
       facts through sigma_pres_ok_iff_proof;
     - target_equal (with_vals over the target schema) gives the lift
       of each source equation in the with_lits form p_main needs;
     - vals_eq (with_vals) and with_lits provability are moved into
       each other by pv_xfer below.
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_reflect_tab
  Proofs.sigma_pointwise_types_lpa Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pointwise_types_pres.
From CqlCoq Require Proofs.sigma_types_if.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Moving provable equality between theories, and between with_vals   *)
(* and with_lits.                                                      *)
(* ------------------------------------------------------------------ *)

Section Xfer.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  (* Same sorts, every symbol of th1 looked up alike in th2, every
     equation of th1 an equation of th2 or trivial: provable equality
     carries over. *)
  Lemma pv_xfer : forall th1 th2 : theory,
    kb_tys th1 = kb_tys th2 ->
    (forall h e, symlook h (kb_syms th1) = Some e -> symlook h (kb_syms th2) = Some e) ->
    (forall c l r, In (c, l, r) (kb_eqs th1) -> In (c, l, r) (kb_eqs th2) \/ l = r) ->
    forall c t u, PV th1 c t u -> PV th2 c t u.
  Proof.
    intros th1 th2 Ht Hs He c t u H.
    assert (KS : forall c t s, ksort (kb_syms th1) c t = Some s ->
                   ksort (kb_syms th2) c t = Some s)
      by (intros c0 t0 s0 H0; eapply ksort_mono; [exact Hs | exact H0]).
    assert (CD : forall c, ctx_declared th1 c -> ctx_declared th2 c)
      by (intros c0 H0 x s0 Hx; rewrite <- Ht; exact (H0 x s0 Hx)).
    induction H as [c t s Hd Hs1 | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End th2 c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact (CD c Hd) | exact (KS _ _ _ Hs1)].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - destruct (He c l r Hin) as [Hin2| <-].
      + apply pv_ax with (s := s);
          [exact Hin2 | exact (CD c Hd) | exact (KS _ _ _ H1) | exact (KS _ _ _ H2)].
      + apply pv_refl with (s := s); [exact (CD c Hd) | exact (KS _ _ _ H1)].
    - apply pv_sym with (s := s);
        [exact (CD c Hd) | exact IH | exact (KS _ _ _ H1) | exact (KS _ _ _ H2)].
    - apply pv_att with (s := s); [exact IH | exact (KS _ _ _ H1) | exact (KS _ _ _ H2)].
    - apply pv_fk with (s := s); [exact IH | exact (KS _ _ _ H1) | exact (KS _ _ _ H2)].
    - apply pv_subst with (theta := theta); [exact IH | exact (CD gamma Hd) |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply KS. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  Lemma vl_syms : forall (C : col) l L, incl l L -> forall h e,
    symlook h (kb_syms (col_to_kb (with_vals C l))) = Some e ->
    symlook h (kb_syms (with_lits (col_to_kb C) L)) = Some e.
  Proof.
    intros C l L Hi h e H. unfold with_lits. cbn [kb_syms]. rewrite lk_app.
    destruct h as [f|k|a|g|s|o ty];
      try (rewrite lk_nonobj_wv in H by (intros; reflexivity); rewrite H; reflexivity).
    destruct (lk_obj_out _ o ty e H) as [-> Hin].
    apply colobjs_wv in Hin. destruct Hin as [Hin|Hin].
    - rewrite (lk_obj_in C o ty Hin). reflexivity.
    - destruct (symlook (h_obj o ty) (kb_syms (col_to_kb C))) as [e0|] eqn:E.
      + destruct (lk_obj_out C o ty e0 E) as [-> _]. reflexivity.
      + exact (lk_litmap_in L o ty (Hi _ Hin)).
  Qed.

  Lemma lv_syms : forall (C : col) L h e,
    symlook h (kb_syms (with_lits (col_to_kb C) L)) = Some e ->
    symlook h (kb_syms (col_to_kb (with_vals C L))) = Some e.
  Proof.
    intros C L h e H. unfold with_lits in H. cbn [kb_syms] in H. rewrite lk_app in H.
    destruct h as [f|k|a|g|s|o ty];
      try (rewrite lk_nonobj_wv by (intros; reflexivity);
           destruct (symlook _ (kb_syms (col_to_kb C))) eqn:E; [exact H|];
           apply lk_in in H; apply in_map_iff in H;
           destruct H as [[o0 ty0] [Ex _]]; discriminate).
    destruct (symlook (h_obj o ty) (kb_syms (col_to_kb C))) as [e0|] eqn:E.
    - injection H as <-. destruct (lk_obj_out C o ty e0 E) as [-> Hin].
      apply lk_obj_in. apply colobjs_wv. left. exact Hin.
    - apply lk_in in H. apply in_map_iff in H.
      destruct H as [[o' ty'] [Ex Hin]]. cbn in Ex.
      injection Ex as E1 E2 E3. subst.
      apply lk_obj_in. apply colobjs_wv. right. exact Hin.
  Qed.

  (* with_vals C l into with_lits C L, for l included in L. *)
  Lemma pv_vl : forall (C : col) l L, incl l L -> forall c t u,
    PV (col_to_kb (with_vals C l)) c t u -> PV (with_lits (col_to_kb C) L) c t u.
  Proof.
    intros C l L Hi. apply pv_xfer.
    - reflexivity.
    - exact (vl_syms C l L Hi).
    - intros c a b Hin. unfold with_vals in Hin. cbn [col_to_kb kb_eqs col_eqs] in Hin.
      rewrite map_app, in_app_iff in Hin. destruct Hin as [Hin|Hin]; [left; exact Hin|].
      right. apply in_map_iff in Hin. destruct Hin as [q [Eq Hq]].
      apply in_map_iff in Hq. destruct Hq as [p [<- _]].
      unfold col_eq_to_kb, val_eq in Eq. cbn in Eq.
      injection Eq as _ <- <-. reflexivity.
  Qed.

  (* with_lits C L into with_vals C L. *)
  Lemma pv_lv : forall (C : col) L c t u,
    PV (with_lits (col_to_kb C) L) c t u -> PV (col_to_kb (with_vals C L)) c t u.
  Proof.
    intros C L. apply pv_xfer.
    - reflexivity.
    - exact (lv_syms C L).
    - intros c a b Hin. left. unfold with_vals. cbn [col_to_kb kb_eqs col_eqs].
      rewrite map_app. apply in_or_app. left. exact Hin.
  Qed.
End Xfer.

(* ------------------------------------------------------------------ *)
(* G7.                                                                 *)
(* ------------------------------------------------------------------ *)

Lemma gap_trans_eq_proof : Proofs.sigma_types_if.gap_trans_eq.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv dI dJ M I fuelI fuelJ TI AI o Hset Hiwf Hsch Hrun.
  destruct Hset as (Hws1 & Hws2 & Hwf & Hre & Hts & _ & _).
  destruct Hrun as (_ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  unfold Proofs.sigma_types_if.gap_trans_eq_at. cbv zeta.
  intros t t' u u' tau _ _ Hu Hu' [l Hp].
  set (J := sgt_out_pres o) in *.
  assert (Hall : forall e, In e (sch_eqs (map_src M)) -> exists W,
    (forall b : Obj * Ty, In b W -> True) /\
    exists en2 l2 r2, map_en_img E1d M (sch_eq_en e) = Some en2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_lhs e) = tr_ok l2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_rhs e) = tr_ok r2
      /\ provable Vd Tyd Syd F2d A2d Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec Od E2d
           (with_lits (sch_theory (map_dst M)) W) [(sch_eq_var e, inr en2)] l2 r2).
  { intros e He. destruct (Hre e He) as [en2 [l2 [r2 [A [B [C [W D]]]]]]].
    exists W. split; [intros; exact Logic.I|].
    exists en2, l2, r2. split; [exact A|]. split; [exact B|].
    split; [exact C|].
    exact (pv_vl (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (Fkd := F2d) (Attd := A2d)
             (Gend := Spec.base_mapping_eqs.empty_set_eq_dec)
             (Skd := Spec.base_mapping_eqs.empty_set_eq_dec) (Objd := Od) (End := E2d)
             (sch_col (map_dst M)) W W (incl_refl W) _ _ _ D). }
  destruct (p_collect _ _ _ Hall) as [Wall [_ HW]].
  set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  set (L2 := l ++ col_objs (inst_collage I) ++ AO ++ Wall).
  assert (HL : forall p, In p (col_objs (inst_collage I)) \/ In p l -> In p L2).
  { intros p [Hq|Hq]; unfold L2; apply in_or_app;
      [right; apply in_or_app; left | left]; exact Hq. }
  assert (HA : forall a img p, In (a, img) (map_atts M) ->
            In p (term_objs (ai_term img)) -> In p L2).
  { intros a img p H1 H2. unfold L2. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. left.
    unfold AO. apply in_flat_map. exists (a, img). split; assumption. }
  assert (HLr : forall e, In e (sch_eqs (map_src M)) ->
    exists en2 l2 r2, map_en_img E1d M (sch_eq_en e) = Some en2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_lhs e) = tr_ok l2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_rhs e) = tr_ok r2
      /\ provable Vd Tyd Syd F2d A2d Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec Od E2d
           (with_lits (sch_theory (map_dst M)) L2) [(sch_eq_var e, inr en2)] l2 r2).
  { intros e He. destruct (HW e He) as [W [Hi [en2 [l2 [r2 [A [B [C D]]]]]]]].
    exists en2, l2, r2. split; [exact A|]. split; [exact B|]. split; [exact C|].
    apply (pv_litsM _ W L2); [|exact D].
    intros q Hq. unfold L2. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact (Hi q Hq). }
  assert (H1 : provable Vd Tyd Syd F1d A1d Gd Skd Od E1d
                 (with_lits (col_to_kb (inst_collage I)) l) [] t t')
    by exact (pv_vl (inst_collage I) l l (incl_refl l) _ _ _ Hp).
  pose proof (p_main (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
             (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
             (Skd := Skd) (Objd := Od)
             (java_tys := java_tys) (obj_test := obj_test) (fk_var := fk_var)
             (M := M) (I := I) (J := J) (Hwf := Hwf) (Hts := Hts) (Hsch := Hsch)
             (HJ := HJ) (Hsk := Hsk) (Hg := Hg) (Heqs := Heqs)
             (L1 := l) (L2 := L2) (HL := HL) (HA := HA) (HLr := HLr)
             [] t t' H1 [] u u' eq_refl Hu Hu') as H2.
  exists L2. exact (pv_lv (inst_collage J) L2 [] u u' H2).
Qed.

Print Assumptions gap_trans_eq_proof.
