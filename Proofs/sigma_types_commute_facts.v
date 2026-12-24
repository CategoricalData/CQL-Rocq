(* Piece sigma-types-commute: the two facts left open by
   sigma_types_commute_fsort (fact_tr, fact_tot of
   sigma_types_commute_assemble), from the statement's hypotheses. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_mapping Spec.base_collage Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate Spec.base_talg Spec.base_translate Spec.base_diverge_guard
  Spec.base_saturate_correct Spec.sigma_pres Spec.sigma_tables
  Spec.base_mapping_check Spec.base_schema_check Spec.base_mapping_eqs
  Spec.sigma_types_iff Spec.sigma_types_commute.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_term
  Proofs.map_trans_respects_tables Proofs.sigma_pres
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_trans_prov
  Proofs.sigma_types_commute_rows Proofs.sigma_types_commute_vals
  Proofs.sigma_types_commute_assemble.
From CqlCoq Require Proofs.sigma_types_iff_base.
From CqlCoq Require Import Proofs.base_term Spec.base_saturate_correct.
Set Warnings "-register-all".

Lemma maps_to_single2 {K X : Type} (y : K) (e : X) k v :
  maps_to [(y, e)] k v -> k = y /\ v = e.
Proof.
  intros (l1 & l2 & Hl & _). destruct l1 as [|p l1].
  - simpl in Hl. inversion Hl. split; reflexivity.
  - simpl in Hl. inversion Hl as [[Hp Hnil]].
    exfalso. exact (app_cons_not_nil l1 l2 (k, v) Hnil).
Qed.

(* sigma_tables finished gives sigma_pres finished, with its answer. *)
Lemma sigma_pres_of_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (Vd : forall x y : V, {x = y} + {x <> y})
  (E1d : forall x y : En1, {x = y} + {x <> y})
  (F1d : forall x y : Fk1, {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Syd : forall x y : Sym, {x = y} + {x <> y})
  (E2d : forall x y : En2, {x = y} + {x <> y})
  (F2d : forall x y : Fk2, {x = y} + {x <> y})
  (A2d : forall x y : Att2, {x = y} + {x <> y})
  (Gd : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Od : forall x y : Obj, {x = y} + {x <> y})
  dv d fuel M I (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  sigma_tables Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od dv d fuel M I = sgt_ok o ->
  Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I = Spec.sigma_pres.sp_ok (sgt_out_pres o).
Proof.
  intro Hsgt.
  unfold Spec.sigma_tables.sigma_tables in Hsgt.
  destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
    [|discriminate].
  repeat match type of Hsgt with
         | context [match ?x with _ => _ end] => destruct x
         end; try discriminate.
  injection Hsgt as <-. reflexivity.
Qed.

Section Facts.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable Hwf : map_wf java_tys obj_test fk_var M.

  Local Abbreviation I := (repr_inst (Sk := Sk) (map_src M) g c).
  Local Abbreviation J := (sgt_out_pres o).
  Local Abbreviation TJ := (sgt_out_tables o).
  Local Abbreviation ETJ := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J).

  Variable Hsp : Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec M I = Spec.sigma_pres.sp_ok J.

  Lemma fact_tr_of
      (Hre : map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               (target_equal V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Obj_eq_dec M) M) :
    fact_tr V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.
  Proof.
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) Hsp)
      as (HJ & _ & Hg & Heqs).
    intros e e2 t r q He2 Ht Hr Hp Hq.
    destruct (sigma_pw_trans_sort_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec java_tys obj_test fk_var M I J Hwf eq_refl Hsp e e2 r He2 Hr)
      as [F0 [HF0 HE0]].
    destruct (sigma_pw_trans_sort_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec java_tys obj_test fk_var M I J Hwf eq_refl Hsp e e2 t He2 Ht)
      as [q' [Hq' HEq]].
    rewrite Hq in Hq'. injection Hq' as <-.
    exists F0. split; [exact HF0|]. split; [exact HEq|]. split; [exact HE0|].
    unfold pres_provable, pres_en_term, col_theory, sort_of in *.
    exact (main java_tys obj_test fk_var M I J Hwf eq_refl HJ Hg Heqs
             (sch_caseV M J HJ I eq_refl Hre) [] t r Hp e Ht q F0 Hq HF0).
  Qed.
  Lemma trans_x_att a arg y :
    talg_nf Fk2_eq_dec Gen_eq_dec TJ arg = Some y ->
    exists w, trans_x Fk2_eq_dec Gen_eq_dec TJ
      (@t_att V Ty Sym Fk2 Att2 Gen Sk Obj a arg) = ta_ok w.
  Proof.
    intro H. exists (t_sk (inr (y, a))).
    first [ (cbn [trans_x]; rewrite H; reflexivity)
          | (simpl; rewrite H; reflexivity) ].
  Qed.

  Lemma tot_ind
      (HJ : inst_sch J = map_dst M)
      (PJ : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J TJ)
      x en F0 (HF0 : ETJ en F0) :
    forall t : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj,
    forall s, has_sort obj_test (dst_decls java_tys M) [] [(x, en)] t s ->
    match s with
    | s_ty _ => exists w, trans_x Fk2_eq_dec Gen_eq_dec TJ
                  (subst1 V_eq_dec x F0 (sch_term_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok w
    | s_en e' => ETJ e' (subst1 V_eq_dec x F0 (sch_term_lift (Gen := Gen) (Sk := Sk) t))
    end.
  Proof.
    apply (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall s, has_sort obj_test (dst_decls java_tys M) [] [(x, en)] t s ->
        match s with
        | s_ty _ => exists w, trans_x Fk2_eq_dec Gen_eq_dec TJ
                      (subst1 V_eq_dec x F0 (sch_term_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok w
        | s_en e' => ETJ e' (subst1 V_eq_dec x F0 (sch_term_lift (Gen := Gen) (Sk := Sk) t))
        end)).
    - intros y s H. inversion H; subst.
      + exfalso. match goal with Hm : maps_to [] _ _ |- _ =>
          exact (Proofs.sigma_types_iff_base.maps_to_nil _ _ Hm) end.
      + match goal with Hm : maps_to [(x, en)] y _ |- _ =>
          destruct (maps_to_single2 _ _ _ _ Hm) as [-> ->] end.
        cbn [sch_term_lift subst1]. destruct (V_eq_dec x x) as [_|n];
          [exact HF0|contradiction n; reflexivity].
    - intros f args IH s H. inversion H; subst.
      cbn [sch_term_lift subst1].
      rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fk2_eq_dec Gen_eq_dec).
      enough (exists w, Proofs.sigma_types_iff_base.trans_xs Fk2_eq_dec Gen_eq_dec TJ
                (map (subst1 V_eq_dec x F0) (map (sch_term_lift (Gen := Gen) (Sk := Sk)) args))
                = ta_ok w) as [w Hw] by (rewrite Hw; eexists; reflexivity).
      match goal with H2 : Forall2 _ args ?d |- _ => clear -IH H2; revert d H2 end.
      induction IH as [|a l Ha Hl IHl]; intros dom H2.
      + exists []. reflexivity.
      + inversion H2; subst.
        destruct (Ha _ ltac:(eassumption)) as [u Hu].
        destruct (IHl _ ltac:(eassumption)) as [us Hus].
        exists (u :: us). cbn [map Proofs.sigma_types_iff_base.trans_xs].
        rewrite Hu, Hus. reflexivity.
    - intros a arg IH s H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg (s_en ?e) |- _ =>
        pose proof (IH _ Ha) as Het; cbn iota beta in Het end.
      cbn [sch_term_lift subst1].
      destruct (row_of_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J TJ _ _ PJ Het)
        as [y [_ [Hnf _]]].
      exact (trans_x_att _ _ y Hnf).
    - intros k arg IH s H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg (s_en ?e) |- _ =>
        pose proof (IH _ Ha) as Het; cbn iota beta in Het end.
      cbn [sch_term_lift subst1].
      unfold pres_en_term, sort_of, col_theory in *.
      eapply ksort_fk_intro; [|exact Het].
      match goal with Hm : maps_to _ k _ |- _ => exact (HLJ M J HJ _ _ _ Hm) end.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o0 ty s H. inversion H; subst. cbn [sch_term_lift subst1].
      eexists. reflexivity.
  Qed.

  Lemma fact_tot_of
      (PJ : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J TJ) :
    fact_tot V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M o.
  Proof.
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) Hsp)
      as (HJ & _).
    intros a img F0 Ha HF0.
    pose proof Hwf as Hw.
    destruct Hw as [_ [_ [_ [_ [_ [Hatts _]]]]]].
    destruct (Hatts a img (Proofs.sigma_types_iff_base.assoc_lookup_in _ _ _ _ Ha))
      as [en [ty [_ [_ Hhs]]]].
    exact (tot_ind HJ PJ _ _ F0 HF0 _ _ Hhs).
  Qed.
End Facts.
