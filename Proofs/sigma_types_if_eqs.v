(* Piece sigma-types-iff: the two Props eqs_sorted_I and eqs_sorted_J
   of Proofs/sigma_types_if_g35.v.
     eqs_sorted_I_proof  I's equations are well sorted in I's collage
                         with their external values declared: inst_wf's
                         has_sort (over ic_decls I, empty contexts) gives
                         the same sort to kb_sort over the collage's
                         symbol table (hs_ks below; no other part of
                         inst_wf or sch_wf is needed, since maps_to and
                         sym_lookup both read the first entry).
     eqs_sorted_J_proof  Sigma_M I's equations are well sorted: each is
                         the translation of an equation of I
                         (sigma_pres_ok_iff_proof); that equation is an
                         axiom of I's collage with both sides of one sort,
                         so provable (pv_ax); translation keeps provable
                         equality (p_main, exactly as in
                         Proofs/sigma_types_if_g7.v gap_trans_eq_proof,
                         here fed from sigma_pres = sp_ok J directly);
                         provable terms have one sort
                         (provable_well_sorted_proof); the external values
                         are cut down to the equation's own
                         (ks_wv_restrict).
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
  Proofs.sigma_pointwise_types_pres Proofs.sigma_types_if_g7.
From CqlCoq Require Proofs.sigma_types_if_g35.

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

Lemma eqs_F2_in_r {A B : Type} (R : A -> B -> Prop) : forall l1 l2,
  Forall2 R l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ R x y.
Proof.
  intros l1 l2 H. induction H as [|x y l1 l2 Hxy _ IH]; intros z Hz; [destruct Hz|].
  destruct Hz as [<-|Hz].
  - exists x. split; [left; reflexivity | exact Hxy].
  - destruct (IH z Hz) as [x' [Hx' Hr]]. exists x'. split; [right; exact Hx' | exact Hr].
Qed.

(* ------------------------------------------------------------------ *)
(* has_sort over ic_decls I gives kb_sort over I's collage.            *)
(* ------------------------------------------------------------------ *)

Definition srt_of {Ty En : Type} (s : sort Ty En) : (Ty + En)%type :=
  match s with s_ty t => inl t | s_en e => inr e end.

Section HsKs.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma ks_sym_some : forall (C : col) f d c,
    assoc_lookup Symd f (sig_syms (col_sig C)) = Some (d, c) ->
    symlook (h_sym f) (kb_syms (col_to_kb C)) = Some (map inl d, inl c).
  Proof.
    intros C f d c H. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    unfold kb_sym_entries at 1.
    assert (Hm : forall L, symlook (h_sym f)
        (map (fun p : Sym * (list Ty * Ty) =>
           (h_sym (Ty := Ty) (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk)
              (Obj := Obj) (fst p),
            (map inl (fst (snd p)), @inl Ty En (snd (snd p))))) L) =
        match assoc_lookup Symd f L with
        | Some (d, c) => Some (map inl d, inl c)
        | None => None
        end).
    { induction L as [|[g [d' c']] L IH]; [reflexivity|]. cbn.
      destruct (Symd f g); [reflexivity | exact IH]. }
    rewrite Hm, H. reflexivity.
  Qed.

  Lemma ks_att_some : forall (C : col) a e t,
    assoc_lookup Attd a (col_atts C) = Some (e, t) ->
    symlook (h_att a) (kb_syms (col_to_kb C)) = Some ([inr e], inl t).
  Proof.
    intros C a e t H. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    unfold kb_att_entries at 1.
    assert (Hm : forall L, symlook (h_att a)
        (map (fun p : Att * (En * Ty) =>
           (h_att (Ty := Ty) (Sym := Sym) (Fk := Fk) (Gen := Gen) (Sk := Sk)
              (Obj := Obj) (fst p),
            ([@inr Ty En (fst (snd p))], @inl Ty En (snd (snd p))))) L) =
        match assoc_lookup Attd a L with
        | Some (e, t) => Some ([inr e], inl t)
        | None => None
        end).
    { induction L as [|[g [e' t']] L IH]; [reflexivity|]. cbn.
      destruct (Attd a g); [reflexivity | exact IH]. }
    rewrite Hm, H. reflexivity.
  Qed.

  Lemma ks_sk_some : forall (C : col) k t,
    assoc_lookup Skd k (col_sks C) = Some t ->
    symlook (h_sk k) (kb_syms (col_to_kb C)) = Some ([], inl t).
  Proof.
    intros C k t H. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    unfold kb_sk_entries.
    revert H. generalize (col_sks C) as L.
    induction L as [|[g t'] L IH]; intros H; cbn in H; [discriminate|]. cbn.
    destruct (Skd k g); [injection H as <-; reflexivity | exact (IH H)].
  Qed.

  Lemma ks_gen_some : forall (C : col) g e,
    assoc_lookup Gend g (col_gens C) = Some e ->
    symlook (h_gen g) (kb_syms (col_to_kb C)) = Some ([], inr e).
  Proof. intros C g e H. rewrite ks_gen, H. reflexivity. Qed.

  Lemma ks_fk_some : forall (C : col) k a b,
    assoc_lookup Fkd k (col_fks C) = Some (a, b) ->
    symlook (h_fk k) (kb_syms (col_to_kb C)) = Some ([inr a], inr b).
  Proof. intros C k a b H. rewrite ks_fk, H. reflexivity. Qed.

  Lemma maps_to_nil {K X : Type} (k : K) (v : X) : ~ maps_to [] k v.
  Proof. intros (l1 & l2 & E & _). destruct l1; discriminate. Qed.

  Lemma hs_ks : forall (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (l : list (Obj * Ty)) (t : tm) (s : sort Ty En),
    has_sort obj_test (ic_decls java_tys I) [] [] t s ->
    (forall p, In p (term_objs t) -> In p l) ->
    ksort (kb_syms (col_to_kb (with_vals (inst_collage I) l))) [] t
      = Some (srt_of s).
  Proof.
    intros I l t. revert t.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test (ic_decls java_tys I) [] [] t s ->
         (forall p, In p (term_objs t) -> In p l) ->
         ksort (kb_syms (col_to_kb (with_vals (inst_collage I) l))) [] t
           = Some (srt_of s)) _ _ _ _ _ _ _).
    - intros x s H _. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ => destruct (maps_to_nil _ _ Hm) end.
    - intros f args HF s H Ho. inversion H; subst. cbn [srt_of].
      match goal with
      | Hm : maps_to _ f (?dom, ?cod), H2 : Forall2 _ args ?dom |- _ =>
          apply (ksort_sym_intro _ _ _ _ (map inl dom));
          [ rewrite lk_nonobj_wv by (intros; reflexivity);
            apply ks_sym_some; exact (maps_to_lookup Symd _ _ _ Hm)
          | clear Hm H; revert dom H2 Ho ]
      end.
      induction HF as [|a args' Ha HF' IH]; intros dom H2 Ho;
        inversion H2; subst; cbn [map]; constructor.
      + apply (Ha (s_ty _)); [assumption|].
        intros p Hp. apply Ho. cbn [term_objs flat_map]. apply in_or_app. left. exact Hp.
      + apply IH; [assumption|].
        intros p Hp. apply Ho. cbn [term_objs flat_map]. apply in_or_app. right. exact Hp.
    - intros a u IH s H Ho. inversion H; subst. cbn [srt_of].
      match goal with
      | Hm : maps_to _ a (?en, ?ty), Hu : has_sort _ _ _ _ u (s_en ?en) |- _ =>
          apply (ksort_att_intro _ _ _ _ (inr en));
          [ rewrite lk_nonobj_wv by (intros; reflexivity);
            apply ks_att_some; exact (maps_to_lookup Attd _ _ _ Hm)
          | exact (IH (s_en en) Hu Ho) ]
      end.
    - intros k u IH s H Ho. inversion H; subst. cbn [srt_of].
      match goal with
      | Hm : maps_to _ k (?en1, ?en2), Hu : has_sort _ _ _ _ u (s_en ?en1) |- _ =>
          apply (ksort_fk_intro _ _ _ _ (inr en1));
          [ rewrite lk_nonobj_wv by (intros; reflexivity);
            apply ks_fk_some; exact (maps_to_lookup Fkd _ _ _ Hm)
          | exact (IH (s_en en1) Hu Ho) ]
      end.
    - intros g s H _. inversion H; subst. cbn [srt_of kb_sort].
      match goal with
      | Hm : maps_to _ g ?en |- _ =>
          rewrite lk_nonobj_wv by (intros; reflexivity);
          rewrite (ks_gen_some (inst_collage I) g en (maps_to_lookup Gend _ _ _ Hm));
          reflexivity
      end.
    - intros k s H _. inversion H; subst. cbn [srt_of kb_sort].
      match goal with
      | Hm : maps_to _ k ?ty |- _ =>
          rewrite lk_nonobj_wv by (intros; reflexivity);
          rewrite (ks_sk_some (inst_collage I) k ty (maps_to_lookup Skd _ _ _ Hm));
          reflexivity
      end.
    - intros o ty s H Ho. inversion H; subst. cbn [srt_of].
      apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv. right.
      apply Ho. left. reflexivity.
  Qed.

End HsKs.

Lemma eqs_sorted_I_proof : Proofs.sigma_types_if_g35.eqs_sorted_I.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d Gd Skd Od java_tys obj_test I _ Hiwf.
  intros e He.
  destruct Hiwf as (_ & _ & _ & _ & Heq).
  destruct (Heq e He) as [s [Hl Hr]].
  exists (srt_of s). unfold sort_of. split.
  - apply (hs_ks java_tys obj_test I); [exact Hl|].
    intros p Hp. apply in_or_app. left. exact Hp.
  - apply (hs_ks java_tys obj_test I); [exact Hr|].
    intros p Hp. apply in_or_app. right. exact Hp.
Qed.

(* ------------------------------------------------------------------ *)
(* Translation keeps provable equality (gap_trans_eq_proof's argument  *)
(* with sigma_pres = sp_ok J given directly).                          *)
(* ------------------------------------------------------------------ *)

Lemma eqs_trans_pv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Syd : forall x y : Sym, {x = y} + {x <> y})
    (E1d : forall x y : En1, {x = y} + {x <> y})
    (F1d : forall x y : Fk1, {x = y} + {x <> y})
    (A1d : forall x y : Att1, {x = y} + {x <> y})
    (E2d : forall x y : En2, {x = y} + {x <> y})
    (F2d : forall x y : Fk2, {x = y} + {x <> y})
    (A2d : forall x y : Att2, {x = y} + {x <> y})
    (Gd : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Od : forall x y : Obj, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (fk_var : V)
    (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
            (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
            (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (l : list (Obj * Ty)) (t t' : term V Ty Sym Fk1 Att1 Gen Sk Obj)
    (u u' : term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  sigma_types_setting Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od
    java_tys obj_test fk_var dI dJ M ->
  inst_sch I = map_src M ->
  Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I = Spec.sigma_pres.sp_ok J ->
  provable Vd Tyd Syd F1d A1d Gd Skd Od E1d
    (col_to_kb (with_vals (inst_collage I) l))
    [] t t' ->
  map_trans_term Vd F1d A1d M t = tr_ok u ->
  map_trans_term Vd F1d A1d M t' = tr_ok u' ->
  vals_eq Vd Tyd Syd F2d A2d Gd Skd Od E2d (inst_collage J) [] u u'.
Proof.
  intros Hset Hsch Hsp Hp Hu Hu'.
  destruct Hset as (Hws1 & Hws2 & Hwf & Hre & Hts & _ & _).
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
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

Lemma eqs_sorted_J_proof : Proofs.sigma_types_if_g35.eqs_sorted_J.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dI dJ M I J Hset Hiwf Hsch Hsp.
  intros e' He'.
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (_ & _ & _ & Heqs).
  destruct (eqs_F2_in_r _ _ _ Heqs e' He') as [e [He [Hl Hr]]].
  destruct Hiwf as (_ & _ & _ & _ & Heq).
  destruct (Heq e He) as [s [Hls Hrs]].
  set (l0 := term_objs (ieq_lhs e) ++ term_objs (ieq_rhs e)).
  assert (Kl : sort_of Vd Tyd Syd F1d A1d Gd Skd Od E1d
     (col_to_kb (with_vals (inst_collage I) l0))
     [] (ieq_lhs e) = Some (srt_of s)).
  { unfold sort_of. apply (hs_ks java_tys obj_test I); [exact Hls|].
    intros p Hp. apply in_or_app. left. exact Hp. }
  assert (Kr : sort_of Vd Tyd Syd F1d A1d Gd Skd Od E1d
     (col_to_kb (with_vals (inst_collage I) l0))
     [] (ieq_rhs e) = Some (srt_of s)).
  { unfold sort_of. apply (hs_ks java_tys obj_test I); [exact Hrs|].
    intros p Hp. apply in_or_app. right. exact Hp. }
  assert (Hp : provable Vd Tyd Syd F1d A1d Gd Skd Od E1d
     (col_to_kb (with_vals (inst_collage I) l0))
     [] (ieq_lhs e) (ieq_rhs e)).
  { eapply pv_ax; [| | exact Kl | exact Kr].
    - cbn [col_to_kb kb_eqs with_vals col_eqs inst_collage].
      apply in_map_iff. exists (inst_eq_to_col e). split; [reflexivity|].
      apply in_or_app. left. apply in_or_app. right. apply in_map. exact He.
    - intros x s0 [] . }
  destruct (eqs_trans_pv Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys
              obj_test fk_var dI dJ M I J l0 _ _ _ _ Hset Hsch Hsp Hp Hl Hr)
    as [L2 HpJ].
  destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HpJ)
    as [_ [s2 [S1 S2]]].
  exists s2. unfold sort_of in *. split.
  - apply (ks_wv_restrict _ L2 _ _ _ _ S1). intros p Hp'. right.
    apply in_or_app. left. exact Hp'.
  - apply (ks_wv_restrict _ L2 _ _ _ _ S2). intros p Hp'. right.
    apply in_or_app. right. exact Hp'.
Qed.

Print Assumptions eqs_sorted_I_proof.
Print Assumptions eqs_sorted_J_proof.
