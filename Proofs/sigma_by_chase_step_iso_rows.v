(* sbc_step_iso_rows: two views whose rows present one P are related by
   a row renaming f (f e y:= the v2-reading of the representative of y). *)

From Stdlib Require Import List Permutation Arith Finite.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_cong Spec.base_decide_free.

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.

Section Helpers.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation LK := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma lk_app : forall (h : hd) l1 l2,
    LK h (l1 ++ l2) = match LK h l1 with Some e => Some e | None => LK h l2 end.
  Proof.
    intros h l1 l2. induction l1 as [|[h' e] l1 IH]; simpl; [reflexivity|].
    destruct (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h');
      [reflexivity|exact IH].
  Qed.

  Lemma lk_map_nofk : forall (A : Type) (f : A -> hd) (g : A -> _) (k : Fk) (l : list A),
    (forall a, match f a with h_fk _ => False | _ => True end) ->
    LK (h_fk k) (map (fun a => (f a, g a)) l) = None.
  Proof.
    intros A f g k l H. induction l as [|a l IH]; simpl; [reflexivity|].
    specialize (H a). destruct (f a); simpl; try exact IH; contradiction.
  Qed.

  Lemma lk_fks : forall (k : Fk) (fks : list (Fk * (En * En))) s t,
    Spec.base_saturate.key_lookup Fk_eq_dec k fks = Some (s, t) ->
    LK (h_fk k) (map (fun p : Fk * (En * En) =>
        (h_fk (fst p), ([inr (fst (snd p))], inr (snd (snd p))))) fks)
      = Some ([inr s], inr t).
  Proof.
    intros k fks s t. induction fks as [|[k' [s' t']] fks IH]; simpl; [discriminate|].
    destruct (Fk_eq_dec k k') as [e|n]; simpl.
    - intros H. injection H as <- <-. reflexivity.
    - intros H. destruct (Fk_eq_dec k k'); [contradiction|]. apply IH, H.
  Qed.

  Lemma lk_syms : forall (C : collage V Ty En Sym Fk Att Gen Sk Obj) k s t,
    Spec.base_saturate.key_lookup Fk_eq_dec k (col_fks C) = Some (s, t) ->
    LK (h_fk k) (kb_syms_of C) = Some ([inr s], inr t).
  Proof.
    intros C k s t H. unfold kb_syms_of. rewrite !lk_app.
    unfold kb_obj_entries.
    rewrite (lk_map_nofk (Obj * Ty)
      (fun p => @h_obj Ty Sym Fk Att Gen Sk Obj (fst p) (snd p))
      (fun p => ([] : list (Ty + En), @inl Ty En (snd p))) k).
    2: { intros a. exact I. }
    unfold kb_sym_entries.
    rewrite (lk_map_nofk (Sym * (list Ty * Ty))
      (fun p => @h_sym Ty Sym Fk Att Gen Sk Obj (fst p))
      (fun p => (map (@inl Ty En) (fst (snd p)), @inl Ty En (snd (snd p)))) k).
    2: { intros a. exact I. }
    unfold kb_fk_entries. rewrite (lk_fks k _ s t H). reflexivity.
  Qed.
End Helpers.

Theorem sbc_step_iso_rows_proof : sbc_step_iso_rows.
Proof.
  unfold sbc_step_iso_rows.
  intros V Ty Sym En Fk Att Gen Sk Obj N1 N2 A1 A2 V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P v1 v2 gr1 gr2
    H1 H2.
  destruct H1 as [rep1 [nd1 [tot1 [rp1 eq1]]]].
  destruct H2 as [rep2 [nd2 [tot2 [rp2 eq2]]]].
  set (f := fun (_ : En) (y : nat) =>
    match rep1 y with
    | Some t => match sbc_ev v2 gr2 t with Some z => z | None => 0 end
    | None => 0 end).
  assert (KEY : forall e t y,
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P e t ->
    sbc_ev v1 gr1 t = Some y -> sbc_ev v2 gr2 t = Some (f e y)).
  { intros e t y Ht Hy.
    destruct (tot1 e t Ht) as [y' [Hy' Hin]]. rewrite Hy in Hy'. injection Hy' as <-.
    destruct (rp1 e y Hin) as [t' [Hr [Hpt' Hev]]].
    assert (Hprov : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P t' t).
    { apply (eq1 e t' t Hpt' Ht). rewrite Hev, Hy. reflexivity. }
    pose proof (proj2 (eq2 e t' t Hpt' Ht) Hprov) as E2.
    destruct (tot2 e t' Hpt') as [z [Hz _]].
    unfold f. rewrite Hr, Hz. rewrite <- E2. exact Hz. }
  exists f. refine (conj _ (conj _ _)).
  - intros e He. split.
    + intros a b Ha Hb Hab.
      destruct (rp1 e a Ha) as [ta [Hra [Hpa Hea]]].
      destruct (rp1 e b Hb) as [tb [Hrb [Hpb Heb]]].
      pose proof (KEY e ta a Hpa Hea) as Ka. pose proof (KEY e tb b Hpb Heb) as Kb.
      assert (sbc_ev v2 gr2 ta = sbc_ev v2 gr2 tb) by (rewrite Ka, Kb, Hab; reflexivity).
      pose proof (proj1 (eq2 e ta tb Hpa Hpb) H) as Pr.
      pose proof (proj2 (eq1 e ta tb Hpa Hpb) Pr) as E1.
      rewrite Hea, Heb in E1. injection E1 as E1. exact E1.
    + apply NoDup_Permutation.
      * apply Finite.Injective_map_NoDup_in with (f := f e); [| apply nd1].
        intros a b Ha Hb Hab.
        destruct (rp1 e a Ha) as [ta [Hra [Hpa Hea]]].
        destruct (rp1 e b Hb) as [tb [Hrb [Hpb Heb]]].
        pose proof (KEY e ta a Hpa Hea) as Ka. pose proof (KEY e tb b Hpb Heb) as Kb.
        assert (sbc_ev v2 gr2 ta = sbc_ev v2 gr2 tb) by (rewrite Ka, Kb, Hab; reflexivity).
        pose proof (proj1 (eq2 e ta tb Hpa Hpb) H) as Pr.
        pose proof (proj2 (eq1 e ta tb Hpa Hpb) Pr) as E1.
        rewrite Hea, Heb in E1. injection E1 as E1. exact E1.
      * apply nd2.
      * intro z. rewrite in_map_iff. split.
        -- intros [a [<- Ha]].
           destruct (rp1 e a Ha) as [ta [Hra [Hpa Hea]]].
           destruct (tot2 e ta Hpa) as [y [Hy Hiny]].
           pose proof (KEY e ta a Hpa Hea) as Ka. rewrite Hy in Ka.
           injection Ka as <-. exact Hiny.
        -- intros Hz.
           destruct (rp2 e z Hz) as [t [Hr [Hp Hev]]].
           destruct (tot1 e t Hp) as [y [Hy Hiny]].
           exists y. split; [|exact Hiny].
           pose proof (KEY e t y Hp Hy) as K. rewrite Hev in K.
           injection K as K. exact (eq_sym K).
  - intros k s t Hkl Hs a Ha.
    assert (Hsort : forall u,
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P s u ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P t (t_fk k u)).
    { intros u Hu.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in *.
      simpl. 
      assert (HL : Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (h_fk k)
        (kb_syms_of (inst_collage P)) = Some ([inr s], inr t)).
      { apply lk_syms. exact Hkl. }
      rewrite HL. simpl in Hu. rewrite Hu.
      unfold Spec.base_decide_cong.srt_eqb.
      destruct (En_eq_dec s s) as [_|n]; [reflexivity|exfalso; apply n; reflexivity]. }
    destruct (rp1 s a Ha) as [r [Hr [Hpr Hevr]]].
    destruct (tot1 t (t_fk k r) (Hsort r Hpr)) as [b [Hb Hinb]].
    assert (Hfk : sv_fk v1 k a = Some b).
    { simpl in Hb. rewrite Hevr in Hb. exact Hb. }
    rewrite Hfk. simpl.
    pose proof (KEY t (t_fk k r) b (Hsort r Hpr) Hb) as K1.
    pose proof (KEY s r a Hpr Hevr) as K2.
    simpl in K1. rewrite K2 in K1. symmetry. exact K1.
  - intros e u Hu.
    destruct (tot1 e u Hu) as [y [Hy _]].
    rewrite Hy. simpl. symmetry. exact (KEY e u y Hu Hy).
Qed.

Print Assumptions sbc_step_iso_rows_proof.
