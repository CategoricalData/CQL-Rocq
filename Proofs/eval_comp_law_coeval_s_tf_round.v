(* Piece eval-comp-law: proof of ecl_cv_tf_round. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage
  Spec.base_instance Spec.base_transform.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_coeval_chain.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface
  Proofs.eval_coeval_chain_tf Proofs.base_decide_sound.

Set Warnings "-register-all".

Lemma cv_tf_round_lookup
    (Ty En Sym Fk Att Gen Sk Obj : Type)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (h : head Ty Sym Fk Att Gen Sk Obj)
    (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
    (e : list (Ty + En) * (Ty + En)) :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h l
    = Some e ->
  exists h', In (h', e) l /\
    Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h'
      = true.
Proof.
  induction l as [|[h0 e0] l IH]; simpl; [discriminate|].
  destruct (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h0) eqn:E.
  - intro H. inversion H; subst. exists h0. split; [left; reflexivity|exact E].
  - intro H. destruct (IH H) as [h' [H1 H2]]. exists h'. split; [right; exact H1|exact H2].
Qed.

(* What an entry of kb_syms_of looks like, by head. *)
Definition cv_tf_round_kind {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (h : head Ty Sym Fk Att Gen Sk Obj) (e : list (Ty + En) * (Ty + En)) : Prop :=
  match h with
  | h_fk _ _ _ _ _ _ _ k => exists e1 e2, e = ([inr e1], inr e2)
  | h_gen _ _ _ _ _ _ _ g => exists en, e = ([], inr en) /\ In (g, en) (col_gens C)
  | _ => exists ty, snd e = inl ty
  end.

Lemma cv_tf_round_entry {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (h : head Ty Sym Fk Att Gen Sk Obj) (e : list (Ty + En) * (Ty + En)) :
  In (h, e) (kb_syms_of C) -> cv_tf_round_kind C h e.
Proof.
  unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
    kb_att_entries, kb_gen_entries, kb_sk_entries.
  rewrite !in_app_iff, !in_map_iff.
  intros [H|[H|[H|[H|[H|H]]]]]; destruct H as [x [H1 H2]].
  - inversion H1; subst. simpl. eauto.
  - inversion H1; subst. simpl. eauto.
  - destruct x as [? [? ?]]. simpl in H1. inversion H1; subst. simpl. eauto.
  - destruct x as [? [? ?]]. simpl in H1. inversion H1; subst. simpl. eauto.
  - destruct x as [? ?]. simpl in H1. inversion H1; subst. simpl. eauto.
  - destruct x as [? ?]. simpl in H1. inversion H1; subst. simpl. eauto.
Qed.

Section Cases.
Context {V Ty En Sym Fk Att G K Obj : Type}.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable P : inst_pres V Ty En Sym Fk Att G K Obj.

Local Abbreviation pen := (Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P).

Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att G K Obj
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec).

Lemma cv_tf_round_pen_unfold (en : En) (t : term V Ty Sym Fk Att G K Obj) :
  pen en t ->
  Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec
    (kb_syms_of (inst_collage P)) [] t = Some (inr en).
Proof. intro H. exact H. Qed.

Lemma cv_tf_round_lk_kind (h : head Ty Sym Fk Att G K Obj) e :
  lk h (kb_syms_of (inst_collage P)) = Some e ->
  exists h', cv_tf_round_kind (inst_collage P) h' e /\
    Spec.base_decide_cong.head_eqb Ty Sym Fk Att G K Obj Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec h h' = true.
Proof.
  intro H. destruct (cv_tf_round_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
    as [h' [H1 H2]].
  exists h'. split; [|exact H2]. apply cv_tf_round_entry. exact H1.
Qed.

Lemma cv_tf_round_gen (en : En) (g : G) :
  pen en (@t_gen V Ty Sym Fk Att G K Obj g) ->
  exists en', In (g, en') (inst_gens P).
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_gen Ty Sym Fk Att G K Obj g) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct (G_eq_dec g g0); [|discriminate]. subst.
  destruct H1 as [en' [_ H3]]. exists en'. simpl in H3. exact H3.
Qed.

Lemma cv_tf_round_var (en : En) (x : V) :
  pen en (@t_var V Ty Sym Fk Att G K Obj x) -> False.
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort Spec.base_decide_cong.ctx_lookup] in H0.
  discriminate.
Qed.

Lemma cv_tf_round_obj (en : En) (o : Obj) (ty : Ty) :
  pen en (@t_obj V Ty Sym Fk Att G K Obj o ty) -> False.
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_obj Ty Sym Fk Att G K Obj o ty) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct ss; [|discriminate]. inversion H0; subst. simpl in H1.
  destruct H1 as [ty' H1]. discriminate.
Qed.

Lemma cv_tf_round_sk (en : En) (s : K) :
  pen en (@t_sk V Ty Sym Fk Att G K Obj s) -> False.
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_sk Ty Sym Fk Att G K Obj s) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct ss; [|discriminate]. inversion H0; subst. simpl in H1.
  destruct H1 as [ty' H1]. discriminate.
Qed.

Lemma cv_tf_round_att (en : En) (a : Att) (u : term V Ty Sym Fk Att G K Obj) :
  pen en (@t_att V Ty Sym Fk Att G K Obj a u) -> False.
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_att Ty Sym Fk Att G K Obj a) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct H1 as [ty' H1]. simpl in H1. subst r.
  destruct ss as [|s0 [|s1 ss]]; try discriminate.
  destruct (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec
    (kb_syms_of (inst_collage P)) [] u); [|discriminate].
  match type of H0 with context [if ?b then _ else _] => destruct b end;
    discriminate.
Qed.

Lemma cv_tf_round_sym (en : En) (f : Sym)
    (l : list (term V Ty Sym Fk Att G K Obj)) :
  pen en (@t_sym V Ty Sym Fk Att G K Obj f l) -> False.
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_sym Ty Sym Fk Att G K Obj f) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct H1 as [ty' H1]. simpl in H1. subst r.
  match type of H0 with context [if ?b then _ else _] => destruct b end;
    inversion H0.
Qed.

Lemma cv_tf_round_fk (en : En) (k : Fk) (a : term V Ty Sym Fk Att G K Obj) :
  pen en (@t_fk V Ty Sym Fk Att G K Obj k a) ->
  exists en0, pen en0 a /\
    forall a', pen en0 a' -> pen en (@t_fk V Ty Sym Fk Att G K Obj k a').
Proof.
  intro H. pose proof (cv_tf_round_pen_unfold _ _ H) as H0.
  cbn [Spec.base_decide_cong.kb_sort] in H0.
  destruct (lk (h_fk Ty Sym Fk Att G K Obj k) (kb_syms_of (inst_collage P)))
    as [[ss r]|] eqn:E; [|discriminate].
  destruct (cv_tf_round_lk_kind _ _ E) as [h' [H1 H2]].
  destruct h'; simpl in H2; try discriminate; simpl in H1.
  destruct H1 as [e1 [e2 H1]]. inversion H1; subst ss r. clear H1.
  destruct (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec
    (kb_syms_of (inst_collage P)) [] a) as [s'|] eqn:Ea; [|discriminate].
  simpl in H0.
  destruct s' as [t'|e']; [simpl in H0; discriminate|].
  simpl in H0. destruct (En_eq_dec e1 e'); [|discriminate].
  subst e'. inversion H0; subst en. clear H0.
  exists e1. split; [exact Ea|].
  intros a' Ha'. unfold Spec.base_saturate_correct.pres_en_term,
    Spec.base_decide_sound.sort_of in Ha' |- *.
  cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb] in Ha' |- *.
  cbn [Spec.base_decide_cong.kb_sort]. rewrite E, Ha'.
  simpl. destruct (En_eq_dec e1 e1); [reflexivity|congruence].
Qed.

End Cases.

Theorem ecl_cv_tf_round_proof : ecl_cv_tf_round.
Proof.
  intros _ V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
    En_eq_dec P P' F B Hsch Hsk Hsk' HF HB HR en t.
  revert en.
  induction t as [x|f l|b a|k a IH|g|s|o ty]; intros en Hen.
  - exfalso. exact (cv_tf_round_var V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en x Hen).
  - exfalso. exact (cv_tf_round_sym V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en f l Hen).
  - exfalso. exact (cv_tf_round_att V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en b a Hen).
  - destruct (cv_tf_round_fk V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en k a Hen)
      as [en0 [Ha Hrec]].
    destruct (IH en0 Ha) as [u [v [T1 [T2 Hp]]]].
    exists (t_fk k u), (t_fk k v).
    split; [simpl; rewrite T1; reflexivity|].
    split; [simpl; rewrite T2; reflexivity|].
    destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
      _ _ _ _ Hp) as [_ [s [S1 S2]]].
    assert (Hv : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
      P en0 v).
    { unfold Spec.base_saturate_correct.pres_en_term.
      unfold Spec.base_saturate_correct.pres_en_term in Ha.
      rewrite Ha in S1. inversion S1; subst s. exact S2. }
    pose proof (Hrec v Hv) as Hv2.
    unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_fk; [exact Hp | exact Hen | exact Hv2].
  - destruct (cv_tf_round_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en g Hen)
      as [en' Hin].
    destruct (HR g en' Hin) as [t' [T Hp]].
    exists (F g), t'.
    split; [exact (ccc_tf_apply_gen G1_eq_dec K1_eq_dec P P' F g en' Hin)|].
    split; [exact T|exact Hp].
  - exfalso. exact (cv_tf_round_sk V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en s Hen).
  - exfalso. exact (cv_tf_round_obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en o ty Hen).
Qed.

Print Assumptions ecl_cv_tf_round_proof.
