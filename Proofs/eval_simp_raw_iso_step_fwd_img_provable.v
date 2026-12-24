(* Step fwd_img_provable of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v). The image u of a null y under
   esr_fwd is the reprT of R's value v of y. By eval_simp_raw_iso_talg.v,
   t_sk y and v are tprov-equal from A's equations; tprov is lifted into
   the relation `rel` on reprTs of P1: equal, or pres_provable in P1, or
   both without a sort (the equal-or-unsorted trick makes symbol
   congruence go through without assuming sibling arguments are sorted;
   dropped equations of eval_inst_eqs are the identical ones). *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Import Spec.base_term Spec.base_talg.
From CqlCoq Require Spec.base_instance Spec.base_transform Spec.base_talg_simplify
  Spec.base_saturate Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_collage Spec.eval_inst Spec.eval_trans
  Proofs.base_saturate Proofs.base_decide_sound Proofs.base_term
  Proofs.base_inst_model_sound_lookup Proofs.eval_simp_raw_iso_nv
  Proofs.eval_simp_raw_iso_talg Proofs.eval_functor.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Section Sorts.
  Variables V Ty Sym Fk Att En Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation sop := (fun t : tm => Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P)) [] t).
  Local Notation pv := (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P).

  Definition rel (u v : tm) : Prop :=
    u = v \/ pv u v \/ (sop u = None /\ sop v = None).

  Lemma pv_ws u v : pv u v -> sop u = sop v /\ sop u <> None.
  Proof.
    intro H.
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec _ _ _ _ H) as [_ [s [Hl Hr]]].
    rewrite Hl, Hr. split; [reflexivity | discriminate].
  Qed.

  Lemma pv_refl_sorted u s : sop u = Some s -> pv u u.
  Proof.
    intro H. unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_refl; [|exact H].
    intros x s0 [].
  Qed.

  Lemma rel_sop u v : rel u v -> sop u = sop v.
  Proof.
    intros [<-|[H|[H1 H2]]]; [reflexivity | exact (proj1 (pv_ws _ _ H)) | congruence].
  Qed.

  Lemma rel_refl u : rel u u.
  Proof. left. reflexivity. Qed.

  Lemma rel_sym u v : rel u v -> rel v u.
  Proof.
    intros [<-|[H|[H1 H2]]]; [left; reflexivity | right; left | right; right].
    - unfold Spec.base_saturate_correct.pres_provable in *.
      eapply Spec.base_decide_sound.pv_symm; exact H.
    - split; assumption.
  Qed.

  Lemma rel_trans u v w : rel u v -> rel v w -> rel u w.
  Proof.
    intros [<-|[H|[H1 H2]]] H'; [exact H' | | ].
    - destruct H' as [<-|[H'|[H1 H2]]].
      + right; left; exact H.
      + right; left. unfold Spec.base_saturate_correct.pres_provable in *.
        eapply Spec.base_decide_sound.pv_trans; [exact H | exact H'].
      + exfalso. exact (proj2 (pv_ws _ _ H) (eq_trans (proj1 (pv_ws _ _ H)) H1)).
    - destruct H' as [<-|[H'|[H3 H4]]].
      + right; right; split; assumption.
      + exfalso. exact (proj2 (pv_ws _ _ H') H2).
      + right; right; split; assumption.
  Qed.

  Lemma sym_sort_dir f (args args' : list tm) :
    Forall2 (fun u v => sop u = sop v) args args' ->
    forall s, sop (t_sym f args) = Some s -> sop (t_sym f args') = Some s.
  Proof.
    intros Hs s H. unfold Spec.base_decide_sound.sort_of in *.
    apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in H as [ss [E HF]].
    apply Proofs.base_inst_model_sound_lookup.ks_sym_iff. exists ss. split; [exact E|].
    clear E. revert ss HF. induction Hs as [|a b l l' Hab Hl IH]; intros ss HF.
    - inversion HF; subst. constructor.
    - inversion HF as [|? s0 ? ss' H1 H2]; subst. constructor.
      + unfold Spec.base_decide_sound.sort_of in Hab. rewrite <- Hab. exact H1.
      + exact (IH _ H2).
  Qed.

  Lemma sym_sort_eq f (args args' : list tm) :
    Forall2 (fun u v => sop u = sop v) args args' ->
    sop (t_sym f args) = sop (t_sym f args').
  Proof.
    intro Hs.
    assert (Hs' : Forall2 (fun u v => sop u = sop v) args' args).
    { clear -Hs. induction Hs; constructor; auto. }
    destruct (sop (t_sym f args)) as [s|] eqn:E.
    - symmetry. exact (sym_sort_dir f args args' Hs s E).
    - destruct (sop (t_sym f args')) as [s'|] eqn:E'; [|reflexivity].
      pose proof (sym_sort_dir f args' args Hs' s' E') as H. congruence.
  Qed.

  Lemma sym_args_sorted f args s :
    sop (t_sym f args) = Some s ->
    exists ss, Forall2 (fun u s0 => sop u = Some s0) args ss.
  Proof.
    intro H. unfold Spec.base_decide_sound.sort_of in H.
    apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in H as [ss [_ HF]].
    exists ss. exact HF.
  Qed.

  Lemma rel_args_pv (args args' : list tm) (ss : list (Ty + En)) :
    Forall2 rel args args' ->
    Forall2 (fun u s0 => sop u = Some s0) args ss ->
    Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P)) [] args args'.
  Proof.
    intro Hr. revert ss. induction Hr as [|a b l l' Hab Hl IH]; intros ss HF.
    - constructor.
    - inversion HF as [|? s0 ? ss' H1 H2]; subst. constructor.
      + destruct Hab as [<-|[H|[H3 H4]]].
        * eapply Spec.base_decide_sound.pv_refl; [intros x s1 [] | exact H1].
        * exact H.
        * congruence.
      + exact (IH ss' H2).
  Qed.

  Lemma rel_cong f (args args' : list tm) :
    Forall2 rel args args' -> rel (t_sym f args) (t_sym f args').
  Proof.
    intro Hr.
    assert (Hs : Forall2 (fun u v => sop u = sop v) args args').
    { clear -Hr. induction Hr; constructor; [exact (rel_sop _ _ H) | exact IHHr]. }
    pose proof (sym_sort_eq f args args' Hs) as Hf.
    destruct (sop (t_sym f args)) as [s|] eqn:E.
    - right. left.
      destruct (sym_args_sorted f args s E) as [ss HF].
      unfold Spec.base_saturate_correct.pres_provable.
      eapply Spec.base_decide_sound.pv_sym with (s := s).
      + intros x s0 [].
      + exact (rel_args_pv args args' ss Hr HF).
      + exact E.
      + exact (eq_sym Hf).
    - right. right. split; [exact E | exact (eq_sym Hf)].
  Qed.
End Sorts.

Section Lift.
  Variables V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Local Notation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation ygen := (talg_gen Sk Att1).
  Local Notation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Notation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Variable row_dec : forall x y : row, {x = y} + {x <> y}.
  Variable ygen_dec : forall x y : ygen, {x = y} + {x <> y}.
  Variable P : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj.
  Local Notation RL := (rel V Ty Sym Fk2 Att2 En2 row ygen Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P).
  Local Notation NV := (Proofs.eval_simp_raw_iso_nv.Nv V Ty Sym Sk Att1 Obj).
  Local Notation rep := (fun t : ttm => (Spec.eval_trans.eval_reprT t : rtm + ttm)).

  Definition prvT (a b : ttm) : Prop :=
    NV a /\ NV b /\ forall ra rb, rep a = inl ra -> rep b = inl rb -> RL ra rb.

  Lemma rgo_f2 (args : list ttm) ras :
    Proofs.eval_simp_raw_iso_nv.rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args = inl ras ->
    Forall2 (fun a r => rep a = inl r) args ras.
  Proof.
    revert ras. induction args as [|a args IH]; intros ras H; cbn [Proofs.eval_simp_raw_iso_nv.rgo] in H.
    - injection H as <-. constructor.
    - destruct (rep a) as [u'|b] eqn:E1; [|discriminate].
      destruct (Proofs.eval_simp_raw_iso_nv.rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args)
        as [us'|b] eqn:E2; [|discriminate].
      injection H as <-. constructor; [exact E1 | exact (IH _ eq_refl)].
  Qed.

  Lemma f2_comb {A B C D : Type} (P1 : A -> B -> Prop) (R1 : A -> C -> Prop)
      (R2 : B -> D -> Prop) (Q : C -> D -> Prop) l1 l2 m1 m2 :
    Forall2 P1 l1 l2 -> Forall2 R1 l1 m1 -> Forall2 R2 l2 m2 ->
    (forall a b x y, P1 a b -> R1 a x -> R2 b y -> Q x y) -> Forall2 Q m1 m2.
  Proof.
    intros H1. revert m1 m2. induction H1 as [|a b l l' Hab Hl IH]; intros m1 m2 H2 H3 HQ.
    - inversion H2; inversion H3; constructor.
    - inversion H2; subst. inversion H3; subst. constructor.
      + eapply HQ; eassumption.
      + eapply IH; eassumption.
  Qed.

  Lemma f2_nv (args args' : list ttm) :
    Forall2 prvT args args' -> Forall NV args /\ Forall NV args'.
  Proof.
    intro H. induction H as [|a b l l' [Na [Nb _]] _ [IH1 IH2]]; split; constructor; auto.
  Qed.

  Lemma prvT_cong f (args args' : list ttm) :
    Forall2 prvT args args' -> prvT (t_sym f args) (t_sym f args').
  Proof.
    intro H. destruct (f2_nv args args' H) as [N1 N2].
    split; [constructor; exact N1|]. split; [constructor; exact N2|].
    intros ra rb Ha Hb.
    rewrite Proofs.eval_simp_raw_iso_nv.reprT_sym in Ha, Hb.
    destruct (Proofs.eval_simp_raw_iso_nv.rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args)
      as [as1|] eqn:E1; [|discriminate].
    destruct (Proofs.eval_simp_raw_iso_nv.rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args')
      as [as2|] eqn:E2; [|discriminate].
    injection Ha as <-. injection Hb as <-.
    apply rel_cong. refine (f2_comb prvT _ _ _ args args' as1 as2 H (rgo_f2 _ _ E1) (rgo_f2 _ _ E2) _).
    intros a b x y [_ [_ Hp]] Hx Hy. exact (Hp x y Hx Hy).
  Qed.

  Lemma lift_cong (E : list (ttm * ttm)) :
    Proofs.eval_simp_raw_iso_nv.NvEqs V Ty Sym Sk Att1 Obj E ->
    (forall a b ra rb, In (a, b) E -> rep a = inl ra -> rep b = inl rb -> RL ra rb) ->
    Proofs.eval_simp_raw_iso_talg.IsCong V Ty Sym Sk Att1 Obj E prvT.
  Proof.
    intros HN Hax. constructor.
    - intros a b Hin. destruct (HN a b Hin) as [Na Nb]. split; [exact Na|]. split; [exact Nb|].
      intros ra rb Ha Hb. exact (Hax a b ra rb Hin Ha Hb).
    - intros t Nt. split; [exact Nt|]. split; [exact Nt|]. intros ra rb Ha Hb.
      rewrite Ha in Hb. injection Hb as <-. apply rel_refl.
    - intros a b [Na [Nb H]]. split; [exact Nb|]. split; [exact Na|].
      intros ra rb Ha Hb. apply rel_sym. exact (H rb ra Hb Ha).
    - intros a b c [Na [Nb H1]] [_ [Nc H2]]. split; [exact Na|]. split; [exact Nc|].
      intros ra rc Ha Hc.
      destruct (Proofs.eval_simp_raw_iso_nv.nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj b Nb)
        as [rb Hb].
      eapply rel_trans; [exact (H1 ra rb Ha Hb) | exact (H2 rb rc Hb Hc)].
    - intros f args args' H. exact (prvT_cong f args args' H).
  Qed.
End Lift.

Section EqsKeep.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma esm_in {A B : Type} (f : A -> B + talg_term V Ty Sym Sk Att1 Obj) (l : list A) xs :
    Spec.eval_trans.eval_sum_map f l = inl xs ->
    forall a x, In a l -> f a = inl x -> In x xs.
  Proof.
    revert xs. induction l as [|a0 l IH]; intros xs H a x Ha Hx; [destruct Ha|].
    cbn [Spec.eval_trans.eval_sum_map] in H.
    destruct (f a0) as [x0|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
    injection H as <-. destruct Ha as [<-|Ha].
    - rewrite Hx in E1. injection E1 as <-. left. reflexivity.
    - right. exact (IH xs' eq_refl a x Ha Hx).
  Qed.

  Lemma eqs_keep (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) e :
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o = inl e ->
    forall a b ra rb,
      In (a, b) (talg_eqs (Spec.eval_inst.evo_talg o)) ->
      (Spec.eval_trans.eval_reprT a : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl ra ->
      (Spec.eval_trans.eval_reprT b : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl rb ->
      ra = rb \/ In (Spec.base_instance.Build_inst_eq ra rb) e.
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs. intro H.
    destruct (Spec.eval_trans.eval_sum_map _ _) as [g2|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (talg_eqs _)) as [g3|b] eqn:E2; [|discriminate].
    injection H as <-. intros a b ra rb Hin Ha Hb.
    assert (Hf : (fun ab : talg_term V Ty Sym Sk Att1 Obj * talg_term V Ty Sym Sk Att1 Obj =>
       match (Spec.eval_trans.eval_reprT (fst ab) : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) with
       | inl a0 => match (Spec.eval_trans.eval_reprT (snd ab) : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) with
         | inl b' => inl (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec a0 b')
         | inr b0 => inr b0 end
       | inr b0 => inr b0 end) (a, b)
       = inl (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec ra rb)).
    { cbn [fst snd]. rewrite Ha, Hb. reflexivity. }
    pose proof (esm_in _ _ _ E2 (a, b) _ Hin Hf) as Hk.
    unfold Spec.eval_trans.eval_keep in Hk.
    destruct (Spec.base_term.term_eqb _ _ _ _ _ _ _ _ ra rb) eqn:Et.
    - left. apply (proj1 (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk2 Att2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec ra rb)). exact Et.
    - right. apply in_or_app. right. apply in_concat. exists [Spec.base_instance.Build_inst_eq ra rb].
      split; [exact Hk | left; reflexivity].
  Qed.
End EqsKeep.

Section SkSorted.
  Variables V Ty Sym Fk Att En Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Lemma sk_sorted y ty :
    In (y, ty) (Spec.base_instance.inst_sks P) ->
    exists s, Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P)) []
      (t_sk y) = Some s.
  Proof.
    intro Hin.
    assert (Hk : exists ty0, Spec.base_saturate.key_lookup Sk_eq_dec y
                    (Spec.base_instance.inst_sks P) = Some ty0).
    { induction (Spec.base_instance.inst_sks P) as [|[k0 t0] l IH]; [destruct Hin|].
      cbn [Spec.base_saturate.key_lookup]. destruct (Sk_eq_dec y k0) as [_|Hne].
      - eexists; reflexivity.
      - apply IH. destruct Hin as [H|H]; [|exact H].
        injection H as H1 _. exfalso. exact (Hne (eq_sym H1)). }
    destruct Hk as [ty0 Hk]. exists (inl ty0).
    unfold Spec.base_decide_sound.sort_of.
    apply Proofs.base_inst_model_sound_lookup.ks_sk_iff.
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
      Spec.base_collage.col_to_kb].
    rewrite Proofs.base_inst_model_sound_lookup.sk_lk.
    cbn [Spec.base_collage.inst_collage Spec.base_collage.col_sks
      Spec.base_collage.sch_collage app].
    rewrite Hk. reflexivity.
  Qed.
End SkSorted.

Lemma step_fwd_img_provable_proof : step_fwd_img_provable.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Q T A q reduction R o1 o2 e1 e2 F row_dec ygen_dec P1 P2
    H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_sorted H_fwd y ty u Hin Himg.
  pose proof (Proofs.eval_functor.eval_inst_talg V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o1 H_raw) as HA.
  pose proof (Proofs.eval_simp_raw_iso_nv.eqs_nv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 e1 H_eqs1) as HN.
  rewrite HA in HN.
  (* the image is the reprT of R's value *)
  assert (Himg' : exists v, Spec.base_talg_simplify.ts_value Att1_eq_dec Sk_eq_dec R y = Some v /\
      (Spec.eval_trans.eval_reprT v : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl u).
  { unfold esr_fwd in H_fwd.
    destruct (esr_sk_images Att1_eq_dec Sk_eq_dec R (Spec.base_instance.inst_sks P1))
      as [ss|e] eqn:Hss; [|discriminate].
    injection H_fwd as <-.
    unfold Spec.base_transform.tf_sk_img in Himg. cbn [Spec.base_transform.tf_sks] in Himg.
    clear -Hss Himg.
    revert ss Hss Himg.
    induction (Spec.base_instance.inst_sks P1) as [|[y0 t0] sks IH]; intros ss Hss Himg.
    - cbn in Hss. injection Hss as <-. discriminate.
    - cbn [esr_sk_images] in Hss.
      destruct (esr_sk_image Att1_eq_dec Sk_eq_dec R y0) as [u0|e] eqn:E0; [|discriminate].
      destruct (esr_sk_images Att1_eq_dec Sk_eq_dec R sks) as [l|e] eqn:E1; [|discriminate].
      injection Hss as <-. cbn [Spec.base_term_type.assoc_lookup] in Himg.
      destruct (ygen_dec y y0) as [->|Hne].
      + injection Himg as <-. unfold esr_sk_image in E0.
        destruct (Spec.base_talg_simplify.ts_value Att1_eq_dec Sk_eq_dec R y0) as [v|] eqn:Ev;
          [|discriminate].
        destruct (Spec.eval_trans.eval_reprT v : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) as [u1|b] eqn:Er; [|discriminate].
        injection E0 as <-. exists v. split; [reflexivity | assumption].
      + exact (IH l eq_refl Himg). }
  destruct Himg' as [v [Hv Hr]].
  assert (Hax : forall a b ra rb, In (a, b) (talg_eqs A) ->
      (Spec.eval_trans.eval_reprT a : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl ra ->
      (Spec.eval_trans.eval_reprT b : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl rb ->
      rel V Ty Sym Fk2 Att2 En2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P1 ra rb).
  { intros a b ra rb Hab Ha Hb.
    destruct (eqs_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1 e1 H_eqs1 a b ra rb (eq_ind_r (fun X => In (a, b) (talg_eqs X)) Hab HA) Ha Hb)
      as [E|E].
    - left. exact E.
    - right. left. exact (H_sorted _ E). }
  pose proof (Proofs.eval_simp_raw_iso_talg.tn_value_prov V Ty Sym Sk Att1 Obj V_eq_dec
    Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R y v HN H_simp Hv) as Hp.
  pose proof (Proofs.eval_simp_raw_iso_talg.tp_lift V Ty Sym Sk Att1 Obj (talg_eqs A)
    (prvT V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec En2_eq_dec row_dec ygen_dec P1) _ _ Hp
    (lift_cong V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec row_dec ygen_dec P1 (talg_eqs A) HN Hax))
    as [_ [_ Hq]].
  specialize (Hq (t_sk y) u eq_refl Hr).
  destruct (sk_sorted V Ty Sym Fk2 Att2 En2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P1 y ty Hin) as [s Hs].
  destruct Hq as [E|[H|[H1 H2]]].
  - subst u. exact (pv_refl_sorted V Ty Sym Fk2 Att2 En2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P1 _ s Hs).
  - eapply Spec.base_decide_sound.pv_symm. exact H.
  - congruence.
Qed.
