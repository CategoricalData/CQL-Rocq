(* Proofs for piece base-trivial-check. Statements: Spec/base_trivial_check.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   inhab_sorts_iff_proof is not here yet (see the note at the end of this file). *)

From Stdlib Require Import List String Ascii Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_trivial_check.

(* ------------------------------------------------------------------ *)
(* Helpers about the loop triv_scan.                                    *)
(* ------------------------------------------------------------------ *)

Lemma ans_cases (a : decide_answer) :
  answer_decided a = true -> a = d_equal \/ a = d_not_equal.
Proof.
  intro H. destruct a as [|  | w].
  - left. reflexivity.
  - right. reflexivity.
  - simpl in H. discriminate H.
Qed.

Lemma scan_none_equal {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
    (ss : list (Ty + En)) :
  (forall s, In s ss -> triv_ask q x y s = d_not_equal) ->
  triv_scan q x y ss = inr [].
Proof.
  induction ss as [|s ss IH]; intro Hall.
  - reflexivity.
  - cbn [triv_scan].
    rewrite (Hall s (or_introl eq_refl)).
    cbn.
    apply IH. intros t Ht. apply Hall. right. exact Ht.
Qed.

Lemma scan_inl_spec {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
    (ss : list (Ty + En)) (why : decide_reason) :
  triv_scan q x y ss = inl why ->
  exists s, In s ss /\ triv_ask q x y s = d_undecided why.
Proof.
  induction ss as [|s ss IH]; intro H.
  - cbn [triv_scan] in H. discriminate H.
  - cbn [triv_scan] in H.
    destruct (triv_ask q x y s) as [|  | w] eqn:Ha; try rewrite Ha in H.
    + destruct (triv_scan q x y ss) as [w'|ts] eqn:Hs; try rewrite Hs in H.
      * cbn in H. destruct (IH H) as [s0 [Hin0 Hu0]].
        exists s0. split; [right; exact Hin0 | exact Hu0].
      * cbn in H. discriminate H.
    + destruct (triv_scan q x y ss) as [w'|ts] eqn:Hs; try rewrite Hs in H.
      * cbn in H. destruct (IH H) as [s0 [Hin0 Hu0]].
        exists s0. split; [right; exact Hin0 | exact Hu0].
      * cbn in H. discriminate H.
    + cbn in H. injection H as <-.
      exists s. split; [left; reflexivity | exact Ha].
Qed.

Lemma scan_inr_spec {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
    (ss : list (Ty + En)) (ts : list (Ty + En)) :
  triv_scan q x y ss = inr ts ->
  (forall s, In s ts <-> In s ss /\ triv_ask q x y s = d_equal) /\
  (forall s, In s ss -> answer_decided (triv_ask q x y s) = true).
Proof.
  revert ts. induction ss as [|s ss IH]; intros ts H.
  - cbn [triv_scan] in H. injection H as <-.
    split.
    + intro t. split.
      * intro F. contradiction.
      * intros [F _]. contradiction.
    + intros t F. contradiction.
  - cbn [triv_scan] in H.
    destruct (triv_ask q x y s) as [|  | w] eqn:Ha; try rewrite Ha in H.
    + destruct (triv_scan q x y ss) as [w'|ts'] eqn:Hs; try rewrite Hs in H.
      * cbn in H. discriminate H.
      * cbn in H. injection H as <-.
        destruct (IH ts' eq_refl) as [Hm Hd].
        split.
        -- intro t. split.
           ++ intros [Hh | Ht].
              ** subst t. split; [left; reflexivity | exact Ha].
              ** destruct (proj1 (Hm t) Ht) as [Hin Heq].
                 split; [right; exact Hin | exact Heq].
           ++ intros [[Hh | Hin] Heq].
              ** left. exact Hh.
              ** right. apply (proj2 (Hm t)). split; assumption.
        -- intros t [Hh | Ht].
           ++ subst t. rewrite Ha. reflexivity.
           ++ apply Hd. exact Ht.
    + destruct (triv_scan q x y ss) as [w'|ts'] eqn:Hs; try rewrite Hs in H.
      * cbn in H. discriminate H.
      * cbn in H. injection H as <-.
        destruct (IH ts' eq_refl) as [Hm Hd].
        split.
        -- intro t. split.
           ++ intro Ht. destruct (proj1 (Hm t) Ht) as [Hin Heq].
              split; [right; exact Hin | exact Heq].
           ++ intros [[Hh | Hin] Heq].
              ** subst t. rewrite Ha in Heq. discriminate Heq.
              ** apply (proj2 (Hm t)). split; assumption.
        -- intros t [Hh | Ht].
           ++ subst t. rewrite Ha. reflexivity.
           ++ apply Hd. exact Ht.
    + cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Unfolding the check.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma triv_skipped_ok_proof : triv_skipped_ok.
Proof.
  unfold triv_skipped_ok.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y H.
  unfold triviality_check.
  rewrite H.
  reflexivity.
Qed.

Lemma triv_not_fresh_iff_proof : triv_not_fresh_iff.
Proof.
  unfold triv_not_fresh_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y H.
  unfold triviality_check.
  rewrite H.
  destruct (fresh_pair_ok V_eq_dec x y th) eqn:Hf.
  - cbn.
    match goal with
    | |- context [triv_scan ?q' ?x' ?y' ?ss'] =>
        destruct (triv_scan q' x' y' ss') as [w|[|s ts]]
    end; cbn; split; intro F; discriminate F.
  - split; intros; reflexivity.
Qed.

Lemma triv_free_ok_proof : triv_free_ok.
Proof.
  unfold triv_free_ok.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th x y H.
  unfold triviality_check.
  destruct (entry_does_check e && opt && supports); [ | reflexivity].
  rewrite H.
  assert (Hne : x <> y).
  { unfold fresh_pair_ok in H. revert H.
    destruct (V_eq_dec x y) as [E|N]; intro H.
    - cbn in H. discriminate H.
    - exact N. }
  assert (Hall : forall s, triv_ask
      (@free_question V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) x y s
      = d_not_equal).
  { intro s. unfold triv_ask, free_question.
    cbn [term_eqb].
    destruct (V_eq_dec x y) as [E|N].
    - exfalso. exact (Hne E).
    - reflexivity. }
  match goal with
  | |- context [triv_scan ?q' ?x' ?y' ?ss'] =>
      rewrite (scan_none_equal q' x' y' ss' (fun s _ => Hall s))
  end.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The check, when it runs with fresh names.                           *)
(* ------------------------------------------------------------------ *)

Lemma triv_ok_iff_proof : triv_ok_iff.
Proof.
  unfold triv_ok_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y Hg Hf.
  unfold triviality_check.
  rewrite Hg, Hf. cbn.
  match goal with
  | |- context [triv_scan ?q' ?x' ?y' ?ss'] =>
      destruct (triv_scan q' x' y' ss') as [w|[|s ts]] eqn:Hs
  end.
  - split; [intro F; discriminate F | intro H2].
    destruct (scan_inl_spec _ _ _ _ _ Hs) as [s0 [Hin0 Hu0]].
    rewrite (H2 s0 Hin0) in Hu0. discriminate Hu0.
  - destruct (scan_inr_spec _ _ _ _ _ Hs) as [Hm Hd].
    split.
    + intros _ s Hin. specialize (Hd s Hin).
      destruct (ans_cases _ Hd) as [Heq | Hne].
      * exfalso. pose proof (proj2 (Hm s) (conj Hin Heq)) as Hc.
        simpl in Hc. contradiction.
      * exact Hne.
    + intros _. reflexivity.
  - split; [intro F; discriminate F | intro H2].
    destruct (scan_inr_spec _ _ _ _ _ Hs) as [Hm _].
    destruct (proj1 (Hm s) (or_introl eq_refl)) as [Hin Heq].
    rewrite (H2 s Hin) in Heq. discriminate Heq.
Qed.

Lemma triv_equal_refuses_proof : triv_equal_refuses.
Proof.
  unfold triv_equal_refuses.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y s.
  cbv zeta.
  intros Hg Hf Hdec Hin Heq.
  unfold triviality_check.
  rewrite Hg, Hf. cbn.
  match goal with
  | |- context [triv_scan ?q' ?x' ?y' ?ss'] =>
      destruct (triv_scan q' x' y' ss') as [w|[|s' ts]] eqn:Hs
  end.
  - exfalso. destruct (scan_inl_spec _ _ _ _ _ Hs) as [s0 [Hin0 Hu0]].
    specialize (Hdec s0 Hin0). rewrite Hu0 in Hdec. simpl in Hdec. discriminate Hdec.
  - exfalso. destruct (scan_inr_spec _ _ _ _ _ Hs) as [Hm _].
    pose proof (proj2 (Hm s) (conj Hin Heq)) as Hc. simpl in Hc. contradiction.
  - exists (s' :: ts). reflexivity.
Qed.

Lemma triv_undecided_refuses_proof : triv_undecided_refuses.
Proof.
  unfold triv_undecided_refuses.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y s why0 Hg Hf Hin Hu.
  unfold triviality_check.
  rewrite Hg, Hf. cbn.
  match goal with
  | |- context [triv_scan ?q' ?x' ?y' ?ss'] =>
      destruct (triv_scan q' x' y' ss') as [w|[|s' ts]] eqn:Hs
  end.
  - exists w. reflexivity.
  - exfalso. destruct (scan_inr_spec _ _ _ _ _ Hs) as [_ Hd].
    specialize (Hd s Hin). rewrite Hu in Hd. simpl in Hd. discriminate Hd.
  - exfalso. destruct (scan_inr_spec _ _ _ _ _ Hs) as [_ Hd].
    specialize (Hd s Hin). rewrite Hu in Hd. simpl in Hd. discriminate Hd.
Qed.

(* ------------------------------------------------------------------ *)
(* The refusals as trivial and as error.                               *)
(* ------------------------------------------------------------------ *)

Lemma triv_error_spec_proof : triv_error_spec.
Proof.
  unfold triv_error_spec.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y why H.
  unfold triviality_check in H.
  destruct (entry_does_check e && opt && supports) eqn:Hg; rewrite ?Hg in H; cbn in H.
  - destruct (fresh_pair_ok V_eq_dec x y th) eqn:Hf; rewrite ?Hf in H; cbn in H.
    + match type of H with
      | context [triv_scan ?q' ?x' ?y' ?ss'] =>
          destruct (triv_scan q' x' y' ss') as [w|[|s ts]] eqn:Hs
      end.
      * try rewrite Hs in H. cbn in H. injection H as <-.
        exact (scan_inl_spec _ _ _ _ _ Hs).
      * try rewrite Hs in H. cbn in H. discriminate H.
      * try rewrite Hs in H. cbn in H. discriminate H.
    + discriminate H.
  - discriminate H.
Qed.

Lemma triv_trivial_spec_proof : triv_trivial_spec.
Proof.
  unfold triv_trivial_spec.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    e opt supports th q x y ss H.
  cbv zeta.
  unfold triviality_check in H.
  destruct (entry_does_check e && opt && supports) eqn:Hg; rewrite ?Hg in H; cbn in H.
  - destruct (fresh_pair_ok V_eq_dec x y th) eqn:Hf; rewrite ?Hf in H; cbn in H.
    + match type of H with
      | context [triv_scan ?q' ?x' ?y' ?ss'] =>
          destruct (triv_scan q' x' y' ss') as [w|[|s ts]] eqn:Hs
      end.
      * try rewrite Hs in H. cbn in H. discriminate H.
      * try rewrite Hs in H. cbn in H. discriminate H.
      * try rewrite Hs in H. cbn in H. injection H as <-.
        destruct (scan_inr_spec _ _ _ _ _ Hs) as [Hm Hd].
        split; [intro F; discriminate F | ].
        split; [exact Hm | exact Hd].
    + discriminate H.
  - discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* inhab_sorts_iff.                                                     *)
(* ------------------------------------------------------------------ *)

From Stdlib Require Import Lia.

Section Inhab.
  Context {Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.

  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ent := (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))%type.
  Local Abbreviation mem := (triv_srt_mem Ty_eq_dec En_eq_dec).

  Lemma srt_eqb_true (s1 s2 : srt) :
    triv_srt_eqb Ty_eq_dec En_eq_dec s1 s2 = true <-> s1 = s2.
  Proof.
    destruct s1 as [a|a], s2 as [b|b]; cbn.
    - destruct (Ty_eq_dec a b); split; intro H; congruence.
    - split; intro H; congruence.
    - split; intro H; congruence.
    - destruct (En_eq_dec a b); split; intro H; congruence.
  Qed.

  Lemma mem_iff (s : srt) (l : list srt) : mem s l = true <-> In s l.
  Proof.
    unfold triv_srt_mem. rewrite existsb_exists. split.
    - intros [x [Hx He]]. apply srt_eqb_true in He. subst. exact Hx.
    - intro H. exists s. split; [exact H | apply srt_eqb_true; reflexivity].
  Qed.

  Definition closed (es : list ent) (inh : list srt) : Prop :=
    forall h args r, In (h, (args, r)) es ->
      (forall a, In a args -> In a inh) -> In r inh.

  Definition hcnt (r : srt) (l : list srt) : nat :=
    if mem r l then 0 else 1.
  Arguments hcnt : simpl never.

  Fixpoint Mcnt (es : list ent) (inh : list srt) : nat :=
    match es with
    | [] => 0
    | (_, (_, r)) :: es' => hcnt r inh + Mcnt es' inh
    end.
  Arguments Mcnt : simpl never.

  Lemma Mcnt_cons h args r es' inh :
    Mcnt ((h, (args, r)) :: es') inh = hcnt r inh + Mcnt es' inh.
  Proof. reflexivity. Qed.

  Lemma Mcnt_nil inh : Mcnt [] inh = 0.
  Proof. reflexivity. Qed.

  Lemma hcnt_le r a b :
    (forall s, In s a -> In s b) -> hcnt r b <= hcnt r a.
  Proof.
    intro H. unfold hcnt.
    destruct (mem r a) eqn:Ha; destruct (mem r b) eqn:Hb; try lia.
    exfalso.
    assert (mem r b = true) by (apply mem_iff; apply H; apply mem_iff; exact Ha).
    congruence.
  Qed.

  Lemma Mcnt_anti es a b :
    (forall s, In s a -> In s b) -> Mcnt es b <= Mcnt es a.
  Proof.
    induction es as [|[h [args r]] es' IH]; intro H.
    - rewrite !Mcnt_nil. lia.
    - rewrite !Mcnt_cons.
      pose proof (hcnt_le r a b H). pose proof (IH H). lia.
  Qed.

  Lemma Mcnt_le_len es inh : Mcnt es inh <= List.length es.
  Proof.
    induction es as [|[h [args r]] es' IH].
    - rewrite Mcnt_nil. cbn. lia.
    - rewrite Mcnt_cons. cbn [List.length].
      unfold hcnt. destruct (mem r inh); lia.
  Qed.

  Lemma pass_mono (es : list ent) (inh : list srt) :
    forall s, In s inh -> In s (fst (inhab_pass Ty_eq_dec En_eq_dec es inh)).
  Proof.
    induction es as [|[h [args r]] es' IH] in inh |- *; intros s Hs.
    - exact Hs.
    - cbn [inhab_pass].
      destruct (forallb (fun t => mem t inh) args).
      + destruct (mem r inh).
        * exact (IH inh s Hs).
        * pose proof (IH (inh ++ [r]) s (in_or_app _ _ _ (or_introl Hs))) as H.
          revert H.
          destruct (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r])) as [x c].
          cbn. exact (fun H => H).
      + exact (IH inh s Hs).
  Qed.

  Lemma pass_sound (Q : srt -> Prop) (es : list ent) :
    (forall h args r, In (h, (args, r)) es ->
       (forall a, In a args -> Q a) -> Q r) ->
    forall inh, (forall s, In s inh -> Q s) ->
    forall s, In s (fst (inhab_pass Ty_eq_dec En_eq_dec es inh)) -> Q s.
  Proof.
    induction es as [|[h [args r]] es' IH]; intros Hq inh Hinh s Hs.
    - exact (Hinh s Hs).
    - assert (Hq' : forall h0 args0 r0, In (h0, (args0, r0)) es' ->
                (forall a, In a args0 -> Q a) -> Q r0)
        by (intros h0 a0 r0 Hin; exact (Hq h0 a0 r0 (or_intror Hin))).
      cbn [inhab_pass] in Hs.
      destruct (forallb (fun t => mem t inh) args) eqn:Hf.
      + destruct (mem r inh) eqn:Hm.
        * exact (IH Hq' inh Hinh s Hs).
        * assert (Hinh' : forall s0, In s0 (inh ++ [r]) -> Q s0).
          { intros s0 H0. apply in_app_iff in H0. destruct H0 as [H0|[H0|F]].
            - exact (Hinh s0 H0).
            - subst s0. apply (Hq h args r (or_introl eq_refl)).
              intros a Ha. apply Hinh. apply mem_iff.
              exact (proj1 (forallb_forall _ _) Hf a Ha).
            - destruct F. }
          pose proof (IH Hq' (inh ++ [r]) Hinh' s) as H.
          revert Hs H.
          destruct (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r])) as [x c].
          cbn. intros Hs H. exact (H Hs).
      + exact (IH Hq' inh Hinh s Hs).
  Qed.

  Lemma pass_unchanged (es : list ent) (inh : list srt) :
    snd (inhab_pass Ty_eq_dec En_eq_dec es inh) = false ->
    fst (inhab_pass Ty_eq_dec En_eq_dec es inh) = inh /\ closed es inh.
  Proof.
    induction es as [|[h [args r]] es' IH] in inh |- *; intro H.
    - split; [reflexivity |]. intros h args r Hin. destruct Hin.
    - cbn [inhab_pass] in H |- *.
      destruct (forallb (fun t => mem t inh) args) eqn:Hf.
      + destruct (mem r inh) eqn:Hm.
        * destruct (IH inh H) as [E Hc]. split; [exact E |].
          intros h' args' r' Hin Hargs. destruct Hin as [Heq|Hin].
          -- inversion Heq; subst. apply mem_iff. exact Hm.
          -- exact (Hc _ _ _ Hin Hargs).
        * exfalso. revert H.
          destruct (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r])) as [x c].
          cbn. intro H. discriminate H.
      + destruct (IH inh H) as [E Hc]. split; [exact E |].
        intros h' args' r' Hin Hargs. destruct Hin as [Heq|Hin].
        * exfalso. inversion Heq; subst.
          assert (forallb (fun t => mem t inh) args' = true).
          { apply forallb_forall. intros t Ht. apply mem_iff. apply Hargs. exact Ht. }
          congruence.
        * exact (Hc _ _ _ Hin Hargs).
  Qed.

  Lemma pass_M (es : list ent) (inh : list srt) :
    Mcnt es (fst (inhab_pass Ty_eq_dec En_eq_dec es inh)) <= Mcnt es inh /\
    (snd (inhab_pass Ty_eq_dec En_eq_dec es inh) = true ->
     Mcnt es (fst (inhab_pass Ty_eq_dec En_eq_dec es inh)) < Mcnt es inh).
  Proof.
    induction es as [|[h [args r]] es' IH] in inh |- *.
    - cbn [inhab_pass]. cbn [fst snd]. split; [lia | intro H; discriminate H].
    - cbn [inhab_pass].
      destruct (forallb (fun t => mem t inh) args) eqn:Hf.
      + destruct (mem r inh) eqn:Hm.
        * destruct (IH inh) as [I1 I2].
          pose proof (hcnt_le r inh _ (pass_mono es' inh)) as Hh.
          rewrite !Mcnt_cons.
          split; [lia | intro H; specialize (I2 H); lia].
        * destruct (IH (inh ++ [r])) as [I1 _].
          pose proof (Mcnt_anti es' inh (inh ++ [r])
                        (fun s H => in_or_app _ _ _ (or_introl H))) as Ha.
          assert (Hr : hcnt r (fst (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r]))) = 0).
          { unfold hcnt.
            destruct (mem r (fst (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r])))) eqn:Hx;
              [reflexivity |].
            exfalso.
            assert (mem r (fst (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r]))) = true).
            { apply mem_iff. apply pass_mono. apply in_or_app. right. left. reflexivity. }
            congruence. }
          assert (Hi : hcnt r inh = 1) by (unfold hcnt; rewrite Hm; reflexivity).
          revert I1 Hr.
          destruct (inhab_pass Ty_eq_dec En_eq_dec es' (inh ++ [r])) as [x c].
          cbn [fst snd]. intros I1 Hr.
          rewrite !Mcnt_cons.
          split; [lia | intros _; lia].
      + destruct (IH inh) as [I1 I2].
        pose proof (hcnt_le r inh _ (pass_mono es' inh)) as Hh.
        rewrite !Mcnt_cons.
        split; [lia | intro H; specialize (I2 H); lia].
  Qed.

  Lemma iter_mono (n : nat) (es : list ent) (inh : list srt) :
    forall s, In s inh -> In s (inhab_iter Ty_eq_dec En_eq_dec n es inh).
  Proof.
    induction n as [|n IH] in inh |- *; intros s Hs.
    - exact Hs.
    - cbn [inhab_iter].
      pose proof (pass_mono es inh s Hs) as Hm.
      revert Hm.
      destruct (inhab_pass Ty_eq_dec En_eq_dec es inh) as [x c].
      cbn [fst]. intro Hm.
      destruct c; [exact (IH x s Hm) | exact Hm].
  Qed.

  Lemma iter_sound (Q : srt -> Prop) (es : list ent) :
    (forall h args r, In (h, (args, r)) es ->
       (forall a, In a args -> Q a) -> Q r) ->
    forall n inh, (forall s, In s inh -> Q s) ->
    forall s, In s (inhab_iter Ty_eq_dec En_eq_dec n es inh) -> Q s.
  Proof.
    intro Hq. induction n as [|n IH]; intros inh Hinh s Hs.
    - exact (Hinh s Hs).
    - cbn [inhab_iter] in Hs.
      pose proof (pass_sound Q es Hq inh Hinh) as Hp.
      revert Hs Hp.
      destruct (inhab_pass Ty_eq_dec En_eq_dec es inh) as [x c].
      cbn [fst]. intros Hs Hp.
      destruct c; exact (IH x Hp s Hs) || exact (Hp s Hs).
  Qed.

  Lemma iter_closed (es : list ent) :
    forall n inh, Mcnt es inh < n ->
    closed es (inhab_iter Ty_eq_dec En_eq_dec n es inh).
  Proof.
    induction n as [|n IH]; intros inh Hlt.
    - lia.
    - cbn [inhab_iter].
      pose proof (pass_M es inh) as [PM1 PM2].
      pose proof (pass_unchanged es inh) as PU.
      revert PM1 PM2 PU.
      destruct (inhab_pass Ty_eq_dec En_eq_dec es inh) as [x c].
      cbn [fst snd]. intros PM1 PM2 PU.
      destruct c.
      + apply IH. specialize (PM2 eq_refl). lia.
      + destruct (PU eq_refl) as [E Hc]. rewrite E. exact Hc.
  Qed.

  Lemma closed_result (es : list ent) :
    closed es (inhab_iter Ty_eq_dec En_eq_dec (S (List.length es)) es []).
  Proof.
    apply iter_closed. pose proof (Mcnt_le_len es []). lia.
  Qed.

End Inhab.

Lemma inhab_sorts_iff_proof : inhab_sorts_iff.
Proof.
  unfold inhab_sorts_iff.
  intros Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms s.
  unfold inhab_sorts.
  split.
  - intro H.
    refine (iter_sound Ty_eq_dec En_eq_dec
              (sort_inhabited Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec syms) _ _ _ [] _ s H).
    + intros h args r Hin Hargs. econstructor; [exact Hin | exact Hargs].
    + intros s0 F. destruct F.
  - induction 1 as [h args r Hin Hargs IH].
    exact (closed_result Ty_eq_dec En_eq_dec _ h args r Hin IH).
Qed.
