(* Helper for piece base-decide-monoidal: generic string
   rewriting over any letter type. One-step rewriting with a list of
   rules, its reflexive-transitive closure, conversion, joinability;
   Newman's lemma for a rewriting that decreases a nat measure; the
   Church-Rosser property; local confluence from the critical pairs
   (inclusions and proper overlaps); and the shortlex measure.
   No spec file is used here. *)

From Stdlib Require Import List PeanoNat Lia Arith.
Import ListNotations.

Ltac lnorm := repeat rewrite <- app_assoc; repeat rewrite app_nil_r; cbn [app].

Section SRS.

  Variable L : Type.
  Local Abbreviation W := (list L).

  Section Rules.
    Variable R : list (W * W).

    Definition step (u v : W) : Prop :=
      exists x l r y, In (l, r) R /\ u = x ++ l ++ y /\ v = x ++ r ++ y.

    Inductive star : W -> W -> Prop :=
    | st_refl u : star u u
    | st_step u v w : step u v -> star v w -> star u w.

    Inductive conv : W -> W -> Prop :=
    | cv_refl u : conv u u
    | cv_step u v : step u v -> conv u v
    | cv_sym u v : conv u v -> conv v u
    | cv_trans u v w : conv u v -> conv v w -> conv u w.

    Definition joinable (u v : W) : Prop := exists w, star u w /\ star v w.

    Definition irred (u : W) : Prop := forall v, ~ step u v.

    Lemma step_at : forall l r x y u v, In (l, r) R ->
      u = x ++ l ++ y -> v = x ++ r ++ y -> step u v.
    Proof. intros l r x y u v H E1 E2. exists x, l, r, y. auto. Qed.

    Lemma step_ctx : forall u v x y, step u v -> step (x ++ u ++ y) (x ++ v ++ y).
    Proof.
      intros u v x y [x0 [l [r [y0 [H [E1 E2]]]]]]. subst.
      apply (step_at l r (x ++ x0) (y0 ++ y)); [exact H| |]; lnorm; reflexivity.
    Qed.

    Lemma star_one : forall u v, step u v -> star u v.
    Proof. intros u v H. eapply st_step; [exact H| apply st_refl]. Qed.

    Lemma star_trans : forall u v w, star u v -> star v w -> star u w.
    Proof.
      intros u v w H. revert w. induction H as [u|u v0 v1 H1 H2 IH]; intros w H3;
        [exact H3|]. eapply st_step; [exact H1| apply IH; exact H3].
    Qed.

    Lemma star_ctx : forall u v x y, star u v -> star (x ++ u ++ y) (x ++ v ++ y).
    Proof.
      intros u v x y H. induction H as [u|u v0 v1 H1 H2 IH]; [apply st_refl|].
      eapply st_step; [apply step_ctx; exact H1| exact IH].
    Qed.

    Lemma star_conv : forall u v, star u v -> conv u v.
    Proof.
      intros u v H. induction H as [u|u v0 v1 H1 H2 IH]; [apply cv_refl|].
      eapply cv_trans; [apply cv_step; exact H1| exact IH].
    Qed.

    Lemma conv_ctx : forall u v x y, conv u v -> conv (x ++ u ++ y) (x ++ v ++ y).
    Proof.
      intros u v x y H. induction H.
      - apply cv_refl.
      - apply cv_step, step_ctx. assumption.
      - apply cv_sym. assumption.
      - eapply cv_trans; eassumption.
    Qed.

    Lemma joinable_sym : forall u v, joinable u v -> joinable v u.
    Proof. intros u v [w [H1 H2]]. exists w. auto. Qed.

    Lemma joinable_ctx : forall u v x y, joinable u v -> joinable (x ++ u ++ y) (x ++ v ++ y).
    Proof.
      intros u v x y [w [H1 H2]]. exists (x ++ w ++ y). split; apply star_ctx; assumption.
    Qed.

    Lemma joinable_eq : forall u v u' v', joinable u v -> u' = u -> v' = v -> joinable u' v'.
    Proof. intros; subst; assumption. Qed.

    (* Newman's lemma, for a rewriting that decreases a measure. *)
    Variable mu : W -> nat.
    Hypothesis mu_dec : forall u v, step u v -> mu v < mu u.

    Definition local_confluent : Prop :=
      forall u v1 v2, step u v1 -> step u v2 -> joinable v1 v2.

    Definition confluent : Prop :=
      forall u v1 v2, star u v1 -> star u v2 -> joinable v1 v2.

    Lemma newman : local_confluent -> confluent.
    Proof.
      intros LC.
      assert (K : forall n u, mu u < n -> forall v1 v2, star u v1 -> star u v2 -> joinable v1 v2).
      { induction n as [|n IH]; intros u Hu v1 v2 H1 H2; [lia|].
        destruct H1 as [u|u a v1 Ha Hav1].
        - exists v2. split; [exact H2| apply st_refl].
        - destruct H2 as [u|u b v2 Hb Hbv2].
          + exists v1. split; [apply st_refl|]. eapply st_step; eassumption.
          + destruct (LC u a b Ha Hb) as [c [Hac Hbc]].
            pose proof (mu_dec _ _ Ha). pose proof (mu_dec _ _ Hb).
            destruct (IH a ltac:(lia) v1 c Hav1 Hac) as [d [Hv1d Hcd]].
            destruct (IH b ltac:(lia) d v2 (star_trans _ _ _ Hbc Hcd) Hbv2) as [e [Hde Hv2e]].
            exists e. split; [eapply star_trans; eassumption| exact Hv2e]. }
      intros u v1 v2. apply (K (S (mu u)) u). lia.
    Qed.

    Lemma church_rosser : confluent -> forall u v, conv u v -> joinable u v.
    Proof.
      intros C u v H. induction H as [u|u v H|u v H IH|u v w H1 IH1 H2 IH2].
      - exists u. split; apply st_refl.
      - exists v. split; [apply star_one; exact H| apply st_refl].
      - apply joinable_sym. exact IH.
      - destruct IH1 as [a [Hua Hva]]. destruct IH2 as [b [Hvb Hwb]].
        destruct (C v a b Hva Hvb) as [d [Had Hbd]].
        exists d. split; eapply star_trans; eassumption.
    Qed.

    Lemma irred_star : forall u v, irred u -> star u v -> v = u.
    Proof.
      intros u v Hi H. destruct H as [u|u v0 v1 H1 _]; [reflexivity|].
      exfalso. exact (Hi _ H1).
    Qed.

    Lemma conv_irred_eq : confluent -> forall u v, conv u v -> irred u -> irred v -> u = v.
    Proof.
      intros C u v H Hu Hv. destruct (church_rosser C u v H) as [w [H1 H2]].
      pose proof (irred_star u w Hu H1). pose proof (irred_star v w Hv H2). congruence.
    Qed.

    (* Local confluence from the critical pairs. *)
    Hypothesis lhs_ne : forall l r, In (l, r) R -> l <> [].
    Hypothesis cp_incl : forall l1 r1 l2 r2 x z, In (l1, r1) R -> In (l2, r2) R ->
      l2 <> [] -> l1 = x ++ l2 ++ z -> joinable r1 (x ++ r2 ++ z).
    Hypothesis cp_over : forall l1 r1 l2 r2 x y z, In (l1, r1) R -> In (l2, r2) R ->
      x <> [] -> y <> [] -> z <> [] -> l1 = x ++ y -> l2 = y ++ z ->
      joinable (r1 ++ z) (x ++ r2).

    Lemma lc_dir : forall x1 l1 r1 y1 m l2 r2 y2,
      In (l1, r1) R -> In (l2, r2) R ->
      l1 ++ y1 = m ++ l2 ++ y2 ->
      joinable (x1 ++ r1 ++ y1) ((x1 ++ m) ++ r2 ++ y2).
    Proof.
      intros x1 l1 r1 y1 m l2 r2 y2 H1 H2 E.
      pose proof (lhs_ne _ _ H1) as N1. pose proof (lhs_ne _ _ H2) as N2.
      apply app_eq_app in E as [n [[E1 E2]|[E1 E2]]].
      - (* l1 = m ++ n, l2 ++ y2 = n ++ y1 *)
        apply app_eq_app in E2 as [z [[F1 F2]|[F1 F2]]].
        + (* l2 = n ++ z, y1 = z ++ y2 *)
          subst l1 l2 y1.
          destruct n as [|a n].
          * (* disjoint *)
            exists (x1 ++ r1 ++ r2 ++ y2). split.
            -- apply star_one. apply (step_at z r2 (x1 ++ r1) y2); [exact H2|lnorm; reflexivity|lnorm; reflexivity].
            -- apply star_one. apply (step_at (m ++ []) r1 x1 (r2 ++ y2)); [exact H1|lnorm; reflexivity|lnorm; reflexivity].
          * destruct m as [|b m].
            -- (* l2 = l1 ++ z: l1 included in l2 at 0 *)
               apply joinable_sym.
               apply (joinable_eq (x1 ++ r2 ++ y2) (x1 ++ ([] ++ r1 ++ z) ++ y2)).
               ++ apply joinable_ctx. apply (cp_incl (a :: n ++ z) r2 (a :: n) r1 [] z H2);
                    [exact H1| discriminate| reflexivity].
               ++ lnorm. reflexivity.
               ++ lnorm. reflexivity.
            -- destruct z as [|c z].
               ++ (* l2 = n, included in l1 at the end *)
                  apply (joinable_eq (x1 ++ r1 ++ y2) (x1 ++ ((b :: m) ++ r2 ++ []) ++ y2)).
                  ** apply joinable_ctx. apply (cp_incl ((b :: m) ++ a :: n) r1 ((a :: n) ++ []) r2 (b :: m) [] H1 H2);
                       [discriminate| lnorm; reflexivity].
                  ** lnorm. reflexivity.
                  ** lnorm. reflexivity.
               ++ (* proper overlap *)
                  apply (joinable_eq (x1 ++ (r1 ++ c :: z) ++ y2) (x1 ++ ((b :: m) ++ r2) ++ y2)).
                  ** apply joinable_ctx. apply (cp_over _ _ _ _ (b :: m) (a :: n) (c :: z) H1 H2);
                       first [discriminate | reflexivity].
                  ** lnorm. reflexivity.
                  ** lnorm. reflexivity.
        + (* n = l2 ++ z, y2 = z ++ y1: l2 included in l1 *)
          subst l1 n y2.
          apply (joinable_eq (x1 ++ r1 ++ y1) (x1 ++ (m ++ r2 ++ z) ++ y1)).
          * apply joinable_ctx. apply (cp_incl _ _ _ _ m z H1 H2 N2). reflexivity.
          * reflexivity.
          * lnorm. reflexivity.
      - (* m = l1 ++ n, y1 = n ++ l2 ++ y2: disjoint *)
        subst m y1.
        exists (x1 ++ r1 ++ n ++ r2 ++ y2). split.
        + apply star_one. apply (step_at l2 r2 (x1 ++ r1 ++ n) y2); [exact H2|lnorm; reflexivity|lnorm; reflexivity].
        + apply star_one. apply (step_at l1 r1 x1 (n ++ r2 ++ y2)); [exact H1|lnorm; reflexivity|lnorm; reflexivity].
    Qed.

    Lemma local_confluence : local_confluent.
    Proof.
      intros u v1 v2 [x1 [l1 [r1 [y1 [H1 [E1 E2]]]]]] [x2 [l2 [r2 [y2 [H2 [F1 F2]]]]]].
      subst v1 v2. rewrite E1 in F1. clear E1 u.
      apply app_eq_app in F1 as [m [[G1 G2]|[G1 G2]]].
      - subst x1. apply joinable_sym. exact (lc_dir x2 l2 r2 y2 m l1 r1 y1 H2 H1 G2).
      - subst x2. exact (lc_dir x1 l1 r1 y1 m l2 r2 y2 H1 H2 G2).
    Qed.

  End Rules.

  Lemma conv_mono : forall R1 R2, (forall a b, In (a, b) R1 -> conv R2 a b) ->
    forall u v, conv R1 u v -> conv R2 u v.
  Proof.
    intros R1 R2 HR u v H. induction H as [u|u v H|u v H IH|u v w H1 IH1 H2 IH2].
    - apply cv_refl.
    - destruct H as [x [l [r [y [Hin [E1 E2]]]]]]. subst.
      apply conv_ctx. apply HR. exact Hin.
    - apply cv_sym. exact IH.
    - eapply cv_trans; eassumption.
  Qed.

  Lemma step_incl : forall R1 R2, incl R1 R2 -> forall u v, step R1 u v -> step R2 u v.
  Proof.
    intros R1 R2 Hi u v [x [l [r [y [H E]]]]]. exists x, l, r, y. split; [apply Hi; exact H| exact E].
  Qed.

  (* The shortlex measure: B^|w| + num w, with every letter's index below B. *)
  Section Measure.
    Variable idx : L -> nat.
    Variable B : nat.
    Hypothesis idx_lt : forall a, idx a < B.
    Hypothesis B_ge2 : 2 <= B.

    Fixpoint num (w : W) : nat :=
      match w with
      | [] => 0
      | a :: w' => idx a * B ^ (length w') + num w'
      end.

    Definition mu (w : W) : nat := B ^ (length w) + num w.

    Definition gt_sl (l r : W) : Prop :=
      length r < length l \/ (length r = length l /\ num r < num l).

    Lemma pow_pos : forall n, 0 < B ^ n.
    Proof. intro n. induction n as [|n IH]; cbn; lia. Qed.

    Lemma num_lt : forall w, num w < B ^ length w.
    Proof.
      induction w as [|a w IH]; cbn; [lia|].
      pose proof (idx_lt a). pose proof (pow_pos (length w)).
      assert (idx a * B ^ length w + B ^ length w <= B * B ^ length w).
      { replace (idx a * B ^ length w + B ^ length w) with ((idx a + 1) * B ^ length w) by ring.
        apply Nat.mul_le_mono_r. lia. }
      lia.
    Qed.

    Lemma num_app : forall x y, num (x ++ y) = num x * B ^ length y + num y.
    Proof.
      induction x as [|a x IH]; intro y; cbn; [lia|].
      rewrite IH, length_app, Nat.pow_add_r. ring.
    Qed.

    Lemma gt_sl_mu : forall l r, gt_sl l r -> mu r < mu l.
    Proof.
      intros l r [H|[H1 H2]]; unfold mu.
      - pose proof (num_lt r) as K1. pose proof (pow_pos (length r)) as K2.
        assert (K3 : B ^ S (length r) <= B ^ length l) by (apply Nat.pow_le_mono_r; lia).
        rewrite Nat.pow_succ_r' in K3.
        assert (K4 : 2 * B ^ length r <= B * B ^ length r) by (apply Nat.mul_le_mono_r; lia).
        lia.
      - rewrite H1. lia.
    Qed.

    Lemma gt_sl_ctx : forall l r x y, gt_sl l r -> gt_sl (x ++ l ++ y) (x ++ r ++ y).
    Proof.
      intros l r x y [H|[H1 H2]]; unfold gt_sl; rewrite !length_app.
      - left. lia.
      - right. split; [lia|]. rewrite !num_app, !length_app, H1.
        pose proof (pow_pos (length y)).
        assert (num r * B ^ length y < num l * B ^ length y) by (apply Nat.mul_lt_mono_pos_r; lia).
        lia.
    Qed.

    Lemma step_mu : forall R, (forall l r, In (l, r) R -> gt_sl l r) ->
      forall u v, step R u v -> mu v < mu u.
    Proof.
      intros R HR u v [x [l [r [y [H [E1 E2]]]]]]. subst.
      apply gt_sl_mu, gt_sl_ctx, HR. exact H.
    Qed.
  End Measure.

End SRS.

Arguments step {L} R u v.
Arguments star {L} R u v.
Arguments conv {L} R u v.
Arguments joinable {L} R u v.
Arguments irred {L} R u.
Arguments confluent {L} R.
Arguments local_confluent {L} R.
