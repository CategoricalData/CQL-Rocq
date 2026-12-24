(* Helper for piece base-decide-monoidal: what the spec's
   word functions compute. Equality tests, one rewrite step, normal
   forms, critical pairs (both ways), orientation, completion, and the
   checker: an accepted rule set is confluent and its rewrite1 = None
   words are irreducible. *)

From Stdlib Require Import List PeanoNat Lia Arith Bool Setoid.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_monoidal.
From CqlCoq Require Import Proofs.base_decide_monoidal_srs.
Import ListNotations.

Lemma firstn_len_app {A : Type} : forall (x y : list A), firstn (length x) (x ++ y) = x.
Proof. induction x as [|a x IH]; intro y; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma skipn_len_app {A : Type} : forall (x y : list A), skipn (length x) (x ++ y) = y.
Proof. induction x as [|a x IH]; intro y; cbn; [reflexivity| apply IH]. Qed.

Section RW.

  Variables Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation letter := (mletter Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation word := (list letter).
  Local Abbreviation rule := (word * word)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).

  Local Abbreviation heqb := (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation leqb := (mn_letter_eqb Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation weqb := (mn_word_eqb Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation reqb := (mn_rule_eqb Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation addr := (mn_add_rule Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation ispre := (mn_is_prefix Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation rwh := (mn_rewrite_here Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation rw1 := (mn_rewrite1 Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation nfn := (mn_nf Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation ovl := (mn_overlaps Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation inc := (mn_inclusions Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation cps := (mn_critical_pairs Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation newr := (mn_new_rules Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation cgo := (mn_complete_go Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation decr := (mn_decreasing Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation ajoin := (mn_all_join Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation chk := (mn_check Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation orient := (mn_orient Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation oall := (mn_orient_all Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation index := (mn_index Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation lex := (mn_lex Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation slex := (mn_shortlex Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma srt_eqb_true : forall a b : Ty + En, srt_eqb Tyd End a b = true <-> a = b.
  Proof.
    intros [a|a] [b|b]; cbn; try (destruct (Tyd a b)); try (destruct (End a b));
      split; intro H; congruence.
  Qed.

  Lemma heqb_true : forall h g : hd, heqb h g = true <-> h = g.
  Proof.
    intros h g; destruct h; destruct g; cbn;
    repeat match goal with
           | |- context [if ?d ?a ?b then _ else _] => destruct (d a b)
           end; split; intro H; congruence.
  Qed.

  Lemma leqb_true : forall a b : letter, leqb a b = true <-> a = b.
  Proof.
    intros a b. unfold mn_letter_eqb, mn_srt_eqb.
    destruct a as [h|s| |s]; destruct b as [g|r| |r]; cbv beta iota;
      try (split; intro H; discriminate H || congruence).
    - rewrite heqb_true. split; intro H; congruence.
    - rewrite srt_eqb_true. split; intro H; congruence.
    - rewrite srt_eqb_true. split; intro H; congruence.
  Qed.

  Lemma weqb_true : forall u w : word, weqb u w = true <-> u = w.
  Proof.
    induction u as [|a u IH]; intros [|b w]; cbn [mn_word_eqb]; try (split; intro H; discriminate H || congruence).
    rewrite andb_true_iff, leqb_true, IH. split; [intros [-> ->]; reflexivity| intro H; injection H; auto].
  Qed.

  Lemma weqb_refl : forall u : word, weqb u u = true.
  Proof. intro u. apply weqb_true. reflexivity. Qed.

  Lemma reqb_true : forall p q : rule, reqb p q = true -> p = q.
  Proof.
    intros [a b] [c d]. unfold mn_rule_eqb. cbn. rewrite andb_true_iff, !weqb_true.
    intros [-> ->]. reflexivity.
  Qed.

  Lemma ispre_true : forall p w : word, ispre p w = true <-> exists y, w = p ++ y.
  Proof.
    induction p as [|a p IH]; intros [|b w]; cbn [mn_is_prefix app].
    - split; [intros _; exists []; reflexivity| reflexivity].
    - split; [intros _; exists (b :: w); reflexivity| reflexivity].
    - split; [discriminate| intros [y H]; discriminate H].
    - rewrite andb_true_iff, leqb_true, IH. split.
      + intros [-> [y ->]]. exists y. reflexivity.
      + intros [y H]. injection H as -> ->. split; [reflexivity| exists y; reflexivity].
  Qed.

  Lemma rwh_some : forall R w w', rwh R w = Some w' ->
    exists l r y, In (l, r) R /\ w = l ++ y /\ w' = r ++ y.
  Proof.
    induction R as [|[l r] R IH]; intros w w' H; [discriminate H|].
    destruct l as [|a l]; cbn [mn_rewrite_here] in H.
    - destruct (IH _ _ H) as [l0 [r0 [y [H1 H2]]]]. exists l0, r0, y. split; [right; exact H1| exact H2].
    - destruct (ispre (a :: l) w) eqn:E.
      + injection H as <-. apply ispre_true in E as [y ->].
        exists (a :: l), r, y. split; [left; reflexivity| split; [reflexivity|]].
        f_equal. exact (skipn_len_app (a :: l) y).
      + destruct (IH _ _ H) as [l0 [r0 [y [H1 H2]]]]. exists l0, r0, y. split; [right; exact H1| exact H2].
  Qed.

  Lemma rwh_none : forall R w, rwh R w = None ->
    forall l r y, In (l, r) R -> l <> [] -> w <> l ++ y.
  Proof.
    induction R as [|[l0 r0] R IH]; intros w H l r y Hin Hne E; [destruct Hin|].
    destruct l0 as [|a0 l0]; cbn [mn_rewrite_here] in H.
    - destruct Hin as [Hin|Hin]; [injection Hin as <- <-; congruence| exact (IH w H l r y Hin Hne E)].
    - destruct (ispre (a0 :: l0) w) eqn:F; [discriminate|].
      destruct Hin as [Hin|Hin].
      + injection Hin as <- <-.
        assert (ispre (a0 :: l0) w = true) by (apply ispre_true; exists y; exact E). congruence.
      + exact (IH w H l r y Hin Hne E).
  Qed.

  Lemma rw1_some : forall R w w', rw1 R w = Some w' -> step R w w'.
  Proof.
    intros R. induction w as [|a w IH]; intros w' H; cbn [mn_rewrite1] in H.
    - destruct (rwh R []) eqn:E; [|discriminate]. injection H as <-.
      destruct (rwh_some _ _ _ E) as [l0 [r0 [y0 [H1 [H2 H3]]]]].
      apply (step_at _ R l0 r0 [] y0); assumption.
    - destruct (rwh R (a :: w)) eqn:E.
      + injection H as <-. destruct (rwh_some _ _ _ E) as [l0 [r0 [y0 [H1 [H2 H3]]]]].
        apply (step_at _ R l0 r0 [] y0); assumption.
      + destruct (rw1 R w) as [v|] eqn:F; [|discriminate]. injection H as <-.
        destruct (IH v eq_refl) as [x0 [l0 [r0 [y0 [H1 [H2 H3]]]]]].
        apply (step_at _ R l0 r0 (a :: x0) y0); [exact H1| rewrite H2; reflexivity| rewrite H3; reflexivity].
  Qed.

  Lemma rw1_none : forall R, (forall l r, In (l, r) R -> l <> []) ->
    forall w, rw1 R w = None -> irred R w.
  Proof.
    intros R Hne. induction w as [|a w IH]; intros H v [x0 [l0 [r0 [y0 [H1 [H2 H3]]]]]]; cbn [mn_rewrite1] in H.
    - destruct (rwh R []) eqn:E; [discriminate|].
      pose proof (Hne _ _ H1). destruct x0; destruct l0; cbn in H2; congruence.
    - destruct (rwh R (a :: w)) eqn:E; [discriminate|].
      destruct (rw1 R w) as [v'|] eqn:F; [discriminate|].
      destruct x0 as [|b x0].
      + exact (rwh_none R _ E l0 r0 y0 H1 (Hne _ _ H1) H2).
      + injection H2 as -> H2. apply (IH eq_refl (x0 ++ r0 ++ y0)).
        apply (step_at _ R l0 r0 x0 y0); [exact H1| exact H2| reflexivity].
  Qed.

  Lemma nfn_spec : forall f R w w' f', nfn f R w = Some (w', f') ->
    star R w w' /\ rw1 R w' = None.
  Proof.
    induction f as [|f IH]; intros R w w' f' H; cbn [mn_nf] in H.
    - destruct (rw1 R w) eqn:E; [discriminate|]. injection H as <- <-.
      split; [apply st_refl| exact E].
    - destruct (rw1 R w) as [v|] eqn:E.
      + destruct (IH R v w' f' H) as [H1 H2]. split; [|exact H2].
        eapply st_step; [apply rw1_some; exact E| exact H1].
      + injection H as <- <-. split; [apply st_refl| exact E].
  Qed.

  Lemma ajoin_true : forall R cs f, ajoin R f cs = Some true ->
    forall u v, In (u, v) cs -> joinable R u v.
  Proof.
    induction cs as [|[u0 v0] cs IH]; intros f H u v Hin; [destruct Hin|].
    cbn [mn_all_join] in H.
    destruct (nfn f R u0) as [[u' f1]|] eqn:E1; [|discriminate].
    destruct (nfn f1 R v0) as [[v' f2]|] eqn:E2; [|discriminate].
    destruct (weqb u' v') eqn:E3; [|discriminate].
    destruct Hin as [Hin|Hin].
    - injection Hin as <- <-. apply weqb_true in E3. subst v'.
      exists u'. split; [exact (proj1 (nfn_spec _ _ _ _ _ E1))| exact (proj1 (nfn_spec _ _ _ _ _ E2))].
    - exact (IH f2 H u v Hin).
  Qed.

  (* Critical pairs: every inclusion and every proper overlap is listed. *)
  Lemma cps_incl : forall R l1 r1 l2 r2 x z, In (l1, r1) R -> In (l2, r2) R ->
    l2 <> [] -> l1 = x ++ l2 ++ z -> In (r1, x ++ r2 ++ z) (cps R).
  Proof.
    intros R l1 r1 l2 r2 x z H1 H2 Hne E. unfold mn_critical_pairs.
    apply in_flat_map. exists (l1, r1). split; [exact H1|].
    apply in_flat_map. exists (l2, r2). split; [exact H2|].
    apply in_or_app. right. unfold mn_inclusions.
    destruct l2 as [|b l2']; [congruence|]. cbv beta iota.
    apply in_flat_map. exists (length x). split.
    - apply in_seq. subst l1. rewrite !length_app. cbn. lia.
    - assert (Ef : firstn (length (b :: l2')) (skipn (length x) l1) = b :: l2').
      { subst l1. rewrite skipn_len_app. apply firstn_len_app. }
      rewrite Ef, weqb_refl. left.
      subst l1. rewrite firstn_len_app.
      assert (Es : skipn (length x + length (b :: l2')) (x ++ (b :: l2') ++ z) = z).
      { rewrite app_assoc, <- length_app. apply skipn_len_app. }
      rewrite Es. reflexivity.
  Qed.

  Lemma cps_over : forall R l1 r1 l2 r2 x y z, In (l1, r1) R -> In (l2, r2) R ->
    x <> [] -> y <> [] -> z <> [] -> l1 = x ++ y -> l2 = y ++ z ->
    In (r1 ++ z, x ++ r2) (cps R).
  Proof.
    intros R l1 r1 l2 r2 x y z H1 H2 Nx Ny Nz E1 E2. unfold mn_critical_pairs.
    apply in_flat_map. exists (l1, r1). split; [exact H1|].
    apply in_flat_map. exists (l2, r2). split; [exact H2|].
    apply in_or_app. left. unfold mn_overlaps. cbv beta iota.
    apply in_flat_map. exists (length y).
    assert (Lx : length x <> 0) by (destruct x; [congruence| cbn; lia]).
    assert (Ly : length y <> 0) by (destruct y; [congruence| cbn; lia]).
    assert (Lz : length z <> 0) by (destruct z; [congruence| cbn; lia]).
    subst l1 l2. rewrite !length_app. split.
    - apply in_seq. lia.
    - replace (length x + length y - length y) with (length x) by lia.
      rewrite ?skipn_len_app, ?firstn_len_app, weqb_refl.
      replace (Nat.ltb (length y) (length y + length z)) with true by (symmetry; apply Nat.ltb_lt; lia).
      left. reflexivity.
  Qed.

  Lemma cps_sound : forall R u v, In (u, v) (cps R) ->
    exists l1 r1 l2 r2, In (l1, r1) R /\ In (l2, r2) R /\
      ((exists x z, l2 <> [] /\ l1 = x ++ l2 ++ z /\ u = r1 /\ v = x ++ r2 ++ z) \/
       (exists x y z, y <> [] /\ l1 = x ++ y /\ l2 = y ++ z /\ u = r1 ++ z /\ v = x ++ r2)).
  Proof.
    intros R u v H. unfold mn_critical_pairs in H.
    apply in_flat_map in H as [[l1 r1] [H1 H]].
    apply in_flat_map in H as [[l2 r2] [H2 H]].
    exists l1, r1, l2, r2. split; [exact H1|]. split; [exact H2|].
    apply in_app_or in H as [H|H].
    - right. unfold mn_overlaps in H. cbv beta iota in H. apply in_flat_map in H as [k [Hk H]].
      apply in_seq in Hk.
      destruct (Nat.ltb k (length l2) && weqb (skipn (length l1 - k) l1) (firstn k l2)) eqn:E;
        [|destruct H].
      destruct H as [H|[]]. injection H as <- <-.
      apply andb_true_iff in E as [Ek E]. apply weqb_true in E. apply Nat.ltb_lt in Ek.
      exists (firstn (length l1 - k) l1), (skipn (length l1 - k) l1), (skipn k l2).
      split; [|split; [|split]].
      + rewrite E. intro F. apply (f_equal (@length _)) in F. rewrite length_firstn in F. cbn in F. lia.
      + symmetry. apply firstn_skipn.
      + rewrite E. symmetry. apply firstn_skipn.
      + split; reflexivity.
    - left. unfold mn_inclusions in H. destruct l2 as [|b l2']; cbv beta iota in H; [destruct H|].
      apply in_flat_map in H as [i [Hi H]].
      destruct (weqb (firstn (length (b :: l2')) (skipn i l1)) (b :: l2')) eqn:E; [|destruct H].
      destruct H as [H|[]]. injection H as <- <-. apply weqb_true in E.
      exists (firstn i l1), (skipn (i + length (b :: l2')) l1).
      split; [discriminate|]. split; [|split; reflexivity].
      rewrite <- (firstn_skipn i l1) at 1. f_equal.
      rewrite <- (firstn_skipn (length (b :: l2')) (skipn i l1)) at 1.
      rewrite E, skipn_skipn, Nat.add_comm. reflexivity.
  Qed.

  (* Orientation and the rule lists. *)
  Lemma orient_some : forall al u w q, orient al u w = Some q -> q = (u, w) \/ q = (w, u).
  Proof.
    intros al u w q H. unfold mn_orient in H.
    destruct (slex al u w); [destruct (weqb u w)|..]; try discriminate; injection H as <-; auto.
  Qed.

  Lemma orient_ne : forall al u w q, orient al u w = Some q -> fst q <> [].
  Proof.
    intros al u w q H.
    destruct u as [|a u]; destruct w as [|b w].
    - unfold mn_orient, mn_shortlex in H. cbn in H. discriminate.
    - unfold mn_orient, mn_shortlex in H. cbn in H. injection H as <-. discriminate.
    - unfold mn_orient, mn_shortlex in H. cbn in H. injection H as <-. discriminate.
    - destruct (orient_some _ _ _ _ H) as [-> | ->]; discriminate.
  Qed.

  Lemma orient_none : forall al u w, orient al u w = None -> u = w.
  Proof.
    intros al u w H. unfold mn_orient in H.
    destruct (slex al u w); [destruct (weqb u w) eqn:E|..]; try discriminate.
    apply weqb_true. exact E.
  Qed.

  Lemma addr_in : forall R p, In p (addr R p).
  Proof.
    intros R p. unfold mn_add_rule. destruct (existsb (reqb p) R) eqn:E.
    - apply existsb_exists in E as [q [Hq E]]. apply reqb_true in E. subst. exact Hq.
    - apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma addr_incl : forall R p, incl R (addr R p).
  Proof.
    intros R p q H. unfold mn_add_rule. destruct (existsb (reqb p) R); [exact H|].
    apply in_or_app. left. exact H.
  Qed.

  Lemma addr_sound : forall R p q, In q (addr R p) -> In q R \/ q = p.
  Proof.
    intros R p q H. unfold mn_add_rule in H. destruct (existsb (reqb p) R); [left; exact H|].
    apply in_app_or in H as [H|[H|[]]]; [left; exact H| right; symmetry; exact H].
  Qed.

  Local Definition ofun (al : word) := fun (R : list rule) (p : rule) =>
    match orient al (fst p) (snd p) with Some q => addr R q | None => R end.

  Lemma oall_fold : forall al ps, oall al ps = fold_left (ofun al) ps [].
  Proof. reflexivity. Qed.

  Lemma ofold_incl : forall al ps R0, incl R0 (fold_left (ofun al) ps R0).
  Proof.
    induction ps as [|p ps IH]; intros R0; cbn; [apply incl_refl|].
    eapply incl_tran; [|apply IH]. unfold ofun.
    destruct (orient al (fst p) (snd p)); [apply addr_incl| apply incl_refl].
  Qed.

  Lemma ofold_complete : forall al ps R0 a b, In (a, b) ps ->
    a = b \/ In (a, b) (fold_left (ofun al) ps R0) \/ In (b, a) (fold_left (ofun al) ps R0).
  Proof.
    induction ps as [|p ps IH]; intros R0 a b H; [destruct H|].
    destruct H as [H|H]; [|apply IH; exact H].
    subst p. cbn [fold_left].
    destruct (orient al a b) as [q|] eqn:E.
    - assert (Eo : ofun al R0 (a, b) = addr R0 q) by (unfold ofun; cbn [fst snd]; rewrite E; reflexivity).
      rewrite Eo. right. destruct (orient_some _ _ _ _ E) as [->| ->];
        [left| right]; apply ofold_incl, addr_in.
    - left. apply (orient_none al). exact E.
  Qed.

  Lemma ofold_sound : forall al ps R0 q, In q (fold_left (ofun al) ps R0) ->
    In q R0 \/ exists a b, In (a, b) ps /\ orient al a b = Some q.
  Proof.
    induction ps as [|p ps IH]; intros R0 q H; cbn [fold_left] in H; [left; exact H|].
    destruct (IH _ _ H) as [H1|[a [b [H1 H2]]]].
    - unfold ofun in H1. destruct (orient al (fst p) (snd p)) as [q'|] eqn:E; [|left; exact H1].
      destruct (addr_sound _ _ _ H1) as [H3|H3]; [left; exact H3|].
      right. destruct p as [a b]. exists a, b. split; [left; reflexivity|].
      subst q'. exact E.
    - right. exists a, b. split; [right; exact H1| exact H2].
  Qed.

  Lemma oall_complete : forall al ps a b, In (a, b) ps ->
    a = b \/ In (a, b) (oall al ps) \/ In (b, a) (oall al ps).
  Proof. intros. rewrite oall_fold. apply ofold_complete. assumption. Qed.

  Lemma oall_sound : forall al ps q, In q (oall al ps) ->
    exists a b, In (a, b) ps /\ orient al a b = Some q.
  Proof.
    intros al ps q H. rewrite oall_fold in H. destruct (ofold_sound _ _ _ _ H) as [[]|H1]. exact H1.
  Qed.

  (* Completion. *)
  Lemma newr_sound : forall al R cs f acc N f', newr al R f cs acc = Some (N, f') ->
    forall q, In q N -> In q acc \/ exists u v u' v', In (u, v) cs /\ star R u u' /\
      star R v v' /\ orient al u' v' = Some q.
  Proof.
    induction cs as [|[u v] cs IH]; intros f acc N f' H q Hq; cbn [mn_new_rules] in H.
    - injection H as <- <-. left. exact Hq.
    - destruct (nfn f R u) as [[u' f1]|] eqn:E1; [|discriminate].
      destruct (nfn f1 R v) as [[v' f2]|] eqn:E2; [|discriminate].
      pose proof (proj1 (nfn_spec _ _ _ _ _ E1)) as S1.
      pose proof (proj1 (nfn_spec _ _ _ _ _ E2)) as S2.
      destruct (orient al u' v') as [q0|] eqn:E3.
      + destruct (IH _ _ _ _ H q Hq) as [H1|[a [b [a' [b' [H1 H2]]]]]].
        * destruct (addr_sound _ _ _ H1) as [H4|H4]; [left; exact H4|].
          right. exists u, v, u', v'. split; [left; reflexivity|]. split; [exact S1|]. split; [exact S2|].
          subst q0. exact E3.
        * right. exists a, b, a', b'. split; [right; exact H1| exact H2].
      + destruct (IH _ _ _ _ H q Hq) as [H1|[a [b [a' [b' [H1 H2]]]]]]; [left; exact H1|].
        right. exists a, b, a', b'. split; [right; exact H1| exact H2].
  Qed.

  Definition cp_closed (al : word) (Q : rule -> Prop) : Prop :=
    forall R u v u' v' q, (forall p, In p R -> Q p) -> In (u, v) (cps R) ->
      star R u u' -> star R v v' -> orient al u' v' = Some q -> Q q.

  Lemma cgo_spec : forall n al f R R' f', cgo n al f R = Some (R', f') ->
    incl R R' /\ (forall Q, (forall p, In p R -> Q p) -> cp_closed al Q -> forall p, In p R' -> Q p).
  Proof.
    induction n as [|n IH]; intros al f R R' f' H; [discriminate H|].
    destruct f as [|f]; cbn [mn_complete_go] in H; [discriminate|].
    destruct (newr al R f (cps R) []) as [[N f'']|] eqn:E; [|discriminate].
    destruct N as [|q N]; cbv beta iota in H.
    - injection H as <- <-. split; [apply incl_refl| auto].
    - destruct (IH _ _ _ _ _ H) as [H1 H2]. split.
      + intros p Hp. apply H1. apply in_or_app. left. exact Hp.
      + intros Q HQ HC. apply H2; [|exact HC].
        intros p Hp. apply in_app_or in Hp as [Hp|Hp]; [exact (HQ p Hp)|].
        destruct (newr_sound _ _ _ _ _ _ _ E p Hp) as [[]|[u [v [u' [v' [K1 [K2 [K3 K4]]]]]]]].
        exact (HC R u v u' v' p HQ K1 K2 K3 K4).
  Qed.

  (* The checker. *)
  Lemma index_le : forall a al, index a al <= length al.
  Proof.
    intros a. induction al as [|b al IH]; cbn [mn_index length]; [lia|]. destruct (leqb a b); lia.
  Qed.

  Section Ord.
    Variable al : word.
    Definition idxf (a : letter) : nat := index a al.
    Definition BB : nat := length al + 2.
    Lemma idx_lt : forall a, idxf a < BB.
    Proof. intro a. unfold idxf, BB. pose proof (index_le a al). lia. Qed.
    Lemma BB_ge2 : 2 <= BB.
    Proof. unfold BB. lia. Qed.

    Lemma lex_num : forall u w : word, length u = length w -> lex al u w = Lt ->
      num _ idxf BB u < num _ idxf BB w.
    Proof.
      induction u as [|a u IH]; intros [|b w] HL H; cbn [mn_lex] in H; try discriminate;
        try (cbn in HL; discriminate HL).
      cbn [num]. cbn [length] in HL. injection HL as HL. rewrite HL.
      pose proof (num_lt _ idxf BB idx_lt BB_ge2 u) as K1. rewrite HL in K1.
      destruct (Nat.compare (index a al) (index b al)) eqn:E; try discriminate.
      - apply Nat.compare_eq_iff in E.
        assert (Ei : idxf a = idxf b) by (unfold idxf; exact E). rewrite Ei.
        pose proof (IH w HL H). lia.
      - apply Nat.compare_lt_iff in E.
        assert (Ei : idxf a < idxf b) by (unfold idxf; exact E).
        assert (K2 : (idxf a + 1) * BB ^ length w <= idxf b * BB ^ length w)
          by (apply Nat.mul_le_mono_r; lia).
        lia.
    Qed.

    Lemma decr_gt : forall p, decr al p = true -> gt_sl _ idxf BB (fst p) (snd p).
    Proof.
      intros [l r] H. unfold mn_decreasing, mn_shortlex in H. cbn in H |- *.
      unfold gt_sl. destruct (Nat.compare (length r) (length l)) eqn:E.
      - apply Nat.compare_eq_iff in E. right. split; [exact E|].
        apply lex_num; [exact E|]. destruct (lex al r l); congruence.
      - apply Nat.compare_lt_iff in E. left. exact E.
      - discriminate.
    Qed.
  End Ord.

  Lemma check_ok : forall al f R, chk al f R = mv_accepted ->
    (forall l r, In (l, r) R -> l <> []) /\ confluent R.
  Proof.
    intros al f R H. unfold mn_check in H.
    destruct (forallb (decr al) R) eqn:Ed; [|discriminate].
    destruct (ajoin R f (cps R)) as [[|]|] eqn:Ej; try discriminate.
    rewrite forallb_forall in Ed.
    assert (G : forall l r, In (l, r) R -> gt_sl _ (idxf al) (BB al) l r)
      by (intros l r Hin; exact (decr_gt al (l, r) (Ed _ Hin))).
    assert (Ne : forall l r, In (l, r) R -> l <> []).
    { intros l r Hin E. subst l. destruct (G _ _ Hin) as [K|[K1 K2]]; cbn in *; lia. }
    split; [exact Ne|].
    apply (newman _ R (mu _ (idxf al) (BB al))).
    - apply step_mu; [apply idx_lt| apply BB_ge2| exact G].
    - apply (local_confluence _ R Ne).
      + intros l1 r1 l2 r2 x z H1 H2 N E. apply (ajoin_true R _ f Ej).
        exact (cps_incl R l1 r1 l2 r2 x z H1 H2 N E).
      + intros l1 r1 l2 r2 x y z H1 H2 Nx Ny Nz E1 E2. apply (ajoin_true R _ f Ej).
        exact (cps_over R l1 r1 l2 r2 x y z H1 H2 Nx Ny Nz E1 E2).
  Qed.

End RW.
