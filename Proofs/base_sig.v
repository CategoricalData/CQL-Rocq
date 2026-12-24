(* Proofs for piece base-sig. Statements: Spec/base_sig.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig.

Section Helpers.

  Variables Ty Sym : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.

  Abbreviation entry := (Sym * (list Ty * Ty))%type.
  Abbreviation smem := (sort_mem Ty Ty_eq_dec).
  Abbreviation seqb := (sorts_eqb Ty Ty_eq_dec).
  Abbreviation dceqb := (dom_cod_eqb Ty Ty_eq_dec).
  Abbreviation fund := (first_undeclared Ty Ty_eq_dec).
  Abbreviation slook := (sym_lookup Ty Sym Sym_eq_dec).
  Abbreviation fconf := (first_conflict Ty Sym Ty_eq_dec Sym_eq_dec).
  Abbreviation fbad := (first_bad_sort Ty Sym Ty_eq_dec).

  (* ---------------- the boolean helpers ---------------- *)

  Lemma sort_mem_true (s : Ty) (ts : list Ty) : smem s ts = true <-> In s ts.
  Proof.
    induction ts as [|a ts IH]; simpl.
    - split; [discriminate | intros []].
    - destruct (Ty_eq_dec s a) as [E|E].
      + split; auto.
      + split.
        * intros H. right. apply IH. exact H.
        * intros [H|H]; [congruence | apply IH; exact H].
  Qed.

  Lemma sort_mem_false (s : Ty) (ts : list Ty) : smem s ts = false <-> ~ In s ts.
  Proof.
    pose proof (sort_mem_true s ts) as H.
    destruct (smem s ts); split; intros H1.
    - discriminate.
    - exfalso. apply H1. apply H. reflexivity.
    - intros H2. apply H in H2. discriminate.
    - reflexivity.
  Qed.

  Lemma sorts_eqb_true (xs ys : list Ty) : seqb xs ys = true <-> xs = ys.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl;
      try (split; congruence).
    destruct (Ty_eq_dec x y) as [E|E].
    - split.
      + intros H. apply IH in H. congruence.
      + intros H. apply IH. congruence.
    - split; congruence.
  Qed.

  Lemma dom_cod_eqb_true (d1 d2 : list Ty * Ty) : dceqb d1 d2 = true <-> d1 = d2.
  Proof.
    destruct d1 as [a1 r1], d2 as [a2 r2]. unfold dom_cod_eqb. simpl.
    destruct (Ty_eq_dec r1 r2) as [E|E].
    - split.
      + intros H. apply sorts_eqb_true in H. congruence.
      + intros H. apply sorts_eqb_true. congruence.
    - split; congruence.
  Qed.

  Lemma first_undeclared_none (ts args : list Ty) :
    fund ts args = None <-> forall t, In t args -> In t ts.
  Proof.
    induction args as [|a args IH]; simpl.
    - split; [intros _ t [] | reflexivity].
    - destruct (smem a ts) eqn:E.
      + apply sort_mem_true in E. split.
        * intros H t [<-|H1]; [exact E | exact (proj1 IH H t H1)].
        * intros H. apply IH. intros t Ht. apply H. right. exact Ht.
      + apply sort_mem_false in E. split; [discriminate|].
        intros H. exfalso. apply E. apply H. left. reflexivity.
  Qed.

  Lemma first_undeclared_some (ts args : list Ty) (t : Ty) :
    fund ts args = Some t ->
    exists a1 a2, args = a1 ++ t :: a2
                  /\ (forall u, In u a1 -> In u ts) /\ ~ In t ts.
  Proof.
    induction args as [|a args IH]; simpl; [discriminate|].
    destruct (smem a ts) eqn:E.
    - intros H. destruct (IH H) as (a1 & a2 & -> & H1 & H2).
      exists (a :: a1), a2. split; [reflexivity|]. split; [|exact H2].
      intros u [<-|Hu]; [apply sort_mem_true; exact E | apply H1; exact Hu].
    - intros H. injection H as <-. exists [], args.
      split; [reflexivity|]. split; [intros u [] | apply sort_mem_false; exact E].
  Qed.

  Lemma first_undeclared_app (ts a1 a2 : list Ty) (t : Ty) :
    (forall u, In u a1 -> In u ts) -> ~ In t ts ->
    fund ts (a1 ++ t :: a2) = Some t.
  Proof.
    induction a1 as [|a a1 IH]; simpl; intros H1 H2.
    - apply sort_mem_false in H2. rewrite H2. reflexivity.
    - assert (Ha : smem a ts = true)
        by (apply sort_mem_true; apply H1; left; reflexivity).
      rewrite Ha. apply IH; [|exact H2]. intros u Hu. apply H1. right. exact Hu.
  Qed.

  Lemma sym_lookup_in (f : Sym) (es : list entry) (d : list Ty * Ty) :
    slook f es = Some d -> In (f, d) es.
  Proof.
    induction es as [|[g d'] es IH]; simpl; [discriminate|].
    destruct (Sym_eq_dec f g) as [E|E].
    - intros H. injection H as ->. subst g. left. reflexivity.
    - intros H. right. apply IH. exact H.
  Qed.

  Lemma sym_lookup_none (f : Sym) (es : list entry) :
    slook f es = None -> forall d, ~ In (f, d) es.
  Proof.
    induction es as [|[g d'] es IH]; simpl.
    - intros _ d [].
    - destruct (Sym_eq_dec f g) as [E|E]; [discriminate|].
      intros H d [H1|H1]; [congruence | exact (IH H d H1)].
  Qed.

  (* ---------------- step 2: undeclared sorts ---------------- *)

  Definition bad_sort_spec (ts : list Ty) (es : list entry)
      (r : option (sig_error Ty Sym)) : Prop :=
    match r with
    | None => forall e, In e es -> entry_sorts_in ts e
    | Some (sig_sym_conflict _ _ _) => False
    | Some (sig_result_undeclared f t) =>
        exists l1 args l3,
          es = l1 ++ (f, (args, t)) :: l3
          /\ (forall e', In e' l1 -> entry_sorts_in ts e')
          /\ ~ In t ts
    | Some (sig_arg_undeclared f t) =>
        exists l1 a1 a2 res l3,
          es = l1 ++ (f, (a1 ++ t :: a2, res)) :: l3
          /\ (forall e', In e' l1 -> entry_sorts_in ts e')
          /\ In res ts
          /\ (forall u, In u a1 -> In u ts)
          /\ ~ In t ts
    end.

  Lemma first_bad_sort_spec (ts : list Ty) (es : list entry) :
    bad_sort_spec ts es (fbad ts es).
  Proof.
    induction es as [|[g [a r]] es IH]; simpl.
    - intros e [].
    - destruct (smem r ts) eqn:Er.
      + destruct (fund ts a) as [t|] eqn:Ea.
        * apply first_undeclared_some in Ea.
          destruct Ea as (a1 & a2 & -> & H1 & H2). simpl.
          exists [], a1, a2, r, es.
          split; [reflexivity|]. split; [intros e' []|].
          split; [apply sort_mem_true; exact Er|]. split; [exact H1 | exact H2].
        * assert (Hg : entry_sorts_in ts (g, (a, r))).
          { split; simpl.
            - apply sort_mem_true. exact Er.
            - apply first_undeclared_none. exact Ea. }
          destruct (fbad ts es) as [[f was now|f t|f t]|]; simpl in *.
          -- exact IH.
          -- destruct IH as (l1 & args & l3 & -> & H1 & H2).
             exists ((g, (a, r)) :: l1), args, l3.
             split; [reflexivity|]. split; [|exact H2].
             intros e' [<-|H]; [exact Hg | apply H1; exact H].
          -- destruct IH as (l1 & a1 & a2 & res & l3 & -> & H1 & H2).
             exists ((g, (a, r)) :: l1), a1, a2, res, l3.
             split; [reflexivity|]. split; [|exact H2].
             intros e' [<-|H]; [exact Hg | apply H1; exact H].
          -- intros e [<-|H]; [exact Hg | apply IH; exact H].
      + simpl. exists [], a, es.
        split; [reflexivity|].
        split; [intros e' [] | apply sort_mem_false; exact Er].
  Qed.

  Lemma first_bad_sort_skip (ts : list Ty) (l1 rest : list entry) :
    (forall e', In e' l1 -> entry_sorts_in ts e') ->
    fbad ts (l1 ++ rest) = fbad ts rest.
  Proof.
    induction l1 as [|[g [a r]] l1 IH]; simpl; intros H1; [reflexivity|].
    destruct (H1 (g, (a, r)) (or_introl eq_refl)) as [Hr Ha]. simpl in Hr, Ha.
    apply sort_mem_true in Hr. rewrite Hr.
    apply first_undeclared_none in Ha. rewrite Ha.
    apply IH. intros e' He. apply H1. right. exact He.
  Qed.

  Lemma first_bad_sort_result (ts : list Ty) (l1 l3 : list entry)
      (f : Sym) (args : list Ty) (t : Ty) :
    (forall e', In e' l1 -> entry_sorts_in ts e') -> ~ In t ts ->
    fbad ts (l1 ++ (f, (args, t)) :: l3) = Some (sig_result_undeclared f t).
  Proof.
    intros H1 H2. rewrite (first_bad_sort_skip ts l1 _ H1). simpl.
    apply sort_mem_false in H2. rewrite H2. reflexivity.
  Qed.

  Lemma first_bad_sort_arg (ts : list Ty) (l1 l3 : list entry)
      (f : Sym) (a1 a2 : list Ty) (t res : Ty) :
    (forall e', In e' l1 -> entry_sorts_in ts e') ->
    In res ts -> (forall u, In u a1 -> In u ts) -> ~ In t ts ->
    fbad ts (l1 ++ (f, (a1 ++ t :: a2, res)) :: l3)
    = Some (sig_arg_undeclared f t).
  Proof.
    intros H1 Hr Ha Ht. rewrite (first_bad_sort_skip ts l1 _ H1). simpl.
    apply sort_mem_true in Hr. rewrite Hr.
    rewrite (first_undeclared_app ts a1 a2 t Ha Ht). reflexivity.
  Qed.

  (* ---------------- step 1: conflicts ---------------- *)

  Definition conflict_spec (L : list entry)
      (r : option (sig_error Ty Sym)) : Prop :=
    match r with
    | None => syms_agree L
    | Some (sig_sym_conflict f was now) =>
        exists l1 l2 l3,
          L = l1 ++ (f, was) :: l2 ++ (f, now) :: l3
          /\ was <> now
          /\ syms_agree (l1 ++ (f, was) :: l2)
    | Some _ => False
    end.

  Lemma first_conflict_spec (es : list entry) :
    forall pre seen : list entry,
      (forall x, In x seen <-> In x pre) -> syms_agree pre ->
      conflict_spec (pre ++ es) (fconf seen es).
  Proof.
    induction es as [|[g d] es IH]; intros pre seen Hs Ha; simpl.
    - rewrite app_nil_r. exact Ha.
    - assert (Eq : pre ++ (g, d) :: es = (pre ++ [(g, d)]) ++ es)
        by (rewrite <- app_assoc; reflexivity).
      destruct (slook g seen) as [d0|] eqn:El.
      + apply sym_lookup_in in El. apply Hs in El.
        destruct (dceqb d0 d) eqn:Ed.
        * apply dom_cod_eqb_true in Ed. subst d0.
          assert (Sub : forall x, In x (pre ++ [(g, d)]) -> In x pre).
          { intros x Hx. apply in_app_or in Hx.
            destruct Hx as [Hx|[<-|[]]]; [exact Hx | exact El]. }
          rewrite Eq. apply IH.
          -- intros x. split.
             ++ intros Hx. apply in_or_app. left. apply Hs. exact Hx.
             ++ intros Hx. apply Hs. apply Sub. exact Hx.
          -- intros f d1 d2 H1 H2. apply Sub in H1. apply Sub in H2.
             exact (Ha f d1 d2 H1 H2).
        * simpl. apply in_split in El. destruct El as (l1 & l2 & ->).
          exists l1, l2, es. split; [rewrite <- app_assoc; reflexivity|].
          split; [|exact Ha].
          intros E. subst d0.
          rewrite (proj2 (dom_cod_eqb_true d d) eq_refl) in Ed. discriminate.
      + pose proof (sym_lookup_none g seen El) as Hno.
        rewrite Eq. apply IH.
        * intros x. pose proof (in_app_iff pre [(g, d)] x) as Hx.
          specialize (Hs x). simpl in *. tauto.
        * intros f d1 d2 H1 H2.
          apply in_app_or in H1. apply in_app_or in H2. simpl in H1, H2.
          destruct H1 as [H1|[H1|[]]]; destruct H2 as [H2|[H2|[]]].
          -- exact (Ha f d1 d2 H1 H2).
          -- injection H2 as -> ->. exfalso.
             apply (Hno d1). apply Hs. exact H1.
          -- injection H1 as -> ->. exfalso.
             apply (Hno d2). apply Hs. exact H2.
          -- congruence.
  Qed.

  Lemma conflict_not_agree (L l1 l2 l3 : list entry) (f : Sym)
      (was now : list Ty * Ty) :
    L = l1 ++ (f, was) :: l2 ++ (f, now) :: l3 -> was <> now -> ~ syms_agree L.
  Proof.
    intros -> Hn Ha. apply Hn. apply (Ha f).
    - apply in_elt.
    - apply in_or_app. right. right. apply in_elt.
  Qed.

  Lemma conflict_unique (L : list entry)
      (f : Sym) (was now : list Ty * Ty) (l1 l2 l3 : list entry)
      (f' : Sym) (was' now' : list Ty * Ty) (l1' l2' l3' : list entry) :
    L = l1 ++ (f, was) :: l2 ++ (f, now) :: l3 ->
    was <> now -> syms_agree (l1 ++ (f, was) :: l2) ->
    L = l1' ++ (f', was') :: l2' ++ (f', now') :: l3' ->
    was' <> now' -> syms_agree (l1' ++ (f', was') :: l2') ->
    sig_sym_conflict f was now = sig_sym_conflict f' was' now'.
  Proof.
    intros -> Hn Ha E Hn' Ha'.
    assert (E2 : (l1 ++ (f, was) :: l2) ++ (f, now) :: l3
                 = (l1' ++ (f', was') :: l2') ++ (f', now') :: l3').
    { rewrite <- !app_assoc. exact E. }
    apply app_eq_app in E2. destruct E2 as [l [[E1 E3]|[E1 E3]]].
    - destruct l as [|x l]; simpl in E3.
      + inversion E3; subst. rewrite app_nil_r in E1.
        assert (Hw : was = was').
        { apply (Ha f).
          - apply in_elt.
          - rewrite E1. apply in_elt. }
        subst. reflexivity.
      + inversion E3; subst. exfalso. apply Hn'. apply (Ha f').
        * rewrite E1. apply in_or_app. left. apply in_elt.
        * rewrite E1. apply in_or_app. right. left. reflexivity.
    - destruct l as [|x l]; simpl in E3.
      + inversion E3; subst. rewrite app_nil_r in E1.
        assert (Hw : was = was').
        { apply (Ha' f').
          - rewrite E1. apply in_elt.
          - apply in_elt. }
        subst. reflexivity.
      + inversion E3; subst. exfalso. apply Hn. apply (Ha' f).
        * rewrite E1. apply in_or_app. left. apply in_elt.
        * rewrite E1. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma first_conflict_top (es : list entry) :
    conflict_spec es (fconf [] es).
  Proof.
    apply (first_conflict_spec es [] []).
    - intros x. split; intros H; exact H.
    - intros f d1 d2 [].
  Qed.

  (* ---------------- the check ---------------- *)

  Abbreviation check := (base_sig_check Ty_eq_dec Sym_eq_dec).

  Lemma check_ok_iff_wf (S : base_sig Ty Sym) : check S = sig_ok <-> base_sig_wf S.
  Proof.
    unfold base_sig_check.
    pose proof (first_conflict_top (sig_syms S)) as Hc.
    pose proof (first_bad_sort_spec (sig_sorts S) (sig_syms S)) as Hb.
    destruct (fconf [] (sig_syms S)) as [e|].
    - split; [discriminate|]. intros [Hag _]. exfalso.
      destruct e as [f was now|f t|f t]; simpl in Hc; try contradiction.
      destruct Hc as (l1 & l2 & l3 & E & Hn & _).
      exact (conflict_not_agree _ _ _ _ _ _ _ E Hn Hag).
    - destruct (fbad (sig_sorts S) (sig_syms S)) as [e|].
      + split; [discriminate|]. intros [_ Hw]. exfalso.
        destruct e as [f was now|f t|f t]; simpl in Hb.
        * exact Hb.
        * destruct Hb as (l1 & args & l3 & E & _ & Hn).
          destruct (Hw f args t) as [Hr _].
          -- unfold sig_has_sym. rewrite E. apply in_elt.
          -- exact (Hn Hr).
        * destruct Hb as (l1 & a1 & a2 & res & l3 & E & _ & _ & _ & Hn).
          destruct (Hw f (a1 ++ t :: a2) res) as [_ Hargs].
          -- unfold sig_has_sym. rewrite E. apply in_elt.
          -- apply Hn. apply Hargs. apply in_elt.
      + split; [intros _ | reflexivity].
        split; [exact Hc|]. intros f args res H. exact (Hb _ H).
  Qed.

  Lemma check_bad_first_fault (S : base_sig Ty Sym) (e : sig_error Ty Sym) :
    check S = sig_bad e -> sig_first_fault S e.
  Proof.
    unfold base_sig_check.
    pose proof (first_conflict_top (sig_syms S)) as Hc.
    pose proof (first_bad_sort_spec (sig_sorts S) (sig_syms S)) as Hb.
    destruct (fconf [] (sig_syms S)) as [e0|].
    - intros H. injection H as <-.
      destruct e0 as [f was now|f t|f t]; simpl in Hc |- *;
        try contradiction.
      exact Hc.
    - destruct (fbad (sig_sorts S) (sig_syms S)) as [e0|]; [|discriminate].
      intros H. injection H as <-.
      destruct e0 as [f was now|f t|f t]; simpl in Hb |- *.
      + contradiction.
      + exact (conj Hc Hb).
      + exact (conj Hc Hb).
  Qed.

  Lemma first_fault_check_bad (S : base_sig Ty Sym) (e : sig_error Ty Sym) :
    sig_first_fault S e -> check S = sig_bad e.
  Proof.
    unfold base_sig_check.
    pose proof (first_conflict_top (sig_syms S)) as Hc.
    destruct e as [f was now|f t|f t]; simpl; intros Hf.
    - destruct Hf as (l1 & l2 & l3 & E & Hn & Ha).
      destruct (fconf [] (sig_syms S)) as [e0|].
      + destruct e0 as [f' was' now'|f' t'|f' t']; simpl in Hc;
          try contradiction.
        destruct Hc as (l1' & l2' & l3' & E' & Hn' & Ha').
        f_equal.
        exact (conflict_unique _ _ _ _ _ _ _ _ _ _ _ _ _ E' Hn' Ha' E Hn Ha).
      + exfalso. exact (conflict_not_agree _ _ _ _ _ _ _ E Hn Hc).
    - destruct Hf as [Hag (l1 & args & l3 & E & H1 & H2)].
      destruct (fconf [] (sig_syms S)) as [e0|].
      + exfalso.
        destruct e0 as [f' was' now'|f' t'|f' t']; simpl in Hc;
          try contradiction.
        destruct Hc as (l1' & l2' & l3' & E' & Hn' & _).
        exact (conflict_not_agree _ _ _ _ _ _ _ E' Hn' Hag).
      + pose proof (first_bad_sort_result (sig_sorts S) l1 l3 f args t H1 H2)
          as R.
        rewrite <- E in R. rewrite R. reflexivity.
    - destruct Hf as [Hag (l1 & a1 & a2 & res & l3 & E & H1 & Hr & Ha & Ht)].
      destruct (fconf [] (sig_syms S)) as [e0|].
      + exfalso.
        destruct e0 as [f' was' now'|f' t'|f' t']; simpl in Hc;
          try contradiction.
        destruct Hc as (l1' & l2' & l3' & E' & Hn' & _).
        exact (conflict_not_agree _ _ _ _ _ _ _ E' Hn' Hag).
      + pose proof (first_bad_sort_arg (sig_sorts S) l1 l3 f a1 a2 t res
                      H1 Hr Ha Ht) as R.
        rewrite <- E in R. rewrite R. reflexivity.
  Qed.

  Lemma first_fault_holds (S : base_sig Ty Sym) (e : sig_error Ty Sym) :
    sig_first_fault S e -> sig_error_holds S e.
  Proof.
    destruct e as [f was now|f t|f t]; simpl.
    - intros (l1 & l2 & l3 & E & Hn & _). rewrite E.
      split; [apply in_elt|].
      split; [apply in_or_app; right; right; apply in_elt | exact Hn].
    - intros [_ (l1 & args & l3 & E & _ & Hn)]. exists args.
      split; [unfold sig_has_sym; rewrite E; apply in_elt | exact Hn].
    - intros [_ (l1 & a1 & a2 & res & l3 & E & _ & _ & _ & Hn)].
      exists (a1 ++ t :: a2), res.
      split; [unfold sig_has_sym; rewrite E; apply in_elt|].
      split; [apply in_elt | exact Hn].
  Qed.

  Lemma lookup_iff (S : base_sig Ty Sym) (f : Sym) (args : list Ty) (res : Ty) :
    sig_syms_agree S ->
    (sig_lookup Sym_eq_dec S f = Some (args, res) <-> sig_has_sym S f args res).
  Proof.
    unfold sig_lookup, sig_has_sym. intros Hag. split.
    - apply sym_lookup_in.
    - intros H. destruct (slook f (sig_syms S)) as [d|] eqn:E.
      + apply sym_lookup_in in E. f_equal. exact (Hag f _ _ E H).
      + exfalso. exact (sym_lookup_none _ _ E _ H).
  Qed.

End Helpers.

(* ------------------------------------------------------------------ *)
(* The five propositions.                                       *)
(* ------------------------------------------------------------------ *)

Theorem base_sig_check_correct_proof : base_sig_check_correct.
Proof.
  intros Ty Sym Ty_eq_dec Sym_eq_dec S. apply check_ok_iff_wf.
Qed.

Theorem base_sig_check_error_true_proof : base_sig_check_error_true.
Proof.
  intros Ty Sym Ty_eq_dec Sym_eq_dec S e H.
  apply first_fault_holds.
  exact (check_bad_first_fault Ty Sym Ty_eq_dec Sym_eq_dec S e H).
Qed.

Theorem base_sig_check_first_fault_proof : base_sig_check_first_fault.
Proof.
  intros Ty Sym Ty_eq_dec Sym_eq_dec S e. split.
  - apply check_bad_first_fault.
  - apply first_fault_check_bad.
Qed.

Theorem base_sig_lookup_correct_proof : base_sig_lookup_correct.
Proof.
  intros Ty Sym Sym_eq_dec S f args res. apply lookup_iff.
Qed.

Theorem sig_of_decls_agree_proof : sig_of_decls_agree.
Proof.
  intros Name Ty sorts decls f d1 d2 H1 H2.
  unfold sig_of_decls in H1, H2. simpl in H1, H2.
  apply in_map_iff in H1. apply in_map_iff in H2.
  destruct H1 as (x1 & E1 & _). destruct H2 as (x2 & E2 & _).
  congruence.
Qed.

Print Assumptions base_sig_check_correct_proof.
Print Assumptions base_sig_check_error_true_proof.
Print Assumptions base_sig_check_first_fault_proof.
Print Assumptions base_sig_lookup_correct_proof.
Print Assumptions sig_of_decls_agree_proof.
