(* Proofs for piece base-decide-sound. Statements: Spec/base_decide_sound.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Proved here: provable_well_sorted, provable_no_eqs_iff_same,
   same_term_first_right, free_decider_right.
   cong_decider_right: proved in the section Cong below.
   Uses term_eqb_correct_proof from piece base-term (Proofs/base_term.v). *)

From Stdlib Require Import List String Bool PeanoNat Lia.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_cong.
Import ListNotations.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-notation-incompatible-prefix".

(* The mutual induction principle of provable / provable_args, used by
   no_eqs_same below. *)
Scheme pv_mut := Induction for provable Sort Prop
  with pa_mut := Induction for provable_args Sort Prop.

Section Helpers.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* Substitution keeps the sort of a term that has one (structural
     recursion on the term, nested fix on its argument list). Ported from
     Examples/base_decide_sound_wellsorted_break.v (sort_subst), with
     the string tests replaced by the carriers' decidable equalities. *)
  Fixpoint sort_subst (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (gamma theta : dp_ctx V Ty En)
      (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj)
      (Hm : ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                         th gamma theta sigma)
      (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} :
      sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec th theta t <> None ->
      sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec th gamma (tm_subst sigma t)
      = sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec th theta t.
  Proof.
    destruct t as [x|f args|a u|kk u|g|sk0|o ty]; intro Hn.
    - unfold sort_of in *.
      match goal with Hn : ?e <> None |- _ => destruct e as [s|] eqn:E; [|congruence] end.
      simpl. exact (Hm x s E).
    - unfold sort_of in *. simpl in *.
      match goal with |- context [match ?e with Some _ => _ | None => _ end] =>
        destruct e as [[ss r]|] end; [|reflexivity].
      revert ss Hn. revert args. fix IHl 1.
      intros [|u args'] [|s0 ss'] Hn; simpl in *; try reflexivity.
      match goal with Hn : context [kb_sort ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?sy theta u] |- _ =>
        destruct (kb_sort a1 a2 a3 a4 a5 a6 a7 a8 a9 sy theta u) as [s'|] eqn:Eu end;
        [|congruence].
      pose proof (sort_subst th gamma theta sigma Hm u) as Hu. unfold sort_of in Hu.
      rewrite Eu in Hu. rewrite (Hu ltac:(discriminate)).
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 s'); simpl in *; [|reflexivity].
      exact (IHl args' ss' Hn).
    - unfold sort_of in *. simpl in *.
      match goal with |- context [match ?e with Some _ => _ | None => _ end] =>
        destruct e as [[[|s0 [|s1 ss]] r]|] end; try reflexivity.
      match goal with Hn : context [kb_sort ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?sy theta u] |- _ =>
        destruct (kb_sort a1 a2 a3 a4 a5 a6 a7 a8 a9 sy theta u) as [s'|] eqn:Eu end;
        [|congruence].
      pose proof (sort_subst th gamma theta sigma Hm u) as Hu. unfold sort_of in Hu.
      rewrite Eu in Hu. rewrite (Hu ltac:(discriminate)). reflexivity.
    - unfold sort_of in *. simpl in *.
      match goal with |- context [match ?e with Some _ => _ | None => _ end] =>
        destruct e as [[[|s0 [|s1 ss]] r]|] end; try reflexivity.
      match goal with Hn : context [kb_sort ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?sy theta u] |- _ =>
        destruct (kb_sort a1 a2 a3 a4 a5 a6 a7 a8 a9 sy theta u) as [s'|] eqn:Eu end;
        [|congruence].
      pose proof (sort_subst th gamma theta sigma Hm u) as Hu. unfold sort_of in Hu.
      rewrite Eu in Hu. rewrite (Hu ltac:(discriminate)). reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Defined.

  (* provable implies question_ok: the context is declared, and both terms
     have one sort in it. Ported from well_sorted_strings. *)
  Lemma well_sorted_gen (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj) :
    provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' ->
    question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec th c t t'.
  Proof.
    intro H.
    induction H as [c t s Hd Hs | c t t' _ [Hd [s [H1 H2]]]
                   | c t t' t'' _ [Hd [s [H1 H2]]] _ [_ [s' [H1' H2']]]
                   | c l r s _ Hd H1 H2 | c f ts us s Hd _ H1 H2
                   | c a u u' s _ [Hd _] H1 H2 | c kk u u' s _ [Hd _] H1 H2
                   | gamma theta t t' sigma _ [_ [s [H1 H2]]] Hd Hm].
    - split; [exact Hd|]. exists s. split; exact Hs.
    - split; [exact Hd|]. exists s. split; assumption.
    - split; [exact Hd|]. exists s. split; [exact H1|]. congruence.
    - split; [exact Hd|]. exists s. split; assumption.
    - split; [exact Hd|]. exists s. split; assumption.
    - split; [exact Hd|]. exists s. split; assumption.
    - split; [exact Hd|]. exists s. split; assumption.
    - split; [exact Hd|]. exists s.
      pose proof (sort_subst th gamma theta sigma Hm t) as A.
      pose proof (sort_subst th gamma theta sigma Hm t') as B.
      rewrite H1 in A. rewrite H2 in B.
      split; [apply A; discriminate | apply B; discriminate].
  Qed.

  (* With no equations, a derivation relates a term to itself. *)
  Lemma no_eqs_same (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj) :
    kb_eqs th = [] ->
    provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' -> t = t'.
  Proof.
    intros Heq H.
    induction H using pv_mut with (P0 := fun c ts us _ => ts = us);
      try (match goal with Hi : In _ (kb_eqs _) |- _ => rewrite Heq in Hi; destruct Hi end);
      try congruence.
  Qed.

  Lemma teqb_iff (t u : term V Ty Sym Fk Att Gen Sk Obj) :
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec t u = true <-> t = u.
  Proof. apply term_eqb_correct_proof. Qed.

  Lemma teqb_self (t : term V Ty Sym Fk Att Gen Sk Obj) :
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec t t = true.
  Proof. apply teqb_iff. reflexivity. Qed.

End Helpers.

(* ------------------------------------------------------------------ *)
(* The proofs.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma provable_well_sorted_proof : provable_well_sorted.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' H.
  apply well_sorted_gen. exact H.
Qed.

Lemma provable_no_eqs_iff_same_proof : provable_no_eqs_iff_same.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' Heq Hq.
  destruct Hq as [Hd [s [Hs _]]].
  split.
  - intro H. eapply no_eqs_same; eassumption.
  - intro E. subst t'. eapply pv_refl; [exact Hd | exact Hs].
Qed.

Lemma same_term_first_right_proof : same_term_first_right.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th q Hq.
  unfold answers_right, same_term_first in *. intros c l r Hok.
  destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec l r) eqn:E.
  - apply teqb_iff in E.
    subst r. split; [|discriminate].
    intros _. destruct Hok as [Hd [s [Hs _]]].
    eapply pv_refl; [exact Hd | exact Hs].
  - exact (Hq c l r Hok).
Qed.

Lemma free_decider_right_proof : free_decider_right.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th q Hb.
  unfold free_decider in Hb.
  destruct (kb_eqs th) eqn:Heq; [|discriminate].
  injection Hb as <-. intros c l r Hok. unfold free_question.
  destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec l r) eqn:E.
  - apply teqb_iff in E.
    split; [|discriminate]. intros _. subst r.
    destruct Hok as [Hd [s [Hs _]]].
    eapply pv_refl; [exact Hd | exact Hs].
  - split; [discriminate|]. intros _ Hp.
    assert (Hsame : l = r) by (eapply no_eqs_same; eassumption).
    subst r. rewrite teqb_self in E.
    discriminate E.
Qed.


Section Cong.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation nf := (cong_nf Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nfeqb :=
    (cong_nf_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nfof :=
    (cong_nf_of V Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ioff :=
    (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ifrom :=
    (index_from V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation tmeqb :=
    (tm_eqb V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nodupt :=
    (nodup_terms V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation closeN :=
    (close Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation findp :=
    (find_pair Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation joineq :=
    (join_equations V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation cterms :=
    (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation ctable :=
    (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation cnode :=
    (node V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation csubterms := (subterms V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation PV := (fun th : theory =>
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th []).
  Local Abbreviation PA := (fun th : theory =>
    provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End th []).

  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation fentries :=
    (first_entries Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation symtab :=
    (sym_table V Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation constt := (const_terms V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation unaryt := (unary_terms V Ty En Sym Fk Att Gen Sk Obj Tyd End).
  Local Abbreviation shapeok := (shape_ok Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation srteqb := (srt_eqb Tyd End).

  Lemma heqb_eq : forall h g, heqb h g = true -> h = g.
  Proof.
    intros h g; destruct h; destruct g; cbn; try discriminate;
    repeat match goal with
           | |- context [if ?d ?a ?b then _ else _] =>
               destruct (d a b); [|discriminate]
           end; intros _; subst; reflexivity.
  Qed.

  Lemma nat_list_eqb_eq : forall xs ys,
    nat_list_eqb xs ys = true -> xs = ys.
  Proof.
    induction xs as [|x xs IH]; intros [|y ys] H; cbn in H; try discriminate; try reflexivity.
    apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst.
    f_equal. apply IH, H2.
  Qed.

  Lemma nat_list_eqb_refl : forall xs, nat_list_eqb xs xs = true.
  Proof.
    induction xs as [|x xs IH]; cbn; [reflexivity|].
    rewrite Nat.eqb_refl; cbn. exact IH.
  Qed.

  Lemma nfeqb_eq : forall x y, nfeqb x y = true -> x = y.
  Proof.
    apply (cnf_ind (fun x => forall y, nfeqb x y = true -> x = y)).
    - intros k [l|h ys] H; cbn in H; try discriminate.
      apply Nat.eqb_eq in H. subst. reflexivity.
    - intros h args HF [l|g ys] H; cbn [cong_nf_eqb] in H; try discriminate.
      apply andb_prop in H as [H1 H2]. apply heqb_eq in H1. subst g.
      f_equal. revert ys H2.
      induction HF as [|a l Ha HF IH]; intros ys H2;
        destruct ys as [|y ys]; cbn in H2; try discriminate; try reflexivity.
      apply andb_prop in H2 as [H3 H4].
      rewrite (Ha y H3). f_equal. apply IH, H4.
  Qed.

  Lemma ifrom_nth : forall (l : list tm) s t i, ifrom t l s = Some i ->
    s <= i /\ nth_error l (i - s) = Some t.
  Proof.
    induction l as [|a l IH]; intros s t i H; cbn in H; [discriminate|].
    destruct (tmeqb t a) eqn:E.
    - injection H as <-. split; [lia|]. rewrite Nat.sub_diag. cbn.
      f_equal. symmetry. apply (proj1 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd t a)). exact E.
    - destruct (IH _ _ _ H) as [H1 H2]. split; [lia|].
      replace (i - s) with (S (i - S s)) by lia. exact H2.
  Qed.

  Lemma ioff_nth : forall (l : list tm) t i, ioff t l = Some i ->
    nth_error l i = Some t.
  Proof.
    intros l t i H. unfold index_of in H.
    destruct (ifrom_nth _ _ _ _ H) as [_ H2]. rewrite Nat.sub_0_r in H2. exact H2.
  Qed.

  Lemma ioff_of_in : forall (l : list tm) t, In t l -> exists i, ioff t l = Some i.
  Proof.
    intros l t H. eapply ioff_some; [exact H | apply tmeqb_refl].
  Qed.

  Lemma nodupt_sub : forall (L : list tm) v, In v (nodupt L) -> In v L.
  Proof.
    induction L as [|t L IH]; intros v Hin; cbn in Hin; [contradiction|].
    destruct (existsb (tmeqb t) L) eqn:Ex.
    - right. apply IH, Hin.
    - destruct Hin as [<-|Hin]; [left; reflexivity | right; apply IH, Hin].
  Qed.

  Lemma in_nodupt : forall (L : list tm) u, In u L -> In u (nodupt L).
  Proof.
    intros L u Hin. destruct (nodupt_in V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd L u Hin) as [v [Hv Hb]].
    assert (u = v).
    { exact (proj1 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd u v) Hb). }
    subst v. exact Hv.
  Qed.


  Lemma first_entries_spec : forall (l : list (hd * (list srt * srt))) seen h e,
    In (h, e) (fentries seen l) ->
    (forall s, In s seen -> heqb h s = false) /\ symlook h l = Some e.
  Proof.
    induction l as [|[h0 e0] l IH]; intros seen h e Hin; cbn in Hin; [contradiction|].
    destruct (existsb (heqb h0) seen) eqn:Ex.
    - destruct (IH _ _ _ Hin) as [H1 H2]. split; [exact H1|].
      cbn. destruct (heqb h h0) eqn:E; [|exact H2].
      exfalso. apply heqb_eq in E. subst h0.
      apply existsb_exists in Ex as [s [Hs Hb]].
      rewrite (H1 s Hs) in Hb. discriminate.
    - destruct Hin as [Hin|Hin].
      + injection Hin as E1 E2. subst h0 e0. split.
        * intros s Hs. destruct (heqb h s) eqn:E; [|reflexivity].
          exfalso. assert (existsb (heqb h) seen = true).
          { apply existsb_exists. exists s. split; assumption. }
          congruence.
        * cbn. rewrite heqb_refl. reflexivity.
      + destruct (IH _ _ _ Hin) as [H1 H2]. split.
        * intros s Hs. apply H1. right. exact Hs.
        * cbn. destruct (heqb h h0) eqn:E; [|exact H2].
          exfalso. pose proof (H1 h0 (or_introl eq_refl)) as H3.
          rewrite E in H3. discriminate.
  Qed.

  Lemma sym_table_lookup : forall (th : theory) h e,
    In (h, e) (symtab th) -> symlook h (kb_syms th) = Some e.
  Proof.
    intros th h e H. exact (proj2 (first_entries_spec _ [] h e H)).
  Qed.

  Lemma sym_table_in : forall (th : theory) h e,
    In (h, e) (symtab th) -> In (h, e) (kb_syms th).
  Proof.
    intros th h e H. unfold sym_table in H.
    cut (forall l seen, In (h, e) (fentries seen l) -> In (h, e) l).
    { intro C. exact (C _ _ H). }
    induction l as [|[h0 e0] l IH]; intros seen Hin; cbn in Hin; [contradiction|].
    destruct (existsb (heqb h0) seen).
    - right. exact (IH _ Hin).
    - destruct Hin as [Hin|Hin]; [left; exact Hin | right; exact (IH _ Hin)].
  Qed.

  Lemma theory_ok_shape : forall (th : theory),
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    forall h ss r, In (h, (ss, r)) (kb_syms th) -> shapeok h ss = true.
  Proof.
    intros th HT h ss r Hin. unfold cong_theory_ok in HT.
    apply andb_prop in HT as [H1 _]. rewrite forallb_forall in H1.
    specialize (H1 _ Hin). unfold sym_entry_ok in H1.
    apply andb_prop in H1 as [_ H]. exact H.
  Qed.

  (* a symbol with no arguments, as a term, has its sort *)
  Lemma ksort_const : forall syms c (h : hd) r (t : tm),
    symlook h syms = Some ([], r) -> term_of_head h [] = Some t ->
    ksort syms c t = Some r.
  Proof.
    intros syms c h r t Hl Ht. destruct h; cbn in Ht;
      try discriminate; injection Ht as <-; cbn; rewrite Hl; reflexivity.
  Qed.

  Lemma term_args_of_head_nil : forall (h : hd) (t : tm), term_of_head h [] = Some t ->
    term_args t = [].
  Proof.
    intros h t Ht. destruct h; cbn in Ht; try discriminate; injection Ht as <-; reflexivity.
  Qed.

  Lemma ksort_args : forall syms c (t : tm) s, ksort syms c t = Some s ->
    forall a, In a (term_args t) -> exists s', ksort syms c a = Some s'.
  Proof.
    intros syms c t s H a Ha. destruct t as [x|f args|g u|k u|g|s0|o ty]; cbn in Ha;
      try contradiction.
    - cbn in H. destruct (symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms) as [[ss r]|]; [|discriminate].
      match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
      clear H. revert ss Eb. induction args as [|u args IH]; intros ss Eb; [contradiction|].
      destruct ss as [|s0 ss]; [discriminate|]. cbn in Eb.
      destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
      apply andb_prop in Eb as [_ Eb].
      destruct Ha as [<-|Ha]; [exists s'; exact Eu | exact (IH Ha ss Eb)].
    - destruct Ha as [E|[]]. cbn in H.
      destruct (symlook (h_att Ty Sym Fk Att Gen Sk Obj g) syms) as [[ss r]|]; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
      exists s'. rewrite <- E. exact Eu.
    - destruct Ha as [E|[]]. cbn in H.
      destruct (symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) syms) as [[ss r]|]; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
      exists s'. rewrite <- E. exact Eu.
  Qed.

  Lemma subterms_sym : forall f args,
    csubterms (t_sym V Ty Sym Fk Att Gen Sk Obj f args) =
    t_sym V Ty Sym Fk Att Gen Sk Obj f args :: flat_map csubterms args.
  Proof.
    intros f args. cbn [subterms]. f_equal.
  Qed.

  Lemma subterms_sorted : forall syms c (t : tm) s, ksort syms c t = Some s ->
    forall u, In u (csubterms t) -> exists s', ksort syms c u = Some s'.
  Proof.
    intros syms c.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms c t = Some s ->
         forall u, In u (csubterms t) -> exists s', ksort syms c u = Some s') _ _ _ _ _ _ _).
    - intros x s H u Hu. cbn in Hu. destruct Hu as [<-|[]]. exists s; exact H.
    - intros f args HF s H u Hu. rewrite subterms_sym in Hu.
      destruct Hu as [<-|Hu]; [exists s; exact H|].
      apply in_flat_map in Hu as [a [Ha Hu]].
      destruct (ksort_args _ _ _ _ H a Ha) as [s' Hs'].
      rewrite Forall_forall in HF. exact (HF a Ha s' Hs' u Hu).
    - intros a u IH s H v Hv. cbn in Hv. destruct Hv as [<-|Hv]; [exists s; exact H|].
      destruct (ksort_args _ _ _ _ H u (or_introl eq_refl)) as [s' Hs'].
      exact (IH s' Hs' v Hv).
    - intros a u IH s H v Hv. cbn in Hv. destruct Hv as [<-|Hv]; [exists s; exact H|].
      destruct (ksort_args _ _ _ _ H u (or_introl eq_refl)) as [s' Hs'].
      exact (IH s' Hs' v Hv).
    - intros g s H u Hu. cbn in Hu. destruct Hu as [<-|[]]. exists s; exact H.
    - intros g s H u Hu. cbn in Hu. destruct Hu as [<-|[]]. exists s; exact H.
    - intros o ty s H u Hu. cbn in Hu. destruct Hu as [<-|[]]. exists s; exact H.
  Qed.

  Lemma subterms_closed : forall (t : tm) u, In u (csubterms t) ->
    forall a, In a (term_args u) -> In a (csubterms t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall u, In u (csubterms t) -> forall a, In a (term_args u) -> In a (csubterms t)) _ _ _ _ _ _ _).
    - intros x u Hu a Ha. cbn in Hu. destruct Hu as [<-|[]]. cbn in Ha. contradiction.
    - intros f args HF u Hu a Ha. rewrite subterms_sym in Hu.
      destruct Hu as [<-|Hu].
      + cbn in Ha. rewrite subterms_sym. right. apply in_flat_map. exists a. split; [exact Ha|].
        destruct a; cbn; left; reflexivity.
      + apply in_flat_map in Hu as [b [Hb Hu]].
        rewrite Forall_forall in HF. specialize (HF b Hb u Hu a Ha).
        rewrite subterms_sym. right. apply in_flat_map. exists b. split; assumption.
    - intros g u IH v Hv a Ha. cbn in Hv. cbn [subterms]. destruct Hv as [<-|Hv].
      + cbn in Ha. destruct Ha as [E|[]]. right. rewrite <- E. destruct u; cbn; left; reflexivity.
      + right. exact (IH v Hv a Ha).
    - intros g u IH v Hv a Ha. cbn in Hv. cbn [subterms]. destruct Hv as [<-|Hv].
      + cbn in Ha. destruct Ha as [E|[]]. right. rewrite <- E. destruct u; cbn; left; reflexivity.
      + right. exact (IH v Hv a Ha).
    - intros g u Hu a Ha. cbn in Hu. destruct Hu as [<-|[]]. cbn in Ha. contradiction.
    - intros g u Hu a Ha. cbn in Hu. destruct Hu as [<-|[]]. cbn in Ha. contradiction.
    - intros o ty u Hu a Ha. cbn in Hu. destruct Hu as [<-|[]]. cbn in Ha. contradiction.
  Qed.

  Lemma const_inv : forall tbl (t : tm), In t (constt tbl) ->
    exists h r, In (h, ([], r)) tbl /\ term_of_head h [] = Some t.
  Proof.
    intros tbl t H. unfold const_terms in H. apply in_flat_map in H as [[h [ss r]] [Hin H]].
    destruct ss as [|s0 ss]; [|contradiction].
    destruct (term_of_head h []) as [t0|] eqn:E; [|contradiction].
    destruct H as [<-|[]]. exists h, r. split; assumption.
  Qed.

  Lemma unary_wit : forall tbl (t : tm), In t (unaryt tbl) ->
    exists ct, In t (csubterms ct) /\
      (forall u, In u (csubterms ct) -> In u (unaryt tbl)) /\
      exists (c : hd) s rc (d : hd) r (dt : tm),
        In (c, ([s], rc)) tbl /\ In (d, ([], r)) tbl /\ srteqb r s = true /\
        term_of_head d [] = Some dt /\ term_of_head c [dt] = Some ct.
  Proof.
    intros tbl t H. unfold unary_terms in H. apply in_flat_map in H as [[c [ss rc]] [Hin H]].
    destruct ss as [|s [|s1 ss]]; try contradiction.
    apply in_flat_map in H as [[d [ds r]] [Hin' H]].
    destruct ds as [|d0 ds]; [|contradiction].
    destruct (srteqb r s) eqn:Es; [|contradiction].
    destruct (term_of_head d []) as [dt|] eqn:Edt; [|contradiction].
    destruct (term_of_head c [dt]) as [ct|] eqn:Ect; [|contradiction].
    exists ct. split; [exact H|]. split.
    - intros u Hu. unfold unary_terms. apply in_flat_map. exists (c, ([s], rc)).
      split; [exact Hin|]. cbn. apply in_flat_map. exists (d, ([], r)).
      split; [exact Hin'|]. cbn. rewrite Es, Edt, Ect. exact Hu.
    - exists c, s, rc, d, r, dt. repeat split; assumption.
  Qed.

  Lemma ct_sorted : forall syms (c d : hd) s rc r (dt ct : tm),
    symlook c syms = Some ([s], rc) -> symlook d syms = Some ([], r) ->
    srteqb r s = true -> shapeok c [s] = true ->
    term_of_head d [] = Some dt -> term_of_head c [dt] = Some ct ->
    ksort syms [] ct = Some rc.
  Proof.
    intros syms c d s rc r dt ct Hc Hd Hs Hsh Hdt Hct.
    pose proof (ksort_const syms [] d r dt Hd Hdt) as Hdk.
    rewrite (srt_eqb_sym Ty En Tyd End) in Hs.
    destruct c; cbn in Hct; try (cbn in Hsh; discriminate);
      injection Hct as <-; cbn; rewrite Hc; rewrite Hdk; rewrite Hs; reflexivity.
  Qed.

  Lemma regs_props : forall (th : theory),
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    cong_ground th = true ->
    (forall t, In t (cterms th) -> exists s, ksort (kb_syms th) [] t = Some s) /\
    (forall t, In t (cterms th) -> forall a, In a (term_args t) -> In a (cterms th)).
  Proof.
    intros th HT HG.
    pose proof (theory_ok_shape th HT) as Hshape.
    unfold cong_theory_ok in HT. apply andb_prop in HT as [_ HE].
    rewrite forallb_forall in HE.
    unfold cong_ground in HG. rewrite forallb_forall in HG.
    assert (Hlook : forall h e, In (h, e) (symtab th) -> symlook h (kb_syms th) = Some e)
      by apply sym_table_lookup.
    assert (Hsh : forall h ss r, In (h, (ss, r)) (symtab th) -> shapeok h ss = true).
    { intros h ss r H. exact (Hshape h ss r (sym_table_in th h _ H)). }
    unfold cong_terms. split.
    - intros t Ht. apply nodupt_sub in Ht. apply in_app_or in Ht as [Ht|Ht].
      + apply in_flat_map in Ht as [[[c l] r] [Hin Ht]].
        pose proof (HG _ Hin) as Hc. cbn in Hc. destruct c as [|x c]; [|discriminate].
        pose proof (HE _ Hin) as He. unfold eq_ok in He. cbn in He.
        destruct (ksort (kb_syms th) [] l) as [s1|] eqn:E1; [|first [discriminate He | (apply andb_prop in He as [_ He]; discriminate He)]].
        destruct (ksort (kb_syms th) [] r) as [s2|] eqn:E2; [|first [discriminate He | (apply andb_prop in He as [_ He]; discriminate He)]].
        apply in_app_or in Ht as [Ht|Ht].
        * exact (subterms_sorted _ _ l s1 E1 t Ht).
        * exact (subterms_sorted _ _ r s2 E2 t Ht).
      + apply in_app_or in Ht as [Ht|Ht].
        * destruct (const_inv _ _ Ht) as [h [r [Hin Hth]]].
          exists r. exact (ksort_const _ _ h r t (Hlook _ _ Hin) Hth).
        * destruct (unary_wit _ _ Ht) as [ct [Hsub [Hcl [c [s [rc [d [r [dt [H1 [H2 [H3 [H4 H5]]]]]]]]]]]]].
          assert (Hs : ksort (kb_syms th) [] ct = Some rc).
          { exact (ct_sorted _ c d s rc r dt ct (Hlook _ _ H1) (Hlook _ _ H2) H3
                     (Hsh _ _ _ H1) H4 H5). }
          exact (subterms_sorted _ _ ct rc Hs t Hsub).
    - intros t Ht a Ha. assert (Ht' := nodupt_sub _ _ Ht). apply in_nodupt.
      apply in_app_or in Ht' as [Ht'|Ht'].
      + apply in_flat_map in Ht' as [[[c l] r] [Hin Ht']].
        apply in_or_app. left. apply in_flat_map. exists (c, l, r). split; [exact Hin|].
        cbn. apply in_app_or in Ht' as [Ht'|Ht'].
        * apply in_or_app. left. exact (subterms_closed _ _ Ht' _ Ha).
        * apply in_or_app. right. exact (subterms_closed _ _ Ht' _ Ha).
      + apply in_app_or in Ht' as [Ht'|Ht'].
        * destruct (const_inv _ _ Ht') as [h [r [Hin Hth]]].
          rewrite (term_args_of_head_nil _ _ Hth) in Ha. contradiction.
        * apply in_or_app. right. apply in_or_app. right.
          destruct (unary_wit _ _ Ht') as [ct [Hsub [Hcl _]]].
          apply Hcl. exact (subterms_closed _ _ Hsub _ Ha).
  Qed.

  Lemma ctx_decl_nil : forall th : theory, ctx_declared th [].
  Proof. intros th x s H. contradiction. Qed.

  Lemma sort_of_def : forall (th : theory) c (t : tm),
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t = ksort (kb_syms th) c t.
  Proof. reflexivity. Qed.

  Lemma pv_sorted : forall (th : theory) c (t u : tm),
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t u ->
    exists s, ksort (kb_syms th) c t = Some s /\ ksort (kb_syms th) c u = Some s.
  Proof.
    intros th c t u H.
    destruct (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t u H) as [_ [s [H1 H2]]].
    exists s. split; assumption.
  Qed.

  Fixpoint aok (syms : list (hd * (list srt * srt))) (c : dp_ctx V Ty En)
      (ts : list tm) (ss : list srt) : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match ksort syms c u with
        | Some s' => srteqb s s' && aok syms c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma ksort_sym : forall syms c f (args : list tm),
    ksort syms c (t_sym V Ty Sym Fk Att Gen Sk Obj f args) =
    match symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms with
    | Some (ss, r) => if aok syms c args ss then Some r else None
    | None => None
    end.
  Proof.
    intros syms c f args. cbn [kb_sort].
    destruct (symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms) as [[ss r]|]; [|reflexivity].
    match goal with |- (if ?a then _ else _) = (if ?b then _ else _) =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    revert ss. induction args as [|u args IH]; intros [|s0 ss]; cbn; try reflexivity.
    destruct (ksort syms c u); [|reflexivity]. rewrite IH. reflexivity.
  Qed.

  Lemma pv_args_aok : forall (th : theory) c ts us,
    provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End th c ts us ->
    forall ss, aok (kb_syms th) c ts ss = true -> aok (kb_syms th) c us ss = true.
  Proof.
    intros th c ts us H. induction H as [|c t u ts us Ht Hts IH]; intros ss Hs; [exact Hs|].
    destruct ss as [|s0 ss]; [discriminate|]. cbn in Hs |- *.
    destruct (pv_sorted th c t u Ht) as [s1 [E1 E2]].
    rewrite E1 in Hs. rewrite E2.
    apply andb_prop in Hs as [Hs1 Hs2]. rewrite Hs1. cbn. exact (IH _ Hs2).
  Qed.

  Lemma pv_head_cong : forall (th : theory) (t u : tm) s,
    ksort (kb_syms th) [] t = Some s ->
    term_head t = term_head u ->
    (exists h, term_head t = Some h) ->
    PA th (term_args t) (term_args u) -> PV th t u.
  Proof.
    intros th t u s Hs Hh [h0 Hh0] Ha.
    destruct t as [x|f ts|a t1|k t1|g|sk|o ty]; destruct u as [y|f' us|a' u1|k' u1|g'|sk'|o' ty'];
      cbn in Hh, Hh0; try discriminate Hh; try discriminate Hh0; cbn in Ha.
    - injection Hh as <-.
      assert (Hs2 : ksort (kb_syms th) [] (t_sym V Ty Sym Fk Att Gen Sk Obj f us) = Some s).
      { rewrite ksort_sym in Hs |- *.
        destruct (symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) (kb_syms th)) as [[ss r]|]; [|exact Hs].
        destruct (aok (kb_syms th) [] ts ss) eqn:Eo; [|discriminate].
        rewrite (pv_args_aok th [] ts us Ha ss Eo). exact Hs. }
      eapply pv_sym; [apply ctx_decl_nil | exact Ha | | ]; [exact Hs | exact Hs2].
    - injection Hh as <-. inversion Ha as [|c0 t0 u0 ts0 us0 Hp Hr]; subst.
      destruct (pv_sorted th [] _ _ Hp) as [s1 [E1 E2]].
      assert (Hs2 : ksort (kb_syms th) [] (t_att V Ty Sym Fk Att Gen Sk Obj a u1) = Some s).
      { cbn in Hs |- *. rewrite E2. rewrite E1 in Hs. exact Hs. }
      eapply pv_att; [exact Hp | exact Hs | exact Hs2].
    - injection Hh as <-. inversion Ha as [|c0 t0 u0 ts0 us0 Hp Hr]; subst.
      destruct (pv_sorted th [] _ _ Hp) as [s1 [E1 E2]].
      assert (Hs2 : ksort (kb_syms th) [] (t_fk V Ty Sym Fk Att Gen Sk Obj k u1) = Some s).
      { cbn in Hs |- *. rewrite E2. rewrite E1 in Hs. exact Hs. }
      eapply pv_fk; [exact Hp | exact Hs | exact Hs2].
    - injection Hh as <-. eapply pv_refl; [apply ctx_decl_nil | exact Hs].
    - injection Hh as <-. eapply pv_refl; [apply ctx_decl_nil | exact Hs].
    - injection Hh as <- <-. eapply pv_refl; [apply ctx_decl_nil | exact Hs].
  Qed.

  Lemma eqs_pv : forall (th : theory),
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    cong_ground th = true ->
    forall c l r, In (c, l, r) (kb_eqs th) -> c = [] /\ PV th l r.
  Proof.
    intros th HT HG c l r Hin.
    unfold cong_theory_ok in HT. apply andb_prop in HT as [_ HE].
    rewrite forallb_forall in HE.
    unfold cong_ground in HG. rewrite forallb_forall in HG.
    pose proof (HG _ Hin) as Hc. cbn in Hc. destruct c as [|x c]; [|discriminate]. split; [reflexivity|].
    pose proof (HE _ Hin) as He. unfold eq_ok in He. cbn in He.
    destruct (ksort (kb_syms th) [] l) as [s1|] eqn:E1; [|first [discriminate He | (apply andb_prop in He as [_ He]; discriminate He)]].
    destruct (ksort (kb_syms th) [] r) as [s2|] eqn:E2; [|first [discriminate He | (apply andb_prop in He as [_ He]; discriminate He)]].
    assert (Hs : srteqb s1 s2 = true).
    { first [exact He | (apply andb_prop in He as [_ He]; exact He)]. }
    assert (s1 = s2).
    { destruct s1 as [a|a]; destruct s2 as [b|b]; cbn in Hs; try discriminate;
        [destruct (Tyd a b) as [e|ne]; [subst; reflexivity | discriminate]
        |destruct (End a b) as [e|ne]; [subst; reflexivity | discriminate]]. }
    subst s2.
    eapply pv_ax; [exact Hin | apply ctx_decl_nil | exact E1 | exact E2].
  Qed.

  Definition rel (th : theory) (regs : list tm) (i j : nat) : Prop :=
    forall t u, nth_error regs i = Some t -> nth_error regs j = Some u -> PV th t u.

  Definition Inv (th : theory) (regs : list tm) (p : list nat) : Prop :=
    List.length p = List.length regs /\
    forall i, i < List.length regs ->
      cls p i < List.length regs /\ cls p (cls p i) = cls p i /\ rel th regs i (cls p i).

  Lemma nth_error_lt : forall (l : list tm) i, i < List.length l ->
    exists t, nth_error l i = Some t.
  Proof.
    intros l i H. destruct (nth_error l i) eqn:E; [eexists; reflexivity|].
    apply nth_error_None in E. lia.
  Qed.

  Lemma rel_sym : forall th regs i j, rel th regs i j -> rel th regs j i.
  Proof.
    intros th regs i j H t u Ht Hu. apply pv_symm. exact (H u t Hu Ht).
  Qed.

  Lemma rel_trans : forall th regs i j k, rel th regs i j -> rel th regs j k ->
    j < List.length regs -> rel th regs i k.
  Proof.
    intros th regs i j k H1 H2 Hj t u Ht Hu.
    destruct (nth_error_lt regs j Hj) as [m Hm].
    eapply pv_trans; [exact (H1 t m Ht Hm) | exact (H2 m u Hm Hu)].
  Qed.

  Lemma rel_refl : forall th regs,
    (forall t, In t regs -> exists s, ksort (kb_syms th) [] t = Some s) ->
    forall i, i < List.length regs -> rel th regs i i.
  Proof.
    intros th regs Hs i Hi t u Ht Hu. rewrite Ht in Hu. injection Hu as <-.
    destruct (Hs t (nth_error_In _ _ Ht)) as [s Hst].
    eapply pv_refl; [apply ctx_decl_nil | exact Hst].
  Qed.

  Lemma Inv_cls_rel : forall th regs p, Inv th regs p -> forall i j,
    i < List.length regs -> j < List.length regs -> cls p i = cls p j -> rel th regs i j.
  Proof.
    intros th regs p [_ HI] i j Hi Hj E.
    destruct (HI i Hi) as [Bi [_ Ri]]. destruct (HI j Hj) as [Bj [_ Rj]].
    rewrite E in Ri. eapply rel_trans; [exact Ri | apply rel_sym, Rj | exact Bj].
  Qed.

  Lemma Inv_init : forall th regs,
    (forall t, In t regs -> exists s, ksort (kb_syms th) [] t = Some s) ->
    Inv th regs (seq 0 (List.length regs)).
  Proof.
    intros th regs Hs. split; [apply length_seq|].
    intros i Hi.
    assert (Hc : forall k, k < List.length regs -> cls (seq 0 (List.length regs)) k = k).
    { intros k Hk. unfold cls. rewrite seq_nth; [reflexivity | exact Hk]. }
    rewrite (Hc i Hi). split; [exact Hi|]. split; [apply Hc, Hi|].
    exact (rel_refl th regs Hs i Hi).
  Qed.

  Lemma Inv_union : forall th regs p i0 j0, Inv th regs p ->
    i0 < List.length regs -> j0 < List.length regs -> rel th regs i0 j0 ->
    Inv th regs (union p (cls p i0) (cls p j0)).
  Proof.
    intros th regs p i0 j0 HInv Hi0 Hj0 R0.
    destruct HInv as [Hlen HI]. set (a := cls p i0). set (b := cls p j0).
    destruct (HI i0 Hi0) as [Ba [Ia Ra]]. destruct (HI j0 Hj0) as [Bb [Ib Rb]].
    fold a in Ba, Ia, Ra. fold b in Bb, Ib, Rb.
    assert (Rab : rel th regs a b).
    { eapply rel_trans; [apply rel_sym, Ra | |exact Hi0].
      eapply rel_trans; [exact R0 | exact Rb | exact Hj0]. }
    assert (Hl2 : List.length (union p a b) = List.length regs)
      by (rewrite length_union; exact Hlen).
    split; [exact Hl2|].
    intros i Hi.
    assert (Hip : i < List.length p) by lia.
    pose proof (cls_union p a b i Hip) as Hci.
    destruct (HI i Hi) as [Bi [Ii Ri]].
    assert (Hua : cls (union p a b) a = a).
    { assert (Hap : a < List.length p) by lia.
      rewrite (cls_union p a b a Hap). rewrite Ia.
      destruct (Nat.eqb a b); reflexivity. }
    destruct (Nat.eqb (cls p i) b) eqn:Eb.
    - pose proof (proj1 (Nat.eqb_eq _ _) Eb) as Eb'.
      rewrite Hci. rewrite Hua.
      split; [exact Ba|]. split; [reflexivity|].
      eapply rel_trans; [exact Ri | | exact Bi]. rewrite Eb'. apply rel_sym, Rab.
    - assert (Hcp : cls p i < List.length p) by lia.
      rewrite Hci.
      rewrite (cls_union p a b (cls p i) Hcp). rewrite Ii, Eb. 
      split; [exact Bi|]. split; [reflexivity | exact Ri].
  Qed.

  Lemma find_pair_spec2 : forall p ins a b, findp p ins = Some (a, b) ->
    exists i ni j nj, In (i, ni) ins /\ In (j, nj) ins /\
      a = cls p i /\ b = cls p j /\ a <> b /\ congruent Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd p ni nj = true.
  Proof.
    intros p ins a b H. unfold find_pair in H.
    apply first_some_spec in H as [[i ni] [Hi H1]]. cbn in H1.
    apply first_some_spec in H1 as [[j nj] [Hj H2]]. cbn in H2.
    match type of H2 with
    | (if ?c then _ else _) = _ => destruct c eqn:Ec; [|discriminate]
    end.
    injection H2 as <- <-.
    apply andb_prop in Ec as [Ec Ecg].
    apply negb_true_iff, Nat.eqb_neq in Ec.
    exists i, ni, j, nj. repeat split; assumption.
  Qed.

  Lemma find_pair_none : forall p ins, findp p ins = None ->
    forall i ni j nj, In (i, ni) ins -> In (j, nj) ins ->
      congruent Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd p ni nj = true ->
      cls p i = cls p j.
  Proof.
    intros p ins H i ni j nj Hi Hj Hc.
    destruct (Nat.eqb (cls p i) (cls p j)) eqn:E; [apply Nat.eqb_eq, E|].
    exfalso. unfold find_pair in H.
    assert (Hx : forall (A B : Type) (f : A -> option B) l x, first_some f l = None -> In x l -> f x = None).
    { intros A B f l. induction l as [|y l IH]; intros x Hn Hx; [contradiction|].
      cbn in Hn. destruct (f y) eqn:Ey; [discriminate|].
      destruct Hx as [<-|Hx]; [exact Ey | exact (IH _ Hn Hx)]. }
    pose proof (Hx _ _ _ _ _ H Hi) as H1. cbn in H1.
    pose proof (Hx _ _ _ _ _ H1 Hj) as H2. cbn in H2.
    rewrite E, Hc in H2. cbn in H2. discriminate.
  Qed.

  Lemma ins_in_iff : forall {B : Type} (f : tm -> B) (l : list tm) s i ni,
    In (i, ni) (combine (seq s (List.length l)) (map f l)) <->
    exists k t, i = s + k /\ nth_error l k = Some t /\ ni = f t.
  Proof.
    intros B f. induction l as [|a l IH]; intros s i ni; cbn.
    - split; [intros []|]. intros [k [t [_ [H _]]]]. destruct k; discriminate.
    - split.
      + intros [H|H].
        * injection H as <- <-. exists 0, a. repeat split; first [lia | reflexivity].
        * apply IH in H as [k [t [E [H1 H2]]]]. exists (S k), t. repeat split; first [lia | exact H1 | exact H2].
      + intros [k [t [E [H1 H2]]]]. destruct k as [|k].
        * cbn in H1. injection H1 as <-. left. rewrite E, H2. f_equal. lia.
        * right. apply IH. exists k, t. repeat split; first [lia | exact H1 | exact H2].
  Qed.

  Lemma args_same_pa : forall th regs p, Inv th regs p ->
    forall as1 as2,
      args_same p (map (fun a => ioff a regs) as1) (map (fun a => ioff a regs) as2) = true ->
      PA th as1 as2.
  Proof.
    intros th regs p HInv as1. induction as1 as [|a as1 IH]; intros as2 H; destruct as2 as [|b as2]; cbn in H;
      try discriminate.
    - apply pa_nil.
    - destruct (ioff a regs) as [i|]; discriminate.
    - destruct (ioff a regs) as [i|] eqn:Ei; [|discriminate].
      destruct (ioff b regs) as [j|] eqn:Ej; [|discriminate].
      apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1.
      apply pa_cons; [|exact (IH _ H2)].
      pose proof (ioff_nth _ _ _ Ei) as Na. pose proof (ioff_nth _ _ _ Ej) as Nb.
      assert (Bi : i < List.length regs) by (apply nth_error_Some; rewrite Na; discriminate).
      assert (Bj : j < List.length regs) by (apply nth_error_Some; rewrite Nb; discriminate).
      exact (Inv_cls_rel th regs p HInv i j Bi Bj H1 a b Na Nb).
  Qed.

  Lemma cong_rel : forall th regs p, Inv th regs p ->
    forall (ti tj : tm) s,
      ksort (kb_syms th) [] ti = Some s ->
      congruent Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd p (cnode regs ti) (cnode regs tj) = true ->
      PV th ti tj.
  Proof.
    intros th regs p HInv ti tj s Hs H. unfold node, congruent in H.
    destruct (term_head ti) as [h1|] eqn:E1; [|discriminate].
    destruct (term_head tj) as [h2|] eqn:E2; [|discriminate].
    apply andb_prop in H as [H1 H2]. apply heqb_eq in H1. subst h2.
    eapply pv_head_cong; [exact Hs | congruence | eauto | exact (args_same_pa th regs p HInv _ _ H2)].
  Qed.

  Lemma close_inv : forall th regs ins count p p',
    Inv th regs p ->
    (forall i ni, In (i, ni) ins -> exists t, nth_error regs i = Some t /\ ni = cnode regs t) ->
    (forall t, In t regs -> exists s, ksort (kb_syms th) [] t = Some s) ->
    closeN ins count p = Some p' -> Inv th regs p'.
  Proof.
    intros th regs ins count. induction count as [|count IH]; intros p p' HInv Hins Hs H.
    - cbn in H. destruct (findp p ins) as [[a b]|]; [discriminate|].
      injection H as <-. exact HInv.
    - cbn in H. destruct (findp p ins) as [[a b]|] eqn:Ef.
      + destruct (find_pair_spec2 _ _ _ _ Ef) as [i [ni [j [nj [Hi [Hj [-> [-> [Hne Hc]]]]]]]]].
        destruct (Hins _ _ Hi) as [ti [Nti ->]]. destruct (Hins _ _ Hj) as [tj [Ntj ->]].
        assert (Bi : i < List.length regs) by (apply nth_error_Some; rewrite Nti; discriminate).
        assert (Bj : j < List.length regs) by (apply nth_error_Some; rewrite Ntj; discriminate).
        destruct (Hs ti (nth_error_In _ _ Nti)) as [s Hsi].
        pose proof (cong_rel th regs p HInv ti tj s Hsi Hc) as Pv.
        assert (Rij : rel th regs i j).
        { intros t u Ht Hu. rewrite Nti in Ht. rewrite Ntj in Hu.
          injection Ht as <-. injection Hu as <-. exact Pv. }
        exact (IH _ _ (Inv_union th regs p i j HInv Bi Bj Rij) Hins Hs H).
      + injection H as <-. exact HInv.
  Qed.

  Lemma join_inv : forall th regs eqs p,
    Inv th regs p ->
    (forall c l r, In (c, l, r) eqs -> PV th l r) ->
    Inv th regs (joineq regs eqs p).
  Proof.
    intros th regs eqs. induction eqs as [|e eqs IH]; intros p HInv HEQ; [exact HInv|].
    destruct e as [[c l] r].
    assert (Hs : forall p', joineq regs ((c, l, r) :: eqs) p'
        = joineq regs eqs
            (match ioff l regs, ioff r regs with
             | Some i, Some j => union p' (cls p' i) (cls p' j)
             | _, _ => p'
             end)) by reflexivity.
    rewrite Hs. apply IH; [|intros c' l' r' Hin; apply (HEQ c' l' r'); right; exact Hin].
    destruct (ioff l regs) as [i|] eqn:Ei; destruct (ioff r regs) as [j|] eqn:Ej; try exact HInv.
    pose proof (ioff_nth _ _ _ Ei) as Nl. pose proof (ioff_nth _ _ _ Ej) as Nr.
    assert (Bi : i < List.length regs) by (apply nth_error_Some; rewrite Nl; discriminate).
    assert (Bj : j < List.length regs) by (apply nth_error_Some; rewrite Nr; discriminate).
    apply Inv_union; try assumption.
    intros t u Ht Hu. rewrite Nl in Ht. rewrite Nr in Hu.
    injection Ht as <-. injection Hu as <-. apply (HEQ c l r). left. reflexivity.
  Qed.

  Lemma close_none : forall count ins p p', closeN ins count p = Some p' -> findp p' ins = None.
  Proof.
    induction count as [|count IH]; intros ins p p' H; cbn in H;
      destruct (findp p ins) as [[a b]|] eqn:E; try discriminate.
    - injection H as <-. exact E.
    - exact (IH _ _ _ H).
    - injection H as <-. exact E.
  Qed.

  Definition insOf (regs : list tm) :=
    combine (seq 0 (List.length regs)) (map (cnode regs) regs).

  Definition Fin (th : theory) (regs : list tm) (p : list nat) : Prop :=
    Inv th regs p /\
    findp p (insOf regs) = None /\
    (forall c l r, In (c, l, r) (kb_eqs th) ->
       exists i j, ioff l regs = Some i /\ ioff r regs = Some j /\ cls p i = cls p j).

  Lemma final_of_closure : forall th regs p,
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    cong_ground th = true ->
    cong_closure Vd Tyd Symd Fkd Attd Gend Skd Objd End th = Some (regs, p) ->
    regs = cterms th /\ Fin th regs p.
  Proof.
    intros th regs p HT HG Hc.
    unfold cong_closure in Hc. cbv zeta in Hc.
    match type of Hc with
    | (match ?e with _ => _ end) = _ => destruct e as [p0|] eqn:Ecl; [|discriminate]
    end.
    injection Hc as Hr Hp. subst p0.
    split; [symmetry; exact Hr|].
    subst regs. pose proof (regs_props th HT HG) as [Hsort Hclo].
    set (regs0 := cterms th) in *.
    assert (HI0 : Inv th regs0 (seq 0 (List.length regs0))) by (apply Inv_init; exact Hsort).
    pose proof (eqs_pv th HT HG) as HEQ.
    assert (HI1 : Inv th regs0 (joineq regs0 (kb_eqs th) (seq 0 (List.length regs0)))).
    { apply join_inv; [exact HI0|]. intros c l r Hin. exact (proj2 (HEQ c l r Hin)). }
    assert (Hins : forall i ni, In (i, ni) (insOf regs0) ->
              exists t, nth_error regs0 i = Some t /\ ni = cnode regs0 t).
    { intros i ni Hin. unfold insOf in Hin. apply ins_in_iff in Hin as [k [t [E [H1 H2]]]].
      exists t. split; [rewrite E; exact H1 | exact H2]. }
    assert (Hfin : Inv th regs0 p) by (exact (close_inv th regs0 _ _ _ _ HI1 Hins Hsort Ecl)).
    split; [exact Hfin|]. split; [exact (close_none _ _ _ _ Ecl)|].
    intros c l r Hin.
    unfold cong_theory_ok in HT. apply andb_prop in HT as [_ HE].
    rewrite forallb_forall in HE. pose proof (HE _ Hin) as He.
    destruct (HEQ c l r Hin) as [Hc0 _]. subst c.
    assert (Hreg : forall t, (In t (csubterms l) \/ In t (csubterms r)) ->
              exists i, ioff t regs0 = Some i).
    { intros t Ht. apply ioff_of_in. unfold regs0, cong_terms. apply in_nodupt.
      apply in_or_app. left. apply in_flat_map. exists ([], l, r). split; [exact Hin|].
      cbn. apply in_or_app. exact Ht. }
    destruct (Hreg l (or_introl (in_subterms_self _ _ _ _ _ _ _ _ l))) as [i Hi].
    destruct (Hreg r (or_intror (in_subterms_self _ _ _ _ _ _ _ _ r))) as [j Hj].
    exists i, j. split; [exact Hi|]. split; [exact Hj|].
    pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Hi) as Bi. pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Hj) as Bj.
    pose proof (join_joins _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd regs0 (kb_eqs th) (seq 0 (List.length regs0)) [] l r i j Hin Hi Hj) as HJ.
    rewrite length_seq in HJ. specialize (HJ Bi Bj).
    destruct (close_pres _ _ _ _ _ _ _ Tyd Symd Fkd Attd Gend Skd Objd _ _ _ _ Ecl) as [Hlen Hpres].
    destruct (join_pres _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd regs0 (kb_eqs th) (seq 0 (List.length regs0))) as [Hjl _].
    rewrite length_seq in Hjl.
    apply Hpres; [rewrite Hjl; exact Bi | rewrite Hjl; exact Bj | exact HJ].
  Qed.

  (* ---------------- the model ---------------- *)
  Local Abbreviation nff :=
    (nf_finish Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Definition evf (tbl : list (hd * list nat * nat)) (rho : V -> nf) : tm -> nf :=
    term_fold rho
      (fun o ty => nff tbl (h_obj Ty Sym Fk Att Gen Sk Obj o ty) [])
      (fun f xs => nff tbl (h_sym Ty Sym Fk Att Gen Sk Obj f) xs)
      (fun k x => nff tbl (h_fk Ty Sym Fk Att Gen Sk Obj k) [x])
      (fun a x => nff tbl (h_att Ty Sym Fk Att Gen Sk Obj a) [x])
      (fun g => nff tbl (h_gen Ty Sym Fk Att Gen Sk Obj g) [])
      (fun s => nff tbl (h_sk Ty Sym Fk Att Gen Sk Obj s) []).

  Lemma evf_sym : forall tbl rho f args,
    evf tbl rho (t_sym V Ty Sym Fk Att Gen Sk Obj f args) = nff tbl (h_sym Ty Sym Fk Att Gen Sk Obj f) (map (evf tbl rho) args).
  Proof. intros. reflexivity. Qed.

  Fixpoint nfgo (tbl : list (hd * list nat * nat)) (ts : list tm) : option (list nf) :=
    match ts with
    | [] => Some []
    | u :: ts' =>
        match nfof tbl u, nfgo tbl ts' with
        | Some x, Some xs => Some (x :: xs)
        | _, _ => None
        end
    end.

  Lemma nfof_sym : forall tbl f args,
    nfof tbl (t_sym V Ty Sym Fk Att Gen Sk Obj f args) =
      match nfgo tbl args with
      | Some l => Some (nff tbl (h_sym Ty Sym Fk Att Gen Sk Obj f) l)
      | None => None
      end.
  Proof.
    intros tbl f args. cbn [cong_nf_of]. 
    destruct (nfgo tbl args) as [l|] eqn:E.
    - assert (Hg : forall ts, (fix go (ts : list tm) : option (list nf) :=
                 match ts with
                 | [] => Some []
                 | u :: ts' =>
                     match nfof tbl u, go ts' with
                     | Some x, Some xs => Some (x :: xs)
                     | _, _ => None
                     end
                 end) ts = nfgo tbl ts).
      { induction ts as [|u ts IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
      rewrite Hg, E. reflexivity.
    - assert (Hg : forall ts, (fix go (ts : list tm) : option (list nf) :=
                 match ts with
                 | [] => Some []
                 | u :: ts' =>
                     match nfof tbl u, go ts' with
                     | Some x, Some xs => Some (x :: xs)
                     | _, _ => None
                     end
                 end) ts = nfgo tbl ts).
      { induction ts as [|u ts IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
      rewrite Hg, E. reflexivity.
  Qed.

  Lemma nfof_ev : forall tbl (t : tm) x, nfof tbl t = Some x -> forall rho, evf tbl rho t = x.
  Proof.
    intros tbl.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall x, nfof tbl t = Some x -> forall rho, evf tbl rho t = x)
      _ _ _ _ _ _ _).
    - intros v x H. cbn in H. discriminate.
    - intros f args HF x H rho. rewrite nfof_sym in H.
      destruct (nfgo tbl args) as [l|] eqn:E; [|discriminate].
      injection H as <-. rewrite evf_sym. f_equal. f_equal.
      revert l E. induction HF as [|a args Ha HF IH]; intros l E; cbn in E.
      + injection E as <-. reflexivity.
      + destruct (nfof tbl a) as [y|] eqn:Ey; [|discriminate].
        destruct (nfgo tbl args) as [ys|] eqn:Eys; [|discriminate].
        injection E as <-. cbn. rewrite (Ha y eq_refl rho). rewrite (IH ys eq_refl). reflexivity.
    - intros a u IH x H rho. cbn [cong_nf_of] in H.
      destruct (nfof tbl u) as [y|] eqn:Ey; [|discriminate].
      injection H as <-. cbn. rewrite (IH y eq_refl rho). reflexivity.
    - intros k u IH x H rho. cbn [cong_nf_of] in H.
      destruct (nfof tbl u) as [y|] eqn:Ey; [|discriminate].
      injection H as <-. cbn. rewrite (IH y eq_refl rho). reflexivity.
    - intros g x H rho. cbn in H. injection H as <-. reflexivity.
    - intros g x H rho. cbn in H. injection H as <-. reflexivity.
    - intros o ty x H rho. cbn in H. injection H as <-. reflexivity.
  Qed.

  Lemma tm_subst_sym : forall (sigma : V -> tm) f (args : list tm),
    tm_subst sigma (t_sym V Ty Sym Fk Att Gen Sk Obj f args) = t_sym V Ty Sym Fk Att Gen Sk Obj f (map (tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [tm_subst]. f_equal.
  Qed.

  Lemma ev_subst : forall tbl rho (sigma : V -> tm) (t : tm),
    evf tbl rho (tm_subst sigma t)
    = evf tbl (fun x => evf tbl rho (sigma x)) t.
  Proof.
    intros tbl rho sigma.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => evf tbl rho (tm_subst sigma t)
                = evf tbl (fun x => evf tbl rho (sigma x)) t)
      _ _ _ _ _ _ _).
    - intros v. reflexivity.
    - intros f args HF. rewrite tm_subst_sym, !evf_sym. f_equal.
      rewrite map_map. apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn. rewrite IH. reflexivity.
    - intros k u IH. cbn. rewrite IH. reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.

  Lemma model_sound : forall th tbl,
    (forall c l r, In (c, l, r) (kb_eqs th) -> forall rho, evf tbl rho l = evf tbl rho r) ->
    forall c (t u : tm), provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t u ->
      forall rho, evf tbl rho t = evf tbl rho u.
  Proof.
    intros th tbl HEQ c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2 | c l r s Hin Hd Hl Hr
                   | c f ts us s Hd _ IH Hl Hr | c a u u' s _ IH Hl Hr | c k u u' s _ IH Hl Hr
                   | gamma theta t t' sigma _ IH Hd Hm | c | c t u ts us _ IH _ IH0]
      using pv_mut with (P0 := fun c ts us _ => forall rho, map (evf tbl rho) ts = map (evf tbl rho) us).
    - intros rho. reflexivity.
    - intros rho. symmetry. apply IH.
    - intros rho. etransitivity; [apply IH1 | apply IH2].
    - intros rho. exact (HEQ c l r Hin rho).
    - intros rho. rewrite !evf_sym. rewrite (IH rho). reflexivity.
    - intros rho. cbn. rewrite (IH rho). reflexivity.
    - intros rho. cbn. rewrite (IH rho). reflexivity.
    - intros rho. rewrite !ev_subst. apply IH.
    - intros rho. reflexivity.
    - intros rho. cbn. rewrite (IH rho), (IH0 rho). reflexivity.
  Qed.

  (* ---------------- registered terms evaluate to their class ---------------- *)
  Local Abbreviation tlk :=
    (table_lookup Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation argsame := args_same.

  Lemma first_some_none : forall (A B : Type) (f : A -> option B) l x,
    first_some f l = None -> In x l -> f x = None.
  Proof.
    intros A B f. induction l as [|y l IH]; intros x H Hx; [contradiction|].
    cbn in H. destruct (f y) as [z|] eqn:Ey; [discriminate|].
    destruct Hx as [<-|Hx]; [exact Ey | exact (IH x H Hx)].
  Qed.

  Lemma all_some_spec : forall l ks, all_some l = Some ks -> l = map Some ks.
  Proof.
    induction l as [|a l IH]; intros ks H; cbn in H.
    - injection H as <-. reflexivity.
    - destruct a as [i|]; [|discriminate].
      destruct (all_some l) as [ks'|] eqn:E; [|discriminate].
      injection H as <-. cbn. f_equal. exact (IH _ eq_refl).
  Qed.

  Definition idx (regs : list tm) (a : tm) : nat :=
    match ioff a regs with Some k => k | None => 0 end.

  Lemma all_some_idx : forall regs (args : list tm),
    (forall a, In a args -> exists k, ioff a regs = Some k) ->
    all_some (map (fun a => ioff a regs) args) = Some (map (idx regs) args).
  Proof.
    intros regs. induction args as [|a args IH]; intros H; [reflexivity|].
    cbn [map all_some]. destruct (H a (or_introl eq_refl)) as [k Hk]. rewrite Hk.
    rewrite (IH (fun b Hb => H b (or_intror Hb))).
    replace (idx regs a) with k by (unfold idx; rewrite Hk; reflexivity). reflexivity.
  Qed.

  Lemma args_same_map : forall p ks1 ks2,
    map (cls p) ks1 = map (cls p) ks2 ->
    argsame p (map Some ks1) (map Some ks2) = true.
  Proof.
    intros p. induction ks1 as [|a ks1 IH]; intros [|b ks2] H; cbn in H |- *;
      try discriminate; try reflexivity.
    injection H as H1 H2. rewrite H1, Nat.eqb_refl. cbn. exact (IH _ H2).
  Qed.

  Lemma nf_classes_map : forall cs, nf_classes Ty Sym Fk Att Gen Sk Obj (map (fun k => cnf_class k) cs) = Some cs.
  Proof.
    induction cs as [|k cs IH]; [reflexivity|]. cbn. rewrite IH. reflexivity.
  Qed.

  Lemma table_in_iff : forall regs p e,
    In e (ctable regs p) <->
    exists i t h ks, nth_error regs i = Some t /\ term_head t = Some h /\
      all_some (map (fun a => ioff a regs) (term_args t)) = Some ks /\
      e = (h, map (cls p) ks, cls p i).
  Proof.
    intros regs p e. unfold cong_table. rewrite in_flat_map. split.
    - intros [[i [oh args]] [Hin Hye]].
      apply ins_in_iff in Hin as [k [t [E [H1 H2]]]].
      cbn in E. subst i. cbn in Hye.
      destruct oh as [h|]; [|contradiction].
      destruct (all_some args) as [ks|] eqn:Ea; [|contradiction].
      destruct Hye as [Hye|[]].
      unfold node in H2. injection H2 as H2a H2b. subst args.
      exists k, t, h, ks. repeat split; [exact H1 | symmetry; exact H2a | exact Ea | symmetry; exact Hye].
    - intros [i [t [h [ks [Hn [Hh [Ha ->]]]]]]].
      exists (i, cnode regs t). split.
      + unfold insOf. rewrite <- (Nat.add_0_l i) at 1. apply ins_in_iff.
        exists i, t. repeat split; first [reflexivity | exact Hn].
      + unfold node in *. cbn. rewrite Hh. cbn in Ha |- *. rewrite Ha. left. reflexivity.
  Qed.

  Lemma tlk_some : forall tbl h ks k, tlk tbl h ks = Some k -> In (h, ks, k) tbl.
  Proof.
    intros tbl h ks k H. unfold table_lookup in H.
    apply first_some_spec in H as [[[h' ks'] k0] [Hin Hf]]. cbn in Hf.
    destruct (heqb h h' && nat_list_eqb ks ks') eqn:E; [|discriminate].
    injection Hf as <-. apply andb_prop in E as [E1 E2].
    apply heqb_eq in E1. apply nat_list_eqb_eq in E2. subst. exact Hin.
  Qed.

  Lemma tlk_exists : forall tbl h ks k, In (h, ks, k) tbl -> exists k', tlk tbl h ks = Some k'.
  Proof.
    intros tbl h ks k H. destruct (tlk tbl h ks) as [k'|] eqn:E; [exists k'; reflexivity|].
    exfalso. unfold table_lookup in E.
    pose proof (first_some_none _ _ _ _ _ E H) as Hn. cbn in Hn.
    rewrite (heqb_refl Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd h), (nat_list_eqb_refl ks) in Hn. discriminate.
  Qed.


  Lemma evf_head : forall tbl rho (t : tm) h, term_head t = Some h ->
    evf tbl rho t = nff tbl h (map (evf tbl rho) (term_args t)).
  Proof.
    intros tbl rho t h H.
    destruct t as [x|f ts|a u|k u|g|s|o ty]; cbn in H; try discriminate;
      injection H as <-; reflexivity.
  Qed.

  Lemma ev_step : forall th regs p, Inv th regs p ->
    findp p (insOf regs) = None ->
    (forall t, In t regs -> forall a, In a (term_args t) -> In a regs) ->
    forall (t : tm) h i, In t regs -> term_head t = Some h -> ioff t regs = Some i ->
    (forall a, In a (term_args t) -> forall k, ioff a regs = Some k ->
        forall rho, evf (ctable regs p) rho a = cnf_class (cls p k)) ->
    forall rho, evf (ctable regs p) rho t = cnf_class (cls p i).
  Proof.
    intros th regs p HInv Hfp Hclo t h i Hint Hh Hi Hargs rho.
    set (tbl := ctable regs p).
    assert (Hreg : forall a, In a (term_args t) -> exists k, ioff a regs = Some k).
    { intros a Ha. apply ioff_of_in. exact (Hclo t Hint a Ha). }
    set (ks := map (idx regs) (term_args t)).
    assert (Hall : all_some (map (fun a => ioff a regs) (term_args t)) = Some ks)
      by (apply all_some_idx; exact Hreg).
    assert (Hev : map (evf tbl rho) (term_args t) = map (fun k => cnf_class k) (map (cls p) ks)).
    { unfold ks. rewrite !map_map. apply map_ext_in. intros a Ha.
      destruct (Hreg a Ha) as [k Hk]. unfold idx. rewrite Hk. exact (Hargs a Ha k Hk rho). }
    rewrite (evf_head tbl rho t h Hh), Hev.
    unfold nf_finish. rewrite nf_classes_map.
    pose proof (ioff_nth _ _ _ Hi) as Nt.
    assert (Hent : In (h, map (cls p) ks, cls p i) tbl).
    { apply table_in_iff. exists i, t, h, ks. repeat split; assumption. }
    destruct (tlk_exists _ _ _ _ Hent) as [k' Hk'].
    rewrite Hk'.
    apply tlk_some in Hk'. apply table_in_iff in Hk' as [i2 [t2 [h2 [ks2 [N2 [H2h [H2a E2]]]]]]].
    injection E2 as Eh Eks Ek. subst h2.
    assert (Hc : congruent Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd p (cnode regs t) (cnode regs t2) = true).
    { unfold node, congruent. rewrite Hh, H2h. rewrite (heqb_refl Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd h). cbn.
      rewrite (all_some_spec _ _ Hall), (all_some_spec _ _ H2a).
      apply args_same_map. exact Eks. }
    assert (Hin1 : In (i, cnode regs t) (insOf regs)).
    { unfold insOf. rewrite <- (Nat.add_0_l i) at 1. apply ins_in_iff.
      exists i, t. repeat split; first [reflexivity | exact Nt]. }
    assert (Hin2 : In (i2, cnode regs t2) (insOf regs)).
    { unfold insOf. rewrite <- (Nat.add_0_l i2) at 1. apply ins_in_iff.
      exists i2, t2. repeat split; first [reflexivity | exact N2]. }
    pose proof (find_pair_none p _ Hfp i _ i2 _ Hin1 Hin2 Hc) as Hcl.
    rewrite Ek, Hcl. reflexivity.
  Qed.

  Lemma ev_reg : forall th regs p, Inv th regs p ->
    findp p (insOf regs) = None ->
    (forall t, In t regs -> forall a, In a (term_args t) -> In a regs) ->
    (forall t, In t regs -> exists s, ksort (kb_syms th) [] t = Some s) ->
    forall (t : tm), In t regs -> forall i, ioff t regs = Some i ->
      forall rho, evf (ctable regs p) rho t = cnf_class (cls p i).
  Proof.
    intros th regs p HInv Hfp Hclo Hsort.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => In t regs -> forall i, ioff t regs = Some i ->
        forall rho, evf (ctable regs p) rho t = cnf_class (cls p i))
      _ _ _ _ _ _ _).
    - intros x Hin. destruct (Hsort _ Hin) as [s Hs]. cbn in Hs. discriminate.
    - intros f args HF Hin i Hi rho.
      rewrite Forall_forall in HF.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros a Ha k Hk rho'. exact (HF a Ha (Hclo _ Hin a Ha) k Hk rho').
    - intros a u IH Hin i Hi rho.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros b Hb k Hk rho'. destruct Hb as [E|[]]. subst b.
      exact (IH (Hclo _ Hin u (or_introl eq_refl)) k Hk rho').
    - intros a u IH Hin i Hi rho.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros b Hb k Hk rho'. destruct Hb as [E|[]]. subst b.
      exact (IH (Hclo _ Hin u (or_introl eq_refl)) k Hk rho').
    - intros g Hin i Hi rho.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros b Hb. contradiction.
    - intros g Hin i Hi rho.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros b Hb. contradiction.
    - intros o ty Hin i Hi rho.
      refine (ev_step th regs p HInv Hfp Hclo _ _ i Hin eq_refl Hi _ rho).
      intros b Hb. contradiction.
  Qed.

  (* ---------------- reading a normal form back as a term ---------------- *)
  Fixpoint den (regs : list tm) (x : nf) : option tm :=
    match x with
    | cnf_class k => nth_error regs k
    | cnf_app h xs =>
        match (fix go (l : list nf) : option (list tm) :=
                 match l with
                 | [] => Some []
                 | y :: l' =>
                     match den regs y, go l' with
                     | Some d, Some ds => Some (d :: ds)
                     | _, _ => None
                     end
                 end) xs with
        | Some ds => term_of_head h ds
        | None => None
        end
    end.

  Fixpoint dgo (regs : list tm) (l : list nf) : option (list tm) :=
    match l with
    | [] => Some []
    | y :: l' =>
        match den regs y, dgo regs l' with
        | Some d, Some ds => Some (d :: ds)
        | _, _ => None
        end
    end.

  Lemma den_app : forall regs h xs,
    den regs (cnf_app h xs) =
      match dgo regs xs with Some ds => term_of_head h ds | None => None end.
  Proof.
    intros regs h xs. cbn [den].
    assert (Hg : forall ts, (fix go (l : list nf) : option (list tm) :=
                 match l with
                 | [] => Some []
                 | y :: l' =>
                     match den regs y, go l' with
                     | Some d, Some ds => Some (d :: ds)
                     | _, _ => None
                     end
                 end) ts = dgo regs ts).
    { induction ts as [|u ts IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite Hg. reflexivity.
  Qed.

  Lemma fa2_pa : forall th (as1 bs : list tm), Forall2 (PV th) as1 bs -> PA th as1 bs.
  Proof.
    intros th as1 bs H. induction H as [|a b as1 bs Hab H IH]; [apply pa_nil | apply pa_cons; assumption].
  Qed.

  Lemma nf_classes_inv : forall xs ks, nf_classes Ty Sym Fk Att Gen Sk Obj xs = Some ks ->
    xs = map (fun k => cnf_class k) ks.
  Proof.
    induction xs as [|x xs IH]; intros ks H; cbn in H.
    - injection H as <-. reflexivity.
    - destruct x as [k|h ys]; [|discriminate].
      destruct (nf_classes Ty Sym Fk Att Gen Sk Obj xs) as [ks'|] eqn:E; [|discriminate].
      injection H as <-. cbn. f_equal. exact (IH _ eq_refl).
  Qed.

  Lemma tofh_len : forall (h : hd) (ds : list tm) (t : tm),
    term_head t = Some h -> List.length ds = List.length (term_args t) ->
    exists d, term_of_head h ds = Some d /\ term_head d = Some h /\ term_args d = ds.
  Proof.
    intros h ds t Ht Hl.
    destruct t as [x|f ts|a u|k u|g|s0|o ty]; cbn in Ht, Hl; try discriminate;
      injection Ht as <-; cbn.
    - eexists. repeat split; reflexivity.
    - destruct ds as [|d [|d2 ds]]; cbn in Hl; try discriminate. eexists. repeat split; reflexivity.
    - destruct ds as [|d [|d2 ds]]; cbn in Hl; try discriminate. eexists. repeat split; reflexivity.
    - destruct ds; [|discriminate]. eexists. repeat split; reflexivity.
    - destruct ds; [|discriminate]. eexists. repeat split; reflexivity.
    - destruct ds; [|discriminate]. eexists. repeat split; reflexivity.
  Qed.

  Lemma nfof_head : forall tbl (t : tm) h x, term_head t = Some h -> nfof tbl t = Some x ->
    exists xs, nfgo tbl (term_args t) = Some xs /\ x = nff tbl h xs.
  Proof.
    intros tbl t h x Hh H.
    destruct t as [v|f ts|a u|k u|g|s0|o ty]; cbn in Hh; try discriminate;
      injection Hh as <-.
    - rewrite nfof_sym in H. destruct (nfgo tbl ts) as [l|] eqn:E; [|discriminate].
      injection H as <-. exists l. split; [exact E | reflexivity].
    - cbn [cong_nf_of] in H. destruct (nfof tbl u) as [y|] eqn:Ey; [|discriminate].
      injection H as <-. exists [y]. split; [cbn; rewrite Ey; reflexivity | reflexivity].
    - cbn [cong_nf_of] in H. destruct (nfof tbl u) as [y|] eqn:Ey; [|discriminate].
      injection H as <-. exists [y]. split; [cbn; rewrite Ey; reflexivity | reflexivity].
    - cbn in H. injection H as <-. exists []. split; reflexivity.
    - cbn in H. injection H as <-. exists []. split; reflexivity.
    - cbn in H. injection H as <-. exists []. split; reflexivity.
  Qed.

  Lemma dgo_fa2 : forall tbl th regs (args : list tm),
    (forall a, In a args -> forall y, nfof tbl a = Some y ->
       exists d, den regs y = Some d /\ PV th a d) ->
    forall xs, nfgo tbl args = Some xs ->
      exists ds, dgo regs xs = Some ds /\ Forall2 (PV th) args ds.
  Proof.
    intros tbl th regs. induction args as [|a args IH]; intros H xs E; cbn in E.
    - injection E as <-. exists []. split; [reflexivity | constructor].
    - destruct (nfof tbl a) as [y|] eqn:Ey; [|discriminate].
      destruct (nfgo tbl args) as [ys|] eqn:Eys; [|discriminate].
      injection E as <-.
      destruct (H a (or_introl eq_refl) y Ey) as [d [Hd Pd]].
      destruct (IH (fun b Hb => H b (or_intror Hb)) ys eq_refl) as [ds [Hds Hf]].
      exists (d :: ds). split; [cbn; rewrite Hd, Hds; reflexivity | constructor; assumption].
  Qed.

  Lemma fa2_join : forall th (as1 ds : list tm), Forall2 (PV th) as1 ds ->
    forall as2, Forall2 (PV th) as2 ds -> Forall2 (PV th) as1 as2.
  Proof.
    intros th as1 ds H. induction H as [|a d as1 ds Had H IH]; intros as2 H2.
    - inversion H2. constructor.
    - inversion H2 as [|b d' as2' ds' Hbd H2' E1 E2]. subst. constructor.
      + eapply pv_trans; [exact Had | apply pv_symm; exact Hbd].
      + exact (IH _ H2').
  Qed.

  Lemma fa2_class : forall th regs p, Inv th regs p ->
    forall (args2 : list tm),
    (forall a, In a args2 -> exists k, ioff a regs = Some k) ->
    forall ds, dgo regs (map (fun k => cnf_class k) (map (cls p) (map (idx regs) args2))) = Some ds ->
      Forall2 (PV th) args2 ds.
  Proof.
    intros th regs p HInv args2. induction args2 as [|a args2 IH]; intros Hreg ds H; cbn in H.
    - injection H as <-. constructor.
    - destruct (nth_error regs (cls p (idx regs a))) as [d|] eqn:Ed; [|discriminate].
      destruct (dgo regs _) as [ds'|] eqn:Eds; [|discriminate].
      injection H as <-.
      constructor.
      + destruct (Hreg a (or_introl eq_refl)) as [k Hk].
        pose proof (ioff_nth _ _ _ Hk) as Na.
        assert (Bk : k < List.length regs) by (apply nth_error_Some; rewrite Na; discriminate).
        destruct HInv as [_ HI]. destruct (HI k Bk) as [_ [_ Rk]].
        unfold idx in Ed |- *. rewrite Hk in Ed. exact (Rk a d Na Ed).
      + exact (IH (fun b Hb => Hreg b (or_intror Hb)) ds' eq_refl).
  Qed.

  Lemma C_step : forall th regs p, Inv th regs p ->
    findp p (insOf regs) = None ->
    (forall t, In t regs -> forall a, In a (term_args t) -> In a regs) ->
    forall (t : tm) h s x, ksort (kb_syms th) [] t = Some s -> term_head t = Some h ->
      nfof (ctable regs p) t = Some x ->
      (forall a, In a (term_args t) -> forall y, nfof (ctable regs p) a = Some y ->
         exists d, den regs y = Some d /\ PV th a d) ->
      exists d, den regs x = Some d /\ PV th t d.
  Proof.
    intros th regs p HInv Hfp Hclo t h s x Hs Hh Hx Hargs.
    set (tbl := ctable regs p) in *.
    destruct (nfof_head tbl t h x Hh Hx) as [xs [Hxs ->]].
    destruct (dgo_fa2 tbl th regs _ Hargs xs Hxs) as [ds [Hds Hf]].
    assert (Happ : exists d, den regs (cnf_app h xs) = Some d /\ PV th t d).
    { destruct (tofh_len h ds t Hh (eq_sym (Forall2_length Hf))) as [d [Hd [Hdh Hda]]].
      exists d. rewrite den_app, Hds. split; [exact Hd|].
      apply (pv_head_cong th t d s Hs); [rewrite Hdh; exact Hh | exists h; exact Hh |].
      rewrite Hda. apply fa2_pa. exact Hf. }
    unfold nf_finish.
    destruct (nf_classes Ty Sym Fk Att Gen Sk Obj xs) as [ks|] eqn:Ecl; [|exact Happ].
    destruct (tlk tbl h ks) as [k|] eqn:Etl; [|exact Happ].
    apply tlk_some in Etl. apply table_in_iff in Etl as [i2 [t2 [h2 [ks2 [N2 [H2h [H2a E2]]]]]]].
    injection E2 as Eh Eks Ek. subst h2.
    pose proof (nf_classes_inv _ _ Ecl) as Exs. subst xs.
    assert (Hin2 : In t2 regs) by (eapply nth_error_In; exact N2).
    assert (Hreg2 : forall a, In a (term_args t2) -> exists k, ioff a regs = Some k).
    { intros a Ha. apply ioff_of_in. exact (Hclo t2 Hin2 a Ha). }
    assert (Hall : all_some (map (fun a => ioff a regs) (term_args t2)) = Some (map (idx regs) (term_args t2)))
      by (apply all_some_idx; exact Hreg2).
    rewrite Hall in H2a. injection H2a as <-.
    pose proof (fa2_class th regs p HInv (term_args t2) Hreg2 ds) as Hf2.
    rewrite <- Eks in Hf2. specialize (Hf2 Hds).
    assert (P1 : PV th t t2).
    { apply (pv_head_cong th t t2 s Hs); [rewrite Hh, H2h; reflexivity | exists h; exact Hh |].
      apply fa2_pa. exact (fa2_join th _ _ Hf _ Hf2). }
    assert (B2 : i2 < List.length regs) by (apply nth_error_Some; rewrite N2; discriminate).
    destruct HInv as [_ HI]. destruct (HI i2 B2) as [Bc [_ R2]].
    destruct (nth_error_lt regs _ Bc) as [r Hr].
    exists r. split; [cbn; rewrite Ek; exact Hr|].
    eapply pv_trans; [exact P1 | exact (R2 t2 r N2 Hr)].
  Qed.

  Lemma NF_prov : forall th regs p, Inv th regs p ->
    findp p (insOf regs) = None ->
    (forall t, In t regs -> forall a, In a (term_args t) -> In a regs) ->
    forall (t : tm) s, ksort (kb_syms th) [] t = Some s ->
      forall x, nfof (ctable regs p) t = Some x ->
      exists d, den regs x = Some d /\ PV th t d.
  Proof.
    intros th regs p HInv Hfp Hclo.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort (kb_syms th) [] t = Some s ->
         forall x, nfof (ctable regs p) t = Some x ->
         exists d, den regs x = Some d /\ PV th t d)
      _ _ _ _ _ _ _).
    - intros v s Hs. cbn in Hs. discriminate.
    - intros f args HF s Hs x Hx. rewrite Forall_forall in HF.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros a Ha y Hy. destruct (ksort_args _ _ _ _ Hs a Ha) as [s' Hs'].
      exact (HF a Ha s' Hs' y Hy).
    - intros a u IH s Hs x Hx.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros b Hb y Hy. destruct (ksort_args _ _ _ _ Hs b Hb) as [s' Hs'].
      destruct Hb as [E|[]]. subst b. exact (IH s' Hs' y Hy).
    - intros a u IH s Hs x Hx.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros b Hb y Hy. destruct (ksort_args _ _ _ _ Hs b Hb) as [s' Hs'].
      destruct Hb as [E|[]]. subst b. exact (IH s' Hs' y Hy).
    - intros g s Hs x Hx.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros b Hb. contradiction.
    - intros g s Hs x Hx.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros b Hb. contradiction.
    - intros o ty s Hs x Hx.
      refine (C_step th regs p HInv Hfp Hclo _ _ s x Hs eq_refl Hx _).
      intros b Hb. contradiction.
  Qed.

  Lemma cong_right_sec : forall th regs p,
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    cong_ground th = true ->
    regs = cterms th -> Fin th regs p ->
    answers_right Vd Tyd Symd Fkd Attd Gend Skd Objd End th
      (cong_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th regs p).
  Proof.
    intros th regs p HT HG Hr [HInv [Hfp Heq]].
    subst regs.
    destruct (regs_props th HT HG) as [Hsort Hclo].
    set (regs := cterms th) in *.
    assert (HEQ : forall c l r, In (c, l, r) (kb_eqs th) -> forall rho, evf (ctable regs p) rho l = evf (ctable regs p) rho r).
    { intros c l r Hin rho. destruct (Heq c l r Hin) as [i [j [Hi [Hj Hc]]]].
      pose proof (ioff_nth _ _ _ Hi) as Ni. pose proof (ioff_nth _ _ _ Hj) as Nj.
      rewrite (ev_reg th regs p HInv Hfp Hclo Hsort l (nth_error_In _ _ Ni) i Hi rho).
      rewrite (ev_reg th regs p HInv Hfp Hclo Hsort r (nth_error_In _ _ Nj) j Hj rho).
      rewrite Hc. reflexivity. }
    intros c lhs rhs Hok.
    unfold cong_question.
    destruct c as [|cx c']; [|split; intro H; discriminate H].
    destruct (ksort (kb_syms th) [] lhs) as [s1|] eqn:E1; [|split; intro H; discriminate H].
    destruct (ksort (kb_syms th) [] rhs) as [s2|] eqn:E2; [|split; intro H; discriminate H].
    destruct (srteqb s1 s2) eqn:Es; [|split; intro H; discriminate H].
    assert (Hss : s1 = s2).
    { destruct s1 as [a|a]; destruct s2 as [b|b]; cbn in Es; try discriminate;
        [destruct (Tyd a b) as [e|ne]; [subst; reflexivity | discriminate]
        |destruct (End a b) as [e|ne]; [subst; reflexivity | discriminate]]. }
    subst s2.
    destruct (ioff lhs regs) as [i|] eqn:Ei; destruct (ioff rhs regs) as [j|] eqn:Ej.
    1: { pose proof (ioff_nth _ _ _ Ei) as Ni. pose proof (ioff_nth _ _ _ Ej) as Nj.
      pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Ei) as Bi.
      pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Ej) as Bj.
      destruct (Nat.eqb (cls p i) (cls p j)) eqn:Ec.
      + apply Nat.eqb_eq in Ec. split; [|discriminate]. intros _.
        exact (Inv_cls_rel th regs p HInv i j Bi Bj Ec lhs rhs Ni Nj).
      + apply Nat.eqb_neq in Ec. split; [discriminate|]. intros _ Hp.
        pose proof (model_sound th (ctable regs p) HEQ _ _ _ Hp (fun _ => cnf_class 0)) as Hm.
        rewrite (ev_reg th regs p HInv Hfp Hclo Hsort lhs (nth_error_In _ _ Ni) i Ei) in Hm.
        rewrite (ev_reg th regs p HInv Hfp Hclo Hsort rhs (nth_error_In _ _ Nj) j Ej) in Hm.
        injection Hm as Hm. exact (Ec Hm). }
    all: destruct (nfof (ctable regs p) lhs) as [x|] eqn:Ex; [|split; intro H; discriminate H];
           destruct (nfof (ctable regs p) rhs) as [y|] eqn:Ey; [|split; intro H; discriminate H];
           destruct (nfeqb x y) eqn:Exy.
    all: first
        [ (split; [|discriminate]; intros _;
           apply nfeqb_eq in Exy; subst y;
           destruct (NF_prov th regs p HInv Hfp Hclo lhs s1 E1 x Ex) as [d1 [Hd1 P1]];
           destruct (NF_prov th regs p HInv Hfp Hclo rhs s1 E2 x Ey) as [d2 [Hd2 P2]];
           rewrite Hd1 in Hd2; injection Hd2 as <-;
           eapply pv_trans; [exact P1 | apply pv_symm; exact P2])
        | (split; [discriminate|]; intros _ Hp;
           pose proof (model_sound th (ctable regs p) HEQ _ _ _ Hp (fun _ => cnf_class 0)) as Hm;
           rewrite (nfof_ev (ctable regs p) lhs x Ex), (nfof_ev (ctable regs p) rhs y Ey) in Hm;
           subst y;
           rewrite (nfeqb_refl Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd x) in Exy;
           discriminate Exy) ].
  Qed.
End Cong.

Lemma cong_decider_right_proof : cong_decider_right.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q Hd.
  destruct (cong_built_inv2 _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [HT [HG [regs [p [Hc ->]]]]].
  destruct (final_of_closure _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd End
              th regs p HT HG Hc) as [Hr Hf].
  exact (cong_right_sec _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd End
              th regs p HT HG Hr Hf).
Qed.


Print Assumptions provable_well_sorted_proof.
Print Assumptions provable_no_eqs_iff_same_proof.
Print Assumptions same_term_first_right_proof.
Print Assumptions free_decider_right_proof.
Print Assumptions cong_decider_right_proof.
