(* Shared helpers for the examples of piece base-saturate-correct. Not an
   example by itself. All nine carriers are strings.

   Contents
   1. The spec's names with string carriers: PP (pres_provable), PE
      (pres_en_term), NF (sat_nf), PRES (sat_presents), srtF (the sort
      of a term in the instance's whole collage, empty context).
   2. chk: a boolean check of sat_presents on one run, given a question
      function qF for the WHOLE collage's theory (not the decider
      saturation used, which is built from the entity side only).
   3. presents_of_chk: if qF answers rightly for the whole collage's
      theory and chk is true, then sat_presents holds. Proved here, for
      every instance, from base_decide_sound's provable_well_sorted and
      the rules pv_fk and pv_trans. So on a concrete example, a computed
      `true` is a proof of sat_presents, independent of the statement
      saturate_correct (which is not used anywhere).
   4. all_hyps: the four hypotheses of saturate_correct, as one Prop; and
      lemmas that discharge answers_right from the proved deciders
      (congruence, monoidal, free). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_monoidal
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.base_decide_monoidal.
From CqlCoq Require Export Examples.base_saturate_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Abbreviation sd := string_dec.
Abbreviation SRT := (sum string string).
Abbreviation HD := (head string string string string string string string).
Abbreviation SL := (sym_lookup string string string string string string string string sd sd sd sd sd sd sd).
Abbreviation HE := (head_eqb string string string string string string string sd sd sd sd sd sd sd).
Abbreviation TH := (kb_theory string string string string string string string string string).

(* 1. The spec's names *)
Definition fullth (I : IP) : TH := col_theory (inst_collage I).
Definition srtF (I : IP) (t : TM) : option SRT :=
  sort_of sd sd sd sd sd sd sd sd sd (fullth I) [] t.
Definition PP (I : IP) (t u : TM) : Prop :=
  pres_provable sd sd sd sd sd sd sd sd sd I t u.
Definition PE (I : IP) (en : string) (t : TM) : Prop :=
  pres_en_term sd sd sd sd sd sd sd sd sd I en t.
Definition NF (T : TB) (t : TM) : option nat := sat_nf sd sd T t.
Definition PRES (I : IP) (T : TB) : Prop :=
  sat_presents sd sd sd sd sd sd sd sd sd I T.
Definition ARZ (Z : COL) (q : QF) : Prop :=
  answers_right sd sd sd sd sd sd sd sd sd (col_theory Z) q.

(* The four hypotheses of saturate_correct, for d, fuel, I, Z, q, T. *)
Definition all_hyps (d : DEC) (fuel : nat) (I : IP) (Z : COL) (q : QF) (T : TB) : Prop :=
  sat_en_collage (inst_sch I) (inst_collage I) = Spec.base_saturate.run_ok Z /\
  d fuel Z = built_ok q /\
  ARZ Z q /\
  saturate_inst sd sd sd d fuel I = Spec.base_saturate.run_ok T.

(* 2. The boolean check *)
Definition is_en (o : option SRT) (en : string) : bool :=
  match o with Some (inr e) => String.eqb e en | _ => false end.

Fixpoint nodupb (l : list nat) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (Nat.eqb x) l') && nodupb l'
  end.

Definition c_rows_sorted (I : IP) (T : TB) : bool :=
  forallb (fun p => match p with (_, (en, r)) => is_en (srtF I r) en end) (sat_rows T).

Definition c_rows_apart (qF : QF) (T : TB) : bool :=
  forallb (fun p1 => forallb (fun p2 =>
    match p1, p2 with
    | (x, (e1, r1)), (y, (e2, r2)) =>
        Nat.eqb x y || negb (String.eqb e1 e2) || ans_is_ne (qF [] r1 r2)
    end) (sat_rows T)) (sat_rows T).

Definition row_is (qF : QF) (T : TB) (t : TM) (y : nat) (e2 : string) : bool :=
  existsb (fun p => match p with (y', (e', r')) =>
    Nat.eqb y y' && String.eqb e' e2 && ans_is_equal (qF [] t r') end) (sat_rows T).

Definition c_fks (I : IP) (qF : QF) (T : TB) : bool :=
  forallb (fun p => match p with (x, (_, r)) =>
    forallb (fun s => match fst s with
      | h_fk _ _ _ _ _ _ _ k =>
          match srtF I (fk k r) with
          | Some (inr e2) =>
              match sat_fk sd T k x with
              | Some y => row_is qF T (fk k r) y e2
              | None => false
              end
          | _ => true
          end
      | _ => true
      end) (kb_syms (fullth I)) end) (sat_rows T).

Definition c_gens (I : IP) (qF : QF) (T : TB) : bool :=
  forallb (fun s => match fst s with
    | h_gen _ _ _ _ _ _ _ g =>
        match srtF I (gen g) with
        | Some (inr en) =>
            match sat_gen sd sd T g with
            | Some x => row_is qF T (gen g) x en
            | None => false
            end
        | _ => true
        end
    | _ => true
    end) (kb_syms (fullth I)).

Definition chk (qF : QF) (I : IP) (T : TB) : bool :=
  nodupb (map fst (sat_rows T)) && c_rows_sorted I T && c_rows_apart qF T
  && c_fks I qF T && c_gens I qF T.

(* Runs everything on one example: saturation with d, the whole-collage
   question function from dF, and chk. *)
Definition chk_run (d dF : DEC) (fuel fuelF : nat) (I : IP) : bool :=
  match sat d fuel I, dF fuelF (inst_collage I) with
  | Spec.base_saturate.run_ok T, built_ok qF => chk qF I T
  | _, _ => false
  end.

(* 3. chk is sound *)
Section Sound.
  Variable I : IP.
  Variable T : TB.
  Variable qF : QF.
  Variable HqF : answers_right sd sd sd sd sd sd sd sd sd (fullth I) qF.

  Lemma nodupb_ok : forall l, nodupb l = true -> NoDup l.
  Proof.
    induction l as [|x l IH]; simpl; intros H; [constructor|].
    apply andb_true_iff in H as [H1 H2]. constructor; [|auto].
    intro Hin. apply negb_true_iff in H1.
    assert (existsb (Nat.eqb x) l = true) by (apply existsb_exists; exists x; split; [auto|apply Nat.eqb_refl]).
    congruence.
  Qed.

  Lemma sym_lookup_in : forall (h : HD) l e,
    SL h l = Some e ->
    exists h', HE h h' = true /\ In (h', e) l.
  Proof.
    intros h l; induction l as [|[h' e'] l IH]; simpl; intros e H; [discriminate|].
    destruct (head_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h') eqn:E.
    - inversion H; subst. eauto.
    - destruct (IH _ H) as (h'' & ? & ?); eauto.
  Qed.

  (* Every entry of a collage's symbol table has the shape toKB gives:
     a foreign key takes one entity, a generator gives an entity, and
     every other head gives a type. *)
  Definition entry_ok (p : HD * (list SRT * SRT)) : Prop :=
    match p with
    | (h_fk _ _ _ _ _ _ _ _, ([inr _], inr _)) => True
    | (h_fk _ _ _ _ _ _ _ _, _) => False
    | (h_gen _ _ _ _ _ _ _ _, ([], inr _)) => True
    | (h_gen _ _ _ _ _ _ _ _, _) => False
    | (_, (_, inl _)) => True
    | _ => False
    end.

  Lemma kb_syms_ok : forall (C : COL) p, In p (kb_syms (col_to_kb C)) -> entry_ok p.
  Proof.
    intros C p H. simpl in H. unfold kb_syms_of in H.
    repeat rewrite in_app_iff in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
             kb_gen_entries, kb_sk_entries in H;
      apply in_map_iff in H as [q [<- _]]; simpl; exact Logic.I.
  Qed.

  Lemma ent_lookup : forall (h : HD) ss r,
    SL h (kb_syms (fullth I)) = Some (ss, r) ->
    exists h', HE h h' = true /\ entry_ok (h', (ss, r))
              /\ In (h', (ss, r)) (kb_syms (fullth I)).
  Proof.
    intros h ss r H. destruct (sym_lookup_in _ _ _ H) as (h' & E & Hin).
    exists h'. split; [auto|split; [|auto]]. eapply kb_syms_ok. exact Hin.
  Qed.

  Lemma P1 : chk qF I T = true -> NoDup (map fst (sat_rows T)).
  Proof. unfold chk; intros H; repeat rewrite andb_true_iff in H; apply nodupb_ok; tauto. Qed.

  Lemma P2 : chk qF I T = true ->
    forall x en r, In (x, (en, r)) (sat_rows T) -> srtF I r = Some (inr en).
  Proof.
    unfold chk; intros H; repeat rewrite andb_true_iff in H.
    destruct H as [[[[_ H] _] _] _]. intros x en r Hin.
    unfold c_rows_sorted in H. rewrite forallb_forall in H.
    specialize (H _ Hin). cbv beta iota delta [fst] in H. unfold is_en in H.
    destruct (srtF I r) as [[|e]|]; try discriminate.
    apply String.eqb_eq in H; subst; reflexivity.
  Qed.

  Lemma qok : forall t u s, srtF I t = Some s -> srtF I u = Some s ->
    question_ok sd sd sd sd sd sd sd sd sd (fullth I) [] t u.
  Proof.
    intros t u s Ht Hu. split; [intros x s' []|]. exists s; split; assumption.
  Qed.

  Lemma P4 : chk qF I T = true ->
    forall x y en en' r r', In (x, (en, r)) (sat_rows T) -> In (y, (en', r')) (sat_rows T) ->
      PP I r r' -> x = y.
  Proof.
    intros Hc. pose proof (P2 Hc) as H2.
    unfold chk in Hc; repeat rewrite andb_true_iff in Hc.
    destruct Hc as [[[[_ _] H] _] _].
    intros x y en en' r r' Hx Hy Hp.
    unfold c_rows_apart in H. rewrite forallb_forall in H.
    specialize (H _ Hx). rewrite forallb_forall in H. specialize (H _ Hy). simpl in H.
    repeat rewrite orb_true_iff in H.
    destruct H as [[H|H]|H].
    - apply Nat.eqb_eq; exact H.
    - exfalso. apply negb_true_iff, String.eqb_neq in H.
      pose proof (provable_well_sorted_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd _ _ _ _ Hp)
        as [_ [s [Hs1 Hs2]]].
      change (srtF I r = Some s) in Hs1. change (srtF I r' = Some s) in Hs2.
      rewrite (H2 _ _ _ Hx) in Hs1. rewrite (H2 _ _ _ Hy) in Hs2. congruence.
    - exfalso. unfold ans_is_ne in H. destruct (qF [] r r') eqn:E; try discriminate.
      pose proof (provable_well_sorted_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd _ _ _ _ Hp)
        as Hq.
      destruct (HqF _ _ _ Hq) as [_ Hn]. exact (Hn E Hp).
  Qed.

  Lemma row_is_ok : forall t y e2, srtF I t = Some (inr e2) ->
    (forall x en r, In (x, (en, r)) (sat_rows T) -> srtF I r = Some (inr en)) ->
    row_is qF T t y e2 = true ->
    exists r', In (y, (e2, r')) (sat_rows T) /\ PP I t r'.
  Proof.
    intros t y e2 Ht H2 H. unfold row_is in H. apply existsb_exists in H.
    destruct H as [[y' [e' r']] [Hin H]].
    repeat rewrite andb_true_iff in H. destruct H as [[Hy He] Hq].
    apply Nat.eqb_eq in Hy. apply String.eqb_eq in He. subst.
    exists r'. split; [exact Hin|].
    unfold ans_is_equal in Hq. destruct (qF [] t r') eqn:E; try discriminate.
    apply (HqF _ _ _ (qok t r' _ Ht (H2 _ _ _ Hin))). exact E.
  Qed.

  Lemma fk_sort_some : forall k u s, srtF I (fk k u) = Some s ->
    exists ss, SL (h_fk _ _ _ _ _ _ _ k) (kb_syms (fullth I)) = Some (ss, s).
  Proof.
    intros k u s H. unfold srtF, sort_of in H. simpl in H.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|]; [|discriminate].
    destruct ss as [|s0 [|]]; try discriminate.
    destruct (kb_sort _ _ _ _ _ _ _ _ _ _ _ u); [|discriminate].
    destruct (srt_eqb _ _ _ _); [|discriminate]. inversion H; subst; eauto.
  Qed.

  Lemma fk_congr : forall k u u', srtF I u = srtF I u' -> srtF I (fk k u) = srtF I (fk k u').
  Proof. intros k u u' H. unfold srtF, sort_of in *. remember (kb_syms (fullth I)) as L. unfold fk; simpl. rewrite H. reflexivity. Qed.

  Lemma head_fk_eq : forall k h', HE (h_fk _ _ _ _ _ _ _ k) h' = true ->
    h' = h_fk _ _ _ _ _ _ _ k.
  Proof. intros k h' H; destruct h'; simpl in H; try discriminate; match type of H with context [sd ?a ?b] => destruct (sd a b) end; congruence. Qed.

  Lemma head_gen_eq : forall g h', HE (h_gen _ _ _ _ _ _ _ g) h' = true ->
    h' = h_gen _ _ _ _ _ _ _ g.
  Proof. intros g h' H; destruct h'; simpl in H; try discriminate; match type of H with context [sd ?a ?b] => destruct (sd a b) end; congruence. Qed.

  Lemma P5 : chk qF I T = true ->
    forall x en e2 r k, In (x, (en, r)) (sat_rows T) -> PE I e2 (fk k r) ->
      exists y r', sat_fk sd T k x = Some y /\ In (y, (e2, r')) (sat_rows T) /\ PP I (fk k r) r'.
  Proof.
    intros Hc. pose proof (P2 Hc) as H2.
    unfold chk in Hc; repeat rewrite andb_true_iff in Hc.
    destruct Hc as [[_ H] _].
    intros x en e2 r k Hx Hs. change (srtF I (fk k r) = Some (inr e2)) in Hs.
    destruct (fk_sort_some _ _ _ Hs) as [ss Hl].
    destruct (sym_lookup_in _ _ _ Hl) as (h' & E & Hin). apply head_fk_eq in E; subst h'.
    unfold c_fks in H. rewrite forallb_forall in H. specialize (H _ Hx). cbv beta iota in H.
    rewrite forallb_forall in H. specialize (H _ Hin). cbv beta iota delta [fst] in H. rewrite Hs in H.
    destruct (sat_fk sd T k x) as [y|] eqn:Ey; [|discriminate].
    destruct (row_is_ok _ _ _ Hs H2 H) as [r' [Hr' Hp]]. eauto.
  Qed.

  Lemma P6 : chk qF I T = true ->
    forall g en, PE I en (gen g) ->
      exists x r, sat_gen sd sd T g = Some x /\ In (x, (en, r)) (sat_rows T) /\ PP I (gen g) r.
  Proof.
    intros Hc. pose proof (P2 Hc) as H2.
    unfold chk in Hc; repeat rewrite andb_true_iff in Hc.
    destruct Hc as [_ H].
    intros g en Hs. change (srtF I (gen g) = Some (inr en)) in Hs.
    assert (Hl : exists ss, SL (h_gen _ _ _ _ _ _ _ g) (kb_syms (fullth I)) = Some (ss, inr en)).
    { unfold srtF, sort_of in Hs. simpl in Hs.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[|] r]|]; try discriminate.
      inversion Hs; subst; eauto. }
    destruct Hl as [ss Hl].
    destruct (sym_lookup_in _ _ _ Hl) as (h' & E & Hin). apply head_gen_eq in E; subst h'.
    unfold c_gens in H. rewrite forallb_forall in H. specialize (H _ Hin). cbv beta iota delta [fst] in H. rewrite Hs in H.
    destruct (sat_gen sd sd T g) as [x|] eqn:Ex; [|discriminate].
    destruct (row_is_ok _ _ _ Hs H2 H) as [r' [Hr' Hp]]. eauto.
  Qed.

  (* Item 3, by induction on the term: only generators and foreign-key
     chains have an entity sort in an instance collage. *)
  Lemma P3 : chk qF I T = true ->
    forall t en, PE I en t ->
      exists x r, NF T t = Some x /\ In (x, (en, r)) (sat_rows T) /\ PP I t r.
  Proof.
    intros Hc. pose proof (P2 Hc) as H2. pose proof (P5 Hc) as H5. pose proof (P6 Hc) as H6.
    intros t; induction t as [v|f args|a u IH|k u IH|g|s|o ty]; intros en Hs;
      pose proof Hs as Hs0; unfold PE, pres_en_term, sort_of in Hs; simpl in Hs.
    - discriminate.
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|] eqn:E; [|discriminate].
      match type of Hs with context [if ?b then _ else _] => destruct b end; [|discriminate].
      inversion Hs; subst r.
      destruct (ent_lookup _ _ _ E) as (h' & Eh & Hok & _).
      destruct h'; simpl in Eh; try discriminate; simpl in Hok; exact (False_ind _ Hok).
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss as [|s0 [|]]; try discriminate.
      destruct (kb_sort _ _ _ _ _ _ _ _ _ _ _ u); [|discriminate].
      destruct (srt_eqb _ _ _ _); [|discriminate]. inversion Hs; subst r.
      destruct (ent_lookup _ _ _ E) as (h' & Eh & Hok & _).
      destruct h'; simpl in Eh; try discriminate; simpl in Hok; exact (False_ind _ Hok).
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss as [|s0 [|]]; try discriminate.
      destruct (kb_sort _ _ _ _ _ _ _ _ _ _ _ u) as [s'|] eqn:Eu; [|discriminate].
      destruct (srt_eqb _ _ _ _) eqn:Eq; [|discriminate]. inversion Hs; subst r.
      destruct (ent_lookup _ _ _ E) as (h' & Eh & Hok & _).
      apply head_fk_eq in Eh; subst h'. simpl in Hok.
      destruct s0 as [|e1]; [contradiction|].
      destruct s' as [|e1']; simpl in Eq; [discriminate|].
      destruct (sd e1 e1'); [subst e1'|discriminate].
      destruct (IH e1 Eu) as (x & r & Hn & Hin & Hp).
      assert (Hu : srtF I u = Some (inr e1)) by exact Eu.
      assert (Hfr : srtF I (fk k r) = Some (inr en)).
      { rewrite (fk_congr k r u (eq_trans (H2 _ _ _ Hin) (eq_sym Hu))). exact Hs0. }
      destruct (H5 _ _ _ _ _ Hin Hfr) as (y & r' & Hy & Hin' & Hp').
      exists y, r'. split; [|split; [exact Hin'|]].
      + unfold NF in *. simpl. rewrite Hn. exact Hy.
      + apply pv_trans with (t' := fk k r); [|exact Hp'].
        apply pv_fk with (s := inr en); [exact Hp|exact Hs0|exact Hfr].
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[|] r]|] eqn:E; try discriminate.
      inversion Hs; subst r.
      assert (Hg : PE I en (gen g)).
      { unfold PE, pres_en_term, sort_of; simpl. rewrite E. reflexivity. }
      destruct (H6 _ _ Hg) as (x & r & Hx & Hin & Hp). exists x, r. auto.
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[|] r]|] eqn:E; try discriminate.
      inversion Hs; subst r.
      destruct (ent_lookup _ _ _ E) as (h' & Eh & Hok & _).
      destruct h'; simpl in Eh; try discriminate; simpl in Hok; exact (False_ind _ Hok).
    - destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[|] r]|] eqn:E; try discriminate.
      inversion Hs; subst r.
      destruct (ent_lookup _ _ _ E) as (h' & Eh & Hok & _).
      destruct h'; simpl in Eh; try discriminate; simpl in Hok; exact (False_ind _ Hok).
  Qed.

  Lemma presents_of_chk : chk qF I T = true -> PRES I T.
  Proof.
    intros Hc. unfold PRES, sat_presents.
    split; [exact (P1 Hc)|]. split; [exact (P2 Hc)|]. split; [intros en t; exact (P3 Hc t en)|].
    split; [intros; eapply P4; eauto|]. split; [exact (P5 Hc)|exact (P6 Hc)].
  Qed.
End Sound.

(* 4. answers_right from the proved deciders *)
Lemma dcong_right : forall fuel (C : COL) q, dcong fuel C = built_ok q ->
  answers_right sd sd sd sd sd sd sd sd sd (col_theory C) q.
Proof. intros fuel C q H. exact (cong_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd fuel _ q H). Qed.

Lemma dmon_right : forall fuel (C : COL) q, dmon fuel C = built_ok q ->
  answers_right sd sd sd sd sd sd sd sd sd (col_theory C) q.
Proof. intros fuel C q H. exact (monoidal_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd fuel _ q H). Qed.

Lemma dfree_right : forall fuel (C : COL) q, dfree fuel C = built_ok q ->
  answers_right sd sd sd sd sd sd sd sd sd (col_theory C) q.
Proof. intros fuel C q H. exact (free_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd fuel _ q H). Qed.

(* Whether the hypotheses of saturate_correct can all be met with d (a
   decider proved right), and the tables then present the instance:
   computed by chk_run. *)
Definition hyps_bool (d : DEC) (fuel : nat) (I : IP) : bool :=
  match sat_en_collage (inst_sch I) (inst_collage I) with
  | Spec.base_saturate.run_ok Z =>
      match d fuel Z, sat d fuel I with
      | built_ok _, Spec.base_saturate.run_ok _ => true
      | _, _ => false
      end
  | _ => false
  end.

(* From two computed booleans: every hypothesis of saturate_correct holds
   (with d one of the proved deciders), and the conclusion holds too. *)
Lemma met_and_presents :
  forall (d dF : DEC) fuel fuelF I,
    (forall fu C q, d fu C = built_ok q -> ARZ C q) ->
    (forall fu C q, dF fu C = built_ok q ->
        answers_right sd sd sd sd sd sd sd sd sd (col_theory C) q) ->
    hyps_bool d fuel I = true -> chk_run d dF fuel fuelF I = true ->
    exists Z q T, all_hyps d fuel I Z q T /\ PRES I T.
Proof.
  intros d dF fuel fuelF I Hd HdF Hh Hc.
  unfold hyps_bool in Hh. unfold chk_run in Hc.
  destruct (sat_en_collage (inst_sch I) (inst_collage I)) as [Z|w] eqn:EZ; [|discriminate].
  destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate].
  destruct (sat d fuel I) as [T|w] eqn:ET; [|discriminate].
  destruct (dF fuelF (inst_collage I)) as [qF|why] eqn:EF; [|discriminate].
  exists Z, q, T. split.
  - split; [exact EZ|]. split; [exact Eq|]. split; [exact (Hd _ _ _ Eq)|exact ET].
  - eapply presents_of_chk; [|exact Hc]. exact (HdF _ _ _ EF).
Qed.

(* Bounded comparison of the two theories' answers (evidence for
   sat_en_conservative, not a proof): every pair of entity-sorted terms
   built from generators and foreign keys up to depth n, of one entity,
   gets the same yes/no from qZ (entity side) and qF (whole collage);
   "did not decide" on either side counts as a disagreement. *)
Fixpoint layer (fks gs : list string) (n : nat) : list TM :=
  match n with
  | O => map gen gs
  | S n' => flat_map (fun t => map (fun k => fk k t) fks) (layer fks gs n')
  end.
Fixpoint terms_upto (fks gs : list string) (n : nat) : list TM :=
  match n with
  | O => layer fks gs O
  | S n' => terms_upto fks gs n' ++ layer fks gs n
  end.

Definition agree (a b : decide_answer) : bool :=
  match a, b with
  | d_equal, d_equal => true
  | d_not_equal, d_not_equal => true
  | _, _ => false
  end.

(* The entity-sorted terms of depth <= n, with their entity. *)
Definition en_terms (I : IP) (n : nat) : list (TM * string) :=
  flat_map (fun t => match srtF I t with Some (inr e) => [(t, e)] | _ => [] end)
    (terms_upto (map fst (sch_fks (inst_sch I))) (map fst (inst_gens I)) n).

Definition conservative_upto (dZ dF : DEC) (fuel : nat) (I : IP) (n : nat) : bool :=
  match sat_en_collage (inst_sch I) (inst_collage I) with
  | Spec.base_saturate.run_ok Z =>
      match dZ fuel Z, dF fuel (inst_collage I) with
      | built_ok qZ, built_ok qF =>
          let ts := en_terms I n in
          forallb (fun p => forallb (fun p' =>
            if String.eqb (snd p) (snd p')
            then agree (qZ [] (fst p) (fst p')) (qF [] (fst p) (fst p'))
            else true) ts) ts
      | _, _ => false
      end
  | _ => false
  end.

(* How many entity-term pairs that comparison looked at. *)
Definition pairs_upto (I : IP) (n : nat) : nat :=
  let ts := en_terms I n in
  List.length (flat_map (fun p => filter (fun p' => String.eqb (snd p) (snd p')) ts) ts).
