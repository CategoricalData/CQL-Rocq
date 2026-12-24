(* Proofs for piece base-schema-read. Statements: Spec/base_schema_read.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Helper lemmas are above the theorems. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_schema_read.

(* ------------------------------------------------------------------ *)
(* Reflection for the name tests.                                      *)
(* ------------------------------------------------------------------ *)

Lemma sr_eqb_spec {N : Type} (d : forall x y : N, {x = y} + {x <> y}) (x y : N) :
  sr_eqb d x y = true <-> x = y.
Proof.
  unfold sr_eqb. destruct (d x y) as [H|H]; simpl.
  - split; [intros _; exact H | intros _; reflexivity].
  - split; [intro Hc; discriminate Hc | intro Hc; contradiction].
Qed.

Lemma sr_pair_eqb_spec {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (p q : N * N) : sr_pair_eqb d p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c e]. unfold sr_pair_eqb. simpl.
  rewrite andb_true_iff, !sr_eqb_spec. split.
  - intros [H1 H2]. subst. reflexivity.
  - intro H. injection H as <- <-. split; reflexivity.
Qed.

Lemma sr_pair_eqb_refl {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (p : N * N) : sr_pair_eqb d p p = true.
Proof. rewrite sr_pair_eqb_spec. reflexivity. Qed.

Lemma sr_line_eqb_spec {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (x y : N * (N * N)) : sr_line_eqb d x y = true <-> x = y.
Proof.
  destruct x as [n [s t]], y as [n' [s' t']]. unfold sr_line_eqb. simpl.
  rewrite andb_true_iff, sr_eqb_spec, sr_pair_eqb_spec. split.
  - intros [H1 H2]. injection H2 as H3 H4. subst. reflexivity.
  - intro H. inversion H; subst. split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic first-occurrence dedup: sr_dedup is dgo from [].            *)
(* ------------------------------------------------------------------ *)

Fixpoint dgo {A : Type} (eqb : A -> A -> bool) (seen l : list A) : list A :=
  match l with
  | [] => []
  | x :: l' =>
      if existsb (eqb x) seen then dgo eqb seen l' else x :: dgo eqb (x :: seen) l'
  end.

Lemma sr_dedup_dgo {A : Type} (eqb : A -> A -> bool) (l : list A) :
  sr_dedup eqb l = dgo eqb [] l.
Proof.
  unfold sr_dedup.
  assert (H : forall l0 seen,
    (fix go (seen l : list A) : list A :=
       match l with
       | [] => []
       | x :: l' => if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
       end) seen l0 = dgo eqb seen l0).
  { induction l0 as [|x l0 IH]; intro seen; simpl.
    - reflexivity.
    - destruct (existsb (eqb x) seen).
      + apply IH.
      + f_equal. apply IH. }
  apply H.
Qed.

Lemma dgo_sub {A : Type} (eqb : A -> A -> bool) (l : list A) :
  forall seen e, In e (dgo eqb seen l) -> In e l.
Proof.
  induction l as [|x l IH]; intros seen e H; simpl in H.
  - contradiction.
  - destruct (existsb (eqb x) seen) eqn:Hx.
    + right. exact (IH _ _ H).
    + simpl in H. destruct H as [H|H].
      * left. exact H.
      * right. exact (IH _ _ H).
Qed.

Lemma dgo_excl {A : Type} (eqb : A -> A -> bool) (l : list A) :
  forall seen e, In e (dgo eqb seen l) -> existsb (eqb e) seen = false.
Proof.
  induction l as [|x l IH]; intros seen e H; simpl in H.
  - contradiction.
  - destruct (existsb (eqb x) seen) eqn:Hx.
    + exact (IH _ _ H).
    + simpl in H. destruct H as [H|H].
      * subst e. exact Hx.
      * pose proof (IH _ _ H) as IH2. simpl in IH2.
        apply orb_false_iff in IH2. exact (proj2 IH2).
Qed.

Lemma dgo_cover {A : Type} (eqb : A -> A -> bool)
  (Hs : forall x y, eqb x y = true <-> x = y) (l : list A) :
  forall seen e, In e l -> existsb (eqb e) seen = false ->
  exists e', In e' (dgo eqb seen l) /\ eqb e e' = true.
Proof.
  induction l as [|x l IH]; intros seen e Hin Hx0; simpl in Hin.
  - contradiction.
  - destruct (existsb (eqb x) seen) eqn:Hx.
    + destruct Hin as [He|Hin].
      * subst e. rewrite Hx0 in Hx. discriminate Hx.
      * simpl. rewrite Hx. exact (IH _ _ Hin Hx0).
    + simpl. rewrite Hx.
      destruct (eqb e x) eqn:Hex.
      * exists x. split; [left; reflexivity | exact Hex].
      * assert (Hx3 : existsb (eqb e) (x :: seen) = false).
        { simpl. rewrite Hex. exact Hx0. }
        destruct Hin as [He|Hin].
        -- subst e. rewrite (proj2 (Hs x x) eq_refl) in Hex. discriminate Hex.
        -- destruct (IH _ _ Hin Hx3) as [e' [H1 H2]].
           exists e'. split; [right; exact H1 | exact H2].
Qed.

Lemma dgo_nodup {A : Type} (eqb : A -> A -> bool)
  (Hs : forall x y, eqb x y = true <-> x = y) (l : list A) :
  forall seen, NoDup (dgo eqb seen l).
Proof.
  induction l as [|x l IH]; intro seen; simpl.
  - constructor.
  - destruct (existsb (eqb x) seen) eqn:Hx.
    + exact (IH seen).
    + constructor.
      * intro Hin. pose proof (dgo_excl eqb l (x :: seen) x Hin) as Hc.
        simpl in Hc. rewrite (proj2 (Hs x x) eq_refl) in Hc. simpl in Hc.
        discriminate Hc.
      * exact (IH (x :: seen)).
Qed.

Lemma dedup_nodup {A : Type} (eqb : A -> A -> bool)
  (Hs : forall x y, eqb x y = true <-> x = y) (l : list A) :
  NoDup (sr_dedup eqb l).
Proof.
  rewrite sr_dedup_dgo. apply dgo_nodup. exact Hs.
Qed.

Lemma dedup_in {A : Type} (eqb : A -> A -> bool)
  (Hs : forall x y, eqb x y = true <-> x = y) (l : list A) (e : A) :
  In e (sr_dedup eqb l) <-> In e l.
Proof.
  rewrite sr_dedup_dgo. split.
  - apply dgo_sub.
  - intro Hin.
    destruct (dgo_cover eqb Hs l [] e Hin eq_refl) as [e' [H1 H2]].
    pose proof (proj1 (Hs e e') H2) as Heq. subst e'. exact H1.
Qed.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma in_app_ext {A : Type} (x a : A) (D L : list A) :
  In x (D ++ L) -> In x (D ++ a :: L).
Proof.
  intro H. rewrite in_app_iff in H. rewrite in_app_iff. simpl. tauto.
Qed.

Lemma in_swap {A : Type} (x a : A) (D L : list A) :
  In x ((a :: D) ++ L) -> In x (D ++ a :: L).
Proof.
  intro H. rewrite in_app_iff in H. rewrite in_app_iff. simpl in H. simpl. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Lines to keys: fline (the entry of a line) and akey (its key).      *)
(* ------------------------------------------------------------------ *)

Definition fline {N : Type} (l : N * (N * N)) : (N * N) * (N * N) :=
  ((fst (snd l), fst l), snd l).

Definition akey {N : Type} (l : N * (N * N)) : N * N :=
  (fst (snd l), fst l).

Lemma fline_inj {N : Type} (p q : N * (N * N)) : fline p = fline q -> p = q.
Proof.
  destruct p as [n [s t]], q as [n' [s' t']]. unfold fline. simpl.
  intro H. inversion H; subst. reflexivity.
Qed.

Lemma in_map_fline_iff {N : Type} (L : list (N * (N * N))) (p : N * (N * N)) :
  In (fline p) (map fline L) <-> In p L.
Proof.
  split.
  - intro H. rewrite in_map_iff in H. destruct H as [q [Hq Hin]].
    apply fline_inj in Hq. subst. exact Hin.
  - intro H. apply in_map. exact H.
Qed.

Lemma map_fst_fline {N : Type} (L : list (N * (N * N))) :
  map fst (map fline L) = map akey L.
Proof.
  induction L as [|x L IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

(* Two members of a list whose image is nodup and which have the same image
   are equal. *)
Lemma nodup_map_inj {A B : Type} (g : A -> B) (l : list A) :
  forall a b, NoDup (map g l) -> In a l -> In b l -> g a = g b -> a = b.
Proof.
  induction l as [|x l IH]; intros a b Hnd Ha Hb Hg; simpl in Ha, Hb.
  - contradiction.
  - simpl in Hnd. inversion Hnd as [|y ys Hni HndL]; subst.
    destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
    + subst. reflexivity.
    + subst. exfalso. apply Hni. rewrite Hg. apply in_map. exact Hb.
    + subst. exfalso. apply Hni. rewrite <- Hg. apply in_map. exact Ha.
    + exact (IH a b HndL Ha Hb Hg).
Qed.

(* ------------------------------------------------------------------ *)
(* conv1 (conv_fks): success gives the lines, a clash makes it refuse. *)
(* ------------------------------------------------------------------ *)

Lemma existsb_key_in {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (k : N * N) (seen : list (N * N)) :
  In k seen -> existsb (sr_pair_eqb d k) seen = true.
Proof.
  intro H. rewrite existsb_exists. exists k. split.
  - exact H.
  - apply sr_pair_eqb_refl.
Qed.

Lemma existsb_key_in_rev {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (k : N * N) (seen : list (N * N)) :
  existsb (sr_pair_eqb d k) seen = true -> In k seen.
Proof.
  intro H. rewrite existsb_exists in H. destruct H as [y [Hy Hk]].
  rewrite sr_pair_eqb_spec in Hk. subst. exact Hy.
Qed.

Lemma conv_fks_ok {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) :
  forall seen M, conv_fks d seen L = sr_ok M ->
    M = map fline L /\ NoDup (map akey L) /\
    (forall l, In l L -> ~ In (akey l) seen).
Proof.
  induction L as [|[n [s t]] L IH]; intros seen M H.
  - simpl in H. injection H as <-.
    split; [reflexivity | split; [constructor | intros l []]].
  - simpl in H.
    destruct (existsb (sr_pair_eqb d (s, n)) seen) eqn:Hx.
    + discriminate H.
    + destruct (conv_fks d ((s, n) :: seen) L) as [r|e] eqn:Hr.
      * simpl in H. injection H as <-.
        destruct (IH _ _ Hr) as [Hr1 [Hr2 Hr3]].
        subst r.
        split; [reflexivity | split].
        -- simpl. constructor.
           ++ intro Hin. rewrite in_map_iff in Hin.
              destruct Hin as [l [Hl Hi]].
              apply (Hr3 l Hi). unfold akey in Hl. unfold akey.
              simpl in Hl. rewrite Hl. simpl. left. reflexivity.
           ++ exact Hr2.
        -- intros l [Hl|Hl].
           ++ subst l. unfold akey. simpl. intro Hin.
              pose proof (existsb_key_in d (s, n) seen Hin) as Hc.
              rewrite Hx in Hc. discriminate Hc.
           ++ intro Hin. apply (Hr3 l Hl). right. exact Hin.
      * simpl in H. discriminate H.
Qed.

Lemma conv_fks_bad {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) :
  forall seen e, NoDup L -> conv_fks d seen L = sr_bad e ->
    (exists n s t, In (s, n) seen /\ In (n, (s, t)) L) \/
    (exists n s t1 t2, t1 <> t2 /\ In (n, (s, t1)) L /\ In (n, (s, t2)) L).
Proof.
  induction L as [|[n [s t]] L IH]; intros seen e Hnd H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (existsb (sr_pair_eqb d (s, n)) seen) eqn:Hx.
    + left. exists n, s, t. split.
      * exact (existsb_key_in_rev d (s, n) seen Hx).
      * apply in_eq.
    + destruct (conv_fks d ((s, n) :: seen) L) as [r|e'] eqn:Hr.
      * simpl in H. discriminate H.
      * simpl in H.
        inversion Hnd as [|y ys Hni HndL]; subst.
        destruct (IH _ _ HndL Hr) as [(n0 & s0 & t0 & Hs0 & Hl0) | (n0 & s0 & t1 & t2 & Ht & Hl1 & Hl2)].
        -- simpl in Hs0. destruct Hs0 as [Heq|Hin].
           ++ injection Heq as Hs Hn. subst.
              right. exists n0, s0, t, t0. split.
              ** intro Heq2. subst t0. contradiction.
              ** split; [apply in_eq | apply in_cons; exact Hl0].
           ++ left. exists n0, s0, t0. split; [exact Hin | apply in_cons; exact Hl0].
        -- right. exists n0, s0, t1, t2. split; [exact Ht | split; apply in_cons; assumption].
Qed.

(* A clash among the lines makes conv_fks refuse: it cannot succeed. *)
Lemma conv_fks_conflict {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) (seen : list (N * N)) :
  (exists n s t1 t2, t1 <> t2 /\ In (n, (s, t1)) L /\ In (n, (s, t2)) L) ->
  forall M, conv_fks d seen L <> sr_ok M.
Proof.
  intros [n [s [t1 [t2 [Ht [H1 H2]]]]]] M H.
  destruct (conv_fks_ok d L seen M H) as [_ [Hnd _]].
  assert (Heq : (n, (s, t1)) = (n, (s, t2))).
  { apply (nodup_map_inj akey L); [exact Hnd | exact H1 | exact H2 | reflexivity]. }
  pose proof (f_equal (fun p => snd (snd p)) Heq) as Hf. simpl in Hf.
  exact (Ht Hf).
Qed.

(* ------------------------------------------------------------------ *)
(* conv2 (conv_atts), with the done list written as map fline D.       *)
(* ------------------------------------------------------------------ *)

Lemma lookup_map_Some {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (D : list (N * (N * N))) : forall n s v,
  sr_lookup d (map fline D) (s, n) = Some v ->
  exists t, v = (s, t) /\ In (n, (s, t)) D.
Proof.
  induction D as [|[n' [s' t']] D IH]; intros n s v H.
  - simpl in H. discriminate H.
  - simpl in H. unfold fline in H. simpl in H.
    destruct (sr_pair_eqb d (s, n) (s', n')) eqn:Hk.
    + rewrite sr_pair_eqb_spec in Hk. injection Hk as Hs Hn. subst.
      injection H as <-. exists t'. split; [reflexivity | apply in_eq].
    + destruct (IH n s v H) as [t [Hv HI]].
      exists t. split; [exact Hv | apply in_cons; exact HI].
Qed.

Lemma lookup_map_None {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (D : list (N * (N * N))) : forall n s,
  sr_lookup d (map fline D) (s, n) = None ->
  ~ exists t, In (n, (s, t)) D.
Proof.
  induction D as [|[n' [s' t']] D IH]; intros n s H [t HI].
  - simpl in HI. contradiction.
  - simpl in H. unfold fline in H. simpl in H.
    destruct (sr_pair_eqb d (s, n) (s', n')) eqn:Hk.
    + discriminate H.
    + simpl in HI. destruct HI as [HI|HI].
      * inversion HI; subst. rewrite sr_pair_eqb_refl in Hk. discriminate Hk.
      * exact (IH n s H (ex_intro _ t HI)).
Qed.

Lemma conv_atts_ok {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) :
  forall (D : list (N * (N * N))) M, NoDup (map akey D) ->
  conv_atts d (map fline D) L = sr_ok M ->
  exists D', M = map fline D' /\ NoDup (map akey D') /\
    (forall l, In l D -> In l D') /\ (forall l, In l L -> In l D') /\
    (forall l, In l D' -> In l D \/ In l L).
Proof.
  induction L as [|[n [s t]] L IH]; intros D M HD H.
  - simpl in H. injection H as <-.
    exists (rev D). split; [symmetry; apply map_rev | split].
    + rewrite map_rev. apply NoDup_rev. exact HD.
    + split.
      * intros l Hl. exact ((proj1 (in_rev D l)) Hl).
      * split; [intros l [] | intros l Hl; left; exact ((proj2 (in_rev D l)) Hl)].
  - simpl in H.
    destruct (sr_lookup d (map fline D) (s, n)) as [old|] eqn:Hl.
    + simpl in H.
      destruct (sr_pair_eqb d old (s, t)) eqn:Heq.
      * simpl in H.
        destruct (lookup_map_Some d D n s old Hl) as [t0 [Hv HinD]].
        rewrite Hv in Heq. rewrite sr_pair_eqb_spec in Heq.
        injection Heq as Ht0. subst t0.
        destruct (IH D M HD H) as (D' & HM & HN & HsD & HsL & HsD').
        exists D'. split; [exact HM | split; [exact HN | split; [exact HsD | split]]].
        -- intros l [Hx|Hx].
           ++ subst l. apply HsD. exact HinD.
           ++ apply HsL. exact Hx.
        -- intros l Hx. destruct (HsD' l Hx) as [H1|H1].
           ++ left. exact H1.
           ++ right. apply in_cons. exact H1.
      * simpl in H. discriminate H.
    + simpl in H.
      change (conv_atts d (map fline ((n, (s, t)) :: D)) L = sr_ok M) in H.
      assert (HD' : NoDup (map akey ((n, (s, t)) :: D))).
      { simpl. constructor.
        - intro Hin. rewrite in_map_iff in Hin.
          destruct Hin as [l [Hk Hi]]. destruct l as [n'' [s'' t'']].
          unfold akey in Hk. simpl in Hk. injection Hk as Hs Hn. subst.
          apply (lookup_map_None d D _ _ Hl). exists t''. exact Hi.
        - exact HD. }
      destruct (IH _ M HD' H) as (D' & HM & HN & HsD & HsL & HsD').
      exists D'. repeat split.
      * exact HM.
      * exact HN.
      * intros l Hx. apply HsD. simpl. right. exact Hx.
      * intros l [Hx|Hx].
        -- subst l. apply HsD. simpl. left. reflexivity.
        -- apply HsL. exact Hx.
      * intros l Hx. destruct (HsD' l Hx) as [H1|H1].
        -- simpl in H1. destruct H1 as [H1|H1].
           ++ subst l. right. simpl. left. reflexivity.
           ++ left. exact H1.
        -- right. apply in_cons. exact H1.
Qed.

Lemma conv_atts_bad {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) :
  forall (D : list (N * (N * N))) e,
  conv_atts d (map fline D) L = sr_bad e ->
  exists n s t1 t2, t1 <> t2 /\ In (n, (s, t1)) (D ++ L) /\ In (n, (s, t2)) (D ++ L).
Proof.
  induction L as [|[n [s t]] L IH]; intros D e H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (sr_lookup d (map fline D) (s, n)) as [old|] eqn:Hl.
    + simpl in H.
      destruct (sr_pair_eqb d old (s, t)) eqn:Heq.
      * simpl in H.
        destruct (IH D e H) as (n0 & s0 & t1 & t2 & Ht & H1 & H2).
        exists n0, s0, t1, t2. split; [exact Ht | split].
        -- apply in_app_ext. exact H1.
        -- apply in_app_ext. exact H2.
      * simpl in H. injection H as <-.
        destruct (lookup_map_Some d D n s old Hl) as [t0 [Hv HinD]].
        assert (Hne : t0 <> t).
        { intro Ht0. subst t0. rewrite Hv in Heq.
          rewrite sr_pair_eqb_refl in Heq. discriminate Heq. }
        exists n, s, t0, t. split; [exact Hne | split].
        -- rewrite in_app_iff. left. exact HinD.
        -- rewrite in_app_iff. right. simpl. left. reflexivity.
    + simpl in H.
      change (conv_atts d (map fline ((n, (s, t)) :: D)) L = sr_bad e) in H.
      destruct (IH _ e H) as (n0 & s0 & t1 & t2 & Ht & H1 & H2).
      exists n0, s0, t1, t2. split; [exact Ht | split].
      * apply in_swap. exact H1.
      * apply in_swap. exact H2.
Qed.

(* A clash among the attribute lines makes conv_atts refuse. *)
Lemma conv_atts_conflict {N : Type} (d : forall x y : N, {x = y} + {x <> y})
  (L : list (N * (N * N))) :
  (exists n s t1 t2, t1 <> t2 /\ In (n, (s, t1)) L /\ In (n, (s, t2)) L) ->
  forall M, conv_atts d [] L <> sr_ok M.
Proof.
  intros [n [s [t1 [t2 [Ht [H1 H2]]]]]] M H.
  destruct (conv_atts_ok d L [] M (NoDup_nil _) H)
    as (D' & _ & HN & _ & HsL & _).
  assert (K1 : In (n, (s, t1)) D') by (apply HsL; exact H1).
  assert (K2 : In (n, (s, t2)) D') by (apply HsL; exact H2).
  assert (Heq : (n, (s, t1)) = (n, (s, t2))).
  { apply (nodup_map_inj akey D'); [exact HN | exact K1 | exact K2 | reflexivity]. }
  pose proof (f_equal (fun p => snd (snd p)) Heq) as Hf. simpl in Hf.
  exact (Ht Hf).
Qed.

(* ------------------------------------------------------------------ *)
(* The reader: a successful read, and the reads that refuse.           *)
(* ------------------------------------------------------------------ *)

Lemma read_of_ok {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) eqs fks atts :
  conv_fks d [] (fks_set d R) = sr_ok fks ->
  conv_atts d [] (atts_set d R) = sr_ok atts ->
  sch_read d R eqs = sr_ok (Build_schema (rs_ts R) (ens_set d R) fks atts eqs).
Proof.
  intros Hf Ha. unfold sch_read, sch_read_decls. rewrite Hf, Ha. reflexivity.
Qed.

Lemma read_ok_inv {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) eqs (S : rschema N V Sym Obj) :
  sch_read d R eqs = sr_ok S ->
  exists fks atts,
    conv_fks d [] (fks_set d R) = sr_ok fks /\
    conv_atts d [] (atts_set d R) = sr_ok atts /\
    S = Build_schema (rs_ts R) (ens_set d R) fks atts eqs.
Proof.
  intro H. unfold sch_read, sch_read_decls in H.
  destruct (conv_fks d [] (fks_set d R)) as [fks|ef] eqn:Hf.
  - destruct (conv_atts d [] (atts_set d R)) as [atts|ea] eqn:Ha.
    + simpl in H. injection H as <-.
      exists fks, atts. repeat split; reflexivity.
    + simpl in H. discriminate H.
  - simpl in H. discriminate H.
Qed.

Lemma read_bad_fks {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) eqs e :
  conv_fks d [] (fks_set d R) = sr_bad e -> sch_read d R eqs = sr_bad e.
Proof.
  intro H. unfold sch_read, sch_read_decls. rewrite H. reflexivity.
Qed.

Lemma read_bad_atts {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) eqs fks e :
  conv_fks d [] (fks_set d R) = sr_ok fks ->
  conv_atts d [] (atts_set d R) = sr_bad e -> sch_read d R eqs = sr_bad e.
Proof.
  intros Hf Ha. unfold sch_read, sch_read_decls. rewrite Hf, Ha. reflexivity.
Qed.

(* Membership of the deduplicated lines, as the raw lines. *)
Lemma fks_set_in {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) (n s t : N) :
  In (n, (s, t)) (fks_set d R) <-> In (n, (s, t)) (all_fks R).
Proof.
  unfold fks_set. exact (dedup_in (sr_line_eqb d) (sr_line_eqb_spec d) (all_fks R) (n, (s, t))).
Qed.

Lemma atts_set_in {N V Sym Obj : Type} (d : forall x y : N, {x = y} + {x <> y})
  (R : raw_sch N V Sym Obj) (n s t : N) :
  In (n, (s, t)) (atts_set d R) <-> In (n, (s, t)) (all_atts R).
Proof.
  unfold atts_set. exact (dedup_in (sr_line_eqb d) (sr_line_eqb_spec d) (all_atts R) (n, (s, t))).
Qed.

(* ------------------------------------------------------------------ *)
(* The three propositions.                                             *)
(* ------------------------------------------------------------------ *)

Lemma sch_read_ens_set_proof : sch_read_ens_set.
Proof.
  unfold sch_read_ens_set.
  intros N V Sym Obj N_eq_dec R eqs S H.
  destruct (read_ok_inv N_eq_dec R eqs S H) as (fks & atts & _ & _ & HS).
  subst S. simpl. split.
  - unfold ens_set. exact (dedup_nodup (sr_eqb N_eq_dec) (sr_eqb_spec N_eq_dec) (all_ens R)).
  - intro e. unfold ens_set.
    exact (dedup_in (sr_eqb N_eq_dec) (sr_eqb_spec N_eq_dec) (all_ens R) e).
Qed.

Lemma sch_read_fks_atts_set_proof : sch_read_fks_atts_set.
Proof.
  unfold sch_read_fks_atts_set.
  intros N V Sym Obj N_eq_dec R eqs S H.
  destruct (read_ok_inv N_eq_dec R eqs S H) as (fks & atts & Hf & Ha & HS).
  subst S.
  destruct (conv_fks_ok N_eq_dec (fks_set N_eq_dec R) [] fks Hf) as (Hf1 & Hf2 & _).
  destruct (conv_atts_ok N_eq_dec (atts_set N_eq_dec R) [] atts (NoDup_nil _) Ha)
    as (D' & HA1 & HA2 & _ & HsL & HsD').
  assert (HD' : forall n s t, In (n, (s, t)) D' <-> In (n, (s, t)) (all_atts R)).
  { intros n s t. split.
    - intro Hh. destruct (HsD' _ Hh) as [H1|H1].
      + simpl in H1. contradiction.
      + exact (proj1 (atts_set_in N_eq_dec R n s t) H1).
    - intro Hh. apply HsL. exact (proj2 (atts_set_in N_eq_dec R n s t) Hh). }
  simpl. repeat apply conj.
  - rewrite Hf1, map_fst_fline. exact Hf2.
  - rewrite HA1, map_fst_fline. exact HA2.
  - intros n0 s0 t0. rewrite Hf1.
    change (In (fline (n0, (s0, t0))) (map fline (fks_set N_eq_dec R)) <-> In (n0, (s0, t0)) (all_fks R)).
    rewrite in_map_fline_iff. exact (fks_set_in N_eq_dec R n0 s0 t0).
  - intros k v Hk. rewrite Hf1 in Hk. rewrite in_map_iff in Hk.
    destruct Hk as [p [Hp _]]. destruct p as [n [s t]].
    unfold fline in Hp. simpl in Hp. injection Hp as <- <-. reflexivity.
  - intros n0 s0 t0. rewrite HA1.
    change (In (fline (n0, (s0, t0))) (map fline D') <-> In (n0, (s0, t0)) (all_atts R)).
    rewrite in_map_fline_iff. exact (HD' n0 s0 t0).
  - intros k v Hk. rewrite HA1 in Hk. rewrite in_map_iff in Hk.
    destruct Hk as [p [Hp _]]. destruct p as [n [s t]].
    unfold fline in Hp. simpl in Hp. injection Hp as <- <-. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma sch_read_refuses_proof : sch_read_refuses.
Proof.
  unfold sch_read_refuses.
  intros N V Sym Obj N_eq_dec R eqs. split.
  - intros [e H].
    destruct (conv_fks N_eq_dec [] (fks_set N_eq_dec R)) as [fks|ef] eqn:Hf.
    + destruct (conv_atts N_eq_dec [] (atts_set N_eq_dec R)) as [atts|ea] eqn:Ha.
      * rewrite (read_of_ok N_eq_dec R eqs fks atts Hf Ha) in H. discriminate H.
      * destruct (conv_atts_bad N_eq_dec (atts_set N_eq_dec R) [] ea Ha)
          as (n & s & t1 & t2 & Ht & H1 & H2).
        exists n, s, t1, t2. split; [exact Ht | right; split].
        -- simpl in H1. exact (proj1 (atts_set_in N_eq_dec R n s t1) H1).
        -- simpl in H2. exact (proj1 (atts_set_in N_eq_dec R n s t2) H2).
    + destruct (conv_fks_bad N_eq_dec (fks_set N_eq_dec R) [] ef
                  (dedup_nodup (sr_line_eqb N_eq_dec) (sr_line_eqb_spec N_eq_dec) (all_fks R)) Hf)
        as [(n & s & t & Hin & _) | (n & s & t1 & t2 & Ht & H1 & H2)].
      * simpl in Hin. contradiction.
      * exists n, s, t1, t2. split; [exact Ht | left; split].
        -- exact (proj1 (fks_set_in N_eq_dec R n s t1) H1).
        -- exact (proj1 (fks_set_in N_eq_dec R n s t2) H2).
  - intros (n & s & t1 & t2 & Ht & [[Hf1 Hf2] | [Ha1 Ha2]]).
    + assert (Hc : exists n0 s0 u1 u2, u1 <> u2 /\
                In (n0, (s0, u1)) (fks_set N_eq_dec R) /\ In (n0, (s0, u2)) (fks_set N_eq_dec R)).
      { exists n, s, t1, t2. split; [exact Ht | split].
        - exact (proj2 (fks_set_in N_eq_dec R n s t1) Hf1).
        - exact (proj2 (fks_set_in N_eq_dec R n s t2) Hf2). }
      destruct (conv_fks N_eq_dec [] (fks_set N_eq_dec R)) as [fks|ef] eqn:Hf.
      * exfalso. exact (conv_fks_conflict N_eq_dec (fks_set N_eq_dec R) [] Hc fks Hf).
      * exists ef. exact (read_bad_fks N_eq_dec R eqs ef Hf).
    + assert (Hc : exists n0 s0 u1 u2, u1 <> u2 /\
                In (n0, (s0, u1)) (atts_set N_eq_dec R) /\ In (n0, (s0, u2)) (atts_set N_eq_dec R)).
      { exists n, s, t1, t2. split; [exact Ht | split].
        - exact (proj2 (atts_set_in N_eq_dec R n s t1) Ha1).
        - exact (proj2 (atts_set_in N_eq_dec R n s t2) Ha2). }
      destruct (conv_fks N_eq_dec [] (fks_set N_eq_dec R)) as [fks|ef] eqn:Hf.
      * destruct (conv_atts N_eq_dec [] (atts_set N_eq_dec R)) as [atts|ea] eqn:Ha.
        -- exfalso. exact (conv_atts_conflict N_eq_dec (atts_set N_eq_dec R) Hc atts Ha).
        -- exists ea. exact (read_bad_atts N_eq_dec R eqs fks ea Hf Ha).
      * exists ef. exact (read_bad_fks N_eq_dec R eqs ef Hf).
Qed.
