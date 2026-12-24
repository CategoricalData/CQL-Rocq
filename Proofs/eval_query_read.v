(* Proofs for piece eval-query-read. Statements: Spec/eval_query_read.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas come first. No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_instance_read Spec.rel_query Spec.eval_query_read.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_instance_read.

(* ------------------------------------------------------------------ *)
(* Helpers on readings (base_instance_read).                           *)
(* ------------------------------------------------------------------ *)

(* A sort meets an expected sort only when they are equal. *)
Lemma eqr_srt_eqb_eq (Name : Type)
    (D : forall x y : Name, {x = y} + {x <> y}) (s s' : sort Name Name) :
  Spec.base_instance_read.srt_eqb Name D s s' = true -> s = s'.
Proof.
  destruct s as [a | a]; destruct s' as [b | b];
    unfold Spec.base_instance_read.srt_eqb; cbn; intro H;
    try discriminate.
  revert H. destruct (D a b) as [E | N]; intro H.
  - subst. reflexivity.
  - discriminate.
  - revert H. destruct (D a b) as [E | N]; intro H.
    + subst. reflexivity.
    + discriminate.
Qed.

Lemma eqr_exp_ok_eq (Name : Type)
    (D : forall x y : Name, {x = y} + {x <> y}) (s x : sort Name Name) :
  Spec.base_instance_read.exp_ok Name D (Some s) x = true -> s = x.
Proof.
  intro H. unfold Spec.base_instance_read.exp_ok in H.
  exact (eqr_srt_eqb_eq Name D s x H).
Qed.

(* A reading at an expected sort s has sort s. *)
Lemma eqr_reading_sort :
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (gens sks : list (Name * Name)) (e : raw Name)
         (s s' : sort Name Name) (t : term Name Name Sym Fk Att Name Name Obj),
    reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
            Sc gens sks e (Some s) t s' -> s' = s.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
    Sc gens sks e s s' t H.
  inversion H; subst;
    first [ reflexivity
          | lazymatch goal with
            | Hk : Spec.base_instance_read.exp_ok _ _ (Some _) _ = true |- _ =>
                apply eqr_exp_ok_eq in Hk; congruence
            end ].
Qed.

(* ------------------------------------------------------------------ *)
(* read_term_correct.                                                  *)
(* ------------------------------------------------------------------ *)

Definition read_term_correct_proof : read_term_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc gens sks e s.
  cbv zeta.
  unfold read_term, unique_term_reading.
  cbv zeta.
  destruct (read_side Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc gens sks
              e (Some s)) as [cs | why] eqn:Hs.
  - pose proof (read_side_correct_proof Name Sym Fk Att Obj Name_eq_dec
                  Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key
                  att_key parse Sc gens sks e (Some s) cs Hs) as [Hnd Hiff].
    split.
    + intro t.
      destruct cs as [|[t0 s0] [|[t1 s1] rest]].
      * simpl. split.
        -- intro H. inversion H.
        -- intros [_ [Hr _]].
           apply (proj2 (Hiff t s)) in Hr. contradiction.
      * simpl. split.
        -- intro H. injection H as Ht. subst t0.
           pose proof (proj1 (Hiff t s0) (or_introl eq_refl)) as Hr0.
           pose proof (eqr_reading_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr0)
             as Es0.
           subst s0.
           split.
           ++ exists [(t, s)]. reflexivity.
           ++ split.
              ** exact Hr0.
              ** intros t' s' Hr'.
                 apply (proj2 (Hiff t' s')) in Hr'.
                 simpl in Hr'.
                 destruct Hr' as [Heq | []].
                 inversion Heq; subst. split; reflexivity.
        -- intros [_ [Hr Huniq]].
           apply (proj2 (Hiff t s)) in Hr.
           simpl in Hr.
           destruct Hr as [Heq | []].
           inversion Heq; subst. reflexivity.
      * simpl. split.
        -- intro H. inversion H.
        -- intros [_ [Hr Huniq]].
           pose proof (proj1 (Hiff t0 s0) (or_introl eq_refl)) as Hr0.
           pose proof (proj1 (Hiff t1 s1) (or_intror (or_introl eq_refl))) as Hr1.
           destruct (Huniq t0 s0 Hr0) as [E0 F0].
           destruct (Huniq t1 s1 Hr1) as [E1 F1].
           inversion Hnd as [| x xs Hni Hnd']; subst.
           exfalso. apply Hni. left. reflexivity.
    + intro why'. split.
      * intro H.
        destruct cs as [|[t0 s0] [|[t1 s1] rest]]; simpl in H; congruence.
      * intro H. discriminate.
  - split.
    + intro t. simpl. split.
      * intro H. inversion H.
      * intros [[cs' H'] _]. discriminate.
    + intro why'. simpl. split.
      * intro H. congruence.
      * intro H. inversion H; subst; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers: put, dedup, raw terms.                                     *)
(* ------------------------------------------------------------------ *)

Section PutLemmas.
  Variables K X : Type.
  Variable Kd : forall x y : K, {x = y} + {x <> y}.

  Lemma put_nil (k : K) (x : X) : put Kd k x [] = [(k, x)].
  Proof. reflexivity. Qed.

  Lemma put_cons_eq (k : K) (x : X) (p : K * X) (l : list (K * X)) :
    fst p = k -> put Kd k x (p :: l) = put Kd k x l.
  Proof.
    intro H. unfold put. simpl. destruct (Kd (fst p) k) as [E | N].
    - reflexivity.
    - contradiction.
  Qed.

  Lemma put_cons_ne (k : K) (x : X) (p : K * X) (l : list (K * X)) :
    fst p <> k -> put Kd k x (p :: l) = p :: put Kd k x l.
  Proof.
    intro H. unfold put. simpl. destruct (Kd (fst p) k) as [E | N].
    - contradiction.
    - reflexivity.
  Qed.

  Lemma put_in (k : K) (x : X) (l : list (K * X)) (a : K) (y : X) :
    In (a, y) (put Kd k x l) <->
    (In (a, y) l /\ a <> k) \/ (a = k /\ y = x).
  Proof.
    induction l as [|p l IH].
    - rewrite put_nil. simpl. split.
      + intros [H | []]. injection H as H1 H2. right. split; symmetry; assumption.
      + intros [[[] _] | [H1 H2]]. left. subst. reflexivity.
    - destruct (Kd (fst p) k) as [E | N].
      + rewrite (put_cons_eq k x p l E), IH. simpl. split.
        * intros [[H1 H2] | H]; [left; split; [right; exact H1 | exact H2] | right; exact H].
        * intros [[[H1 | H1] H2] | H].
          -- exfalso. apply H2. subst p. simpl in E. exact E.
          -- left. split; assumption.
          -- right. exact H.
      + rewrite (put_cons_ne k x p l N). simpl. rewrite IH. split.
        * intros [H | [[H1 H2] | H]].
          -- left. split; [left; exact H |]. subst p. simpl in N. exact N.
          -- left. split; [right; exact H1 | exact H2].
          -- right. exact H.
        * intros [[[H1 | H1] H2] | H].
          -- left. exact H1.
          -- right. left. split; assumption.
          -- right. right. exact H.
  Qed.

  Lemma put_keys (k : K) (x : X) (l : list (K * X)) (a : K) :
    In a (map fst (put Kd k x l)) <-> a = k \/ In a (map fst l).
  Proof.
    split.
    - intro H. apply in_map_iff in H as [[a' y] [E Hin]]. simpl in E. subst a'.
      apply put_in in Hin as [[H1 H2] | [H1 H2]].
      + right. apply in_map_iff. exists (a, y). split; [reflexivity | exact H1].
      + left. exact H1.
    - intros [H | H].
      + subst a. apply in_map_iff. exists (k, x). split; [reflexivity |].
        apply put_in. right. split; reflexivity.
      + apply in_map_iff in H as [[a' y] [E Hin]]. simpl in E. subst a'.
        destruct (Kd a k) as [E | N].
        * subst a. apply in_map_iff. exists (k, x). split; [reflexivity |].
          apply put_in. right. split; reflexivity.
        * apply in_map_iff. exists (a, y). split; [reflexivity |].
          apply put_in. left. split; assumption.
  Qed.

  Lemma put_nodup (k : K) (x : X) (l : list (K * X)) :
    NoDup (map fst l) -> NoDup (map fst (put Kd k x l)).
  Proof.
    induction l as [|p l IH]; intro H.
    - rewrite put_nil. simpl. constructor; [intros [] | constructor].
    - simpl in H. inversion H as [| z zs Hn Hnd]; subst.
      destruct (Kd (fst p) k) as [E | N].
      + rewrite (put_cons_eq k x p l E). apply IH. exact Hnd.
      + rewrite (put_cons_ne k x p l N). simpl. constructor.
        * intro Hin. apply put_keys in Hin as [Hk | Hl]; [apply N; exact Hk | apply Hn; exact Hl].
        * apply IH. exact Hnd.
  Qed.

  Lemma put_pres (k : K) (x : X) (l : list (K * X)) (a : K) (y : X) :
    In (a, y) l -> exists y', In (a, y') (put Kd k x l).
  Proof.
    intro H. destruct (Kd a k) as [E | N].
    - subst a. exists x. apply put_in. right. split; reflexivity.
    - exists y. apply put_in. left. split; assumption.
  Qed.

  Lemma put_lookup_same (k : K) (x : X) (l : list (K * X)) :
    assoc_lookup Kd k (put Kd k x l) = Some x.
  Proof.
    induction l as [|p l IH].
    - rewrite put_nil. simpl. destruct (Kd k k) as [_ | N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Kd (fst p) k) as [E | N].
      + rewrite (put_cons_eq k x p l E). exact IH.
      + rewrite (put_cons_ne k x p l N). destruct p as [a y]. simpl in *.
        destruct (Kd k a) as [E | N'].
        * exfalso. apply N. symmetry. exact E.
        * exact IH.
  Qed.

  Lemma put_lookup_ne (k : K) (x : X) (l : list (K * X)) (a : K) :
    a <> k -> assoc_lookup Kd a (put Kd k x l) = assoc_lookup Kd a l.
  Proof.
    intro Hne. induction l as [|p l IH].
    - rewrite put_nil. simpl. destruct (Kd a k) as [E | N]; [contradiction | reflexivity].
    - destruct (Kd (fst p) k) as [E | N].
      + rewrite (put_cons_eq k x p l E). rewrite IH.
        destruct p as [b y]. simpl in *. destruct (Kd a b) as [E2 | N2].
        * subst. contradiction.
        * reflexivity.
      + rewrite (put_cons_ne k x p l N). destruct p as [b y]. simpl in *.
        destruct (Kd a b) as [E2 | N2]; [reflexivity | exact IH].
  Qed.

  (* assoc_lookup answers with an entry. *)
  Lemma lookup_in (a : K) (l : list (K * X)) (y : X) :
    assoc_lookup Kd a l = Some y -> In (a, y) l.
  Proof.
    induction l as [|[b z] l IH]; simpl; intro H.
    - discriminate.
    - destruct (Kd a b) as [E | N].
      + injection H as H. subst. left. reflexivity.
      + right. apply IH. exact H.
  Qed.

  (* An entry of a list with distinct keys is what the key looks up. *)
  Lemma lookup_of_in (a : K) (l : list (K * X)) (y : X) :
    NoDup (map fst l) -> In (a, y) l -> assoc_lookup Kd a l = Some y.
  Proof.
    induction l as [|[b z] l IH]; simpl; intros Hnd Hin.
    - destruct Hin.
    - inversion Hnd as [| w ws Hn Hnd']; subst.
      destruct (Kd a b) as [E | N].
      + subst b. destruct Hin as [H | H].
        * injection H as H. subst. reflexivity.
        * exfalso. apply Hn. apply in_map_iff. exists (a, y). split; [reflexivity | exact H].
      + destruct Hin as [H | H].
        * injection H as H1 H2. exfalso. apply N. symmetry. exact H1.
        * apply IH; assumption.
  Qed.

  Lemma lookup_some_key (a : K) (l : list (K * X)) (y : X) :
    assoc_lookup Kd a l = Some y -> In a (map fst l).
  Proof.
    intro H. apply lookup_in in H. apply in_map_iff. exists (a, y). split; [reflexivity | exact H].
  Qed.

  Lemma key_lookup (a : K) (l : list (K * X)) :
    In a (map fst l) -> exists y, assoc_lookup Kd a l = Some y.
  Proof.
    induction l as [|[b z] l IH]; simpl; intro H.
    - destruct H.
    - destruct (Kd a b) as [E | N].
      + exists z. reflexivity.
      + apply IH. destruct H as [H | H]; [exfalso; apply N; symmetry; exact H | exact H].
  Qed.

End PutLemmas.

Section DedupLemmas.
  Variable A : Type.
  Variable eqb : A -> A -> bool.

  Lemma dedup_from_sub (l seen : list A) (x : A) :
    In x (dedup_from eqb seen l) -> In x l.
  Proof.
    revert seen. induction l as [|y l IH]; intros seen H; simpl in *.
    - exact H.
    - destruct (existsb (eqb y) seen).
      + right. eapply IH. exact H.
      + destruct H as [H | H]; [left; exact H | right; eapply IH; exact H].
  Qed.

  Lemma dedup_sub (l : list A) (x : A) : In x (dedup eqb l) -> In x l.
  Proof. apply dedup_from_sub. Qed.

  Lemma dedup_from_cover (Hrefl : forall x, eqb x x = true) (l seen : list A) (x : A) :
    In x l -> exists y, (In y seen \/ In y (dedup_from eqb seen l)) /\ eqb x y = true.
  Proof.
    revert seen. induction l as [|y l IH]; intros seen H; simpl in *.
    - destruct H.
    - destruct (existsb (eqb y) seen) eqn:Hex.
      + apply existsb_exists in Hex as [s [Hs He]].
        destruct H as [H | H].
        * subst x. exists s. split; [left; exact Hs | exact He].
        * destruct (IH seen H) as [z [Hz Hez]]. exists z. split; assumption.
      + destruct H as [H | H].
        * subst x. exists y. split; [right; left; reflexivity | apply Hrefl].
        * destruct (IH (y :: seen) H) as [z [[Hz | Hz] Hez]].
          -- simpl in Hz. destruct Hz as [Hz | Hz].
             ++ exists z. split; [right; left; exact Hz | exact Hez].
             ++ exists z. split; [left; exact Hz | exact Hez].
          -- exists z. split; [right; right; exact Hz | exact Hez].
  Qed.

  Lemma dedup_cover (Hrefl : forall x, eqb x x = true) (l : list A) (x : A) :
    In x l -> exists y, In y (dedup eqb l) /\ eqb x y = true.
  Proof.
    intro H. destruct (dedup_from_cover Hrefl l [] x H) as [y [[Hy | Hy] He]].
    - destruct Hy.
    - exists y. split; assumption.
  Qed.

End DedupLemmas.

Section RawEqb.
  Variable Name : Type.
  Variable D : forall x y : Name, {x = y} + {x <> y}.

  Fixpoint args_eqb_ (xs ys : list (raw Name)) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' =>
        if raw_eqb D x y then args_eqb_ xs' ys' else false
    | _, _ => false
    end.

  Lemma raw_eqb_app (h h' : Name) (xs ys : list (raw Name)) :
    raw_eqb D (raw_app h xs) (raw_app h' ys) =
    if D h h' then args_eqb_ xs ys else false.
  Proof. reflexivity. Qed.

  Lemma raw_eqb_ann (h a h' a' : Name) :
    raw_eqb D (raw_ann h a) (raw_ann h' a') =
    if D h h' then (if D a a' then true else false) else false.
  Proof. reflexivity. Qed.

  Lemma raw_eqb_iff (e f : raw Name) : raw_eqb D e f = true <-> e = f.
  Proof.
    revert f. induction e as [h args IH | h a] using raw_induction_proof; intro f.
    - destruct f as [h' ys | h' a'].
      + rewrite raw_eqb_app. destruct (D h h') as [E | N].
        * subst h'.
          assert (Ha : forall xs, Forall (fun e => forall f, raw_eqb D e f = true <-> e = f) xs ->
                         forall ys, args_eqb_ xs ys = true <-> xs = ys).
          { intros xs Hf. induction Hf as [|x xs Hx Hxs IHa]; intro zs.
            - destruct zs; simpl; split; intro H; try discriminate; try reflexivity.
            - destruct zs as [|z zs]; simpl; [split; intro H; discriminate |].
              destruct (raw_eqb D x z) eqn:Ez.
              + apply (proj1 (Hx z)) in Ez. subst z. rewrite IHa. split.
                * intro H. f_equal. exact H.
                * intro H. injection H as H. exact H.
              + split; [intro H; discriminate |].
                intro H. injection H as H1 H2. subst z. rewrite (proj2 (Hx x) eq_refl) in Ez. discriminate. }
          rewrite (Ha args IH ys). split.
          -- intro H. f_equal. exact H.
          -- intro H. injection H as H. exact H.
        * split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
      + split; [intro H; discriminate | intro H; discriminate].
    - destruct f as [h' ys | h' a'].
      + split; [intro H; discriminate | intro H; discriminate].
      + rewrite raw_eqb_ann. destruct (D h h') as [E | N].
        * destruct (D a a') as [E2 | N2].
          -- subst. split; reflexivity || intros _; reflexivity.
          -- split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
        * split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
  Qed.

  Lemma raw_eqb_refl (e : raw Name) : raw_eqb D e e = true.
  Proof. apply raw_eqb_iff. reflexivity. Qed.

End RawEqb.

(* ------------------------------------------------------------------ *)
(* One block: FROM map, FROM sorts, WHERE.                             *)
(* ------------------------------------------------------------------ *)

Definition agree {A B : Type} (l : list (A * B)) : Prop :=
  forall v s1 s2, In (v, s1) l -> In (v, s2) l -> s1 = s2.

Lemma agree_mono {A B : Type} (l1 l2 : list (A * B)) :
  (forall x, In x l1 -> In x l2) -> agree l2 -> agree l1.
Proof.
  intros Hs Ha v s1 s2 H1 H2. exact (Ha v s1 s2 (Hs _ H1) (Hs _ H2)).
Qed.

Lemma rd_dichotomy {E A : Type} (r : rd E A) :
  (exists a, r = rd_ok a) \/ (exists e, r = rd_err e).
Proof. destruct r; [left | right]; eexists; reflexivity. Qed.

Lemma fef_congr {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) :
  forall s1 s2, (forall x, In x s1 <-> In x s2) ->
    first_entries_from D s1 l = first_entries_from D s2 l.
Proof.
  induction l as [|[k v] l IH]; intros s1 s2 H; simpl; [reflexivity |].
  destruct (mem_dec D k s1) eqn:E1.
  - apply mem_dec_in_iff in E1. apply H in E1.
    apply (proj2 (mem_dec_in_iff D k s2)) in E1. rewrite E1. apply IH. exact H.
  - destruct (mem_dec D k s2) eqn:E2.
    + apply mem_dec_in_iff in E2. apply H in E2.
      apply (proj2 (mem_dec_in_iff D k s1)) in E2. congruence.
    + f_equal. apply IH. intro x. simpl. split.
      * intros [h | h]; [left; exact h | right; apply H; exact h].
      * intros [h | h]; [left; exact h | right; apply H; exact h].
Qed.

(* Some pair of a key has a first entry. *)
Lemma has_first {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (s : X) :
  In (k, s) l -> exists s', maps_to l k s'.
Proof.
  induction l as [|[a y] l IH]; simpl; intro H.
  - destruct H.
  - destruct (D a k) as [E | N].
    + subst a. exists y. apply maps_to_cons_eq. reflexivity.
    + destruct H as [H | H].
      * injection H as H1 H2. exfalso. apply N. exact H1.
      * destruct (IH H) as [s' Hs']. exists s'.
        apply (maps_to_cons_ne l a y k s' N). exact Hs'.
Qed.

Lemma fe_cover {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (s : X) :
  agree l -> In (k, s) l -> In (k, s) (first_entries D l).
Proof.
  intros Ha H. destruct (has_first D l k s H) as [s' Hs'].
  assert (E : s = s').
  { apply (Ha k s s' H). eapply maps_to_in. exact Hs'. }
  subst s'. apply first_entries_spec. exact Hs'.
Qed.

Lemma fe_sub {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (p : K * X) :
  In p (first_entries D l) -> In p l.
Proof.
  destruct p as [k s]. intro H. apply first_entries_spec in H.
  eapply maps_to_in. exact H.
Qed.

Section BlockLemmas.
  Context {Name Sym Fk Att Obj : Type}
    {Name_eq_dec : forall x y : Name, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
    {sym_name : Sym -> Name} {fk_key : Name -> Name -> Fk}
    {att_key : Name -> Name -> Att} {parse : Name -> Name -> option Obj}.

  Local Abbreviation FM := (from_map Name Sym Fk Att Obj Name_eq_dec).
  Local Abbreviation FS := (from_sorts Name Sym Fk Att Obj Name_eq_dec).
  Local Abbreviation RE := (read_eq Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse).
  Local Abbreviation RWS := (read_wheres Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse).
  Local Abbreviation RB := (read_block Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse).

  Lemma fm_ok_inv : forall (l seen m : list (Name * Name)),
    agree seen -> FM seen l = rd_ok m ->
    agree (seen ++ l) /\
    m = seen ++ first_entries_from Name_eq_dec (map fst seen) l.
  Proof.
    induction l as [|[v s] l IH]; intros seen m Hag H; simpl in H.
    - injection H as H. subst m. rewrite !app_nil_r. split; [exact Hag | reflexivity].
    - destruct (assoc_lookup Name_eq_dec v seen) as [s0|] eqn:Hl.
      + destruct (Name_eq_dec s s0) as [E | N]; [|discriminate]. subst s0.
        destruct (IH seen m Hag H) as [Ha Hm]. split.
        * eapply agree_mono; [|exact Ha]. intros x Hx.
          apply in_app_iff in Hx as [Hx | Hx]; apply in_app_iff.
          -- left. exact Hx.
          -- simpl in Hx. destruct Hx as [Hx | Hx].
             ++ left. subst x. eapply lookup_in. exact Hl.
             ++ right. exact Hx.
        * rewrite Hm. simpl.
          assert (Hm2 : mem_dec Name_eq_dec v (map fst seen) = true).
          { apply (proj2 (mem_dec_in_iff Name_eq_dec _ _)). eapply lookup_some_key. exact Hl. }
          rewrite Hm2. reflexivity.
      + assert (Hnk : ~ In v (map fst seen)).
        { intro Hin. destruct (key_lookup Name Name Name_eq_dec v seen Hin) as [y Hy]. congruence. }
        assert (Hag' : agree (seen ++ [(v, s)])).
        { intros w a b Ha Hb. apply in_app_iff in Ha. apply in_app_iff in Hb.
          destruct Ha as [Ha | [Ha | []]]; destruct Hb as [Hb | [Hb | []]].
          - exact (Hag w a b Ha Hb).
          - injection Hb as H1 H2. subst w b. exfalso. apply Hnk.
            apply in_map_iff. exists (v, a). split; [reflexivity | exact Ha].
          - injection Ha as H1 H2. subst w a. exfalso. apply Hnk.
            apply in_map_iff. exists (v, b). split; [reflexivity | exact Hb].
          - injection Ha as H1 H2. injection Hb as H3 H4. congruence. }
        destruct (IH (seen ++ [(v, s)]) m Hag' H) as [Ha Hm]. split.
        * eapply agree_mono; [|exact Ha]. intros x Hx.
          rewrite <- app_assoc. exact Hx.
        * rewrite Hm.
          assert (Hm2 : mem_dec Name_eq_dec v (map fst seen) = false).
          { destruct (mem_dec Name_eq_dec v (map fst seen)) eqn:E; [|reflexivity].
            exfalso. apply Hnk. apply (proj1 (mem_dec_in_iff Name_eq_dec _ _)). exact E. }
          simpl. rewrite Hm2.
          rewrite (fef_congr Name_eq_dec l (map fst (seen ++ [(v, s)])) (v :: map fst seen)).
          -- rewrite <- app_assoc. reflexivity.
          -- intro x. rewrite map_app. simpl. rewrite in_app_iff. simpl. split.
             ++ intros [h | [h | []]]; [right; exact h | left; exact h].
             ++ intros [h | h]; [right; left; exact h | left; exact h].
  Qed.

  Lemma fm_err_inv : forall (l seen : list (Name * Name)) why,
    FM seen l = rd_err why ->
    ~ agree (seen ++ l) /\ why <> be_not_target_entity.
  Proof.
    induction l as [|[v s] l IH]; intros seen why H; simpl in H; [discriminate |].
    destruct (assoc_lookup Name_eq_dec v seen) as [s0|] eqn:Hl.
    - destruct (Name_eq_dec s s0) as [E | N].
      + subst s0. destruct (IH seen why H) as [Hn Hw]. split; [|exact Hw].
        intro Ha. apply Hn. eapply agree_mono; [|exact Ha]. intros x Hx.
        apply in_app_iff in Hx as [Hx | Hx]; apply in_app_iff.
        * left. exact Hx.
        * right. right. exact Hx.
      + injection H as <-. split.
        * intro Ha. apply N. apply (Ha v s s0).
          -- apply in_app_iff. right. left. reflexivity.
          -- apply in_app_iff. left. eapply lookup_in. exact Hl.
        * discriminate.
    - destruct (IH (seen ++ [(v, s)]) why H) as [Hn Hw]. split; [|exact Hw].
      intro Ha. apply Hn. rewrite <- app_assoc. exact Ha.
  Qed.

  Definition FR (ens : list Name) (p : Name * Name) (x : Name * (Name + Name)) : Prop :=
    fst x = fst p /\
    ((In (snd p) ens /\ snd x = inl (snd p)) \/
     (~ In (snd p) ens /\ snd x = inr (snd p))).

  Lemma fs_ok_inv : forall (Sc : schema Name Name Name Sym Fk Att Obj)
      (m : list (Name * Name)) fr,
    FS Sc m = rd_ok fr ->
    Forall2 (FR (sch_ens Sc)) m fr /\
    (forall v s, In (v, s) m ->
       In s (sch_ens Sc) \/ In s (sig_sorts (ts_sig (sch_ts Sc)))).
  Proof.
    intros Sc. induction m as [|[v s] m IH]; intros fr H; simpl in H.
    - injection H as <-. split; [constructor | intros v s []].
    - destruct (mem_dec Name_eq_dec s (sch_ens Sc)) eqn:E1.
      + destruct (FS Sc m) as [r|why] eqn:E2; [|discriminate].
        injection H as <-. destruct (IH r eq_refl) as [IH1 IH2].
        apply mem_dec_in_iff in E1. split.
        * constructor; [|exact IH1]. split; [reflexivity |]. left. split; [exact E1 | reflexivity].
        * intros w t [Hw | Hw].
          -- injection Hw as H1 H2. subst t. left. exact E1.
          -- exact (IH2 w t Hw).
      + destruct (mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) eqn:E3;
          [|discriminate].
        destruct (FS Sc m) as [r|why] eqn:E2; [|discriminate].
        injection H as <-. destruct (IH r eq_refl) as [IH1 IH2].
        apply mem_dec_in_iff in E3.
        assert (E1' : ~ In s (sch_ens Sc)).
        { intro Hin. apply (proj2 (mem_dec_in_iff Name_eq_dec s _)) in Hin. congruence. }
        split.
        * constructor; [|exact IH1]. split; [reflexivity |]. right. split; [exact E1' | reflexivity].
        * intros w t [Hw | Hw].
          -- injection Hw as H1 H2. subst t. right. exact E3.
          -- exact (IH2 w t Hw).
  Qed.

  Lemma fs_err_inv : forall (Sc : schema Name Name Name Sym Fk Att Obj)
      (m : list (Name * Name)) why,
    FS Sc m = rd_err why ->
    (exists v s, In (v, s) m /\ ~ In s (sch_ens Sc) /\
                 ~ In s (sig_sorts (ts_sig (sch_ts Sc)))) /\
    why <> be_not_target_entity.
  Proof.
    intros Sc. induction m as [|[v s] m IH]; intros why H; simpl in H; [discriminate |].
    destruct (mem_dec Name_eq_dec s (sch_ens Sc)) eqn:E1.
    - destruct (FS Sc m) as [r|why'] eqn:E2; [discriminate |].
      injection H as <-. destruct (IH why' eq_refl) as [[v' [s' [Hi Hn]]] Hw].
      split; [|exact Hw]. exists v', s'. split; [right; exact Hi | exact Hn].
    - destruct (mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) eqn:E3.
      + destruct (FS Sc m) as [r|why'] eqn:E2; [discriminate |].
        injection H as <-. destruct (IH why' eq_refl) as [[v' [s' [Hi Hn]]] Hw].
        split; [|exact Hw]. exists v', s'. split; [right; exact Hi | exact Hn].
      + injection H as <-. split; [|discriminate]. exists v, s. split; [left; reflexivity |].
        split; intro Hin; apply (proj2 (mem_dec_in_iff Name_eq_dec s _)) in Hin; congruence.
  Qed.

  Lemma gens_sks_filter : forall (ens : list Name) (m : list (Name * Name)) fr,
    Forall2 (FR ens) m fr ->
    Spec.rel_query.qb_gens_of fr =
      filter (fun p => mem_dec Name_eq_dec (snd p) ens) m /\
    Spec.rel_query.qb_sks_of fr =
      filter (fun p => negb (mem_dec Name_eq_dec (snd p) ens)) m.
  Proof.
    intros ens m fr H. induction H as [|[v s] [v' e] m fr HR HF IH].
    - split; reflexivity.
    - destruct HR as [Hv [[Hi He] | [Hn He]]]; simpl in Hv, He.
      + simpl in Hi. subst v' e. destruct IH as [IH1 IH2].
        assert (Hm : mem_dec Name_eq_dec s ens = true) by (apply (proj2 (mem_dec_in_iff Name_eq_dec _ _)); exact Hi).
        simpl. rewrite Hm. simpl. split; [f_equal; exact IH1 | exact IH2].
      + simpl in Hn. subst v' e. destruct IH as [IH1 IH2].
        assert (Hm : mem_dec Name_eq_dec s ens = false).
        { destruct (mem_dec Name_eq_dec s ens) eqn:E; [|reflexivity].
          exfalso. apply Hn. apply (proj1 (mem_dec_in_iff Name_eq_dec _ _)). exact E. }
        simpl. rewrite Hm. simpl. split; [exact IH1 | f_equal; exact IH2].
  Qed.

  Lemma FR_unique : forall ens (m : list (Name * Name)) fr1 fr2,
    Forall2 (FR ens) m fr1 -> Forall2 (FR ens) m fr2 -> fr1 = fr2.
  Proof.
    intros ens m fr1 fr2 H1. revert fr2.
    induction H1 as [|[v s] [v1 e1] m fr1 HR HF IH]; intros fr2 H2.
    - inversion H2. reflexivity.
    - inversion H2 as [|p x m' fr2' HR2 HF2]; subst.
      destruct x as [v2 e2]. f_equal; [|exact (IH _ HF2)].
      destruct HR as [Hv [[Hi He] | [Hn He]]]; destruct HR2 as [Hv2 [[Hi2 He2] | [Hn2 He2]]];
        simpl in *; subst; try reflexivity; contradiction.
  Qed.

  Lemma rw_ok_iff : forall Sc gens sks es eqs,
    RWS Sc gens sks es = rd_ok eqs <->
    Forall2 (fun p q => RE Sc gens sks (fst p) (snd p)
                        = rd_ok (ieq_lhs q, ieq_rhs q)) es eqs.
  Proof.
    intros Sc gens sks. split.
    - revert eqs. induction es as [|[l r] es IH]; intros eqs H; simpl in H.
      + injection H as <-. constructor.
      + destruct (RE Sc gens sks l r) as [[a b]|why] eqn:E1; [|discriminate].
        destruct (RWS Sc gens sks es) as [rest|why] eqn:E2; [|discriminate].
        injection H as <-. constructor; [simpl; exact E1 | apply IH; reflexivity].
    - intro H. induction H as [|[l r] q es eqs HR HF IH]; [reflexivity |].
      destruct q as [a b]. simpl in HR. simpl. rewrite HR, IH. reflexivity.
  Qed.

  Lemma rw_err_inv : forall Sc gens sks es why,
    RWS Sc gens sks es = rd_err why ->
    (exists l r why', In (l, r) es /\ RE Sc gens sks l r = rd_err why') /\
    why <> be_not_target_entity.
  Proof.
    intros Sc gens sks. induction es as [|[l r] es IH]; intros why H; simpl in H;
      [discriminate |].
    destruct (RE Sc gens sks l r) as [[a b]|why1] eqn:E1.
    - destruct (RWS Sc gens sks es) as [rest|why2] eqn:E2; [discriminate |].
      injection H as <-. destruct (IH why2 eq_refl) as [[l' [r' [w [Hi He]]]] Hw].
      split; [|exact Hw]. exists l', r', w. split; [right; exact Hi | exact He].
    - injection H as <-. split; [|discriminate]. exists l, r, why1. split; [left; reflexivity | exact E1].
  Qed.

  Lemma rw_err_intro : forall Sc gens sks es l r why',
    In (l, r) es -> RE Sc gens sks l r = rd_err why' ->
    exists why, RWS Sc gens sks es = rd_err why.
  Proof.
    intros Sc gens sks. induction es as [|[l0 r0] es IH]; intros l r why' Hi He.
    - destruct Hi.
    - simpl. destruct (RE Sc gens sks l0 r0) as [[a b]|why1] eqn:E1.
      + destruct Hi as [Hi | Hi].
        * injection Hi as H1 H2. subst l0 r0. congruence.
        * destruct (IH l r why' Hi He) as [why Hw]. rewrite Hw. exists why. reflexivity.
      + exists (be_equation l0 r0 why1). reflexivity.
  Qed.

  Lemma Forall2_in_l {A B : Type} (P : A -> B -> Prop) (l : list A) (l' : list B) (x : A) :
    Forall2 P l l' -> In x l -> exists y, P x y.
  Proof.
    intro H. induction H as [|a b l l' HP HF IH]; intro Hi.
    - destruct Hi.
    - destruct Hi as [Hi | Hi]; [subst a; exists b; exact HP | exact (IH Hi)].
  Qed.

  (* One block read: what read_block answers, in terms of its parts. *)
  Lemma rb_ok_char : forall src dst b qb,
    RB src dst b = rd_ok qb ->
    In (rb_en b) (sch_ens dst) /\
    agree (rb_from b) /\
    (forall v s, In (v, s) (rb_from b) ->
       In s (sch_ens src) \/ In s (sig_sorts (ts_sig (sch_ts src)))) /\
    Forall2 (FR (sch_ens src)) (first_entries Name_eq_dec (rb_from b)) (qb_from qb) /\
    Forall2 (fun p q =>
               RE src
                 (filter (fun p => mem_dec Name_eq_dec (snd p) (sch_ens src))
                    (first_entries Name_eq_dec (rb_from b)))
                 (filter (fun p => negb (mem_dec Name_eq_dec (snd p) (sch_ens src)))
                    (first_entries Name_eq_dec (rb_from b)))
                 (fst p) (snd p) = rd_ok (ieq_lhs q, ieq_rhs q))
      (dedup (where_pair_eqb Name Name_eq_dec) (rb_where b)) (qb_where qb).
  Proof.
    intros src dst b qb H. unfold read_block in H.
    destruct (mem_dec Name_eq_dec (rb_en b) (sch_ens dst)) eqn:Hmem; [|discriminate].
    apply mem_dec_in_iff in Hmem.
    destruct (FM [] (rb_from b)) as [m|why1] eqn:E1; [|discriminate].
    destruct (FS src m) as [fr|why2] eqn:E2; [|discriminate].
    destruct (RWS src (Spec.rel_query.qb_gens_of fr) (Spec.rel_query.qb_sks_of fr)
                (dedup (where_pair_eqb Name Name_eq_dec) (rb_where b)))
      as [eqs|why3] eqn:E3; [|discriminate].
    injection H as <-. simpl.
    destruct (fm_ok_inv _ _ _ (fun v a b' (H : In (v, a) []) => match H with end) E1)
      as [Hag Hm]. simpl in Hag, Hm.
    destruct (fs_ok_inv src m fr E2) as [HF Hs].
    assert (Hmeq : m = first_entries Name_eq_dec (rb_from b)) by exact Hm.
    subst m.
    repeat split.
    - exact Hmem.
    - exact Hag.
    - intros v s Hi. apply (Hs v s). apply fe_cover; assumption.
    - exact HF.
    - destruct (gens_sks_filter _ _ _ HF) as [G S].
      rewrite G, S in E3. apply rw_ok_iff in E3. exact E3.
  Qed.

  Lemma rb_err_char : forall src dst b why,
    RB src dst b = rd_err why ->
    (~ In (rb_en b) (sch_ens dst) /\ why = be_not_target_entity) \/
    (In (rb_en b) (sch_ens dst) /\ why <> be_not_target_entity /\
     (~ agree (rb_from b) \/
      (agree (rb_from b) /\
       ~ (forall v s, In (v, s) (rb_from b) ->
            In s (sch_ens src) \/ In s (sig_sorts (ts_sig (sch_ts src))))) \/
      (agree (rb_from b) /\
       (forall v s, In (v, s) (rb_from b) ->
            In s (sch_ens src) \/ In s (sig_sorts (ts_sig (sch_ts src)))) /\
       exists l r why', In (l, r) (rb_where b) /\
         RE src
           (filter (fun p => mem_dec Name_eq_dec (snd p) (sch_ens src))
              (first_entries Name_eq_dec (rb_from b)))
           (filter (fun p => negb (mem_dec Name_eq_dec (snd p) (sch_ens src)))
              (first_entries Name_eq_dec (rb_from b)))
           l r = rd_err why'))).
  Proof.
    intros src dst b why H. unfold read_block in H.
    destruct (mem_dec Name_eq_dec (rb_en b) (sch_ens dst)) eqn:Hmem.
    2:{ injection H as <-. left. split; [|reflexivity].
        intro Hin. apply (proj2 (mem_dec_in_iff Name_eq_dec _ _)) in Hin. congruence. }
    apply mem_dec_in_iff in Hmem. right. split; [exact Hmem |].
    destruct (FM [] (rb_from b)) as [m|why1] eqn:E1.
    - destruct (fm_ok_inv _ _ _ (fun v a b' (H : In (v, a) []) => match H with end) E1)
        as [Hag Hm]. simpl in Hag, Hm.
      destruct (FS src m) as [fr|why2] eqn:E2.
      + destruct (fs_ok_inv src _ fr E2) as [HF Hs].
        destruct (RWS src (Spec.rel_query.qb_gens_of fr) (Spec.rel_query.qb_sks_of fr)
                    (dedup (where_pair_eqb Name Name_eq_dec) (rb_where b)))
          as [eqs|why3] eqn:E3; [discriminate |].
        injection H as <-.
        assert (Hmeq : m = first_entries Name_eq_dec (rb_from b)) by exact Hm.
        subst m.
        destruct (rw_err_inv _ _ _ _ _ E3) as [[l [r [w [Hi He]]]] Hw].
        split; [exact Hw |]. right. right. split; [exact Hag |].
        split.
        * intros v s Hi'. apply (Hs v s). apply fe_cover; assumption.
        * exists l, r, w. split.
          -- eapply dedup_sub. exact Hi.
          -- destruct (gens_sks_filter _ _ _ HF) as [G S]. rewrite G, S in He. exact He.
      + injection H as <-.
        assert (Hmeq : m = first_entries Name_eq_dec (rb_from b)) by exact Hm.
        subst m.
        destruct (fs_err_inv _ _ _ E2) as [[v [s [Hi [Hn1 Hn2]]]] Hw].
        split; [exact Hw |]. right. left. split; [exact Hag |].
        intro Hall. apply fe_sub in Hi. destruct (Hall v s Hi) as [h | h]; contradiction.
    - injection H as <-. destruct (fm_err_inv _ _ _ E1) as [Hn Hw].
      split; [exact Hw |]. left. intro Ha. apply Hn. exact Ha.
  Qed.

End BlockLemmas.

Lemma where_pair_eqb_iff {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : raw Name * raw Name) : where_pair_eqb Name D p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold where_pair_eqb. simpl.
  rewrite andb_true_iff, (raw_eqb_iff Name D a c), (raw_eqb_iff Name D b d).
  split.
  - intros [H1 H2]. subst. reflexivity.
  - intro H. injection H as H1 H2. split; assumption.
Qed.

Lemma where_pair_eqb_refl {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p : raw Name * raw Name) : where_pair_eqb Name D p p = true.
Proof. apply where_pair_eqb_iff. reflexivity. Qed.

Lemma ieq_unique {Name Sym Fk Att Obj : Type} {X : Type}
  (P : X -> rd (eq_error Name Sym Fk Att Obj)
          (term Name Name Sym Fk Att Name Name Obj * term Name Name Sym Fk Att Name Name Obj))
  (es : list X) (e1 e2 : list (inst_eq Name Name Sym Fk Att Name Name Obj)) :
  Forall2 (fun p q => P p = rd_ok (ieq_lhs q, ieq_rhs q)) es e1 ->
  Forall2 (fun p q => P p = rd_ok (ieq_lhs q, ieq_rhs q)) es e2 -> e1 = e2.
Proof.
  intro H1. revert e2.
  induction H1 as [|p q es e1 HP HF IH]; intros e2 H2.
  - inversion H2. reflexivity.
  - inversion H2 as [|p' q' es' e2' HP2 HF2]; subst.
    f_equal; [|exact (IH _ HF2)].
    rewrite HP in HP2. injection HP2 as H3 H4.
    destruct q as [a b], q' as [a' b']. simpl in *. subst. reflexivity.
Qed.

Section BlockLemmas2.
  Context {Name Sym Fk Att Obj : Type}
    {Name_eq_dec : forall x y : Name, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
    {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
    {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
    {sym_name : Sym -> Name} {fk_key : Name -> Name -> Fk}
    {att_key : Name -> Name -> Att} {parse : Name -> Name -> option Obj}.

  Local Abbreviation RE := (read_eq Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse).
  Local Abbreviation RB := (read_block Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse).

  Lemma rb_ok_no_fail : forall src dst b qb l r why,
    RB src dst b = rd_ok qb -> In (l, r) (rb_where b) ->
    RE src
      (filter (fun p => mem_dec Name_eq_dec (snd p) (sch_ens src))
         (first_entries Name_eq_dec (rb_from b)))
      (filter (fun p => negb (mem_dec Name_eq_dec (snd p) (sch_ens src)))
         (first_entries Name_eq_dec (rb_from b)))
      l r = rd_err why -> False.
  Proof.
    intros src dst b qb l r why H Hi He.
    destruct (rb_ok_char _ _ _ _ H) as [_ [_ [_ [_ HF2]]]].
    destruct (dedup_cover _ (where_pair_eqb Name Name_eq_dec)
                (where_pair_eqb_refl Name_eq_dec) (rb_where b) (l, r) Hi)
      as [y [Hy Hey]].
    apply where_pair_eqb_iff in Hey. subst y.
    destruct (Forall2_in_l _ _ _ _ HF2 Hy) as [q Hq].
    simpl in Hq. rewrite He in Hq. discriminate.
  Qed.

End BlockLemmas2.

Definition read_block_correct_proof : read_block_correct.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse src dst b.
  cbv zeta.
  set (rb := read_block Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key
               parse src dst b).
  split; [|split].
  - intro qb. split.
    + intro H. destruct (rb_ok_char _ _ _ _ H) as [Hin [Hag [Hs [HF1 HF2]]]].
      split; [split; [exact Hin | split; [exact Hag | exact Hs]] |].
      split; [exact HF1 | exact HF2].
    + intros [[Hin [Hag Hs]] [HF1 HF2]].
      destruct (rd_dichotomy rb) as [[qb' Hq] | [why Hw]].
      * destruct (rb_ok_char _ _ _ _ Hq) as [_ [_ [_ [HF1' HF2']]]].
        assert (Hf : qb_from qb' = qb_from qb) by exact (FR_unique _ _ _ _ HF1' HF1).
        assert (Hw2 : qb_where qb' = qb_where qb) by exact (ieq_unique _ _ _ _ HF2' HF2).
        destruct qb, qb'. simpl in Hf, Hw2. subst. exact Hq.
      * exfalso. destruct (rb_err_char _ _ _ _ Hw) as [[Hn _] | [_ [_ [Hna | [[_ Hns] | [_ [_ [l [r [w [Hi He]]]]]]]]]]].
        -- exact (Hn Hin).
        -- exact (Hna Hag).
        -- apply Hns. exact Hs.
        -- destruct (dedup_cover _ (where_pair_eqb Name ND)
                (where_pair_eqb_refl ND) (rb_where b) (l, r) Hi) as [y [Hy Hey]].
           apply where_pair_eqb_iff in Hey. subst y.
           destruct (Forall2_in_l _ _ _ _ HF2 Hy) as [q Hq].
           simpl in Hq. rewrite He in Hq. discriminate.
  - split.
    + intros [why Hw].
      destruct (rb_err_char _ _ _ _ Hw) as [[Hn _] | [Hin [_ [Hna | [[Hag Hns] | [Hag [Hs Hex]]]]]]].
      * left. intros [Hin _]. exact (Hn Hin).
      * left. intros [_ [Hag _]]. exact (Hna Hag).
      * left. intros [_ [_ Hs]]. apply Hns. exact Hs.
      * right. split; [split; [exact Hin | split; [exact Hag | exact Hs]] | exact Hex].
    + intros [Hnw | [[Hin [Hag Hs]] [l [r [w [Hi He]]]]]].
      * destruct (rd_dichotomy rb) as [[qb' Hq] | Hw]; [|exact Hw].
        exfalso. destruct (rb_ok_char _ _ _ _ Hq) as [Hin [Hag [Hs _]]].
        apply Hnw. split; [exact Hin | split; [exact Hag | exact Hs]].
      * destruct (rd_dichotomy rb) as [[qb' Hq] | Hw]; [|exact Hw].
        exfalso. exact (rb_ok_no_fail _ _ _ _ _ _ _ Hq Hi He).
  - split.
    + intro H. destruct (rb_err_char _ _ _ _ H) as [[Hn _] | [_ [Hne _]]].
      * exact Hn.
      * exfalso. apply Hne. reflexivity.
    + intro Hn. unfold rb, read_block.
      destruct (mem_dec ND (rb_en b) (sch_ens dst)) eqn:E; [|reflexivity].
      exfalso. apply Hn. apply (proj1 (mem_dec_in_iff ND _ _)). exact E.
Qed.

(* ------------------------------------------------------------------ *)
(* Kept blocks, return clauses, passes over blocks.                    *)
(* ------------------------------------------------------------------ *)

Lemma att_clause_eqb_iff {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : Name * raw Name) : att_clause_eqb Name D p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold att_clause_eqb. simpl.
  rewrite andb_true_iff, (raw_eqb_iff Name D b d).
  destruct (D a c) as [E | N]; simpl.
  - subst c. split.
    + intros [_ H]. subst. reflexivity.
    + intro H. inversion H. subst. split; reflexivity.
  - split.
    + intros [H _]. discriminate.
    + intro H. inversion H. subst. contradiction.
Qed.

Lemma att_clause_eqb_refl {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p : Name * raw Name) : att_clause_eqb Name D p p = true.
Proof. apply att_clause_eqb_iff. reflexivity. Qed.

Lemma plain_atts_in {Name : Type} (l : list (Name * raw_ret Name)) :
  forall cls, plain_atts Name l = Some cls ->
  forall n e, In (n, e) cls <-> In (n, rr_term e) l.
Proof.
  induction l as [|[a r] l IH]; simpl; intros cls H n e.
  - injection H as <-. split; intros [].
  - destruct r as [e0|g]; [|discriminate].
    destruct (plain_atts Name l) as [r'|] eqn:E; [|discriminate].
    injection H as <-. simpl. rewrite (IH r' eq_refl n e). split.
    + intros [Hc | Hc].
      * injection Hc as H1 H2. subst. left. reflexivity.
      * right. exact Hc.
    + intros [Hc | Hc].
      * injection Hc as H1 H2. subst. left. reflexivity.
      * right. exact Hc.
Qed.

Section QueryLemmas.
  Context {Name Sym Fk Att Obj : Type}
    {ND : forall x y : Name, {x = y} + {x <> y}}
    {SD : forall x y : Sym, {x = y} + {x <> y}}
    {FD : forall x y : Fk, {x = y} + {x <> y}}
    {AD : forall x y : Att, {x = y} + {x <> y}}
    {OD : forall x y : Obj, {x = y} + {x <> y}}
    {sym_name : Sym -> Name} {fk_key : Name -> Name -> Fk}
    {att_key : Name -> Name -> Att} {parse : Name -> Name -> option Obj}.

  Local Abbreviation KB := (kept_blocks Name ND).
  Local Abbreviation RB := (read_block Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RT := (read_term Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RA := (read_att Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RAs := (read_atts Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation PB := (pass_blocks Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation bgens := (block_gens Name Sym Fk Att Obj).
  Local Abbreviation bsks := (block_sks Name Sym Fk Att Obj).

  Lemma kb_sub : forall bs b, In b (KB bs) -> In b bs.
  Proof.
    induction bs as [|b0 bs IH]; intros b H; simpl in H; [destruct H |].
    destruct (existsb _ bs).
    - right. exact (IH b H).
    - destruct H as [H | H]; [left; exact H | right; exact (IH b H)].
  Qed.

  Lemma kb_in : forall bs b, In b (KB bs) ->
    exists l1 l2, bs = l1 ++ b :: l2 /\ forall b', In b' l2 -> rb_en b' <> rb_en b.
  Proof.
    induction bs as [|b0 bs IH]; intros b H; simpl in H; [destruct H |].
    destruct (existsb (fun b' => if ND (rb_en b0) (rb_en b') then true else false) bs)
      eqn:Hex.
    - destruct (IH b H) as [l1 [l2 [E Hn]]]. exists (b0 :: l1), l2. split.
      + simpl. f_equal. exact E.
      + exact Hn.
    - destruct H as [H | H].
      + subst b0. exists [], bs. split; [reflexivity |].
        intros b' Hb' Heq. assert (Hc : existsb (fun b'' => if ND (rb_en b) (rb_en b'') then true else false) bs = true).
        { apply existsb_exists. exists b'. split; [exact Hb' |].
          destruct (ND (rb_en b) (rb_en b')) as [E | N]; [reflexivity | exfalso; apply N; symmetry; exact Heq]. }
        congruence.
      + destruct (IH b H) as [l1 [l2 [E Hn]]]. exists (b0 :: l1), l2. split.
        * simpl. f_equal. exact E.
        * exact Hn.
  Qed.

  Lemma kb_nodup : forall bs, NoDup (map rb_en (KB bs)).
  Proof.
    induction bs as [|b0 bs IH]; simpl; [constructor |].
    destruct (existsb (fun b' => if ND (rb_en b0) (rb_en b') then true else false) bs)
      eqn:Hex; [exact IH |].
    simpl. constructor; [|exact IH].
    intro Hin. apply in_map_iff in Hin as [b [Heq Hb]].
    apply kb_sub in Hb.
    assert (Hc : existsb (fun b' => if ND (rb_en b0) (rb_en b') then true else false) bs = true).
    { apply existsb_exists. exists b. split; [exact Hb |].
      destruct (ND (rb_en b0) (rb_en b)) as [E | N]; [reflexivity | exfalso; apply N; symmetry; exact Heq]. }
    congruence.
  Qed.

  Lemma pb_cons_inv : forall src dst b bs ens atts res,
    PB src dst (b :: bs) ens atts = rd_ok res ->
    exists qb cls atts1,
      RB src dst b = rd_ok qb /\
      plain_atts Name (rb_atts b) = Some cls /\
      RAs src dst (put ND (rb_en b) qb ens) (rb_en b)
          (dedup (att_clause_eqb Name ND) cls) atts = rd_ok atts1 /\
      PB src dst bs (put ND (rb_en b) qb ens) atts1 = rd_ok res.
  Proof.
    intros src dst b bs ens atts res H. simpl in H.
    destruct (RB src dst b) as [qb|why] eqn:E1; [|discriminate].
    destruct (plain_atts Name (rb_atts b)) as [cls|] eqn:E2; [|discriminate].
    destruct (RAs src dst (put ND (rb_en b) qb ens) (rb_en b)
                (dedup (att_clause_eqb Name ND) cls) atts) as [atts1|why] eqn:E3;
      [|discriminate].
    exists qb, cls, atts1. repeat split; assumption.
  Qed.

  Lemma pb_entries : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall en qb, In (en, qb) ens' ->
      (In (en, qb) ens /\ ~ In en (map rb_en bs)) \/
      exists b, In b bs /\ rb_en b = en /\ RB src dst b = rd_ok qb.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H en qb Hin.
    - simpl in H. injection H as <- <-. left. split; [exact Hin | intros []].
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      destruct (IH _ _ _ _ E4 en qb Hin) as [[Hin1 Hn1] | [b' [Hb' [Hen' Hrb']]]].
      + apply put_in in Hin1 as [[Hi Hne] | [Heq Hq]].
        * left. split; [exact Hi |]. intros [Hc | Hc].
          -- apply Hne. symmetry. exact Hc.
          -- apply Hn1. exact Hc.
        * right. exists b. split; [left; reflexivity |]. split.
          -- symmetry. exact Heq.
          -- subst qb. exact E1.
      + right. exists b'. split; [right; exact Hb' |]. split; assumption.
  Qed.

  Lemma pb_keys_pres : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall en qb, In (en, qb) ens -> exists qb', In (en, qb') ens'.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H en qb Hin.
    - simpl in H. injection H as <- <-. exists qb. exact Hin.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      destruct (put_pres _ _ ND (rb_en b) qb0 ens en qb Hin) as [y Hy].
      exact (IH _ _ _ _ E4 en y Hy).
  Qed.

  Lemma pb_cover : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall b, In b bs -> exists qb, In (rb_en b, qb) ens'.
  Proof.
    intros src dst. induction bs as [|b0 bs IH]; intros ens atts ens' atts' H b Hb.
    - destruct Hb.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      destruct Hb as [Hb | Hb].
      + subst b0. assert (Hin : In (rb_en b, qb0) (put ND (rb_en b) qb0 ens)).
        { apply put_in. right. split; reflexivity. }
        exact (pb_keys_pres _ _ _ _ _ _ _ E4 _ _ Hin).
      + exact (IH _ _ _ _ E4 b Hb).
  Qed.

  Lemma pb_nodup : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    NoDup (map fst ens) -> NoDup (map fst ens').
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H Hn.
    - simpl in H. injection H as <- <-. exact Hn.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      exact (IH _ _ _ _ E4 (put_nodup _ _ ND _ _ ens Hn)).
  Qed.

  Lemma pb_lookup : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall en qb, ~ In en (map rb_en bs) ->
      assoc_lookup ND en ens = Some qb -> assoc_lookup ND en ens' = Some qb.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H en qb Hn Hl.
    - simpl in H. injection H as <- <-. exact Hl.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      assert (Hne : en <> rb_en b) by (intro Hc; apply Hn; left; symmetry; exact Hc).
      apply (IH _ _ _ _ E4 en qb).
      + intro Hc. apply Hn. right. exact Hc.
      + rewrite (put_lookup_ne _ _ ND (rb_en b) qb0 ens en Hne). exact Hl.
  Qed.

  Lemma read_att_ok : forall src dst ens en a e t,
    RA src dst ens en a e = rd_ok t ->
    exists aen ty qb,
      assoc_lookup AD (att_key en a) (sch_atts dst) = Some (aen, ty) /\
      assoc_lookup ND aen ens = Some qb /\
      RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_ok t.
  Proof.
    intros src dst ens en a e t H. unfold read_att in H.
    destruct (assoc_lookup AD (att_key en a) (sch_atts dst)) as [[aen ty]|] eqn:E1;
      [|discriminate].
    destruct (assoc_lookup ND aen ens) as [qb|] eqn:E2; [|discriminate].
    destruct (RT src (bgens qb) (bsks qb) e (s_ty ty)) as [t'|why] eqn:E3; [|discriminate].
    injection H as <-. exists aen, ty, qb. repeat split; assumption.
  Qed.

  Lemma ra_props : forall src dst ens en cls acc acc',
    RAs src dst ens en cls acc = rd_ok acc' ->
    (forall a t, In (a, t) acc' -> In (a, t) acc \/
       exists n e aen ty qb, In (n, e) cls /\ a = att_key en n /\
         assoc_lookup AD a (sch_atts dst) = Some (aen, ty) /\
         assoc_lookup ND aen ens = Some qb /\
         RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_ok t) /\
    (forall n e, In (n, e) cls -> exists t, In (att_key en n, t) acc') /\
    (forall a t, In (a, t) acc -> exists t', In (a, t') acc') /\
    (NoDup (map fst acc) -> NoDup (map fst acc')).
  Proof.
    intros src dst ens en. induction cls as [|[n0 e0] cls IH]; intros acc acc' H;
      simpl in H.
    - injection H as <-. repeat split.
      + intros a t Hi. left. exact Hi.
      + intros n e [].
      + intros a t Hi. exists t. exact Hi.
      + intro H. exact H.
    - destruct (RA src dst ens en n0 e0) as [t0|why] eqn:E1; [|discriminate].
      destruct (IH _ _ H) as [I1 [I2 [I3 I4]]].
      repeat split.
      + intros a t Hi. destruct (I1 a t Hi) as [Hi1 | [n [e [aen [ty [qb [Hc [Ha [Hl [Hq Hr]]]]]]]]]].
        * apply put_in in Hi1 as [[Hi2 Hne] | [Heq Ht]].
          -- left. exact Hi2.
          -- right. destruct (read_att_ok _ _ _ _ _ _ _ E1) as [aen [ty [qb [L1 [L2 L3]]]]].
             exists n0, e0, aen, ty, qb. subst a t.
             split; [left; reflexivity |]. split; [reflexivity |].
             rewrite L1. split; [reflexivity |]. split; [exact L2 | exact L3].
        * right. exists n, e, aen, ty, qb. repeat split; try assumption.
          right. exact Hc.
      + intros n e [Hc | Hc].
        * inversion Hc; subst.
          assert (Hin : In (att_key en n, t0) (put AD (att_key en n) t0 acc)).
          { apply put_in. right. split; reflexivity. }
          exact (I3 _ _ Hin).
        * exact (I2 n e Hc).
      + intros a t Hi. destruct (put_pres _ _ AD (att_key en n0) t0 acc a t Hi) as [y Hy].
        exact (I3 a y Hy).
      + intro Hnd. apply I4. apply put_nodup. exact Hnd.
  Qed.

  Lemma pb_atts_prov : forall src dst bs ens atts ens' atts',
    NoDup (map rb_en bs) ->
    (forall en, In en (map fst ens) -> ~ In en (map rb_en bs)) ->
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall a t, In (a, t) atts' ->
      In (a, t) atts \/
      exists b n e aen ty qb, In b bs /\ In (n, rr_term e) (rb_atts b) /\
        a = att_key (rb_en b) n /\
        assoc_lookup AD a (sch_atts dst) = Some (aen, ty) /\
        assoc_lookup ND aen ens' = Some qb /\
        RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_ok t.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' Hnd Hdis H a t Hin.
    - simpl in H. injection H as <- <-. left. exact Hin.
    - inversion Hnd as [| x xs Hnb Hnd']; subst.
      destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      assert (Hdis' : forall en, In en (map fst (put ND (rb_en b) qb0 ens)) ->
                ~ In en (map rb_en bs)).
      { intros en Hen. apply put_keys in Hen as [Hc | Hc].
        - subst en. exact Hnb.
        - intro Hc2. apply (Hdis en Hc). right. exact Hc2. }
      destruct (IH _ _ _ _ Hnd' Hdis' E4 a t Hin) as [Hin1 | [b' [n [e [aen [ty [qb [Hb' Hrest]]]]]]]].
      + destruct (proj1 (ra_props _ _ _ _ _ _ _ E3) a t Hin1) as [Hin2 | [n [e [aen [ty [qb [Hc [Ha [Hl [Hq Hr]]]]]]]]]].
        * left. exact Hin2.
        * right. exists b, n, e, aen, ty, qb.
          apply dedup_sub in Hc. apply (plain_atts_in _ _ E2) in Hc.
          repeat split; try assumption; [left; reflexivity |].
          apply (pb_lookup _ _ _ _ _ _ _ E4 aen qb); [|exact Hq].
          apply Hdis'. eapply lookup_some_key. exact Hq.
      + right. exists b', n, e, aen, ty, qb. destruct Hrest as [H1 H2].
        split; [right; exact Hb' |]. split; assumption.
  Qed.

  Lemma rt_unique : forall Sc gens sks e s t,
    RT Sc gens sks e s = rd_ok t ->
    unique_term_reading Name Sym Fk Att Obj ND sym_name fk_key att_key parse
      Sc gens sks e s t.
  Proof.
    intros Sc gens sks e s t H.
    pose proof (read_term_correct_proof Name Sym Fk Att Obj ND SD FD AD OD
      sym_name fk_key att_key parse Sc gens sks e s) as [H1 _].
    exact (proj2 (proj1 (H1 t) H)).
  Qed.

  Lemma pb_atts_pres : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall a t, In (a, t) atts -> exists t', In (a, t') atts'.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H a t Hin.
    - simpl in H. injection H as <- <-. exists t. exact Hin.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      destruct (proj1 (proj2 (proj2 (ra_props _ _ _ _ _ _ _ E3))) a t Hin) as [y Hy].
      exact (IH _ _ _ _ E4 a y Hy).
  Qed.

  Lemma pb_atts_cover : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    forall b n e, In b bs -> In (n, rr_term e) (rb_atts b) ->
      exists t, In (att_key (rb_en b) n, t) atts'.
  Proof.
    intros src dst. induction bs as [|b0 bs IH]; intros ens atts ens' atts' H b n e Hb Hn.
    - destruct Hb.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      destruct Hb as [Hb | Hb].
      + subst b0. apply (plain_atts_in _ _ E2) in Hn.
        destruct (dedup_cover _ (att_clause_eqb Name ND) (att_clause_eqb_refl ND) cls (n, e) Hn)
          as [y [Hy Hq]].
        apply att_clause_eqb_iff in Hq. subst y.
        destruct (proj1 (proj2 (ra_props _ _ _ _ _ _ _ E3)) n e Hy) as [t Ht].
        exact (pb_atts_pres _ _ _ _ _ _ _ E4 _ _ Ht).
      + exact (IH _ _ _ _ E4 b n e Hb Hn).
  Qed.

  Lemma pb_atts_nodup : forall src dst bs ens atts ens' atts',
    PB src dst bs ens atts = rd_ok (ens', atts') ->
    NoDup (map fst atts) -> NoDup (map fst atts').
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros ens atts ens' atts' H Hn.
    - simpl in H. injection H as <- <-. exact Hn.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb0 [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      exact (IH _ _ _ _ E4 (proj2 (proj2 (proj2 (ra_props _ _ _ _ _ _ _ E3))) Hn)).
  Qed.

  Lemma rq_inv : forall allow R Q,
    read_query Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R = rd_ok Q ->
    exists ens atts fks,
      q_src Q = rq_src R /\ q_dst Q = rq_dst R /\
      q_ens Q = ens /\ q_atts Q = atts /\ q_fks Q = fks /\
      PB (rq_src R) (rq_dst R) (KB (rq_blocks R)) [] [] = rd_ok (ens, atts) /\
      pass_fks Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse
        (rq_src R) (rq_dst R) ens (KB (rq_blocks R)) [] = rd_ok fks.
  Proof.
    intros allow R Q H. unfold read_query in H.
    destruct (existsb (block_has_agg Name) (KB (rq_blocks R))) eqn:Ea.
    - destruct allow; discriminate.
    - destruct (PB (rq_src R) (rq_dst R) (KB (rq_blocks R)) [] []) as [[ens atts]|why] eqn:E1;
        [|discriminate].
      destruct (pass_fks Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse
        (rq_src R) (rq_dst R) ens (KB (rq_blocks R)) []) as [fks|why] eqn:E2; [|discriminate].
      injection H as <-. exists ens, atts, fks. repeat split; try reflexivity; assumption.
  Qed.
End QueryLemmas.

Definition read_query_blocks_proof : read_query_blocks.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q H.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  split; [exact Es |]. split; [exact Ed |]. rewrite Ee. split.
  - eapply pb_nodup; [exact Hp | constructor].
  - intros en qb Hin.
    destruct (pb_entries _ _ _ _ _ _ _ Hp en qb Hin) as [[Hi _] | [b [Hb [Hen Hrb]]]].
    + destruct Hi.
    + pose proof (read_block_correct_proof Name Sym Fk Att Obj ND SD FD AD OD
        sym_name fk_key att_key parse (rq_src R) (rq_dst R) b) as Hc.
      destruct Hc as [Hc _].
      destruct (proj1 (Hc qb) Hrb) as [[Hw _] _].
      subst en. split; [exact Hw |].
      destruct (kb_in _ _ Hb) as [l1 [l2 [E Hn]]].
      exists l1, b, l2. repeat split; try assumption.
Qed.

Definition read_query_blocks_complete_proof : read_query_blocks_complete.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q H b Hb.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  rewrite Ee. exact (pb_cover _ _ _ _ _ _ _ Hp b Hb).
Qed.

Definition read_query_atts_proof : read_query_atts.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q H bs.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  rewrite Ee, Ea. subst bs. split; [|split].
  - intros a t Hin.
    assert (Hdis : forall en, In en (map fst (@nil (Name * q_block Name Name Name Sym Fk Att Obj))) ->
              ~ In en (map rb_en (kept_blocks Name ND (rq_blocks R)))) by (intros en Hen; destruct Hen).
    destruct (pb_atts_prov _ _ _ _ _ _ _ (kb_nodup (rq_blocks R)) Hdis Hp a t Hin) as [Hc | [b [n [e [aen [ty [qb [H1 [H2 [H3 [H4 [H5 H6]]]]]]]]]]]].
    + destruct Hc.
    + exists b, n, e, aen, ty, qb.
      exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (rt_unique _ _ _ _ _ _ H6)))))).
  - intros b n e Hb Hn.
    exact (pb_atts_cover _ _ _ _ _ _ _ Hp b n e Hb Hn).
  - eapply pb_atts_nodup; [exact Hp | constructor].
Qed.

(* ------------------------------------------------------------------ *)
(* Foreign-key clauses.                                                *)
(* ------------------------------------------------------------------ *)

Lemma body_pair_eqb_refl {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p : Name * raw Name) : body_pair_eqb Name D p p = true.
Proof.
  unfold body_pair_eqb. rewrite (raw_eqb_refl Name D). 
  destruct (D (fst p) (fst p)) as [_ | N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma fk_clause_eqb_refl {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p : Name * list (Name * raw Name)) : fk_clause_eqb Name D p p = true.
Proof.
  unfold fk_clause_eqb.
  destruct (D (fst p) (fst p)) as [_ | N]; [|exfalso; apply N; reflexivity].
  simpl. rewrite andb_true_iff. split.
  - apply forallb_forall. intros x Hx. apply existsb_exists. exists x.
    split; [exact Hx | apply body_pair_eqb_refl].
  - apply forallb_forall. intros x Hx. apply existsb_exists. exists x.
    split; [exact Hx | apply body_pair_eqb_refl].
Qed.

Lemma fk_clause_eqb_fst {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : Name * list (Name * raw Name)) : fk_clause_eqb Name D p q = true -> fst p = fst q.
Proof.
  unfold fk_clause_eqb. intro H.
  destruct (D (fst p) (fst q)) as [E | N]; [exact E | discriminate].
Qed.

Section QueryLemmas2.
  Context {Name Sym Fk Att Obj : Type}
    {ND : forall x y : Name, {x = y} + {x <> y}}
    {SD : forall x y : Sym, {x = y} + {x <> y}}
    {FD : forall x y : Fk, {x = y} + {x <> y}}
    {AD : forall x y : Att, {x = y} + {x <> y}}
    {OD : forall x y : Obj, {x = y} + {x <> y}}
    {sym_name : Sym -> Name} {fk_key : Name -> Name -> Fk}
    {att_key : Name -> Name -> Att} {parse : Name -> Name -> option Obj}.

  Local Abbreviation RT := (read_term Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RFB := (read_fk_body Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RFC := (read_fk_clauses Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation PF := (pass_fks Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation bgens := (block_gens Name Sym Fk Att Obj).
  Local Abbreviation bsks := (block_sks Name Sym Fk Att Obj).

  Lemma reading_ht : forall Sc gens sks e exp t s,
    reading Name Sym Fk Att Obj ND sym_name fk_key att_key parse Sc gens sks e exp t s ->
    has_type_type Name Sym Fk Att Obj t =
      Some (match s with s_en _ => false | s_ty _ => true end).
  Proof.
    intros Sc gens sks e exp t s H. induction H; simpl; try reflexivity.
    exact IHreading.
  Qed.

  Lemma rt_ht : forall Sc gens sks e s t,
    RT Sc gens sks e s = rd_ok t ->
    has_type_type Name Sym Fk Att Obj t =
      Some (match s with s_en _ => false | s_ty _ => true end).
  Proof.
    intros Sc gens sks e s t H.
    exact (reading_ht _ _ _ _ _ _ _ (proj1 (rt_unique _ _ _ _ _ _ H))).
  Qed.

  Definition FkImg (src dst : schema Name Name Name Sym Fk Att Obj) (ens : list (Name * q_block Name Name Name Sym Fk Att Obj)) (k : Fk) (body : list (Name * raw Name)) v t (vs : Name + Name) : Prop :=
    exists e fsrc ftgt qt qs,
      In (v, e) body /\
      assoc_lookup FD k (sch_fks dst) = Some (fsrc, ftgt) /\
      assoc_lookup ND ftgt ens = Some qt /\
      assoc_lookup ND v (qb_from qt) = Some vs /\
      assoc_lookup ND fsrc ens = Some qs /\
      RT src (bgens qs) (bsks qs) e
        (match vs with inl en => s_en en | inr ty => s_ty ty end) = rd_ok t.

  Lemma FkImg_mono : forall src dst ens k body body' v t vs,
    (forall x, In x body' -> In x body) ->
    FkImg src dst ens k body' v t vs -> FkImg src dst ens k body v t vs.
  Proof.
    intros src dst ens k body body' v t vs Hs [e [fsrc [ftgt [qt [qs [H1 H2]]]]]].
    exists e, fsrc, ftgt, qt, qs. split; [apply Hs; exact H1 | exact H2].
  Qed.

  Lemma rfb_cons_inv : forall src dst ens k v e body gs ks r,
    RFB src dst ens k ((v, e) :: body) gs ks = rd_ok r ->
    exists fsrc ftgt tb vs sb t,
      assoc_lookup FD k (sch_fks dst) = Some (fsrc, ftgt) /\
      assoc_lookup ND ftgt ens = Some tb /\
      assoc_lookup ND v (qb_from tb) = Some vs /\
      assoc_lookup ND fsrc ens = Some sb /\
      RT src (bgens sb) (bsks sb) e
        (match vs with inl en => s_en en | inr ty => s_ty ty end) = rd_ok t /\
      ((has_type_type Name Sym Fk Att Obj t = Some false /\
        RFB src dst ens k body (put ND v t gs) ks = rd_ok r) \/
       (has_type_type Name Sym Fk Att Obj t = Some true /\
        RFB src dst ens k body gs (put ND v t ks) = rd_ok r)).
  Proof.
    intros src dst ens k v e body gs ks r H. simpl in H.
    destruct (assoc_lookup FD k (sch_fks dst)) as [[fsrc ftgt]|] eqn:E1; [|discriminate].
    destruct (assoc_lookup ND ftgt ens) as [tb|] eqn:E2; [|discriminate].
    destruct (assoc_lookup ND v (qb_from tb)) as [vs|] eqn:E3; [|discriminate].
    destruct (assoc_lookup ND fsrc ens) as [sb|] eqn:E4; [|discriminate].
    destruct (RT src (bgens sb) (bsks sb) e
        (match vs with inl en => s_en en | inr ty => s_ty ty end)) as [t|why] eqn:E5;
      [|discriminate].
    destruct (has_type_type Name Sym Fk Att Obj t) as [[|]|] eqn:E6; [| |discriminate].
    - exists fsrc, ftgt, tb, vs, sb, t. repeat split; try assumption.
      right. split; assumption.
    - exists fsrc, ftgt, tb, vs, sb, t. repeat split; try assumption.
      left. split; assumption.
  Qed.

  Lemma rfb_props : forall src dst ens k body gs ks gs' ks',
    RFB src dst ens k body gs ks = rd_ok (gs', ks') ->
    (forall v t, In (v, t) gs' -> In (v, t) gs \/ exists en, FkImg src dst ens k body v t (inl en)) /\
    (forall v t, In (v, t) ks' -> In (v, t) ks \/ exists ty, FkImg src dst ens k body v t (inr ty)) /\
    (forall v e, In (v, e) body -> (exists t, In (v, t) gs') \/ (exists t, In (v, t) ks')) /\
    (forall v t, In (v, t) gs -> exists t', In (v, t') gs') /\
    (forall v t, In (v, t) ks -> exists t', In (v, t') ks') /\
    (NoDup (map fst gs) -> NoDup (map fst gs')) /\
    (NoDup (map fst ks) -> NoDup (map fst ks')).
  Proof.
    intros src dst ens k body. induction body as [|[v0 e0] body IH]; intros gs ks gs' ks' H.
    - simpl in H. injection H as <- <-. repeat split.
      + intros v t Hi. left. exact Hi.
      + intros v t Hi. left. exact Hi.
      + intros v e [].
      + intros v t Hi. exists t. exact Hi.
      + intros v t Hi. exists t. exact Hi.
      + intro H. exact H.
      + intro H. exact H.
    - destruct (rfb_cons_inv _ _ _ _ _ _ _ _ _ _ H)
        as [fsrc [ftgt [tb [vs [sb [t [L1 [L2 [L3 [L4 [L5 [[Ht Hr] | [Ht Hr]]]]]]]]]]]]].
      + destruct (IH _ _ _ _ Hr) as [P1 [P2 [P3 [P4 [P5 [P6 P7]]]]]].
        assert (Hvs : exists en, vs = inl en).
        { destruct vs as [en|ty]; [exists en; reflexivity |].
          exfalso. pose proof (rt_ht _ _ _ _ _ _ L5) as Hh. simpl in Hh.
          rewrite Ht in Hh. discriminate. }
        destruct Hvs as [en Hen]. subst vs.
        assert (Himg : FkImg src dst ens k ((v0, e0) :: body) v0 t (inl en)).
        { exists e0, fsrc, ftgt, tb, sb. split; [left; reflexivity |].
          repeat split; assumption. }
        repeat split.
        * intros v t' Hi. destruct (P1 v t' Hi) as [Hi1 | [en' Hi1]].
          -- apply put_in in Hi1 as [[Hi2 Hne] | [E1 E2]].
             ++ left. exact Hi2.
             ++ right. subst v t'. exists en. exact Himg.
          -- right. exists en'. eapply FkImg_mono; [|exact Hi1].
             intros x Hx. right. exact Hx.
        * intros v t' Hi. destruct (P2 v t' Hi) as [Hi1 | [ty Hi1]].
          -- left. exact Hi1.
          -- right. exists ty. eapply FkImg_mono; [|exact Hi1].
             intros x Hx. right. exact Hx.
        * intros v e [Hve | Hve].
          -- injection Hve as E1 E2. subst v e. left.
             assert (Hin : In (v0, t) (put ND v0 t gs)) by (apply put_in; right; split; reflexivity).
             exact (P4 _ _ Hin).
          -- exact (P3 v e Hve).
        * intros v t' Hi. destruct (put_pres _ _ ND v0 t gs v t' Hi) as [y Hy]. exact (P4 _ _ Hy).
        * intros v t' Hi. exact (P5 _ _ Hi).
        * intro Hn. apply P6. apply put_nodup. exact Hn.
        * intro Hn. exact (P7 Hn).
      + destruct (IH _ _ _ _ Hr) as [P1 [P2 [P3 [P4 [P5 [P6 P7]]]]]].
        assert (Hvs : exists ty, vs = inr ty).
        { destruct vs as [en|ty]; [|exists ty; reflexivity].
          exfalso. pose proof (rt_ht _ _ _ _ _ _ L5) as Hh. simpl in Hh.
          rewrite Ht in Hh. discriminate. }
        destruct Hvs as [ty Hty]. subst vs.
        assert (Himg : FkImg src dst ens k ((v0, e0) :: body) v0 t (inr ty)).
        { exists e0, fsrc, ftgt, tb, sb. split; [left; reflexivity |].
          repeat split; assumption. }
        repeat split.
        * intros v t' Hi. destruct (P1 v t' Hi) as [Hi1 | [en' Hi1]].
          -- left. exact Hi1.
          -- right. exists en'. eapply FkImg_mono; [|exact Hi1].
             intros x Hx. right. exact Hx.
        * intros v t' Hi. destruct (P2 v t' Hi) as [Hi1 | [ty' Hi1]].
          -- apply put_in in Hi1 as [[Hi2 Hne] | [E1 E2]].
             ++ left. exact Hi2.
             ++ right. subst v t'. exists ty. exact Himg.
          -- right. exists ty'. eapply FkImg_mono; [|exact Hi1].
             intros x Hx. right. exact Hx.
        * intros v e [Hve | Hve].
          -- injection Hve as E1 E2. subst v e. right.
             assert (Hin : In (v0, t) (put ND v0 t ks)) by (apply put_in; right; split; reflexivity).
             exact (P5 _ _ Hin).
          -- exact (P3 v e Hve).
        * intros v t' Hi. exact (P4 _ _ Hi).
        * intros v t' Hi. destruct (put_pres _ _ ND v0 t ks v t' Hi) as [y Hy]. exact (P5 _ _ Hy).
        * intro Hn. exact (P6 Hn).
        * intro Hn. apply P7. apply put_nodup. exact Hn.
  Qed.

  Lemma rfc_props : forall src dst ens en cls acc acc',
    RFC src dst ens en cls acc = rd_ok acc' ->
    (forall k c, In (k, c) acc' -> In (k, c) acc \/
       exists f body gs ks, In (f, body) cls /\ k = fk_key en f /\
         c = Build_q_fk gs ks /\ RFB src dst ens k body [] [] = rd_ok (gs, ks)) /\
    (forall f body, In (f, body) cls -> exists c, In (fk_key en f, c) acc') /\
    (forall k c, In (k, c) acc -> exists c', In (k, c') acc') /\
    (NoDup (map fst acc) -> NoDup (map fst acc')).
  Proof.
    intros src dst ens en. induction cls as [|[f0 body0] cls IH]; intros acc acc' H;
      simpl in H.
    - injection H as <-. repeat split.
      + intros k c Hi. left. exact Hi.
      + intros f body [].
      + intros k c Hi. exists c. exact Hi.
      + intro H. exact H.
    - destruct (RFB src dst ens (fk_key en f0) body0 [] []) as [[gs ks]|why] eqn:E1;
        [|discriminate].
      destruct (IH _ _ H) as [I1 [I2 [I3 I4]]].
      repeat split.
      + intros k c Hi. destruct (I1 k c Hi) as [Hi1 | [f [body [gs' [ks' [Hc [Hk [Hcc Hr]]]]]]]].
        * apply put_in in Hi1 as [[Hi2 Hne] | [Heq Hq]].
          -- left. exact Hi2.
          -- right. exists f0, body0, gs, ks. subst k c.
             split; [left; reflexivity |]. split; [reflexivity |]. split; [reflexivity | exact E1].
        * right. exists f, body, gs', ks'. split; [right; exact Hc |]. exact (conj Hk (conj Hcc Hr)).
      + intros f body [Hc | Hc].
        * injection Hc as E1' E2'. subst f body.
          assert (Hin : In (fk_key en f0, Build_q_fk gs ks) (put FD (fk_key en f0) (Build_q_fk gs ks) acc))
            by (apply put_in; right; split; reflexivity).
          exact (I3 _ _ Hin).
        * exact (I2 f body Hc).
      + intros k c Hi. destruct (put_pres _ _ FD (fk_key en f0) (Build_q_fk gs ks) acc k c Hi) as [y Hy].
        exact (I3 _ _ Hy).
      + intro Hnd. apply I4. apply put_nodup. exact Hnd.
  Qed.

  Lemma pf_props : forall src dst ens bs acc fks,
    PF src dst ens bs acc = rd_ok fks ->
    (forall k c, In (k, c) fks -> In (k, c) acc \/
       exists b f body gs ks, In b bs /\ In (f, body) (rb_fks b) /\
         k = fk_key (rb_en b) f /\ c = Build_q_fk gs ks /\
         RFB src dst ens k body [] [] = rd_ok (gs, ks)) /\
    (forall b f body, In b bs -> In (f, body) (rb_fks b) ->
       exists c, In (fk_key (rb_en b) f, c) fks) /\
    (forall k c, In (k, c) acc -> exists c', In (k, c') fks) /\
    (NoDup (map fst acc) -> NoDup (map fst fks)).
  Proof.
    intros src dst ens. induction bs as [|b bs IH]; intros acc fks H; simpl in H.
    - injection H as <-. repeat split.
      + intros k c Hi. left. exact Hi.
      + intros b f body [].
      + intros k c Hi. exists c. exact Hi.
      + intro H. exact H.
    - destruct (RFC src dst ens (rb_en b)
                  (dedup (fk_clause_eqb Name ND) (rb_fks b)) acc) as [acc1|why] eqn:E1;
        [|discriminate].
      destruct (rfc_props _ _ _ _ _ _ _ E1) as [R1 [R2 [R3 R4]]].
      destruct (IH _ _ H) as [I1 [I2 [I3 I4]]].
      repeat split.
      + intros k c Hi. destruct (I1 k c Hi) as [Hi1 | [b' [f [body [gs [ks Hr]]]]]].
        * destruct (R1 k c Hi1) as [Hi2 | [f [body [gs [ks [Hc [Hk [Hcc Hr]]]]]]]].
          -- left. exact Hi2.
          -- right. exists b, f, body, gs, ks. apply dedup_sub in Hc.
             split; [left; reflexivity |]. split; [exact Hc |].
             split; [exact Hk |]. split; assumption.
        * right. exists b', f, body, gs, ks. destruct Hr as [Hb' Hr].
          split; [right; exact Hb' |]. exact Hr.
      + intros b' f body [Hb | Hb] Hf.
        * subst b'.
          destruct (dedup_cover _ (fk_clause_eqb Name ND) (fk_clause_eqb_refl ND) _ (f, body) Hf)
            as [[f' body'] [Hy Hq]].
          pose proof (fk_clause_eqb_fst ND _ _ Hq) as Hfst. simpl in Hfst. subst f'.
          destruct (R2 f body' Hy) as [c Hc].
          exact (I3 _ _ Hc).
        * exact (I2 b' f body Hb Hf).
      + intros k c Hi. destruct (R3 k c Hi) as [c' Hc']. exact (I3 _ _ Hc').
      + intro Hnd. exact (I4 (R4 Hnd)).
  Qed.

  Lemma fk_clause_prov : forall src dst ens bs fks,
    PF src dst ens bs [] = rd_ok fks ->
    forall k c, In (k, c) fks ->
      exists b f body gs ks, In b bs /\ In (f, body) (rb_fks b) /\
        k = fk_key (rb_en b) f /\ c = Build_q_fk gs ks /\
        (forall v t, In (v, t) gs -> exists en, FkImg src dst ens k body v t (inl en)) /\
        (forall v t, In (v, t) ks -> exists ty, FkImg src dst ens k body v t (inr ty)) /\
        (forall v e, In (v, e) body -> (exists t, In (v, t) gs) \/ (exists t, In (v, t) ks)) /\
        NoDup (map fst gs) /\ NoDup (map fst ks).
  Proof.
    intros src dst ens bs fks H k c Hi.
    destruct (proj1 (pf_props _ _ _ _ _ _ H) k c Hi) as [Hn | (b & f & body & gs & ks & Hb & Hf & Hk & Hc & Hr)].
    - destruct Hn.
    - destruct (rfb_props _ _ _ _ _ _ _ _ _ Hr) as [P1 [P2 [P3 [P4 [P5 [P6 P7]]]]]].
      exists b, f, body, gs, ks.
      split; [exact Hb |]. split; [exact Hf |]. split; [exact Hk |]. split; [exact Hc |].
      split.
      + intros v t Ht. destruct (P1 v t Ht) as [[] | Hq]. exact Hq.
      + split.
        * intros v t Ht. destruct (P2 v t Ht) as [[] | Hq]. exact Hq.
        * split; [exact P3 |]. split; [apply P6 | apply P7]; constructor.
  Qed.

  Lemma nodup_app_intro : forall {A : Type} (l l' : list A),
    NoDup l -> NoDup l' -> (forall x, In x l -> ~ In x l') -> NoDup (l ++ l').
  Proof.
    intros A l l' H1 H2 H3. induction H1 as [|x l Hn Hl IH]; simpl; [exact H2 |].
    constructor.
    - intro Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Hn Hin) |].
      exact (H3 x (or_introl eq_refl) Hin).
    - apply IH. intros y Hy. apply H3. right. exact Hy.
  Qed.
  Lemma fkimg_sort_fun : forall src dst ens k b1 b2 v t1 t2 vs1 vs2,
    FkImg src dst ens k b1 v t1 vs1 -> FkImg src dst ens k b2 v t2 vs2 -> vs1 = vs2.
  Proof.
    intros src dst ens k b1 b2 v t1 t2 vs1 vs2
      (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)
      (e' & fsrc' & ftgt' & qt' & qs' & H1' & H2' & H3' & H4' & H5' & H6').
    rewrite H2 in H2'. injection H2' as E1 E2. subst fsrc' ftgt'.
    rewrite H3 in H3'. injection H3' as E3. subst qt'.
    rewrite H4 in H4'. injection H4' as E4. exact E4.
  Qed.

End QueryLemmas2.

Definition read_query_fk_images_proof : read_query_fk_images.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q H bs k c v t Hkc Hvt.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  rewrite Ef in Hkc.
  destruct (fk_clause_prov _ _ _ _ _ Hf k c Hkc)
    as (b & f & body & gs & ks & Hb & Hf' & Hk & Hc & Hg & Hs & _ & _ & _).
  subst c. simpl in Hvt.
  rewrite Ee. subst bs.
  destruct Hvt as [Hv | Hv].
  - destruct (Hg v t Hv) as [en (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
    exists b, f, body, e, fsrc, ftgt, qt, (inl en), qs.
    exact (conj Hb (conj Hf' (conj Hk (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (rt_unique _ _ _ _ _ _ H6))))))))).
  - destruct (Hs v t Hv) as [en (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
    exists b, f, body, e, fsrc, ftgt, qt, (inr en), qs.
    exact (conj Hb (conj Hf' (conj Hk (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (rt_unique _ _ _ _ _ _ H6))))))))).
Qed.

Definition read_query_fk_complete_proof : read_query_fk_complete.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q H bs.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  rewrite Ee, Ef. subst bs.
  destruct (pf_props _ _ _ _ _ _ Hf) as [F1 [F2 [F3 F4]]].
  split; [exact (F4 (NoDup_nil _)) |]. split; [exact F2 |].
  intros k c Hkc.
  destruct (fk_clause_prov _ _ _ _ _ Hf k c Hkc)
    as (b & f & body & gs & ks & Hb & Hf' & Hk & Hc & Hg & Hs & Hcov & Hn1 & Hn2).
  subst c. simpl.
  split.
  - rewrite map_app. apply nodup_app_intro; [exact Hn1 | exact Hn2 |].
    intros x Hx Hx'. apply in_map_iff in Hx as [[x1 t1] [E1 Hx1]].
    apply in_map_iff in Hx' as [[x2 t2] [E2 Hx2]]. simpl in E1, E2. subst x1 x2.
    destruct (Hg _ _ Hx1) as [en Hi1]. destruct (Hs _ _ Hx2) as [ty Hi2].
    pose proof (fkimg_sort_fun _ _ _ _ _ _ _ _ _ _ _ Hi1 Hi2) as Hd. discriminate Hd.
  - exists b, f, body. split; [exact Hb |]. split; [exact Hf' |]. split; [exact Hk |]. split.
    + intro v. split.
      * intros [e He]. destruct (Hcov v e He) as [[t Ht] | [t Ht]]; exists t;
          apply in_or_app; [left | right]; exact Ht.
      * intros [t Ht]. apply in_app_or in Ht as [Ht | Ht].
        -- destruct (Hg _ _ Ht) as [en (e & _ & _ & _ & _ & H1 & _)]. exists e. exact H1.
        -- destruct (Hs _ _ Ht) as [ty (e & _ & _ & _ & _ & H1 & _)]. exists e. exact H1.
    + intros v t Ht. apply in_app_or in Ht as [Ht | Ht].
      * destruct (Hg _ _ Ht) as [en (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
        exists e, fsrc, ftgt, qt, (inl en), qs.
        subst k. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (rt_unique _ _ _ _ _ _ H6)))))).
      * destruct (Hs _ _ Ht) as [ty (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
        exists e, fsrc, ftgt, qt, (inr ty), qs.
        subst k. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (rt_unique _ _ _ _ _ _ H6)))))).
Qed.

Definition read_query_fk_filing_proof : read_query_fk_filing.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R Q
    k c e1 e2 b2 H Hkc Hfk Hen.
  destruct (rq_inv _ _ _ H) as [ens [atts [fks [Es [Ed [Ee [Ea [Ef [Hp Hf]]]]]]]]].
  assert (Hin : In (k, c) fks).
  { rewrite <- Ef. exact (maps_to_in _ _ _ Hkc). }
  destruct (fk_clause_prov _ _ _ _ _ Hf k c Hin)
    as (b & f & body & gs & ks & Hb & Hf' & Hk & Hc & Hg & Hs & Hcov & Hn1 & Hn2).
  subst c. simpl.
  assert (Hl1 : assoc_lookup FD k (sch_fks (rq_dst R)) = Some (e1, e2)).
  { rewrite <- Ed. exact (maps_to_lookup FD _ _ _ Hfk). }
  assert (Hl2 : assoc_lookup ND e2 ens = Some b2).
  { rewrite <- Ee. exact (maps_to_lookup ND _ _ _ Hen). }
  split.
  - intros v t Ht. destruct (Hg _ _ Ht) as [en (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
    rewrite Hl1 in H2. injection H2 as E1 E2. subst fsrc ftgt.
    rewrite Hl2 in H3. injection H3 as E3. subst qt.
    exists en. exact (lk_some ND _ _ _ H4).
  - intros v t Ht. destruct (Hs _ _ Ht) as [ty (e & fsrc & ftgt & qt & qs & H1 & H2 & H3 & H4 & H5 & H6)].
    rewrite Hl1 in H2. injection H2 as E1 E2. subst fsrc ftgt.
    rewrite Hl2 in H3. injection H3 as E3. subst qt.
    exists ty. exact (lk_some ND _ _ _ H4).
Qed.


(* ------------------------------------------------------------------ *)
(* Refusal.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma plain_none {Name : Type} (l : list (Name * raw_ret Name)) :
  plain_atts Name l = None -> existsb (is_agg Name) l = true.
Proof.
  induction l as [|[a r] l IH]; simpl; intro H.
  - discriminate.
  - destruct r as [e|g]; simpl.
    + destruct (plain_atts Name l) as [r'|] eqn:E; [discriminate |].
      exact (IH eq_refl).
    + reflexivity.
Qed.

Lemma nodup_before {A B : Type} (f : A -> B) (P bs : list A) (b : A) :
  NoDup (map f (P ++ b :: bs)) -> forall b0, In b0 P -> f b0 <> f b.
Proof.
  intros H b0 Hb0 Heq. rewrite map_app in H. simpl in H.
  apply NoDup_remove_2 in H. apply H. apply in_or_app. left.
  rewrite <- Heq. apply in_map. exact Hb0.
Qed.

Section QueryLemmas4.
  Context {Name Sym Fk Att Obj : Type}
    {ND : forall x y : Name, {x = y} + {x <> y}}
    {SD : forall x y : Sym, {x = y} + {x <> y}}
    {FD : forall x y : Fk, {x = y} + {x <> y}}
    {AD : forall x y : Att, {x = y} + {x <> y}}
    {OD : forall x y : Obj, {x = y} + {x <> y}}
    {sym_name : Sym -> Name} {fk_key : Name -> Name -> Fk}
    {att_key : Name -> Name -> Att} {parse : Name -> Name -> option Obj}.

  Local Abbreviation RB := (read_block Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RT := (read_term Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RA := (read_att Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RAs := (read_atts Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation PB := (pass_blocks Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation bgens := (block_gens Name Sym Fk Att Obj).
  Local Abbreviation bsks := (block_sks Name Sym Fk Att Obj).

  Definition Inv (src dst : schema Name Name Name Sym Fk Att Obj)
      (P : list (raw_block Name))
      (ens : list (Name * q_block Name Name Name Sym Fk Att Obj)) : Prop :=
    NoDup (map fst ens) /\
    (forall b0, In b0 P -> exists q, RB src dst b0 = rd_ok q) /\
    (forall en q, In (en, q) ens <->
       exists b0, In b0 P /\ rb_en b0 = en /\ RB src dst b0 = rd_ok q).

  Lemma inv_nil : forall src dst, Inv src dst [] [].
  Proof.
    intros src dst. unfold Inv. repeat split.
    - constructor.
    - intros b0 [].
    - intros [].
    - intros [b0 [[] _]].
  Qed.

  Lemma inv_step : forall src dst P bs b qb ens,
    Inv src dst P ens -> NoDup (map rb_en (P ++ b :: bs)) ->
    RB src dst b = rd_ok qb ->
    Inv src dst (P ++ [b]) (put ND (rb_en b) qb ens).
  Proof.
    intros src dst P bs b qb ens [I1 [I2 I3]] Hnd Hb.
    pose proof (nodup_before rb_en P bs b Hnd) as Hne.
    unfold Inv. split; [|split].
    - apply put_nodup. exact I1.
    - intros b0 Hb0. apply in_app_or in Hb0 as [Hb0 | [Hb0 | []]].
      + exact (I2 b0 Hb0).
      + subst b0. exists qb. exact Hb.
    - intros en q. rewrite put_in. split.
      + intros [[Hi Hne'] | [E1 E2]].
        * destruct (proj1 (I3 en q) Hi) as [b0 [H1 [H2 H3]]].
          exists b0. split; [apply in_or_app; left; exact H1 |]. split; assumption.
        * subst en q. exists b. split; [apply in_or_app; right; left; reflexivity |].
          split; [reflexivity | exact Hb].
      + intros [b0 [H1 [H2 H3]]]. apply in_app_or in H1 as [H1 | [H1 | []]].
        * left. split; [apply (proj2 (I3 en q)); exists b0; repeat split; assumption |].
          intro Hc. apply (Hne b0 H1). rewrite H2. exact Hc.
        * subst b0. right. split; [symmetry; exact H2 |].
          rewrite Hb in H3. injection H3 as H3. symmetry. exact H3.
  Qed.

  Lemma ra1_err : forall src dst ens en a e w,
    RA src dst ens en a e = rd_err w ->
    assoc_lookup AD (att_key en a) (sch_atts dst) = None \/
    exists aen ty, assoc_lookup AD (att_key en a) (sch_atts dst) = Some (aen, ty) /\
      (assoc_lookup ND aen ens = None \/
       exists qb, assoc_lookup ND aen ens = Some qb /\
         exists w', RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_err w').
  Proof.
    intros src dst ens en a e w H. unfold read_att in H.
    destruct (assoc_lookup AD (att_key en a) (sch_atts dst)) as [[aen ty]|] eqn:E1.
    - right. exists aen, ty. split; [reflexivity |].
      destruct (assoc_lookup ND aen ens) as [qb|] eqn:E2.
      + right. exists qb. split; [reflexivity |].
        destruct (RT src (bgens qb) (bsks qb) e (s_ty ty)) as [t|w'] eqn:E3;
          [discriminate |]. exists w'. reflexivity.
      + left. reflexivity.
    - left. reflexivity.
  Qed.

  Lemma ra_err : forall src dst ens en cls acc w,
    RAs src dst ens en cls acc = rd_err w ->
    exists n e w', In (n, e) cls /\ RA src dst ens en n e = rd_err w'.
  Proof.
    intros src dst ens en. induction cls as [|[n0 e0] cls IH]; intros acc w H; simpl in H.
    - discriminate.
    - destruct (RA src dst ens en n0 e0) as [t|w'] eqn:E1.
      + destruct (IH _ _ H) as [n [e [w'' [Hc Hr]]]]. exists n, e, w''.
        split; [right; exact Hc | exact Hr].
      + exists n0, e0, w'. split; [left; reflexivity | exact E1].
  Qed.

  Lemma ra_clauses : forall src dst ens en cls acc acc',
    RAs src dst ens en cls acc = rd_ok acc' ->
    forall n e, In (n, e) cls ->
      exists aen ty qb t,
        assoc_lookup AD (att_key en n) (sch_atts dst) = Some (aen, ty) /\
        assoc_lookup ND aen ens = Some qb /\
        RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_ok t.
  Proof.
    intros src dst ens en. induction cls as [|[n0 e0] cls IH]; intros acc acc' H n e Hin;
      simpl in H.
    - destruct Hin.
    - destruct (RA src dst ens en n0 e0) as [t0|w] eqn:E1; [|discriminate].
      destruct Hin as [Hin | Hin].
      + injection Hin as <- <-.
        destruct (read_att_ok _ _ _ _ _ _ _ E1) as [aen [ty [qb [L1 [L2 L3]]]]].
        exists aen, ty, qb, t0. exact (conj L1 (conj L2 L3)).
      + exact (IH _ _ H n e Hin).
  Qed.

  Lemma pb_ok_run : forall src dst bs P ens atts ens2 atts2,
    NoDup (map rb_en (P ++ bs)) -> Inv src dst P ens ->
    PB src dst bs ens atts = rd_ok (ens2, atts2) ->
    Inv src dst (P ++ bs) ens2 /\
    (forall l1 b l2 n e, bs = l1 ++ b :: l2 -> In (n, rr_term e) (rb_atts b) ->
       exists aen ty qb b' t,
         assoc_lookup AD (att_key (rb_en b) n) (sch_atts dst) = Some (aen, ty) /\
         In b' (P ++ l1 ++ [b]) /\ rb_en b' = aen /\ RB src dst b' = rd_ok qb /\
         RT src (bgens qb) (bsks qb) e (s_ty ty) = rd_ok t).
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros P ens atts ens2 atts2 Hnd Hinv H.
    - simpl in H. injection H as <- <-. rewrite app_nil_r. split; [exact Hinv |].
      intros l1 b l2 n e Heq. destruct l1; discriminate.
    - destruct (pb_cons_inv _ _ _ _ _ _ _ H) as [qb [cls [atts1 [E1 [E2 [E3 E4]]]]]].
      assert (Hinv1 := inv_step _ _ _ _ _ _ _ Hinv Hnd E1).
      assert (Hnd1 : NoDup (map rb_en ((P ++ [b]) ++ bs))) by (rewrite <- app_assoc; exact Hnd).
      destruct (IH _ _ _ _ _ Hnd1 Hinv1 E4) as [J1 J2].
      rewrite <- app_assoc in J1. simpl in J1.
      split; [exact J1 |].
      intros l1 b2 l2 n e Heq Hc. destruct l1 as [|x l1].
      + simpl in Heq. injection Heq as <- <-.
        apply (plain_atts_in _ _ E2) in Hc.
        destruct (dedup_cover _ (att_clause_eqb Name ND) (att_clause_eqb_refl ND) cls (n, e) Hc)
          as [y [Hy Hq]].
        apply att_clause_eqb_iff in Hq. subst y.
        destruct (ra_clauses _ _ _ _ _ _ _ E3 n e Hy) as [aen [ty [qb' [t [L1 [L2 L3]]]]]].
        destruct Hinv1 as [_ [_ I3]].
        destruct (proj1 (I3 aen qb') (lookup_in _ _ ND _ _ _ L2)) as [b' [H1 [H2 H3]]].
        exists aen, ty, qb', b', t. simpl.
        exact (conj L1 (conj H1 (conj H2 (conj H3 L3)))).
      + simpl in Heq. injection Heq as <- Heq'.
        destruct (J2 l1 b2 l2 n e Heq' Hc) as [aen [ty [qb' [b' [t [L1 [L2 [L3 [L4 L5]]]]]]]]].
        exists aen, ty, qb', b', t.
        assert (Ee : (P ++ [b]) ++ l1 ++ [b2] = P ++ (b :: l1) ++ [b2])
          by (rewrite <- app_assoc; reflexivity).
        rewrite Ee in L2.
        exact (conj L1 (conj L2 (conj L3 (conj L4 L5)))).
  Qed.

  Definition CCond (src dst : schema Name Name Name Sym Fk Att Obj)
      (P bs : list (raw_block Name)) : Prop :=
    exists l1 b l2 n e,
      bs = l1 ++ b :: l2 /\ In (n, rr_term e) (rb_atts b) /\
      match assoc_lookup AD (att_key (rb_en b) n) (sch_atts dst) with
      | None => True
      | Some (aen, ty) =>
          (forall b', In b' (P ++ l1 ++ [b]) -> rb_en b' <> aen) \/
          (exists b' qb' why,
             In b' (P ++ l1 ++ [b]) /\ rb_en b' = aen /\
             RB src dst b' = rd_ok qb' /\
             RT src (bgens qb') (bsks qb') e (s_ty ty) = rd_err why)
      end.

  Lemma pb_err_run : forall src dst bs P ens atts why,
    NoDup (map rb_en (P ++ bs)) -> Inv src dst P ens ->
    PB src dst bs ens atts = rd_err why ->
    (exists b why', In b bs /\ RB src dst b = rd_err why') \/
    (exists b, In b bs /\ block_has_agg Name b = true) \/
    CCond src dst P bs.
  Proof.
    intros src dst. induction bs as [|b bs IH]; intros P ens atts why Hnd Hinv H.
    - simpl in H. discriminate.
    - simpl in H.
      destruct (RB src dst b) as [qb|w] eqn:E1.
      2: { left. exists b, w. split; [left; reflexivity | exact E1]. }
      destruct (plain_atts Name (rb_atts b)) as [cls|] eqn:E2.
      2: { right. left. exists b. split; [left; reflexivity |].
           unfold block_has_agg. exact (plain_none _ E2). }
      assert (Hinv1 := inv_step _ _ _ _ _ _ _ Hinv Hnd E1).
      destruct (RAs src dst (put ND (rb_en b) qb ens) (rb_en b)
                  (dedup (att_clause_eqb Name ND) cls) atts) as [atts1|w] eqn:E3.
      + assert (Hnd1 : NoDup (map rb_en ((P ++ [b]) ++ bs))) by (rewrite <- app_assoc; exact Hnd).
        destruct (IH _ _ _ _ Hnd1 Hinv1 H) as [[b2 [w2 [Hb2 Hr2]]] | [[b2 [Hb2 Ha2]] | Hc]].
        * left. exists b2, w2. split; [right; exact Hb2 | exact Hr2].
        * right. left. exists b2. split; [right; exact Hb2 | exact Ha2].
        * right. right. destruct Hc as (l1 & b2 & l2 & n & e & Heq & Hc & Hm).
          exists (b :: l1), b2, l2, n, e. split; [rewrite Heq; reflexivity |]. split; [exact Hc |].
          assert (Ee : (P ++ [b]) ++ l1 ++ [b2] = P ++ (b :: l1) ++ [b2])
            by (rewrite <- app_assoc; reflexivity).
          revert Hm. rewrite Ee.
          destruct (assoc_lookup AD (att_key (rb_en b2) n) (sch_atts dst)) as [[aen ty]|];
            [|intros _; exact I].
          intro Hm. exact Hm.
      + destruct (ra_err _ _ _ _ _ _ _ E3) as (n & e & w' & Hc & Hr).
        right. right. exists [], b, bs, n, e. split; [reflexivity |].
        apply dedup_sub in Hc. apply (plain_atts_in _ _ E2) in Hc. split; [exact Hc |].
        destruct Hinv1 as [I1 [I2 I3]].
        destruct (ra1_err _ _ _ _ _ _ _ Hr) as [Hn | (aen & ty & Hl & Hk)].
        * rewrite Hn. exact I.
        * rewrite Hl. destruct Hk as [Hk | (qb' & Hq & w2 & Hrt)].
          -- left. intros b' Hb' Heq. destruct (I2 b' Hb') as [q Hq].
             assert (Hin : In (aen, q) (put ND (rb_en b) qb ens)).
             { apply (proj2 (I3 aen q)). exists b'. split; [exact Hb' |]. split; assumption. }
             rewrite (lookup_of_in _ _ ND _ _ _ I1 Hin) in Hk. discriminate.
          -- right. destruct (proj1 (I3 aen qb') (lookup_in _ _ ND _ _ _ Hq)) as (b' & H1 & H2 & H3).
             exists b', qb', w2. exact (conj H1 (conj H2 (conj H3 Hrt))).
  Qed.

  Local Abbreviation RFB := (read_fk_body Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation RFC := (read_fk_clauses Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).
  Local Abbreviation PF := (pass_fks Name Sym Fk Att Obj ND SD FD AD OD
    sym_name fk_key att_key parse).

  Definition FkFail (src dst : schema Name Name Name Sym Fk Att Obj)
      (ens : list (Name * q_block Name Name Name Sym Fk Att Obj))
      (k : Fk) (v : Name) (e : raw Name) : Prop :=
    match assoc_lookup FD k (sch_fks dst) with
    | None => True
    | Some (fsrc, ftgt) =>
        assoc_lookup ND ftgt ens = None \/
        exists qt, assoc_lookup ND ftgt ens = Some qt /\
          match assoc_lookup ND v (qb_from qt) with
          | None => True
          | Some vs =>
              assoc_lookup ND fsrc ens = None \/
              exists qs, assoc_lookup ND fsrc ens = Some qs /\
                exists w, RT src (bgens qs) (bsks qs) e
                  (match vs with inl en => s_en en | inr ty => s_ty ty end) = rd_err w
          end
    end.

  Lemma rfb_err : forall src dst ens k body gs ks w,
    RFB src dst ens k body gs ks = rd_err w ->
    exists v e, In (v, e) body /\ FkFail src dst ens k v e.
  Proof.
    intros src dst ens k. induction body as [|[v0 e0] body IH]; intros gs ks w H; simpl in H.
    - discriminate.
    - destruct (assoc_lookup FD k (sch_fks dst)) as [[fsrc ftgt]|] eqn:E1.
      2: { exists v0, e0. split; [left; reflexivity |]. unfold FkFail; rewrite E1. exact I. }
      destruct (assoc_lookup ND ftgt ens) as [tb|] eqn:E2.
      2: { exists v0, e0. split; [left; reflexivity |]. unfold FkFail; rewrite E1. left. exact E2. }
      destruct (assoc_lookup ND v0 (qb_from tb)) as [vs|] eqn:E3.
      2: { exists v0, e0. split; [left; reflexivity |]. unfold FkFail; rewrite E1. right. exists tb.
           split; [exact E2 |]. rewrite E3. exact I. }
      destruct (assoc_lookup ND fsrc ens) as [sb|] eqn:E4.
      2: { exists v0, e0. split; [left; reflexivity |]. unfold FkFail; rewrite E1. right. exists tb.
           split; [exact E2 |]. rewrite E3. left. exact E4. }
      destruct (RT src (bgens sb) (bsks sb) e0
          (match vs with inl en => s_en en | inr ty => s_ty ty end)) as [t|w'] eqn:E5.
      + destruct (has_type_type Name Sym Fk Att Obj t) as [[|]|] eqn:E6.
        * destruct (IH _ _ _ H) as (v & e & Hin & Hf). exists v, e. split; [right; exact Hin |].
          exact Hf.
        * destruct (IH _ _ _ H) as (v & e & Hin & Hf). exists v, e. split; [right; exact Hin |].
          exact Hf.
        * exfalso. pose proof (rt_ht _ _ _ _ _ _ E5) as Hh. rewrite E6 in Hh. discriminate.
      + exists v0, e0. split; [left; reflexivity |]. unfold FkFail; rewrite E1. right. exists tb.
        split; [exact E2 |]. rewrite E3. right. exists sb. split; [exact E4 |].
        exists w'. exact E5.
  Qed.

  Lemma rfb_entry_ok : forall src dst ens k body gs ks r,
    RFB src dst ens k body gs ks = rd_ok r ->
    forall v e, In (v, e) body ->
      exists fsrc ftgt qt vs qs t,
        assoc_lookup FD k (sch_fks dst) = Some (fsrc, ftgt) /\
        assoc_lookup ND ftgt ens = Some qt /\
        assoc_lookup ND v (qb_from qt) = Some vs /\
        assoc_lookup ND fsrc ens = Some qs /\
        RT src (bgens qs) (bsks qs) e
          (match vs with inl en => s_en en | inr ty => s_ty ty end) = rd_ok t.
  Proof.
    intros src dst ens k. induction body as [|[v0 e0] body IH]; intros gs ks r H v e Hin.
    - destruct Hin.
    - destruct (rfb_cons_inv _ _ _ _ _ _ _ _ _ _ H)
        as (fsrc & ftgt & tb & vs & sb & t & L1 & L2 & L3 & L4 & L5 & [[Ht Hr] | [Ht Hr]]);
        destruct Hin as [Hin | Hin].
      + injection Hin as <- <-. exists fsrc, ftgt, tb, vs, sb, t. exact (conj L1 (conj L2 (conj L3 (conj L4 L5)))).
      + exact (IH _ _ _ Hr v e Hin).
      + injection Hin as <- <-. exists fsrc, ftgt, tb, vs, sb, t. exact (conj L1 (conj L2 (conj L3 (conj L4 L5)))).
      + exact (IH _ _ _ Hr v e Hin).
  Qed.

  Lemma rfc_err : forall src dst ens en cls acc w,
    RFC src dst ens en cls acc = rd_err w ->
    exists f body w', In (f, body) cls /\
      RFB src dst ens (fk_key en f) body [] [] = rd_err w'.
  Proof.
    intros src dst ens en. induction cls as [|[f0 body0] cls IH]; intros acc w H; simpl in H.
    - discriminate.
    - destruct (RFB src dst ens (fk_key en f0) body0 [] []) as [[gs ks]|w'] eqn:E1.
      + destruct (IH _ _ H) as (f & body & w'' & Hc & Hr). exists f, body, w''.
        split; [right; exact Hc | exact Hr].
      + exists f0, body0, w'. split; [left; reflexivity | exact E1].
  Qed.

  Lemma rfc_ok_clauses : forall src dst ens en cls acc acc',
    RFC src dst ens en cls acc = rd_ok acc' ->
    forall f body, In (f, body) cls ->
      exists gs ks, RFB src dst ens (fk_key en f) body [] [] = rd_ok (gs, ks).
  Proof.
    intros src dst ens en. induction cls as [|[f0 body0] cls IH]; intros acc acc' H f body Hin;
      simpl in H.
    - destruct Hin.
    - destruct (RFB src dst ens (fk_key en f0) body0 [] []) as [[gs ks]|w'] eqn:E1;
        [|discriminate].
      destruct Hin as [Hin | Hin].
      + injection Hin as <- <-. exists gs, ks. exact E1.
      + exact (IH _ _ H f body Hin).
  Qed.

  Lemma pf_err : forall src dst ens bs acc w,
    PF src dst ens bs acc = rd_err w ->
    exists b f body v e, In b bs /\ In (f, body) (rb_fks b) /\ In (v, e) body /\
      FkFail src dst ens (fk_key (rb_en b) f) v e.
  Proof.
    intros src dst ens. induction bs as [|b bs IH]; intros acc w H; simpl in H.
    - discriminate.
    - destruct (RFC src dst ens (rb_en b) (dedup (fk_clause_eqb Name ND) (rb_fks b)) acc)
        as [acc1|w1] eqn:E1.
      + destruct (IH _ _ H) as (b2 & f & body & v & e & Hb & Hf & Hv & Hff).
        exists b2, f, body, v, e. split; [right; exact Hb |]. exact (conj Hf (conj Hv Hff)).
      + destruct (rfc_err _ _ _ _ _ _ _ E1) as (f & body & w' & Hc & Hr).
        destruct (rfb_err _ _ _ _ _ _ _ _ Hr) as (v & e & Hv & Hff).
        exists b, f, body, v, e. apply dedup_sub in Hc.
        split; [left; reflexivity |]. exact (conj Hc (conj Hv Hff)).
  Qed.

  Lemma pf_ok_clauses : forall src dst ens bs acc fks,
    PF src dst ens bs acc = rd_ok fks ->
    forall b f body, In b bs -> In (f, body) (dedup (fk_clause_eqb Name ND) (rb_fks b)) ->
      exists gs ks, RFB src dst ens (fk_key (rb_en b) f) body [] [] = rd_ok (gs, ks).
  Proof.
    intros src dst ens. induction bs as [|b bs IH]; intros acc fks H b2 f body Hb Hin; simpl in H.
    - destruct Hb.
    - destruct (RFC src dst ens (rb_en b) (dedup (fk_clause_eqb Name ND) (rb_fks b)) acc)
        as [acc1|w1] eqn:E1; [|discriminate].
      destruct Hb as [Hb | Hb].
      + subst b2. exact (rfc_ok_clauses _ _ _ _ _ _ _ E1 f body Hin).
      + exact (IH _ _ H b2 f body Hb Hin).
  Qed.
  Lemma inv_none : forall src dst P ens a,
    Inv src dst P ens -> assoc_lookup ND a ens = None ->
    forall b', In b' P -> rb_en b' <> a.
  Proof.
    intros src dst P ens a [I1 [I2 I3]] Hn b' Hb' Heq.
    destruct (I2 b' Hb') as [q Hq].
    assert (Hin : In (a, q) ens).
    { apply (proj2 (I3 a q)). exists b'. split; [exact Hb' |]. split; assumption. }
    rewrite (lookup_of_in _ _ ND _ _ _ I1 Hin) in Hn. discriminate.
  Qed.

  Lemma inv_some : forall src dst P ens a q,
    Inv src dst P ens -> assoc_lookup ND a ens = Some q ->
    exists b', In b' P /\ rb_en b' = a /\ RB src dst b' = rd_ok q.
  Proof.
    intros src dst P ens a q [I1 [I2 I3]] Hl.
    exact (proj1 (I3 a q) (lookup_in _ _ ND _ _ _ Hl)).
  Qed.

  Lemma ffail_D : forall src dst bs ens k v e,
    Inv src dst bs ens -> FkFail src dst ens k v e ->
    match assoc_lookup FD k (sch_fks dst) with
    | None => True
    | Some (fsrc, ftgt) =>
        (forall b', In b' bs -> rb_en b' <> ftgt) \/
        (exists bt qt, In bt bs /\ rb_en bt = ftgt /\ RB src dst bt = rd_ok qt /\
           match assoc_lookup ND v (qb_from qt) with
           | None => True
           | Some vs =>
               (forall b', In b' bs -> rb_en b' <> fsrc) \/
               (exists bs' qs why, In bs' bs /\ rb_en bs' = fsrc /\
                  RB src dst bs' = rd_ok qs /\
                  RT src (bgens qs) (bsks qs) e
                    (match vs with inl en => s_en en | inr ty => s_ty ty end) = rd_err why)
           end)
    end.
  Proof.
    intros src dst bs ens k v e Hinv H. unfold FkFail in H. revert H.
    destruct (assoc_lookup FD k (sch_fks dst)) as [[fsrc ftgt]|]; [|intros _; exact I].
    intros [H | (qt & Hq & Hm)].
    - left. exact (inv_none _ _ _ _ _ Hinv H).
    - right. destruct (inv_some _ _ _ _ _ _ Hinv Hq) as (bt & H1 & H2 & H3).
      exists bt, qt. split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 |].
      revert Hm. destruct (assoc_lookup ND v (qb_from qt)) as [vs|]; [|intros _; exact I].
      intros [Hm | (qs & Hqs & w & Hrt)].
      + left. exact (inv_none _ _ _ _ _ Hinv Hm).
      + right. destruct (inv_some _ _ _ _ _ _ Hinv Hqs) as (bs' & J1 & J2 & J3).
        exists bs', qs, w. exact (conj J1 (conj J2 (conj J3 Hrt))).
  Qed.
End QueryLemmas4.

Lemma nodup_inj {A B : Type} (f : A -> B) (l : list A) :
  NoDup (map f l) -> forall x y, In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros Hnd x y Hx Hy Hf; simpl in *.
  - destruct Hx.
  - inversion Hnd as [| z zs Hn Hnd']; subst.
    destruct Hx as [Hx | Hx], Hy as [Hy | Hy].
    + subst. reflexivity.
    + subst x. exfalso. apply Hn. rewrite Hf. apply in_map. exact Hy.
    + subst y. exfalso. apply Hn. rewrite <- Hf. apply in_map. exact Hx.
    + exact (IH Hnd' x y Hx Hy Hf).
Qed.

Lemma body_pair_eqb_iff {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : Name * raw Name) : body_pair_eqb Name D p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold body_pair_eqb. simpl.
  rewrite andb_true_iff, (raw_eqb_iff Name D b d).
  destruct (D a c) as [E | N]; simpl.
  - subst c. split.
    + intros [_ H]. subst. reflexivity.
    + intro H. inversion H. subst. split; reflexivity.
  - split.
    + intros [H _]. discriminate.
    + intro H. inversion H. subst. contradiction.
Qed.

Lemma fk_clause_eqb_body {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : Name * list (Name * raw Name)) :
  fk_clause_eqb Name D p q = true -> forall x, In x (snd p) -> In x (snd q).
Proof.
  unfold fk_clause_eqb. intros H x Hx.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. destruct (existsb_exists (body_pair_eqb Name D x) (snd q)) as [Hx2 _].
  destruct (Hx2 (H x Hx)) as [y [Hy Hq]].
  apply body_pair_eqb_iff in Hq. subst y. exact Hy.
Qed.

Definition read_query_refuses_proof : read_query_refuses.
Proof.
  intros Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse allow R.
  cbv zeta. split.
  - intros [err Herr]. unfold read_query in Herr.
    destruct (existsb (block_has_agg Name) (kept_blocks Name ND (rq_blocks R))) eqn:Ea.
    + left. apply existsb_exists in Ea. exact Ea.
    + right. destruct (pass_blocks Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key
        parse (rq_src R) (rq_dst R) (kept_blocks Name ND (rq_blocks R)) [] [])
        as [[ens atts]|why] eqn:Hp.
      * destruct (pass_fks Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse
          (rq_src R) (rq_dst R) ens (kept_blocks Name ND (rq_blocks R)) []) as [fks|w] eqn:Hf;
          [discriminate |].
        destruct (pf_err _ _ _ _ _ _ Hf) as (b & f & body & v & e & Hb & Hf' & Hv & Hff).
        destruct (pb_ok_run _ _ _ [] [] [] ens atts (kb_nodup _) (inv_nil _ _) Hp) as [Hinv _].
        rewrite app_nil_l in Hinv.
        right. right. exists b, f, body, v, e.
        exact (conj Hb (conj Hf' (conj Hv (ffail_D _ _ _ _ _ _ _ Hinv Hff)))).
      * destruct (pb_err_run _ _ _ [] [] [] why (kb_nodup _) (inv_nil _ _) Hp)
          as [B | [A | C]].
        -- left. exact B.
        -- exfalso. destruct A as (b & Hb & Hh).
           assert (Ht : existsb (block_has_agg Name) (kept_blocks Name ND (rq_blocks R)) = true)
             by (apply existsb_exists; exists b; split; assumption).
           rewrite Ea in Ht. discriminate.
        -- right. left. exact C.
  - intro Hcond.
    destruct (read_query Name Sym Fk Att Obj ND SD FD AD OD sym_name fk_key att_key parse
      allow R) as [Q|err] eqn:Hq; [|exists err; reflexivity].
    exfalso.
    assert (Hna : existsb (block_has_agg Name) (kept_blocks Name ND (rq_blocks R)) = false).
    { unfold read_query in Hq.
      destruct (existsb (block_has_agg Name) (kept_blocks Name ND (rq_blocks R))) eqn:E;
        [destruct allow; discriminate | reflexivity]. }
    destruct (rq_inv _ _ _ Hq) as (ens & atts & fks & _ & _ & _ & _ & _ & Hp & Hf).
    destruct (pb_ok_run _ _ _ [] [] [] ens atts (kb_nodup _) (inv_nil _ _) Hp) as [Hinv Hcl].
    rewrite app_nil_l in Hinv.
    assert (Hinv' := Hinv). destruct Hinv' as [I1 [I2 I3]].
    destruct Hcond as [A | [B | [C | D]]].
    + destruct A as (b & Hb & Hh).
      assert (Ht : existsb (block_has_agg Name) (kept_blocks Name ND (rq_blocks R)) = true)
        by (apply existsb_exists; exists b; split; assumption).
      rewrite Hna in Ht. discriminate.
    + destruct B as (b & why & Hb & Hr). destruct (I2 b Hb) as [q Hq']. rewrite Hq' in Hr. discriminate.
    + destruct C as (l1 & b & l2 & n & e & Heq & Hc & Hm).
      destruct (Hcl l1 b l2 n e Heq Hc) as (aen & ty & qb & b' & t & L1 & L2 & L3 & L4 & L5).
      rewrite L1 in Hm.
      assert (Hsub : forall x, In x (l1 ++ [b]) -> In x (kept_blocks Name ND (rq_blocks R))).
      { intros x Hx. rewrite Heq. apply in_app_or in Hx as [Hx | [Hx | []]];
          apply in_or_app; [left; exact Hx | right; left; exact Hx]. }
      destruct Hm as [Hm | (b'' & qb'' & why & J1 & J2 & J3 & J4)].
      * exact (Hm b' L2 L3).
      * assert (Hbb : b'' = b').
        { apply (nodup_inj rb_en _ (kb_nodup (rq_blocks R)) b'' b' (Hsub _ J1) (Hsub _ L2)).
          rewrite J2, L3. reflexivity. }
        subst b''. rewrite L4 in J3. injection J3 as J3. subst qb''.
        rewrite L5 in J4. discriminate.
    + destruct D as (b & f & body & v & e & Hb & Hf' & Hv & Hm).
      destruct (dedup_cover _ (fk_clause_eqb Name ND) (fk_clause_eqb_refl ND) (rb_fks b) (f, body) Hf')
        as [[f' body'] [Hy Hq2]].
      pose proof (fk_clause_eqb_fst ND _ _ Hq2) as Hfst. simpl in Hfst. subst f'.
      pose proof (fk_clause_eqb_body ND _ _ Hq2 (v, e) Hv) as Hv'. simpl in Hv'.
      destruct (pf_ok_clauses _ _ _ _ _ _ Hf b f body' Hb Hy) as (gs & ks & Hr).
      destruct (rfb_entry_ok _ _ _ _ _ _ _ _ Hr v e Hv')
        as (fsrc & ftgt & qt & vs & qs & t & L1 & L2 & L3 & L4 & L5).
      rewrite L1 in Hm.
      destruct (inv_some _ _ _ _ _ _ Hinv L2) as (b0 & K1 & K2 & K3).
      destruct Hm as [Hm | (bt & qt' & J1 & J2 & J3 & J4)].
      * exact (Hm b0 K1 K2).
      * assert (Hbb : bt = b0).
        { apply (nodup_inj rb_en _ (kb_nodup (rq_blocks R)) bt b0 J1 K1).
          rewrite J2, K2. reflexivity. }
        subst bt. rewrite K3 in J3. injection J3 as J3. subst qt'.
        rewrite L3 in J4.
        destruct (inv_some _ _ _ _ _ _ Hinv L4) as (b1 & M1 & M2 & M3).
        destruct J4 as [J4 | (bs' & qs' & why & N1 & N2 & N3 & N4)].
        -- exact (J4 b1 M1 M2).
        -- assert (Hb2 : bs' = b1).
           { apply (nodup_inj rb_en _ (kb_nodup (rq_blocks R)) bs' b1 N1 M1).
             rewrite N2, M2. reflexivity. }
           subst bs'. rewrite M3 in N3. injection N3 as N3. subst qs'.
           rewrite L5 in N4. discriminate.
Qed.
