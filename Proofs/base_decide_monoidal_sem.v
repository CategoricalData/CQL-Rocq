(* Helper for piece base-decide-monoidal: the meaning of the
   words. Part 1: an induction principle for terms, inversion of kb_sort,
   the closure of mn_inhabited. Part 2 (direction "not equal"): every
   provable equation becomes a conversion of the raw rules. Part 3
   (direction "equal"): every rule the completion builds is valid in a
   semantics of words as partial maps on terms. *)

From Stdlib Require Import List PeanoNat Lia Arith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_monoidal.
From CqlCoq Require Import Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_monoidal_srs Proofs.base_decide_monoidal_rw.
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Sem.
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
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation letter := (mletter Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation word := (list letter).
  Local Abbreviation rule := (word * word)%type.
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.

  Local Abbreviation lookup := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb := (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation seqb := (srt_eqb Tyd End).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation clookup := (ctx_lookup V Ty En Vd).

  (* ---------------------------------------------------------------- *)
  (* Part 1.                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma seqb_true : forall a b : srt, seqb a b = true <-> a = b.
  Proof.
    intros [a|a] [b|b]; cbn; try (destruct (Tyd a b)); try (destruct (End a b));
      split; intro H; congruence.
  Qed.

  Lemma seqb_refl : forall a : srt, seqb a a = true.
  Proof. intro a. apply seqb_true. reflexivity. Qed.

  Lemma heqb_true' : forall h g : hd, heqb h g = true <-> h = g.
  Proof.
    intros h g; destruct h; destruct g; cbn;
    repeat match goal with
           | |- context [if ?d ?a ?b then _ else _] => destruct (d a b)
           end; split; intro H; congruence.
  Qed.

  Lemma lookup_in : forall h (l : list sym_entry) e, lookup h l = Some e -> In (h, e) l.
  Proof.
    intros h l e. induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct (heqb h h') eqn:E.
    - intro H. injection H as <-. apply heqb_true' in E. subst. left. reflexivity.
    - intro H. right. exact (IH H).
  Qed.

  Definition term_ind' (P : tm -> Prop)
      (Hv : forall x, P (t_var x))
      (Hs : forall f args, Forall P args -> P (t_sym f args))
      (Ha : forall a u, P u -> P (t_att a u))
      (Hf : forall k u, P u -> P (t_fk k u))
      (Hg : forall g, P (t_gen g))
      (Hk : forall s, P (t_sk s))
      (Ho : forall o ty, P (t_obj o ty)) : forall t, P t :=
    fix go (t : tm) : P t :=
      match t with
      | t_var x => Hv x
      | t_sym f args =>
          Hs f args ((fix gol (l : list tm) : Forall P l :=
                        match l with
                        | [] => Forall_nil P
                        | u :: l' => Forall_cons u (go u) (gol l')
                        end) args)
      | t_att a u => Ha a u (go u)
      | t_fk k u => Hf k u (go u)
      | t_gen g => Hg g
      | t_sk s => Hk s
      | t_obj o ty => Ho o ty
      end.

  (* Inversion of kb_sort. *)
  Lemma ksort_sym_inv : forall syms c f (args : list tm) s,
    ksort syms c (t_sym f args) = Some s ->
    exists ss, lookup (h_sym f) syms = Some (ss, s) /\
      Forall2 (fun u s' => ksort syms c u = Some s') args ss.
  Proof.
    intros syms c f args s H. cbn in H.
    destruct (lookup (h_sym f) syms) as [[ss r]|]; [|discriminate].
    exists ss. revert ss H. induction args as [|u args IH]; intros [|s0 ss] H.
    - injection H as <-. split; [reflexivity| constructor].
    - discriminate.
    - discriminate.
    - destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
      destruct (seqb s0 s') eqn:Es; [|discriminate]. cbn in H.
      apply seqb_true in Es. subst s'.
      destruct (IH ss H) as [H1 H2]. split; [congruence|]. constructor; assumption.
  Qed.

  Lemma ksort_sym_intro : forall syms c f (args : list tm) ss s,
    lookup (h_sym f) syms = Some (ss, s) ->
    Forall2 (fun u s' => ksort syms c u = Some s') args ss ->
    ksort syms c (t_sym f args) = Some s.
  Proof.
    intros syms c f args ss s E H. cbn. rewrite E. clear E.
    induction H as [|u s0 args ss Hu H IH]; [reflexivity|].
    rewrite Hu, seqb_refl. exact IH.
  Qed.

  Lemma ksort_att_inv : forall syms c a (u : tm) s,
    ksort syms c (t_att a u) = Some s ->
    exists s1, lookup (h_att a) syms = Some ([s1], s) /\ ksort syms c u = Some s1.
  Proof.
    intros syms c a u s H. cbn in H.
    destruct (lookup (h_att a) syms) as [[[|s1 [|s2 ss]] r]|]; try discriminate.
    destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
    destruct (seqb s1 s') eqn:Es; [|discriminate]. injection H as <-.
    apply seqb_true in Es. subst. exists s'. split; reflexivity.
  Qed.

  Lemma ksort_fk_inv : forall syms c k (u : tm) s,
    ksort syms c (t_fk k u) = Some s ->
    exists s1, lookup (h_fk k) syms = Some ([s1], s) /\ ksort syms c u = Some s1.
  Proof.
    intros syms c k u s H. cbn in H.
    destruct (lookup (h_fk k) syms) as [[[|s1 [|s2 ss]] r]|]; try discriminate.
    destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
    destruct (seqb s1 s') eqn:Es; [|discriminate]. injection H as <-.
    apply seqb_true in Es. subst. exists s'. split; reflexivity.
  Qed.

  Lemma ksort_gen_inv : forall syms c g s,
    ksort syms c (t_gen g : tm) = Some s -> lookup (h_gen g) syms = Some ([], s).
  Proof.
    intros syms c g s H. cbn in H.
    destruct (lookup (h_gen g) syms) as [[[|s1 ss] r]|]; try discriminate.
    injection H as <-. reflexivity.
  Qed.

  Lemma ksort_sk_inv : forall syms c k s,
    ksort syms c (t_sk k : tm) = Some s -> lookup (h_sk k) syms = Some ([], s).
  Proof.
    intros syms c k s H. cbn in H.
    destruct (lookup (h_sk k) syms) as [[[|s1 ss] r]|]; try discriminate.
    injection H as <-. reflexivity.
  Qed.

  Lemma ksort_obj_inv : forall syms c o ty s,
    ksort syms c (t_obj o ty : tm) = Some s -> lookup (h_obj o ty) syms = Some ([], s).
  Proof.
    intros syms c o ty s H. cbn in H.
    destruct (lookup (h_obj o ty) syms) as [[[|s1 ss] r]|]; try discriminate.
    injection H as <-. reflexivity.
  Qed.

  Lemma clookup_one : forall (c : ctx) x s, length c <= 1 -> clookup x c = Some s ->
    exists y, c = [(y, s)] /\ x = y.
  Proof.
    intros [|[y s0] [|p c]] x s Hl H; cbn in *; try lia; [discriminate|].
    destruct (Vd x y) as [->|]; [|discriminate]. injection H as <-. exists y. auto.
  Qed.

  Local Abbreviation smem := (mn_srt_mem Ty En Tyd End).
  Local Abbreviation mlookup := (mn_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation istep := (mn_inhabited_step Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation iiter := (mn_inhabited_iter Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation inhab := (mn_inhabited V Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma smem_in : forall s l, smem s l = true <-> In s l.
  Proof.
    intros s l. unfold mn_srt_mem, mn_srt_eqb. rewrite existsb_exists. split.
    - intros [x [Hx E]]. apply seqb_true in E. subst. exact Hx.
    - intro H. exists s. split; [exact H| apply seqb_refl].
  Qed.

  Definition srt_dec : forall a b : srt, {a = b} + {a <> b}.
  Proof. decide equality. Defined.

  Definition list_eq_dec_srt := list_eq_dec srt_dec.

  Lemma filter_le {A : Type} : forall (p q : A -> bool) l,
    (forall x, In x l -> p x = true -> q x = true) ->
    length (filter p l) <= length (filter q l).
  Proof.
    intros p q l. induction l as [|a l IH]; intro H; cbn; [lia|].
    assert (IH' : length (filter p l) <= length (filter q l))
      by (apply IH; intros x Hx; apply H; right; exact Hx).
    destruct (p a) eqn:Ep; [rewrite (H a (or_introl eq_refl) Ep); cbn; lia|].
    destruct (q a); cbn; lia.
  Qed.

  Lemma filter_lt {A : Type} : forall (p q : A -> bool) l,
    (forall x, In x l -> p x = true -> q x = true) ->
    (exists x, In x l /\ p x = false /\ q x = true) ->
    length (filter p l) < length (filter q l).
  Proof.
    intros p q l. induction l as [|a l IH]; intros H [x [Hx [E1 E2]]]; [destruct Hx|].
    cbn. destruct Hx as [<-|Hx].
    - rewrite E1, E2. cbn.
      assert (length (filter p l) <= length (filter q l))
        by (apply filter_le; intros y Hy; apply H; right; exact Hy). lia.
    - assert (IH' : length (filter p l) < length (filter q l)).
      { apply IH; [intros y Hy; apply H; right; exact Hy| exists x; auto]. }
      destruct (p a) eqn:Ep; [rewrite (H a (or_introl eq_refl) Ep); cbn; lia|].
      destruct (q a); cbn; lia.
  Qed.

  Lemma filter_len {A : Type} : forall (p : A -> bool) l, length (filter p l) <= length l.
  Proof. intros p l. induction l as [|a l IH]; cbn; [lia|]. destruct (p a); cbn; lia. Qed.

  Section Inh.
    Variable syms : list sym_entry.

    Definition ig (acc : list srt) (e : sym_entry) : list srt :=
      match mlookup (fst e) syms with
      | Some (ss, r) =>
          if forallb (fun s => smem s acc) ss && negb (smem r acc)
          then acc ++ [r] else acc
      | None => acc
      end.

    Lemma istep_fold : forall acc, istep syms acc = fold_left ig syms acc.
    Proof. reflexivity. Qed.

    Lemma ig_ext : forall acc e, exists x, ig acc e = acc ++ x.
    Proof.
      intros acc e. unfold ig. destruct (mlookup (fst e) syms) as [[ss r]|].
      - destruct (_ && _); [exists [r]; reflexivity| exists []; rewrite app_nil_r; reflexivity].
      - exists []; rewrite app_nil_r; reflexivity.
    Qed.

    Lemma fold_ext : forall es acc, exists x, fold_left ig es acc = acc ++ x.
    Proof.
      induction es as [|e es IH]; intro acc; cbn; [exists []; rewrite app_nil_r; reflexivity|].
      destruct (ig_ext acc e) as [x1 E1]. destruct (IH (ig acc e)) as [x2 E2].
      exists (x1 ++ x2). rewrite E2, E1, app_assoc. reflexivity.
    Qed.

    Lemma fold_fix : forall es acc, fold_left ig es acc = acc ->
      forall e ss r, In e es -> mlookup (fst e) syms = Some (ss, r) ->
      (forall s, In s ss -> In s acc) -> In r acc.
    Proof.
      induction es as [|e0 es IH]; intros acc H e ss r Hin E Hss; [destruct Hin|].
      cbn in H.
      destruct (ig_ext acc e0) as [x1 E1]. destruct (fold_ext es (ig acc e0)) as [x2 E2].
      assert (Hx : x1 = []).
      { rewrite E2, E1 in H. apply (f_equal (@length _)) in H. rewrite !length_app in H.
        destruct x1; [reflexivity| cbn in H; lia]. }
      subst x1. rewrite app_nil_r in E1. rewrite E1 in H.
      destruct Hin as [<-|Hin]; [|exact (IH acc H e ss r Hin E Hss)].
      unfold ig in E1. rewrite E in E1.
      destruct (forallb (fun s => smem s acc) ss && negb (smem r acc)) eqn:C.
      - apply (f_equal (@length _)) in E1. rewrite length_app in E1. cbn in E1. lia.
      - assert (Hf : forallb (fun s => smem s acc) ss = true).
        { apply forallb_forall. intros s Hs. apply smem_in. apply Hss. exact Hs. }
        rewrite Hf in C. cbn in C. apply negb_false_iff in C. apply smem_in. exact C.
    Qed.

    Lemma fold_new : forall es acc, fold_left ig es acc <> acc ->
      exists e ss r, In e es /\ mlookup (fst e) syms = Some (ss, r) /\
        smem r acc = false /\ In r (fold_left ig es acc).
    Proof.
      induction es as [|e es IH]; intros acc H; cbn in H; [congruence|].
      destruct (ig_ext acc e) as [x1 E1]. destruct x1 as [|r0 x1].
      - rewrite app_nil_r in E1. rewrite E1 in H.
        destruct (IH acc H) as [e' [ss [r [H1 [H2 [H3 H4]]]]]].
        exists e', ss, r. split; [right; exact H1|]. cbn. rewrite E1. auto.
      - unfold ig in E1. destruct (mlookup (fst e) syms) as [[ss r]|] eqn:L.
        + destruct (forallb (fun s => smem s acc) ss && negb (smem r acc)) eqn:C.
          * assert (Eg : ig acc e = acc ++ [r]) by (unfold ig; rewrite L, C; reflexivity).
            exists e, ss, r. split; [left; reflexivity|]. split; [exact L|].
            apply andb_true_iff in C as [_ C]. apply negb_true_iff in C. split; [exact C|].
            cbn. rewrite Eg. destruct (fold_ext es (acc ++ [r])) as [x Ex]. rewrite Ex.
            apply in_or_app. left. apply in_or_app. right. left. reflexivity.
          * apply (f_equal (@length _)) in E1. rewrite length_app in E1. cbn in E1. lia.
        + apply (f_equal (@length _)) in E1. rewrite length_app in E1. cbn in E1. lia.
    Qed.
    Definition cnt (acc : list srt) : nat :=
      length (filter (fun e => match mlookup (fst e) syms with
                               | Some (_, r) => smem r acc
                               | None => false end) syms).

    Lemma cnt_step : forall acc, istep syms acc <> acc -> cnt acc < cnt (istep syms acc).
    Proof.
      intros acc H. rewrite istep_fold in *. unfold cnt.
      destruct (fold_ext syms acc) as [x Ex].
      destruct (fold_new syms acc H) as [e [ss [r [H1 [H2 [H3 H4]]]]]].
      apply filter_lt.
      - intros e' _. destruct (mlookup (fst e') syms) as [[ss' r']|]; [|auto].
        rewrite !smem_in, Ex. intro K. apply in_or_app. left. exact K.
      - exists e. split; [exact H1|]. rewrite H2. split; [exact H3|]. apply smem_in. exact H4.
    Qed.

    Lemma iter_S : forall n acc, iiter (Datatypes.S n) syms acc = istep syms (iiter n syms acc).
    Proof.
      induction n as [|n IH]; intro acc; [reflexivity|].
      change (iiter (Datatypes.S (Datatypes.S n)) syms acc)
        with (iiter (Datatypes.S n) syms (istep syms acc)).
      rewrite IH. reflexivity.
    Qed.

    Lemma iter_fix_or : forall n acc,
      istep syms (iiter n syms acc) = iiter n syms acc \/ n <= cnt (iiter n syms acc).
    Proof.
      induction n as [|n IH]; intro acc; [right; lia|].
      rewrite iter_S.
      destruct (IH acc) as [H|H].
      - left. rewrite H. exact H.
      - destruct (list_eq_dec_srt (istep syms (iiter n syms acc)) (iiter n syms acc)) as [E|E].
        + left. rewrite E. exact E.
        + right. pose proof (cnt_step _ E). lia.
    Qed.

    Lemma iter_closed : forall acc,
      istep syms (iiter (Datatypes.S (length syms)) syms acc) = iiter (Datatypes.S (length syms)) syms acc.
    Proof.
      intro acc. destruct (iter_fix_or (Datatypes.S (length syms)) acc) as [H|H]; [exact H|].
      unfold cnt in H. pose proof (filter_len (fun e => match mlookup (fst e) syms with
                               | Some (_, r) => smem r (iiter (Datatypes.S (length syms)) syms acc)
                               | None => false end) syms). lia.
    Qed.

    Lemma iter_ext : forall n acc, exists x, iiter n syms acc = acc ++ x.
    Proof.
      induction n as [|n IH]; intro acc; [exists []; rewrite app_nil_r; reflexivity|].
      change (iiter (Datatypes.S n) syms acc) with (iiter n syms (istep syms acc)).
      destruct (IH (istep syms acc)) as [x2 E2]. rewrite E2, istep_fold.
      destruct (fold_ext syms acc) as [x1 E1]. rewrite E1. exists (x1 ++ x2).
      rewrite app_assoc. reflexivity.
    Qed.

    Lemma iter_closure : forall acc e ss r, In e syms -> mlookup (fst e) syms = Some (ss, r) ->
      (forall s, In s ss -> In s (iiter (Datatypes.S (length syms)) syms acc)) ->
      In r (iiter (Datatypes.S (length syms)) syms acc).
    Proof.
      intros acc e ss r H1 H2 H3. pose proof (iter_closed acc) as H. rewrite istep_fold in H.
      exact (fold_fix syms _ H e ss r H1 H2 H3).
    Qed.

    Lemma ig_inv : forall (P : srt -> Prop) acc e,
      (forall s, In s acc -> P s) ->
      (forall ss r, mlookup (fst e) syms = Some (ss, r) -> (forall s, In s ss -> P s) -> P r) ->
      forall s, In s (ig acc e) -> P s.
    Proof.
      intros P acc e H1 H2 s Hs. unfold ig in Hs.
      destruct (mlookup (fst e) syms) as [[ss r]|] eqn:L; [|exact (H1 s Hs)].
      destruct (forallb (fun s => smem s acc) ss && negb (smem r acc)) eqn:C; [|exact (H1 s Hs)].
      apply in_app_or in Hs as [Hs|[<-|[]]]; [exact (H1 s Hs)|].
      apply (H2 ss r eq_refl). intros s0 Hs0. apply H1.
      apply andb_true_iff in C as [C _]. rewrite forallb_forall in C. apply smem_in. exact (C s0 Hs0).
    Qed.

    Lemma fold_inv : forall (P : srt -> Prop),
      (forall (e : sym_entry) ss r, mlookup (fst e) syms = Some (ss, r) -> (forall s, In s ss -> P s) -> P r) ->
      forall es acc, (forall s, In s acc -> P s) -> forall s, In s (fold_left ig es acc) -> P s.
    Proof.
      intros P HP es. induction es as [|e es IH]; intros acc H; cbn; [exact H|].
      apply IH. apply ig_inv; [exact H| apply HP].
    Qed.

    Lemma iter_inv : forall (P : srt -> Prop),
      (forall (e : sym_entry) ss r, mlookup (fst e) syms = Some (ss, r) -> (forall s, In s ss -> P s) -> P r) ->
      forall n acc, (forall s, In s acc -> P s) -> forall s, In s (iiter n syms acc) -> P s.
    Proof.
      intros P HP n. induction n as [|n IH]; intros acc H; [exact H|].
      change (iiter (Datatypes.S n) syms acc) with (iiter n syms (istep syms acc)).
      apply IH. rewrite istep_fold. apply fold_inv; assumption.
    Qed.

  End Inh.

  Lemma forall2_in {A B : Type} : forall (P : A -> Prop) (Rl : A -> B -> Prop) (Q : B -> Prop) xs ys,
    Forall P xs -> Forall2 Rl xs ys -> (forall x y, P x -> Rl x y -> Q y) -> forall y, In y ys -> Q y.
  Proof.
    intros P Rl Q xs ys H1 H2 H3. induction H2 as [|x y xs ys Hr H2 IH]; intros y0 Hy; [destruct Hy|].
    inversion H1 as [|x0 xs0 Hx H1']; subst.
    destruct Hy as [<-|Hy]; [exact (H3 x y Hx Hr)| exact (IH H1' y0 Hy)].
  Qed.

  Lemma inhab_closed : forall syms (c : ctx) (t : tm) s, length c <= 1 ->
    ksort syms c t = Some s -> In s (inhab syms c).
  Proof.
    intros syms c t s Hc. revert s.
    induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros s H.
    - destruct (clookup_one c x s Hc H) as [y [-> _]].
      unfold mn_inhabited. destruct (iter_ext syms (Datatypes.S (length syms)) [s]) as [z Ez].
      rewrite Ez. left. reflexivity.
    - destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [E F2]].
      apply (iter_closure syms _ (h_sym f, (ss, s)) ss s (lookup_in _ _ _ E) E).
      apply (forall2_in _ _ _ _ _ IH F2). intros u s' Hu Hs. exact (Hu s' Hs).
    - destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [E Hu]].
      apply (iter_closure syms _ (h_att a, ([s1], s)) [s1] s (lookup_in _ _ _ E) E).
      intros s' [<-|[]]. exact (IH s1 Hu).
    - destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [E Hu]].
      apply (iter_closure syms _ (h_fk k, ([s1], s)) [s1] s (lookup_in _ _ _ E) E).
      intros s' [<-|[]]. exact (IH s1 Hu).
    - pose proof (ksort_gen_inv _ _ _ _ H) as E.
      apply (iter_closure syms _ (h_gen g, ([], s)) [] s (lookup_in _ _ _ E) E). intros _ [].
    - pose proof (ksort_sk_inv _ _ _ _ H) as E.
      apply (iter_closure syms _ (h_sk k, ([], s)) [] s (lookup_in _ _ _ E) E). intros _ [].
    - pose proof (ksort_obj_inv _ _ _ _ _ H) as E.
      apply (iter_closure syms _ (h_obj o ty, ([], s)) [] s (lookup_in _ _ _ E) E). intros _ [].
  Qed.

  Definition shp (h : hd) (ss : list srt) : Prop :=
    match h with
    | h_sym _ => True
    | h_att _ | h_fk _ => length ss = 1
    | _ => ss = []
    end.

  Lemma wit_list : forall syms (c : ctx) ss,
    (forall s, In s ss -> exists t : tm, ksort syms c t = Some s) ->
    exists ts, Forall2 (fun t s => ksort syms c t = Some s) ts ss.
  Proof.
    intros syms c ss. induction ss as [|s ss IH]; intro H; [exists []; constructor|].
    destruct (H s (or_introl eq_refl)) as [t Ht].
    destruct IH as [ts Hts]; [intros s' Hs'; apply H; right; exact Hs'|].
    exists (t :: ts). constructor; assumption.
  Qed.

  Lemma inhab_sound : forall syms (c : ctx), length c <= 1 ->
    (forall h ss r, lookup h syms = Some (ss, r) -> shp h ss) ->
    forall s, In s (inhab syms c) -> exists t : tm, ksort syms c t = Some s.
  Proof.
    intros syms c Hc Hsh. unfold mn_inhabited. apply iter_inv.
    - intros [h [ss0 r0]] ss r L Hss. cbn [fst] in L. unfold mn_lookup in L.
      pose proof (Hsh _ _ _ L) as Sh.
      destruct (wit_list syms c ss Hss) as [ts Hts].
      destruct h as [f|k|a|g|k|o ty]; cbn in Sh.
      + exists (t_sym f ts). exact (ksort_sym_intro _ _ _ _ _ _ L Hts).
      + destruct ss as [|s1 [|s2 ss]]; cbn in Sh; try discriminate.
        inversion Hts as [|t s1' ts' ss' Ht Hts']; subst. inversion Hts'; subst.
        exists (t_fk k t). cbn. rewrite L, Ht, seqb_refl. reflexivity.
      + destruct ss as [|s1 [|s2 ss]]; cbn in Sh; try discriminate.
        inversion Hts as [|t s1' ts' ss' Ht Hts']; subst. inversion Hts'; subst.
        exists (t_att a t). cbn. rewrite L, Ht, seqb_refl. reflexivity.
      + subst ss. exists (t_gen g). cbn. rewrite L. reflexivity.
      + subst ss. exists (t_sk k). cbn. rewrite L. reflexivity.
      + subst ss. exists (t_obj o ty). cbn. rewrite L. reflexivity.
    - destruct c as [|[y s0] [|p c]]; cbn in Hc; [intros s []| |lia].
      intros s [<-|[]]. exists (t_var y). cbn. destruct (Vd y y); [reflexivity| congruence].
  Qed.

  (* Substitution. *)
  Lemma tsub_sym : forall (sigma : V -> tm) f args,
    tm_subst sigma (t_sym f args) = t_sym f (map (tm_subst sigma) args).
  Proof.
    intros sigma f args. induction args as [|u args IH]; [reflexivity|].
    cbn in *. congruence.
  Qed.

  Lemma tsub_id : forall t : tm, tm_subst t_var t = t.
  Proof.
    induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; try reflexivity.
    - rewrite tsub_sym. f_equal. induction IH as [|u l Hu _ IH']; [reflexivity|].
      cbn. rewrite Hu. f_equal. exact IH'.
    - cbn. rewrite IH. reflexivity.
    - cbn. rewrite IH. reflexivity.
  Qed.

  Lemma tsub_comp : forall (sigma tau : V -> tm) (t : tm),
    tm_subst sigma (tm_subst tau t) = tm_subst (fun x => tm_subst sigma (tau x)) t.
  Proof.
    intros sigma tau t.
    induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; try reflexivity.
    - rewrite !tsub_sym. f_equal. rewrite map_map. induction IH as [|u l Hu _ IH']; [reflexivity|].
      cbn. rewrite Hu. f_equal. exact IH'.
    - cbn. rewrite IH. reflexivity.
    - cbn. rewrite IH. reflexivity.
  Qed.

  Lemma word_some_pre : forall (t : tm) (w : word) (pre : word),
    mn_word_of [] t = Some w -> exists w', mn_word_of pre t = Some w'.
  Proof.
    intros t w pre. revert w.
    induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros w H;
      try (eexists; reflexivity).
    - destruct args as [|u [|u2 args]]; [eexists; reflexivity| |discriminate].
      inversion IH as [|u0 l0 Hu _]; subst. cbn in H.
      destruct (mn_word_of [] u) as [wu|] eqn:E; [|discriminate].
      destruct (Hu wu eq_refl) as [w' Hw']. cbn. rewrite Hw'. eexists; reflexivity.
    - cbn in H. destruct (mn_word_of [] u) as [wu|] eqn:E; [|discriminate].
      destruct (IH wu eq_refl) as [w' Hw']. cbn. rewrite Hw'. eexists; reflexivity.
    - cbn in H. destruct (mn_word_of [] u) as [wu|] eqn:E; [|discriminate].
      destruct (IH wu eq_refl) as [w' Hw']. cbn. rewrite Hw'. eexists; reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Part 2: provable equations are conversions of the raw rules.      *)
  (* ---------------------------------------------------------------- *)

  Section CDir.
    Variable th : theory.
    Variable c : ctx.
    Hypothesis Hc : length c <= 1.
    Hypothesis Hmon : mn_theory_monoidal th = true.

    Local Abbreviation syms := (kb_syms th).
    Local Abbreviation E := (mn_prefix (En := En) c).
    Local Abbreviation raw := (mn_raw_rules V Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End th c).
    Local Abbreviation cv := (conv raw).

    Fixpoint tw (t : tm) : word :=
      match t with
      | t_var _ => []
      | t_sym f [] => E ++ [ml_head (h_sym f)]
      | t_sym f [u] => tw u ++ [ml_head (h_sym f)]
      | t_sym f _ =>
          E ++ match lookup (h_sym f) syms with Some (_, r) => [ml_inh r] | None => [] end
      | t_att a u => tw u ++ [ml_head (h_att a)]
      | t_fk k u => tw u ++ [ml_head (h_fk k)]
      | t_gen g => E ++ [ml_head (h_gen g)]
      | t_sk k => E ++ [ml_head (h_sk k)]
      | t_obj o ty => E ++ [ml_head (h_obj o ty)]
      end.

    Lemma tw_word : forall (t : tm) w, mn_word_of E t = Some w -> tw t = w.
    Proof.
      induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros w H;
        cbn in H; try (injection H as <-; reflexivity).
      - destruct args as [|u [|u2 args]]; [injection H as <-; reflexivity| |discriminate].
        inversion IH as [|u0 l0 Hu _]; subst.
        destruct (mn_word_of E u) as [wu|] eqn:Ew; [|discriminate]. injection H as <-.
        cbn. rewrite (Hu wu eq_refl). reflexivity.
      - destruct (mn_word_of E u) as [wu|] eqn:Ew; [|discriminate]. injection H as <-.
        cbn. rewrite (IH wu eq_refl). reflexivity.
      - destruct (mn_word_of E u) as [wu|] eqn:Ew; [|discriminate]. injection H as <-.
        cbn. rewrite (IH wu eq_refl). reflexivity.
    Qed.

    Lemma cv_eq : forall u v u' v', cv u v -> u' = u -> v' = v -> cv u' v'.
    Proof. intros; subst; assumption. Qed.

    Lemma cv_rule : forall l r x y u v, In (l, r) raw -> u = x ++ l ++ y -> v = x ++ r ++ y -> cv u v.
    Proof. intros l r x y u v H E1 E2. apply cv_step. exact (step_at _ raw l r x y u v H E1 E2). Qed.

    Lemma raw_end1 : In ([ml_end1], []) raw.
    Proof. left. reflexivity. Qed.

    Lemma raw_head0 : forall h r, lookup h syms = Some ([], r) ->
      In ([ml_head h; ml_end r], [ml_end1]) raw.
    Proof.
      intros h r L. right. apply in_or_app. left. apply in_flat_map.
      exists (h, ([], r)). split; [apply lookup_in; exact L|].
      unfold mn_head_rules. cbn [fst]. unfold mn_lookup. rewrite L. left. reflexivity.
    Qed.

    Lemma raw_head1 : forall h s r, lookup h syms = Some ([s], r) ->
      In ([ml_head h; ml_end r], [ml_end s]) raw.
    Proof.
      intros h s r L. right. apply in_or_app. left. apply in_flat_map.
      exists (h, ([s], r)). split; [apply lookup_in; exact L|].
      unfold mn_head_rules. cbn [fst]. unfold mn_lookup. rewrite L. left. reflexivity.
    Qed.

    Lemma raw_inh : forall s, In s (inhab syms c) -> In ([ml_inh s; ml_end s], [ml_end1]) raw.
    Proof.
      intros s H. right. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists s. split; [reflexivity| exact H].
    Qed.

    Lemma raw_eq : forall e p, In e (kb_eqs th) -> In p (mn_eq_rules V Ty En Sym Fk Att Gen Sk Obj e) -> In p raw.
    Proof.
      intros e p H1 H2. right. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists e. auto.
    Qed.

    (* x.h.!_r = x.!_1 = x, for a head h of no argument. *)
    Lemma cv_const : forall h r, lookup h syms = Some ([], r) ->
      cv ((E ++ [ml_head h]) ++ [ml_end r]) E.
    Proof.
      intros h r L. eapply cv_trans.
      - apply (cv_rule _ _ E [] _ _ (raw_head0 h r L)); [lnorm; reflexivity| reflexivity].
      - apply (cv_rule _ _ E [] _ _ raw_end1); [reflexivity| lnorm; reflexivity].
    Qed.

    Lemma cv_unary : forall h s r w, lookup h syms = Some ([s], r) ->
      cv (w ++ [ml_end s]) E -> cv ((w ++ [ml_head h]) ++ [ml_end r]) E.
    Proof.
      intros h s r w L H. eapply cv_trans; [|exact H].
      apply (cv_rule _ _ w [] _ _ (raw_head1 h s r L)); lnorm; reflexivity.
    Qed.

    Lemma absorb : forall (t : tm) s, ksort syms c t = Some s -> cv (tw t ++ [ml_end s]) E.
    Proof.
      induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros s H.
      - destruct (clookup_one c x s Hc H) as [y [-> _]]. apply cv_refl.
      - destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [L F2]].
        destruct args as [|u [|u2 args]].
        + inversion F2; subst. exact (cv_const _ _ L).
        + inversion F2 as [|u0 s1 l0 ss' Hu F2']; subst. inversion F2'; subst.
          inversion IH as [|u0 l0 IHu _]; subst.
          exact (cv_unary _ _ _ _ L (IHu s1 Hu)).
        + cbn [tw]. rewrite L.
          pose proof (inhab_closed syms c _ s Hc H) as Hi.
          eapply cv_trans.
          * apply (cv_rule _ _ E [] _ _ (raw_inh s Hi)); [lnorm; reflexivity| reflexivity].
          * apply (cv_rule _ _ E [] _ _ raw_end1); [reflexivity| lnorm; reflexivity].
      - destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [L Hu]].
        exact (cv_unary _ _ _ _ L (IH s1 Hu)).
      - destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [L Hu]].
        exact (cv_unary _ _ _ _ L (IH s1 Hu)).
      - exact (cv_const _ _ (ksort_gen_inv _ _ _ _ H)).
      - exact (cv_const _ _ (ksort_sk_inv _ _ _ _ H)).
      - exact (cv_const _ _ (ksort_obj_inv _ _ _ _ _ H)).
    Qed.

    Lemma cv_app : forall u v x y, cv u v -> cv (x ++ u ++ y) (x ++ v ++ y).
    Proof. exact (conv_ctx _ raw). Qed.

    Lemma cv_post : forall u v y, cv u v -> cv (u ++ y) (v ++ y).
    Proof. intros u v y H. exact (cv_app u v [] y H). Qed.

    (* The word of a substituted term: the variable's word X in front. *)
    Lemma SW : forall (ce : ctx) (sigma : V -> tm) (X : word),
      cv (X ++ mn_prefix ce) E ->
      (forall x s, ksort syms ce (t_var x) = Some s -> tw (sigma x) = X) ->
      forall (t : tm) w s, mn_word_of (mn_prefix ce) t = Some w -> ksort syms ce t = Some s ->
      cv (tw (tm_subst sigma t)) (X ++ w).
    Proof.
      intros ce sigma X HX Hvar t.
      induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros w s Hw Hs.
      - cbn in Hw. injection Hw as <-. cbn [tm_subst]. rewrite (Hvar x s Hs), app_nil_r. apply cv_refl.
      - destruct args as [|u [|u2 args]]; [| |discriminate].
        + cbn in Hw. injection Hw as <-. cbn [tm_subst tw].
          apply cv_sym. apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_sym f)] HX)); lnorm; reflexivity.
        + cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
          injection Hw as <-. inversion IH as [|u0 l0 IHu _]; subst.
          destruct (ksort_sym_inv _ _ _ _ _ Hs) as [ss [L F2]].
          inversion F2 as [|u0 s1 l0 ss' Hu _]; subst.
          rewrite tsub_sym. cbn [map tw].
          apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_sym f)] (IHu wu s1 Ewu Hu))); lnorm; reflexivity.
      - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
        injection Hw as <-. destruct (ksort_att_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
        cbn [tm_subst tw].
        apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_att a)] (IH wu s1 eq_refl Hu))); lnorm; reflexivity.
      - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
        injection Hw as <-. destruct (ksort_fk_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
        cbn [tm_subst tw].
        apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_fk k)] (IH wu s1 eq_refl Hu))); lnorm; reflexivity.
      - cbn in Hw. injection Hw as <-. cbn [tm_subst tw].
        apply cv_sym. apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_gen g)] HX)); lnorm; reflexivity.
      - cbn in Hw. injection Hw as <-. cbn [tm_subst tw].
        apply cv_sym. apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_sk k)] HX)); lnorm; reflexivity.
      - cbn in Hw. injection Hw as <-. cbn [tm_subst tw].
        apply cv_sym. apply (cv_eq _ _ _ _ (cv_post _ _ [ml_head (h_obj o ty)] HX)); lnorm; reflexivity.
    Qed.

    Lemma eq_monoidal : forall ce l r, In (ce, l, r) (kb_eqs th) ->
      length ce <= 1 /\ (exists u, mn_word_of (mn_prefix ce) l = Some u)
                     /\ (exists w, mn_word_of (mn_prefix ce) r = Some w).
    Proof.
      intros ce l r Hin. unfold mn_theory_monoidal in Hmon.
      pose proof (proj1 (forallb_forall _ _) Hmon _ Hin) as H. cbn in H.
      apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hl1 Hl].
      apply Nat.leb_le in Hl1. split; [exact Hl1|].
      unfold mn_unary in Hl, Hr.
      destruct (mn_word_of (En := En) [] l) as [wl|] eqn:El; [|discriminate].
      destruct (mn_word_of (En := En) [] r) as [wr|] eqn:Er; [|discriminate].
      split; [exact (word_some_pre l wl _ El)| exact (word_some_pre r wr _ Er)].
    Qed.

    Local Abbreviation sortof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
    Local Abbreviation morph := (ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

    Lemma pv_cv : forall c1 a b, provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c1 a b ->
      forall sigma, morph c c1 sigma -> cv (tw (tm_subst sigma a)) (tw (tm_subst sigma b)).
    Proof.
      intros c1 a b H.
      induction H as [c1 t s Hd Hs | c1 t t' _ IH | c1 t t' t'' _ IH1 _ IH2 | ce l r s Hin Hd Hl Hr
                     | c1 f ts us s Hd _ IH Hl Hr | c1 a u u' s _ IH Hl Hr | c1 k u u' s _ IH Hl Hr
                     | gamma theta t t' tau _ IH Hd Hm | c1 | c1 t u ts us _ IH _ IH0]
        using pv_mut with (P0 := fun c1 ts us _ => forall sigma, morph c c1 sigma ->
          Forall2 (fun a b => cv (tw (tm_subst sigma a)) (tw (tm_subst sigma b))) ts us).
      - intros sigma _. apply cv_refl.
      - intros sigma Hm. apply cv_sym. exact (IH sigma Hm).
      - intros sigma Hm. eapply cv_trans; [exact (IH1 sigma Hm)| exact (IH2 sigma Hm)].
      - intros sigma Hm.
        destruct (eq_monoidal ce l r Hin) as [Hce [[u Eu] [w Ew]]].
        assert (Hrule : In (u, w) raw).
        { apply (raw_eq (ce, l, r) (u, w) Hin). cbn beta iota delta [mn_eq_rules].
          rewrite Eu, Ew. left. reflexivity. }
        set (X := match ce with [] => E | (y, _) :: _ => tw (sigma y) end).
        assert (HX : cv (X ++ mn_prefix ce) E).
        { subst X. destruct ce as [|[y s0] [|p ce]]; cbn in Hce; [| |lia].
          - rewrite app_nil_r. apply cv_refl.
          - apply absorb. apply (Hm y s0). cbn. destruct (Vd y y); [reflexivity| congruence]. }
        assert (Hvar : forall x s1, ksort syms ce (t_var x) = Some s1 -> tw (sigma x) = X).
        { intros x s1 Hx. subst X. destruct ce as [|[y s0] [|p ce]]; cbn in Hce; [| |lia].
          - cbn in Hx. discriminate.
          - cbn in Hx. destruct (Vd x y) as [->|n]; [reflexivity|].
            destruct (Vd y x); [congruence| discriminate]. }
        pose proof (SW ce sigma X HX Hvar l u s Eu Hl) as A.
        pose proof (SW ce sigma X HX Hvar r w s Ew Hr) as B.
        eapply cv_trans; [exact A|]. eapply cv_trans; [|apply cv_sym; exact B].
        apply cv_step. apply (step_at _ raw u w X []); [exact Hrule| |]; lnorm; reflexivity.
      - intros sigma Hm. rewrite !tsub_sym. pose proof (IH sigma Hm) as F.
        destruct F as [|t u ts us Htu F]; [apply cv_refl|].
        destruct F as [|t2 u2 ts2 us2 _ _].
        + cbn [map tw]. exact (cv_post _ _ _ Htu).
        + cbn [map tw]. apply cv_refl.
      - intros sigma Hm. cbn [tm_subst tw]. exact (cv_post _ _ _ (IH sigma Hm)).
      - intros sigma Hm. cbn [tm_subst tw]. exact (cv_post _ _ _ (IH sigma Hm)).
      - intros sigma Hs. rewrite !tsub_comp. apply IH.
        intros x s Hx. pose proof (Hm x s Hx) as Hg.
        rewrite (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd End
                   th c gamma sigma Hs (tau x)); [exact Hg| rewrite Hg; discriminate].
      - intros sigma _. constructor.
      - intros sigma Hm. constructor; [exact (IH sigma Hm)| exact (IH0 sigma Hm)].
    Qed.

    Lemma pv_cv0 : forall a b, provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c a b ->
      cv (tw a) (tw b).
    Proof.
      intros a b H. pose proof (pv_cv c a b H t_var) as K.
      rewrite !tsub_id in K. apply K. intros x s Hx. exact Hx.
    Qed.

    (* Every raw rule is a conversion of the oriented rules. *)
    Lemma raw_oall : forall al a b, In (a, b) raw ->
      conv (mn_orient_all Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End al raw) a b.
    Proof.
      intros al a b H.
      assert (D : a = b \/ In (a, b) (mn_orient_all Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End al raw)
                 \/ In (b, a) (mn_orient_all Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End al raw))
        by (apply oall_complete; exact H).
      destruct D as [->|[H1|H1]].
      - apply cv_refl.
      - apply cv_step. apply (step_at _ _ a b [] []); [exact H1| |]; lnorm; reflexivity.
      - apply cv_sym. apply cv_step. apply (step_at _ _ b a [] []); [exact H1| |]; lnorm; reflexivity.
    Qed.

    Lemma ne_sound : forall fuel lhs rhs,
      mn_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th fuel c lhs rhs = d_not_equal ->
      ~ provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c lhs rhs.
    Proof.
      intros fuel lhs rhs H Hp. unfold mn_question in H.
      destruct (Nat.ltb 1 (length c)); [discriminate|].
      destruct (mn_word_of E lhs) as [u|] eqn:Eu; [|discriminate].
      destruct (mn_word_of E rhs) as [w|] eqn:Ew; [|discriminate].
      destruct (negb _); [discriminate|].
      destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms c lhs) as [s1|];
        [|discriminate].
      destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms c rhs) as [s2|];
        [|discriminate].
      destruct (mn_srt_eqb _ _ _ _ s1 s2); [|discriminate].
      unfold mn_initial, mn_complete in H. cbv beta iota zeta in H.
      match type of H with context [mn_complete_go ?n ?al ?f ?R0] =>
        destruct (mn_complete_go n al f R0) as [[R f1]|] eqn:Ec; [|discriminate];
        apply cgo_spec in Ec as [Hi _]
      end.
      destruct (mn_nf Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End f1 R u) as [[u' f2]|] eqn:E1; [|discriminate].
      destruct (mn_nf Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End f2 R w) as [[w' f3]|] eqn:E2; [|discriminate].
      destruct (mn_word_eqb Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End u' w') eqn:Eq; [discriminate|].
      match type of H with context [mn_check ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?al ?f ?R'] =>
        destruct (mn_check a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 al f R') eqn:Ek end; try discriminate.
      apply check_ok in Ek as [Hne Hcf].
      apply nfn_spec in E1 as [S1 N1]. apply nfn_spec in E2 as [S2 N2].
      apply rw1_none in N1; [|exact Hne]. apply rw1_none in N2; [|exact Hne].
      pose proof (pv_cv0 lhs rhs Hp) as K.
      rewrite (tw_word lhs u Eu), (tw_word rhs w Ew) in K.
      assert (K1 : conv R u w).
      { match type of Hi with incl ?R0 _ =>
          apply (conv_mono _ R0 R); [| apply (conv_mono _ raw R0); [| exact K]] end.
        - intros a b Hab. apply cv_step. apply (step_at _ _ a b [] []); [apply Hi; exact Hab| |]; lnorm; reflexivity.
        - intros a b Hab. apply raw_oall. exact Hab. }
      assert (K2 : conv R u' w').
      { eapply cv_trans; [apply cv_sym; apply star_conv; exact S1|].
        eapply cv_trans; [exact K1| apply star_conv; exact S2]. }
      pose proof (conv_irred_eq _ R Hcf u' w' K2 N1 N2) as Eqw.
      subst w'. rewrite weqb_refl in Eq. discriminate.
    Qed.

    (* -------------------------------------------------------------- *)
    (* Part 3: every completed rule is valid in the term model.       *)
    (* -------------------------------------------------------------- *)

    Section BDir.
      Hypothesis Hd : ctx_declared th c.
      Hypothesis Hsh : forall h ss r, lookup h syms = Some (ss, r) -> shp h ss.
      Hypothesis Hok_eq : forall ce l r, In (ce, l, r) (kb_eqs th) ->
        ctx_declared th ce /\ exists s, ksort syms ce l = Some s /\ ksort syms ce r = Some s.
      Variable tau : srt -> option tm.
      Hypothesis Htau : forall s, In s (inhab syms c) -> exists t, tau s = Some t /\ ksort syms c t = Some s.

      Local Abbreviation Prov := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c).

      Definition ltyp (a : letter) : option (option srt * option srt) :=
        match a with
        | ml_head h =>
            match lookup h syms with
            | Some ([], r) => Some (None, Some r)
            | Some ([s], r) => Some (Some s, Some r)
            | _ => None
            end
        | ml_end s => Some (Some s, None)
        | ml_end1 => Some (None, None)
        | ml_inh s => if smem s (inhab syms c) then Some (None, Some s) else None
        end.

      Definition lsem (a : letter) (v : option tm) : option tm :=
        match a with
        | ml_head h =>
            match h with
            | h_sym f => match v with None => Some (t_sym f []) | Some u => Some (t_sym f [u]) end
            | h_att x => match v with Some u => Some (t_att x u) | None => None end
            | h_fk k => match v with Some u => Some (t_fk k u) | None => None end
            | h_gen g => Some (t_gen g)
            | h_sk k => Some (t_sk k)
            | h_obj o ty => Some (t_obj o ty)
            end
        | ml_end _ => None
        | ml_end1 => None
        | ml_inh s => tau s
        end.

      Fixpoint tp (A : option srt) (w : word) (B : option srt) : Prop :=
        match w with
        | [] => A = B
        | a :: w' => exists M, ltyp a = Some (A, M) /\ tp M w' B
        end.

      Fixpoint sem (w : word) (v : option tm) : option tm :=
        match w with
        | [] => v
        | a :: w' => sem w' (lsem a v)
        end.

      Definition good (A : option srt) (v : option tm) : Prop :=
        match A with
        | None => v = None
        | Some s => exists t, v = Some t /\ ksort syms c t = Some s
        end.

      Definition rel (v1 v2 : option tm) : Prop :=
        forall a b, v1 = Some a -> v2 = Some b -> Prov a b.

      Lemma tp_app : forall x y A B, tp A (x ++ y) B <-> exists M, tp A x M /\ tp M y B.
      Proof.
        induction x as [|a x IH]; intros y A B; cbn [app tp].
        - split; [intro H; exists A; auto| intros [M [-> H]]; exact H].
        - split.
          + intros [M [H1 H2]]. apply IH in H2 as [N [H2 H3]]. exists N. split; [exists M; auto| exact H3].
          + intros [N [[M [H1 H2]] H3]]. exists M. split; [exact H1|]. apply IH. exists N. auto.
      Qed.

      Lemma sem_app : forall x y v, sem (x ++ y) v = sem y (sem x v).
      Proof. induction x as [|a x IH]; intros y v; cbn; [reflexivity| apply IH]. Qed.

      Lemma tp1 : forall a A B, ltyp a = Some (A, B) -> tp A [a] B.
      Proof. intros a A B H. exists B. split; [exact H| reflexivity]. Qed.

      Lemma tp_det : forall w A B B', tp A w B -> tp A w B' -> B = B'.
      Proof.
        induction w as [|a w IH]; intros A B B' H1 H2; cbn in H1, H2.
        - congruence.
        - destruct H1 as [M [L1 T1]], H2 as [M' [L2 T2]]. rewrite L1 in L2.
          injection L2 as <-. exact (IH M B B' T1 T2).
      Qed.

      Lemma tp_uniq : forall w A B A' B', w <> [] -> tp A w B -> tp A' w B' -> A = A' /\ B = B'.
      Proof.
        intros [|a w] A B A' B' N H1 H2; [congruence|].
        destruct H1 as [M [L1 T1]], H2 as [M' [L2 T2]]. rewrite L1 in L2.
        injection L2 as <- <-. split; [reflexivity|]. exact (tp_det w M B B' T1 T2).
      Qed.

      Lemma ksort_att_intro : forall a (u : tm) s r, lookup (h_att a) syms = Some ([s], r) ->
        ksort syms c u = Some s -> ksort syms c (t_att a u) = Some r.
      Proof. intros a u s r L H. cbn. rewrite L, H, seqb_refl. reflexivity. Qed.

      Lemma ksort_fk_intro : forall k (u : tm) s r, lookup (h_fk k) syms = Some ([s], r) ->
        ksort syms c u = Some s -> ksort syms c (t_fk k u) = Some r.
      Proof. intros k u s r L H. cbn. rewrite L, H, seqb_refl. reflexivity. Qed.

      Lemma lgood : forall a A B v, ltyp a = Some (A, B) -> good A v -> good B (lsem a v).
      Proof.
        intros a A B v Ht Hg. destruct a as [h|s| |s].
        - cbn in Ht. destruct (lookup h syms) as [[[|s [|s2 ss]] r]|] eqn:L; try discriminate;
            injection Ht as <- <-; pose proof (Hsh _ _ _ L) as Sh.
          + cbn in Hg. subst v. destruct h as [f|k|x|g|k|o ty]; cbn in Sh |- *; try discriminate.
            * exists (t_sym f []). split; [reflexivity|]. apply (ksort_sym_intro _ _ _ _ [] _ L). constructor.
            * exists (t_gen g). split; [reflexivity|]. cbn. rewrite L. reflexivity.
            * exists (t_sk k). split; [reflexivity|]. cbn. rewrite L. reflexivity.
            * exists (t_obj o ty). split; [reflexivity|]. cbn. rewrite L. reflexivity.
          + destruct Hg as [u [-> Hu]]. destruct h as [f|k|x|g|k|o ty]; cbn in Sh |- *; try discriminate.
            * exists (t_sym f [u]). split; [reflexivity|]. apply (ksort_sym_intro _ _ _ _ [s] _ L).
              constructor; [exact Hu| constructor].
            * exists (t_fk k u). split; [reflexivity| exact (ksort_fk_intro k u s r L Hu)].
            * exists (t_att x u). split; [reflexivity| exact (ksort_att_intro x u s r L Hu)].
        - cbn in Ht. injection Ht as <- <-. reflexivity.
        - cbn in Ht. injection Ht as <- <-. reflexivity.
        - unfold ltyp in Ht. destruct (smem s (inhab syms c)) eqn:Es; [|discriminate].
          injection Ht as <- <-. apply smem_in in Es. destruct (Htau s Es) as [t [E1 E2]].
          exists t. cbn. auto.
      Qed.

      Lemma wgood : forall w A B v, tp A w B -> good A v -> good B (sem w v).
      Proof.
        induction w as [|a w IH]; intros A B v Ht Hg; cbn in Ht |- *.
        - subst. exact Hg.
        - destruct Ht as [M [L T]]. exact (IH M B _ T (lgood a A M v L Hg)).
      Qed.

      Lemma rel_refl : forall B v, good B v -> rel v v.
      Proof.
        intros [s|] v H a b E1 E2.
        - destruct H as [t [-> S]]. injection E1 as <-. injection E2 as <-.
          eapply pv_refl; [exact Hd| exact S].
        - subst. discriminate.
      Qed.

      Lemma rel_sym : forall v1 v2, rel v1 v2 -> rel v2 v1.
      Proof. intros v1 v2 H a b E1 E2. apply pv_symm. exact (H b a E2 E1). Qed.

      Lemma rel_trans : forall B v1 v2 v3, good B v1 -> good B v2 -> rel v1 v2 -> rel v2 v3 -> rel v1 v3.
      Proof.
        intros [s|] v1 v2 v3 G1 G H1 H2 a b E1 E3.
        - destruct G as [m [-> _]]. eapply pv_trans; [exact (H1 a m E1 eq_refl)| exact (H2 m b eq_refl E3)].
        - cbn in G1. congruence.
      Qed.

      Lemma lrel : forall a A B v1 v2, ltyp a = Some (A, B) -> good A v1 -> good A v2 -> rel v1 v2 ->
        rel (lsem a v1) (lsem a v2).
      Proof.
        intros a A B v1 v2 Ht G1 G2 Hr. pose proof Ht as Ht0. destruct A as [s|].
        2: { cbn in G1, G2. subst v1 v2. exact (rel_refl B _ (lgood a None B None Ht eq_refl)). }
        destruct G1 as [u1 [-> S1]], G2 as [u2 [-> S2]].
        pose proof (Hr u1 u2 eq_refl eq_refl) as P.
        destruct a as [h|s'| |s'].
        - cbn in Ht. destruct (lookup h syms) as [[[|s0 [|s2 ss]] r]|] eqn:L; inversion Ht; subst; clear Ht.
          destruct h as [f|k|x|g|k|o ty].
          + intros a b E1 E2. cbn in E1, E2. injection E1 as <-. injection E2 as <-.
            eapply pv_sym with (s := r); [exact Hd| constructor; [exact P| constructor]| |].
            * apply (ksort_sym_intro _ _ _ _ [s] _ L). constructor; [exact S1| constructor].
            * apply (ksort_sym_intro _ _ _ _ [s] _ L). constructor; [exact S2| constructor].
          + intros a b E1 E2. cbn in E1, E2. injection E1 as <-. injection E2 as <-.
            eapply pv_fk with (s := r); [exact P| exact (ksort_fk_intro k u1 s r L S1)| exact (ksort_fk_intro k u2 s r L S2)].
          + intros a b E1 E2. cbn in E1, E2. injection E1 as <-. injection E2 as <-.
            eapply pv_att with (s := r); [exact P| exact (ksort_att_intro x u1 s r L S1)| exact (ksort_att_intro x u2 s r L S2)].
          + cbn [lsem]. apply (rel_refl (Some r)). apply (lgood _ (Some s) _ (Some u1) Ht0). exists u1; auto.
          + cbn [lsem]. apply (rel_refl (Some r)). apply (lgood _ (Some s) _ (Some u1) Ht0). exists u1; auto.
          + cbn [lsem]. apply (rel_refl (Some r)). apply (lgood _ (Some s) _ (Some u1) Ht0). exists u1; auto.
        - intros a b E1 E2. cbn in E1. discriminate.
        - cbn in Ht. inversion Ht.
        - unfold ltyp in Ht. destruct (smem s' (inhab syms c)); inversion Ht.
      Qed.

      Lemma wrel : forall w A B v1 v2, tp A w B -> good A v1 -> good A v2 -> rel v1 v2 ->
        rel (sem w v1) (sem w v2).
      Proof.
        induction w as [|a w IH]; intros A B v1 v2 Ht G1 G2 Hr; cbn in Ht |- *; [exact Hr|].
        destruct Ht as [M [L T]].
        exact (IH M B _ _ T (lgood a A M v1 L G1) (lgood a A M v2 L G2) (lrel a A M v1 v2 L G1 G2 Hr)).
      Qed.

      Definition EQ (A B : option srt) (l r : word) : Prop :=
        tp A l B /\ tp A r B /\ forall v, good A v -> rel (sem l v) (sem r v).

      Lemma EQ_refl : forall A B w, tp A w B -> EQ A B w w.
      Proof.
        intros A B w T. split; [exact T| split; [exact T|]].
        intros v G. exact (rel_refl B _ (wgood w A B v T G)).
      Qed.

      Lemma EQ_sym : forall A B l r, EQ A B l r -> EQ A B r l.
      Proof.
        intros A B l r [T1 [T2 H]]. split; [exact T2| split; [exact T1|]].
        intros v G. apply rel_sym. exact (H v G).
      Qed.

      Lemma EQ_trans : forall A B x y z, EQ A B x y -> EQ A B y z -> EQ A B x z.
      Proof.
        intros A B x y z [T1 [T2 H1]] [_ [T3 H2]]. split; [exact T1| split; [exact T3|]].
        intros v G. exact (rel_trans B _ _ _ (wgood x A B v T1 G) (wgood y A B v T2 G) (H1 v G) (H2 v G)).
      Qed.

      Lemma EQ_ctx : forall M1 M2 l r A B x y, EQ M1 M2 l r -> tp A x M1 -> tp M2 y B ->
        EQ A B (x ++ l ++ y) (x ++ r ++ y).
      Proof.
        intros M1 M2 l r A B x y [T1 [T2 H]] Tx Tyy.
        split; [|split].
        - apply tp_app. exists M1. split; [exact Tx|]. apply tp_app. exists M2. auto.
        - apply tp_app. exists M1. split; [exact Tx|]. apply tp_app. exists M2. auto.
        - intros v G. rewrite !sem_app.
          pose proof (wgood x A M1 v Tx G) as Gx.
          exact (wrel y M2 B _ _ Tyy (wgood l M1 M2 _ T1 Gx) (wgood r M1 M2 _ T2 Gx) (H _ Gx)).
      Qed.

      Definition Q (p : rule) : Prop := fst p <> [] /\ exists A B, EQ A B (fst p) (snd p).

      Lemma step_EQ : forall R, (forall p, In p R -> Q p) -> forall A B u v,
        tp A u B -> step R u v -> EQ A B u v.
      Proof.
        intros R HR A B u v Ht [x [l [r [y [Hin [-> ->]]]]]].
        destruct (HR _ Hin) as [Nl [A0 [B0 [T1 [T2 Hs]]]]]. cbn [fst snd] in *.
        apply tp_app in Ht as [M [Tx Ht]]. apply tp_app in Ht as [N [Tl Tyy]].
        destruct (tp_uniq l A0 B0 M N Nl T1 Tl) as [<- <-].
        exact (EQ_ctx A0 B0 l r A B x y (conj T1 (conj T2 Hs)) Tx Tyy).
      Qed.

      Lemma star_EQ : forall R, (forall p, In p R -> Q p) -> forall A B u v,
        tp A u B -> star R u v -> EQ A B u v.
      Proof.
        intros R HR A B u v Ht H. revert Ht.
        induction H as [u|u v0 v1 H1 H2 IH]; intro Ht; [exact (EQ_refl A B u Ht)|].
        pose proof (step_EQ R HR A B u v0 Ht H1) as E1.
        exact (EQ_trans A B _ _ _ E1 (IH (proj1 (proj2 E1)))).
      Qed.

      Lemma cp_EQ : forall R, (forall p, In p R -> Q p) -> forall u v,
        In (u, v) (mn_critical_pairs Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End R) ->
        exists A B, EQ A B u v.
      Proof.
        intros R HR u v H. apply cps_sound in H.
        destruct H as [l1 [r1 [l2 [r2 [H1 [H2 H]]]]]].
        destruct H as [[x [z [Nl2 [El1 [-> ->]]]]]|[x [y [z [Ny [El1 [El2 [-> ->]]]]]]]].
        - destruct (HR _ H1) as [_ [A1 [B1 [T1l [T1r H1s]]]]]. cbn [fst snd] in *.
          exists A1, B1.
          assert (S : step R l1 (x ++ r2 ++ z)) by exact (step_at _ R l2 r2 x z l1 _ H2 El1 eq_refl).
          exact (EQ_trans A1 B1 _ _ _ (EQ_sym A1 B1 _ _ (conj T1l (conj T1r H1s))) (step_EQ R HR A1 B1 _ _ T1l S)).
        - destruct (HR _ H1) as [_ [A1 [B1 [T1l [T1r H1s]]]]].
          destruct (HR _ H2) as [_ [A2 [B2 [T2l [T2r H2s]]]]]. cbn [fst snd] in *.
          rewrite El1 in T1l. rewrite El2 in T2l.
          apply tp_app in T1l as [M [Tx Ty1]]. apply tp_app in T2l as [N [Ty2 Tz]].
          destruct (tp_uniq y M B1 A2 N Ny Ty1 Ty2) as [-> ->].
          assert (TW : tp A1 (x ++ y ++ z) B2).
          { apply tp_app. exists A2. split; [exact Tx|]. apply tp_app. exists N. auto. }
          assert (S1 : step R (x ++ y ++ z) (r1 ++ z)).
          { apply (step_at _ R l1 r1 [] z); [exact H1| rewrite El1; lnorm; reflexivity| reflexivity]. }
          assert (S2 : step R (x ++ y ++ z) (x ++ r2)).
          { apply (step_at _ R l2 r2 x []); [exact H2| rewrite El2; lnorm; reflexivity| lnorm; reflexivity]. }
          exists A1, B2.
          exact (EQ_trans A1 B2 _ _ _ (EQ_sym A1 B2 _ _ (step_EQ R HR A1 B2 _ _ TW S1)) (step_EQ R HR A1 B2 _ _ TW S2)).
      Qed.

      Lemma cpc : forall al, cp_closed Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End al Q.
      Proof.
        intros al R u v u' v' q HR Hin Su Sv Hq.
        destruct (cp_EQ R HR u v Hin) as [A [B Euv]].
        pose proof (star_EQ R HR A B u u' (proj1 Euv) Su) as Eu.
        pose proof (star_EQ R HR A B v v' (proj1 (proj2 Euv)) Sv) as Ev.
        pose proof (EQ_trans A B _ _ _ (EQ_trans A B _ _ _ (EQ_sym A B _ _ Eu) Euv) Ev) as E'.
        split; [eapply orient_ne; exact Hq|].
        apply orient_some in Hq as [->| ->]; exists A, B; cbn [fst snd]; [exact E'| exact (EQ_sym A B _ _ E')].
      Qed.

      Lemma EQ_none : forall A l r, tp A l None -> tp A r None -> EQ A None l r.
      Proof.
        intros A l r T1 T2. split; [exact T1| split; [exact T2|]].
        intros v G a b E1 _. pose proof (wgood l A None v T1 G) as G1. cbn in G1. congruence.
      Qed.

      Lemma WTt : forall (ce : ctx) A, tp A (mn_prefix ce) None ->
        (forall x s, ksort syms ce (t_var x) = Some s -> A = Some s) ->
        forall (t : tm) w s, mn_word_of (mn_prefix ce) t = Some w -> ksort syms ce t = Some s ->
        tp A w (Some s).
      Proof.
        intros ce A Hp Hv t.
        induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros w s Hw Hs.
        - cbn in Hw. injection Hw as <-. exact (Hv x s Hs).
        - destruct args as [|u [|u2 args]]; [| |discriminate].
          + cbn in Hw. injection Hw as <-. destruct (ksort_sym_inv _ _ _ _ _ Hs) as [ss [L F2]].
            inversion F2; subst. apply tp_app. exists None. split; [exact Hp|].
            apply tp1. unfold ltyp. rewrite L. reflexivity.
          + cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
            injection Hw as <-. inversion IH as [|u0 l0 IHu _]; subst.
            destruct (ksort_sym_inv _ _ _ _ _ Hs) as [ss [L F2]].
            inversion F2 as [|u0 s1 l0 ss' Hu F2']; subst. inversion F2'; subst.
            apply tp_app. exists (Some s1). split; [exact (IHu wu s1 Ewu Hu)|].
            apply tp1. unfold ltyp. rewrite L. reflexivity.
        - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
          injection Hw as <-. destruct (ksort_att_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
          apply tp_app. exists (Some s1). split; [exact (IH wu s1 eq_refl Hu)|].
          apply tp1. unfold ltyp. rewrite L. reflexivity.
        - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
          injection Hw as <-. destruct (ksort_fk_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
          apply tp_app. exists (Some s1). split; [exact (IH wu s1 eq_refl Hu)|].
          apply tp1. unfold ltyp. rewrite L. reflexivity.
        - cbn in Hw. injection Hw as <-. pose proof (ksort_gen_inv _ _ _ _ Hs) as L.
          apply tp_app. exists None. split; [exact Hp|]. apply tp1. unfold ltyp. rewrite L. reflexivity.
        - cbn in Hw. injection Hw as <-. pose proof (ksort_sk_inv _ _ _ _ Hs) as L.
          apply tp_app. exists None. split; [exact Hp|]. apply tp1. unfold ltyp. rewrite L. reflexivity.
        - cbn in Hw. injection Hw as <-. pose proof (ksort_obj_inv _ _ _ _ _ Hs) as L.
          apply tp_app. exists None. split; [exact Hp|]. apply tp1. unfold ltyp. rewrite L. reflexivity.
      Qed.

      Lemma WTs : forall (ce : ctx) (sigma : V -> tm) v, sem (mn_prefix ce) v = None ->
        (forall x s, ksort syms ce (t_var x) = Some s -> v = Some (sigma x)) ->
        forall (t : tm) w s, mn_word_of (mn_prefix ce) t = Some w -> ksort syms ce t = Some s ->
        sem w v = Some (tm_subst sigma t).
      Proof.
        intros ce sigma v Hp Hv t.
        induction t as [x|f args IH|a u IH|k u IH|g|k|o ty] using term_ind'; intros w s Hw Hs.
        - cbn in Hw. injection Hw as <-. exact (Hv x s Hs).
        - destruct args as [|u [|u2 args]]; [| |discriminate].
          + cbn in Hw. injection Hw as <-. rewrite sem_app, Hp. reflexivity.
          + cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
            injection Hw as <-. inversion IH as [|u0 l0 IHu _]; subst.
            destruct (ksort_sym_inv _ _ _ _ _ Hs) as [ss [L F2]].
            inversion F2 as [|u0 s1 l0 ss' Hu F2']; subst.
            rewrite sem_app, (IHu wu s1 Ewu Hu). reflexivity.
        - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
          injection Hw as <-. destruct (ksort_att_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
          rewrite sem_app, (IH wu s1 eq_refl Hu). reflexivity.
        - cbn in Hw. destruct (mn_word_of (mn_prefix ce) u) as [wu|] eqn:Ewu; [|discriminate].
          injection Hw as <-. destruct (ksort_fk_inv _ _ _ _ _ Hs) as [s1 [L Hu]].
          rewrite sem_app, (IH wu s1 eq_refl Hu). reflexivity.
        - cbn in Hw. injection Hw as <-. rewrite sem_app, Hp. reflexivity.
        - cbn in Hw. injection Hw as <-. rewrite sem_app, Hp. reflexivity.
        - cbn in Hw. injection Hw as <-. rewrite sem_app, Hp. reflexivity.
      Qed.

      Lemma one_var : forall y s0 x s1, ksort syms [(y, s0)] (t_var x) = Some s1 -> s1 = s0 /\ x = y.
      Proof.
        intros y s0 x s1 H. cbn in H.
        repeat match type of H with context [if ?d then _ else _] => destruct d end; subst;
          try discriminate; injection H as <-; auto.
      Qed.

      Lemma raw_valid : forall p, In p raw -> exists A B, EQ A B (fst p) (snd p).
      Proof.
        intros p H. unfold mn_raw_rules in H. destruct H as [<-|H].
        { exists None, None. apply EQ_none; [apply tp1; reflexivity| reflexivity]. }
        apply in_app_or in H as [H|H].
        { apply in_flat_map in H as [[h [ss r]] [He H]]. unfold mn_head_rules, mn_lookup in H.
          cbn [fst] in H.
          destruct (lookup h syms) as [[[|s [|s2 ss']] r']|] eqn:L; cbn in H; try contradiction;
            destruct H as [<-|[]]; cbn [fst snd].
          - exists None, None. apply EQ_none; [|apply tp1; reflexivity].
            exists (Some r'). split; [unfold ltyp; rewrite L; reflexivity| apply tp1; reflexivity].
          - exists (Some s), None. apply EQ_none; [|apply tp1; reflexivity].
            exists (Some r'). split; [unfold ltyp; rewrite L; reflexivity| apply tp1; reflexivity]. }
        apply in_app_or in H as [H|H].
        { apply in_map_iff in H as [s [<- Hs]]. cbn [fst snd].
          exists None, None. apply EQ_none; [|apply tp1; reflexivity].
          exists (Some s). split; [|apply tp1; reflexivity].
          unfold ltyp. apply smem_in in Hs. rewrite Hs. reflexivity. }
        apply in_flat_map in H as [[[ce l] r] [He H]].
        cbn beta iota delta [mn_eq_rules] in H.
        destruct (mn_word_of (mn_prefix ce) l) as [u|] eqn:Eu; [|contradiction].
        destruct (mn_word_of (mn_prefix ce) r) as [w|] eqn:Ew; [|contradiction].
        destruct H as [<-|[]]. cbn [fst snd].
        destruct (Hok_eq ce l r He) as [Hdce [s [Sl Sr]]].
        destruct (eq_monoidal ce l r He) as [Hce _].
        destruct ce as [|[y s0] [|q ce]]; cbn in Hce; [| |lia].
        - assert (Hv : forall x s1, ksort syms [] (t_var x) = Some s1 -> (None : option srt) = Some s1)
            by (intros x s1 Hx; cbn in Hx; discriminate).
          assert (Hv' : forall x s1, ksort syms [] (t_var x) = Some s1 -> (None : option tm) = Some (t_var x))
            by (intros x s1 Hx; cbn in Hx; discriminate).
          exists None, (Some s). split; [|split].
          + exact (WTt [] None eq_refl Hv l u s Eu Sl).
          + exact (WTt [] None eq_refl Hv r w s Ew Sr).
          + intros v G. cbn in G. subst v.
            rewrite (WTs [] t_var None eq_refl Hv' l u s Eu Sl), (WTs [] t_var None eq_refl Hv' r w s Ew Sr).
            intros a b E1 E2. injection E1 as <-. injection E2 as <-.
            eapply pv_subst; [eapply pv_ax; [exact He| exact Hdce| exact Sl| exact Sr]| exact Hd|].
            intros x s1 Hx. cbn in Hx. discriminate.
        - assert (Hp : tp (Some s0) [ml_end s0] None) by (apply tp1; reflexivity).
          assert (Hv : forall x s1, ksort syms [(y, s0)] (t_var x) = Some s1 -> Some s0 = Some s1)
            by (intros x s1 Hx; destruct (one_var y s0 x s1 Hx) as [-> _]; reflexivity).
          exists (Some s0), (Some s). split; [|split].
          + exact (WTt [(y, s0)] (Some s0) Hp Hv l u s Eu Sl).
          + exact (WTt [(y, s0)] (Some s0) Hp Hv r w s Ew Sr).
          + intros v G. destruct G as [t0 [-> S0]].
            assert (Hv' : forall x s1, ksort syms [(y, s0)] (t_var x) = Some s1 ->
                      Some t0 = Some ((fun _ : V => t0) x)) by (intros; reflexivity).
            rewrite (WTs [(y, s0)] (fun _ => t0) (Some t0) eq_refl Hv' l u s Eu Sl),
                    (WTs [(y, s0)] (fun _ => t0) (Some t0) eq_refl Hv' r w s Ew Sr).
            intros a b E1 E2. injection E1 as <-. injection E2 as <-.
            eapply pv_subst; [eapply pv_ax; [exact He| exact Hdce| exact Sl| exact Sr]| exact Hd|].
            intros x s1 Hx. destruct (one_var y s0 x s1 Hx) as [-> _]. exact S0.
      Qed.

      Lemma ctx_init : exists (A0 : option srt) (v0 : option tm),
        tp A0 E None /\ (forall x s, ksort syms c (t_var x) = Some s -> A0 = Some s) /\
        sem E v0 = None /\ (forall x s, ksort syms c (t_var x) = Some s -> v0 = Some (t_var x)) /\
        good A0 v0.
      Proof.
        assert (Hcase : c = [] \/ exists y s0, c = [(y, s0)]).
        { clear - Hc. destruct c as [|[y s0] [|q c']]; cbn in Hc; [left; reflexivity| right; eauto| lia]. }
        destruct Hcase as [Ec0|[y [s0 Ec0]]].
        - exists None, None. split; [rewrite Ec0; reflexivity|].
          split; [intros x s Hx; rewrite Ec0 in Hx; cbn in Hx; discriminate|].
          split; [rewrite Ec0; reflexivity|].
          split; [intros x s Hx; rewrite Ec0 in Hx; cbn in Hx; discriminate| reflexivity].
        - exists (Some s0), (Some (t_var y)). split; [rewrite Ec0; apply tp1; reflexivity|].
          split; [intros x s Hx; rewrite Ec0 in Hx; destruct (one_var y s0 x s Hx) as [-> _]; reflexivity|].
          split; [rewrite Ec0; reflexivity|].
          split; [intros x s Hx; rewrite Ec0 in Hx; destruct (one_var y s0 x s Hx) as [_ ->]; reflexivity|].
          exists (t_var y). split; [reflexivity|]. rewrite Ec0. cbn. destruct (Vd y y); [reflexivity| congruence].
      Qed.

      Lemma eq_sound : forall fuel lhs rhs s, ksort syms c lhs = Some s -> ksort syms c rhs = Some s ->
        mn_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th fuel c lhs rhs = d_equal ->
        Prov lhs rhs.
      Proof.
        intros fuel lhs rhs s Sl Sr H. unfold mn_question in H.
        destruct (Nat.ltb 1 (length c)); [discriminate|].
        destruct (mn_word_of E lhs) as [u|] eqn:Eu; [|discriminate].
        destruct (mn_word_of E rhs) as [w|] eqn:Ew; [|discriminate].
        destruct (negb _); [discriminate|].
        rewrite Sl, Sr in H.
        destruct (mn_srt_eqb _ _ _ _ s s); [|discriminate].
        unfold mn_initial, mn_complete in H. cbv beta iota zeta in H.
        match type of H with context [mn_complete_go ?n ?al ?f ?R0] =>
          destruct (mn_complete_go n al f R0) as [[R f1]|] eqn:Ec; [|discriminate];
          apply cgo_spec in Ec as [_ HQ];
          assert (HR : forall p, In p R -> Q p);
          [ apply (HQ Q); [| apply cpc];
            intros p Hp; apply oall_sound in Hp as [a [b [Hab Ho]]];
            split; [eapply orient_ne; exact Ho|];
            destruct (raw_valid (a, b) Hab) as [A [B E0]]; cbn [fst snd] in E0;
            apply orient_some in Ho as [->| ->]; exists A, B; cbn [fst snd];
            [exact E0| exact (EQ_sym A B _ _ E0)]
          | ]
        end.
        destruct (mn_nf Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End f1 R u)
          as [[u' f2]|] eqn:E1; [|discriminate].
        destruct (mn_nf Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End f2 R w)
          as [[w' f3]|] eqn:E2; [|discriminate].
        destruct (mn_word_eqb Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd End u' w') eqn:Eq.
        2: { match type of H with context [mn_check ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?al ?f ?R'] =>
               destruct (mn_check a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 al f R'); discriminate end. }
        apply weqb_true in Eq. subst w'.
        apply nfn_spec in E1 as [S1 _]. apply nfn_spec in E2 as [S2 _].
        destruct ctx_init as [A0 [v0 [P1 [P2 [P3 [P4 G0]]]]]].
        pose proof (WTt c A0 P1 P2 lhs u s Eu Sl) as Tu.
        pose proof (WTt c A0 P1 P2 rhs w s Ew Sr) as Tw.
        pose proof (star_EQ R HR A0 (Some s) u u' Tu S1) as Eu'.
        pose proof (star_EQ R HR A0 (Some s) w u' Tw S2) as Ew'.
        pose proof (EQ_trans A0 (Some s) _ _ _ Eu' (EQ_sym A0 (Some s) _ _ Ew')) as [_ [_ Hrel]].
        specialize (Hrel v0 G0).
        rewrite (WTs c t_var v0 P3 P4 lhs u s Eu Sl), (WTs c t_var v0 P3 P4 rhs w s Ew Sr) in Hrel.
        pose proof (Hrel _ _ eq_refl eq_refl) as P. rewrite !tsub_id in P. exact P.
      Qed.

    End BDir.

  End CDir.

  Lemma choose_wit : forall (P : srt -> tm -> Prop) (l : list srt),
    (forall s, In s l -> exists t, P s t) ->
    exists f : srt -> option tm, forall s, In s l -> exists t, f s = Some t /\ P s t.
  Proof.
    intros P l. induction l as [|a l IH]; intro H.
    - exists (fun _ => None). intros s [].
    - destruct IH as [f Hf]; [intros s Hs; apply H; right; exact Hs|].
      destruct (H a (or_introl eq_refl)) as [ta Ha].
      exists (fun s => if srt_dec s a then Some ta else f s). intros s [<-|Hs].
      + exists ta. destruct (srt_dec a a); [auto| congruence].
      + destruct (srt_dec s a) as [->|_]; [exists ta; auto| exact (Hf s Hs)].
  Qed.

  Lemma mq_right : forall (th : theory) fuel,
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true ->
    mn_theory_monoidal th = true ->
    answers_right Vd Tyd Symd Fkd Attd Gend Skd Objd End th
      (mn_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th fuel).
  Proof.
    intros th fuel Hok Hmon c lhs rhs [Hd [s [Sl Sr]]].
    destruct (Nat.ltb 1 (length c)) eqn:Elt.
    { split; intro H; unfold mn_question in H; rewrite Elt in H; discriminate. }
    apply Nat.ltb_ge in Elt.
    split; [| intro H; exact (ne_sound th c Elt Hmon fuel lhs rhs H)].
    intro H.
    unfold cong_theory_ok in Hok. apply andb_prop in Hok as [Hs He].
    assert (Hsh : forall h ss r, lookup h (kb_syms th) = Some (ss, r) -> shp h ss).
    { intros h ss r L. apply lookup_in in L.
      pose proof (proj1 (forallb_forall _ _) Hs _ L) as K. unfold sym_entry_ok in K.
      apply andb_prop in K as [_ K].
      destruct h; cbn in K |- *; [trivial| apply Nat.eqb_eq; exact K| apply Nat.eqb_eq; exact K| ..];
        destruct ss; [reflexivity| discriminate| reflexivity| discriminate| reflexivity| discriminate]. }
    assert (Hok_eq : forall ce l r, In (ce, l, r) (kb_eqs th) ->
      ctx_declared th ce /\ exists s, ksort (kb_syms th) ce l = Some s /\ ksort (kb_syms th) ce r = Some s).
    { intros ce l r Hin. pose proof (proj1 (forallb_forall _ _) He _ Hin) as K.
      unfold eq_ok in K. apply andb_prop in K as [K1 K2]. split.
      - intros x s1 Hx. pose proof (proj1 (forallb_forall _ _) K1 _ Hx) as K3. cbn in K3.
        unfold srt_mem in K3. apply existsb_exists in K3 as [s2 [Hs2 E2]].
        apply seqb_true in E2. subst s2. exact Hs2.
      - destruct (ksort (kb_syms th) ce l) as [s1|]; [|discriminate].
        destruct (ksort (kb_syms th) ce r) as [s2|]; [|discriminate].
        apply seqb_true in K2. subst s2. exists s1. auto. }
    destruct (choose_wit (fun s t => ksort (kb_syms th) c t = Some s) (inhab (kb_syms th) c)
               (inhab_sound (kb_syms th) c Elt Hsh)) as [tau Htau].
    exact (eq_sound th c Elt Hmon Hd Hsh Hok_eq tau Htau fuel lhs rhs s Sl Sr H).
  Qed.

End Sem.
