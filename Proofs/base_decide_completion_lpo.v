(* Proofs for piece base-decide-completion-lpo. Statements: Spec/base_decide_completion_lpo.v.
   Helper lemmas are in this file, in one section; the five _proof terms are at the end.
   Proof plan (no Kruskal): G = lpo_gt is split as  G s t = sub || (above && heads)
   (pf_sub, pf_abv, pf_hb). Transitivity is by induction on the total term size, with
   the argument lists handled by pf_lex_trans; irreflexivity follows from transitivity
   and size; closure under substitution and under context are direct inductions. *)

From Stdlib Require Import List PeanoNat Lia Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_lpo.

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

Section Pf.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Notation TE := (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation HE := (lpo_head_eqb Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation PI := (lpo_prec_index Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation PG := (prec_gt Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation G := (lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Pieces of G, as in the spec's body.                              *)
  (* ---------------------------------------------------------------- *)

  Definition pf_sub (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) : bool :=
    match s with
    | t_sym _ ss => existsb (fun si => TE si t || G p si t) ss
    | t_att _ s0 => TE s0 t || G p s0 t
    | t_fk _ s0 => TE s0 t || G p s0 t
    | _ => false
    end.

  Definition pf_abv (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) : bool :=
    match t with
    | t_sym _ ts => forallb (G p s) ts
    | t_att _ t0 => G p s t0
    | t_fk _ t0 => G p s t0
    | _ => true
    end.

  Definition pf_lex (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) : list tm -> list tm -> bool :=
    fix lex (xs ys : list tm) {struct xs} : bool :=
      match xs, ys with
      | x :: xs', y :: ys' => G p x y || (TE x y && lex xs' ys')
      | _, _ => false
      end.

  Lemma pf_lex_cons (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (x y : tm) (xs ys : list tm) :
    pf_lex p (x :: xs) (y :: ys) = G p x y || (TE x y && pf_lex p xs ys).
  Proof. reflexivity. Qed.

  Lemma pf_lex_nil_l (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (ys : list tm) : pf_lex p [] ys = false.
  Proof. destruct ys; reflexivity. Qed.

  Lemma pf_lex_nil_r (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (xs : list tm) : pf_lex p xs [] = false.
  Proof. destruct xs; reflexivity. Qed.

  Definition pf_argc (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) : bool :=
    match s, t with
    | t_sym _ ss, t_sym _ ts => Nat.eqb (length ss) (length ts) && pf_lex p ss ts
    | t_att _ x, t_att _ y => G p x y
    | t_fk _ x, t_fk _ y => G p x y
    | _, _ => false
    end.

  Definition pf_hb (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) : bool :=
    match term_head s, term_head t with
    | Some hs, Some ht => if HE hs ht then pf_argc p s t else PG p hs ht
    | _, _ => false
    end.

  (* pf_G_unfold (G = sub || (abv && hb)). The spec's nested fix (lex,
     forallb gt_s) does not convert with the pf_ definitions as it stands,
     so the proof first splits both terms into cases; each case then holds
     by reflexivity. *)

  Lemma pf_G_unfold (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    G p s t = pf_sub p s t || (pf_abv p s t && pf_hb p s t).
  Proof.
    destruct s as [x|f ss|a s0|k s0|g|sk|o ty]; destruct t as [y|f' ts|a' t0|k' t0|g'|sk'|o' ty'];
      reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Equality of terms: reflexive and exact.                          *)
  (* ---------------------------------------------------------------- *)

  Fixpoint pf_eqlist (xs ys : list tm) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' => if TE x y then pf_eqlist xs' ys' else false
    | _, _ => false
    end.

  Lemma pf_TE_sym (f g : Sym) (ts us : list tm) :
    TE (t_sym f ts) (t_sym g us) = if Sym_eq_dec f g then pf_eqlist ts us else false.
  Proof.
    cbn. destruct (Sym_eq_dec f g) as [E|N]; [|reflexivity].
    revert us. induction ts as [|x ts IH]; intros [|y us]; cbn; try reflexivity.
  Qed.

  Lemma pf_eqlist_refl (xs : list tm) :
    (forall x, In x xs -> TE x x = true) -> pf_eqlist xs xs = true.
  Proof.
    induction xs as [|x xs IH]; intro H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)). cbn. apply IH. intros y Hy. apply H. right. exact Hy.
  Qed.

  Lemma pf_eqlist_eq (xs ys : list tm) :
    (forall x, In x xs -> forall y, TE x y = true -> x = y) ->
    pf_eqlist xs ys = true -> xs = ys.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros [|y ys] H Hl; cbn in Hl; try reflexivity; try discriminate.
    destruct (TE x y) eqn:E; [|discriminate].
    assert (x = y) by (apply (H x (or_introl eq_refl)); exact E). subst y.
    f_equal. apply IH; [intros z Hz; apply H; right; exact Hz | exact Hl].
  Qed.

  Lemma pf_in_size (xs : list tm) (x : tm) : In x xs -> term_size x <= list_sum (map term_size xs).
  Proof.
    induction xs as [|a xs IH]; intro H.
    - contradiction.
    - simpl. destruct H as [E|H].
      + subst x. lia.
      + pose proof (IH H). lia.
  Qed.

  Lemma pf_teq_refl_n (n : nat) : forall (t : tm), term_size t <= n -> TE t t = true.
  Proof.
    induction n as [|n IH]; intros t Hs.
    - destruct t; cbn in Hs; lia.
    - destruct t as [x|f ts|a s0|k s0|g|sk|o ty]; cbn [term_size] in Hs.
      + cbn. destruct (V_eq_dec x x) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
      + rewrite pf_TE_sym. destruct (Sym_eq_dec f f) as [_|N]; [|exfalso; apply N; reflexivity].
        apply pf_eqlist_refl. intros x Hx.
        apply IH. pose proof (pf_in_size ts x Hx). cbn in Hs. lia.
      + cbn. destruct (Att_eq_dec a a) as [_|N]; [|exfalso; apply N; reflexivity].
        apply IH. cbn in Hs. lia.
      + cbn. destruct (Fk_eq_dec k k) as [_|N]; [|exfalso; apply N; reflexivity].
        apply IH. cbn in Hs. lia.
      + cbn. destruct (Gen_eq_dec g g) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
      + cbn. destruct (Sk_eq_dec sk sk) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
      + cbn. destruct (Ty_eq_dec ty ty) as [_|N]; [|exfalso; apply N; reflexivity].
        destruct (Obj_eq_dec o o) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
  Qed.

  Lemma pf_teq_refl (t : tm) : TE t t = true.
  Proof. exact (pf_teq_refl_n (term_size t) t (Nat.le_refl _)). Qed.

  Lemma pf_teq_eq_n (n : nat) : forall (t u : tm), term_size t <= n -> TE t u = true -> t = u.
  Proof.
    induction n as [|n IH]; intros t u Hs H.
    - destruct t; cbn in Hs; lia.
    - destruct t as [x|f ts|a s0|k s0|g|sk|o ty]; destruct u as [y|g' us|a' s1|k' s1|h|sk'|o' ty'];
        cbn [term_size] in Hs; try (cbn in H; discriminate).
      + cbn in H. destruct (V_eq_dec x y) as [E|N]; [subst; reflexivity | discriminate].
      + rewrite pf_TE_sym in H. destruct (Sym_eq_dec f g') as [E|N]; [|discriminate].
        subst g'. f_equal. apply pf_eqlist_eq; [|exact H].
        intros x Hx y' Hxy. apply IH; [|exact Hxy].
        pose proof (pf_in_size ts x Hx). lia.
      + cbn in H. destruct (Att_eq_dec a a') as [E|N]; [|discriminate]. subst a'.
        f_equal. apply IH; [cbn in Hs; lia | exact H].
      + cbn in H. destruct (Fk_eq_dec k k') as [E|N]; [|discriminate]. subst k'.
        f_equal. apply IH; [cbn in Hs; lia | exact H].
      + cbn in H. destruct (Gen_eq_dec g h) as [E|N]; [subst; reflexivity | discriminate].
      + cbn in H. destruct (Sk_eq_dec sk sk') as [E|N]; [subst; reflexivity | discriminate].
      + cbn in H. destruct (Ty_eq_dec ty ty') as [E|N]; [|discriminate].
        destruct (Obj_eq_dec o o') as [E'|N']; [subst; reflexivity | discriminate].
  Qed.

  Lemma pf_teq_eq (t u : tm) : TE t u = true -> t = u.
  Proof. exact (pf_teq_eq_n (term_size t) t u (Nat.le_refl _)). Qed.

  (* ---------------------------------------------------------------- *)
  (* Sizes.                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma pf_size_pos (t : tm) : 1 <= term_size t.
  Proof. destruct t; cbn; lia. Qed.

  Lemma pf_sub_lt (s u : tm) : In u (term_args s) -> term_size u < term_size s.
  Proof.
    destruct s; cbn; try contradiction.
    - intro Hin. pose proof (pf_in_size args u Hin). lia.
    - intros [<-|[]]. cbn. lia.
    - intros [<-|[]]. cbn. lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Heads.                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma pf_HE_refl (h : hd) : HE h h = true.
  Proof.
    destruct h; cbn.
    - destruct (Sym_eq_dec f f) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Fk_eq_dec k k) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Att_eq_dec a a) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Gen_eq_dec g g) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Sk_eq_dec s s) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    - destruct (Ty_eq_dec ty ty) as [_|N]; [|exfalso; apply N; reflexivity].
      destruct (Obj_eq_dec o o) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
  Qed.

  Lemma pf_HE_eq (h h' : hd) : HE h h' = true -> h = h'.
  Proof.
    destruct h as [f|k|a|g|s|o ty], h' as [f'|k'|a'|g'|s'|o' ty']; cbn; try discriminate.
    - destruct (Sym_eq_dec f f') as [E|N]; [subst; reflexivity | discriminate].
    - destruct (Fk_eq_dec k k') as [E|N]; [subst; reflexivity | discriminate].
    - destruct (Att_eq_dec a a') as [E|N]; [subst; reflexivity | discriminate].
    - destruct (Gen_eq_dec g g') as [E|N]; [subst; reflexivity | discriminate].
    - destruct (Sk_eq_dec s s') as [E|N]; [subst; reflexivity | discriminate].
    - destruct (Ty_eq_dec ty ty') as [E|N]; [|discriminate].
      destruct (Obj_eq_dec o o') as [E'|N']; [subst; reflexivity | discriminate].
  Qed.

  Lemma pf_PG_irrefl (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (h : hd) : PG p h h = false.
  Proof.
    unfold prec_gt. destruct (PI p h) as [i|]; [|reflexivity].
    cbn. apply Nat.ltb_irrefl.
  Qed.

  Lemma pf_PG_trans (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (a b c : hd) :
    PG p a b = true -> PG p b c = true -> PG p a c = true.
  Proof.
    unfold prec_gt. destruct (PI p a) as [i|]; destruct (PI p b) as [j|]; destruct (PI p c) as [k|];
      cbn; try discriminate.
    intros H1 H2. apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. apply Nat.ltb_lt. lia.
  Qed.

  (* Heads of an argument-level comparison, as an iff. *)
  Lemma pf_hb_iff (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    pf_hb p s t = true <->
    exists hs ht, term_head s = Some hs /\ term_head t = Some ht /\
      ((hs = ht /\ pf_argc p s t = true) \/ PG p hs ht = true).
  Proof.
    unfold pf_hb. split.
    - intro H. destruct (term_head s) as [hs|] eqn:Es; destruct (term_head t) as [ht|] eqn:Et;
        try discriminate.
      exists hs, ht. split; [reflexivity|]. split; [reflexivity|].
      destruct (HE hs ht) eqn:Eh.
      + left. split; [apply pf_HE_eq; exact Eh | exact H].
      + right. exact H.
    - intros (hs & ht & Es & Et & [[Heq Harg]|HPG]).
      + rewrite Es, Et. subst ht. rewrite pf_HE_refl. exact Harg.
      + rewrite Es, Et. destruct (HE hs ht) eqn:Eh.
        * apply pf_HE_eq in Eh. subst ht. rewrite pf_PG_irrefl in HPG. discriminate.
        * exact HPG.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Argument lists: lex transitivity, and transitivity of argc.      *)
  (* ---------------------------------------------------------------- *)

  Lemma pf_lex_trans (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (xs ys zs : list tm) :
    (forall x y z, In x xs -> In y ys -> In z zs ->
       G p x y = true -> G p y z = true -> G p x z = true) ->
    pf_lex p xs ys = true -> pf_lex p ys zs = true -> pf_lex p xs zs = true.
  Proof.
    revert ys zs. induction xs as [|x xs IH]; intros ys zs Htr H1 H2.
    - rewrite pf_lex_nil_l in H1. discriminate.
    - destruct ys as [|y ys]; [rewrite pf_lex_nil_r in H1; discriminate|].
      destruct zs as [|z zs]; [rewrite pf_lex_nil_r in H2; discriminate|].
      rewrite pf_lex_cons in H1, H2. rewrite pf_lex_cons. apply orb_true_iff in H1 as [Gxy|Hr1]; apply orb_true_iff in H2 as [Gyz|Hr2].
      + apply orb_true_iff. left. apply (Htr x y z); [left; reflexivity | left; reflexivity | left; reflexivity | exact Gxy | exact Gyz].
      + apply andb_true_iff in Hr2 as [Eyz _]. apply pf_teq_eq in Eyz. subst z.
        apply orb_true_iff. left. exact Gxy.
      + apply andb_true_iff in Hr1 as [Exy _]. apply pf_teq_eq in Exy. subst y.
        apply orb_true_iff. left. exact Gyz.
      + apply andb_true_iff in Hr1 as [Exy Lxy]. apply andb_true_iff in Hr2 as [Eyz Lyz].
        apply pf_teq_eq in Exy. apply pf_teq_eq in Eyz. subst y z.
        apply orb_true_iff. right. apply andb_true_iff. split; [apply pf_teq_refl|].
        apply (IH ys zs); [|exact Lxy|exact Lyz].
        intros x' y' z' Hx' Hy' Hz' G1 G2. apply (Htr x' y' z');
          [right; exact Hx' | right; exact Hy' | right; exact Hz' | exact G1 | exact G2].
  Qed.

  Lemma pf_argc_trans (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t u : tm) :
    (forall x y z, In x (term_args s) -> In y (term_args t) -> In z (term_args u) ->
       G p x y = true -> G p y z = true -> G p x z = true) ->
    pf_argc p s t = true -> pf_argc p t u = true -> pf_argc p s u = true.
  Proof.
    intros Htr H1 H2. destruct s, t, u; cbn in H1, H2 |- *; try discriminate.
    - apply andb_true_iff in H1 as [L1 X1]. apply andb_true_iff in H2 as [L2 X2].
      rewrite Nat.eqb_eq in L1, L2. apply andb_true_iff. split.
      + rewrite Nat.eqb_eq. lia.
      + apply (pf_lex_trans p args args0 args1); [exact Htr | exact X1 | exact X2].
    - eapply Htr; [cbn; left; reflexivity | cbn; left; reflexivity | cbn; left; reflexivity | exact H1 | exact H2].
    - eapply Htr; [cbn; left; reflexivity | cbn; left; reflexivity | cbn; left; reflexivity | exact H1 | exact H2].
  Qed.

  Lemma pf_hb_trans (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t u : tm) :
    (forall x y z, In x (term_args s) -> In y (term_args t) -> In z (term_args u) ->
       G p x y = true -> G p y z = true -> G p x z = true) ->
    pf_hb p s t = true -> pf_hb p t u = true -> pf_hb p s u = true.
  Proof.
    intros Htr H1 H2.
    apply pf_hb_iff in H1 as (hs & ht & Es & Et & A1).
    apply pf_hb_iff in H2 as (ht2 & hu & Et2 & Eu & A2).
    rewrite Et in Et2. injection Et2 as E2. subst ht2.
    apply pf_hb_iff. exists hs, hu. split; [exact Es|]. split; [exact Eu|].
    destruct A1 as [[Heq1 Harg1]|P1]; destruct A2 as [[Heq2 Harg2]|P2].
    - left. split; [congruence|]. eapply pf_argc_trans; eauto.
    - right. subst hs. exact P2.
    - right. subst hu. exact P1.
    - right. eapply pf_PG_trans; eauto.
  Qed.

  Lemma pf_abv_elim (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    pf_abv p s t = true -> forall w, In w (term_args t) -> G p s w = true.
  Proof.
    intro H. unfold pf_abv in H. destruct t; cbn in H; intros w Hw; cbn in Hw; try contradiction.
    - exact (proj1 (forallb_forall _ _) H w Hw).
    - destruct Hw as [<-|[]]. exact H.
    - destruct Hw as [<-|[]]. exact H.
  Qed.

  Lemma pf_abv_intro (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    (forall w, In w (term_args t) -> G p s w = true) -> pf_abv p s t = true.
  Proof.
    intro H. unfold pf_abv. destruct t; cbn; try reflexivity.
    - apply forallb_forall. intros w Hw. apply H. exact Hw.
    - apply H. left. reflexivity.
    - apply H. left. reflexivity.
  Qed.

  Lemma pf_sub_intro (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t si : tm) :
    In si (term_args s) -> (TE si t = true \/ G p si t = true) -> pf_sub p s t = true.
  Proof.
    intros Hin Hr. unfold pf_sub. destruct s; cbn in Hin |- *; try contradiction.
    - rewrite existsb_exists. exists si. split; [exact Hin|].
      apply orb_true_iff. tauto.
    - destruct Hin as [<-|[]]. apply orb_true_iff. tauto.
    - destruct Hin as [<-|[]]. apply orb_true_iff. tauto.
  Qed.

  Lemma pf_sub_elim (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    pf_sub p s t = true ->
    exists si, In si (term_args s) /\ (TE si t = true \/ G p si t = true).
  Proof.
    intro H. unfold pf_sub in H. destruct s as [x|f ss|a s0|k s0|g|sk|o ty]; cbn in H; try discriminate.
    - rewrite existsb_exists in H. destruct H as [si [Hin H]].
      exists si. split; [exact Hin | apply orb_true_iff in H; exact H].
    - apply orb_true_iff in H. exists s0. split; [left; reflexivity | exact H].
    - apply orb_true_iff in H. exists s0. split; [left; reflexivity | exact H].
  Qed.


  (* ---------------------------------------------------------------- *)
  (* Decomposition of G, transitivity, irreflexivity.                 *)
  (* ---------------------------------------------------------------- *)

  Lemma pf_G_sub (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    pf_sub p s t = true -> G p s t = true.
  Proof. intro H. rewrite pf_G_unfold, H. reflexivity. Qed.

  Lemma pf_G_hbabv (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    pf_abv p s t = true -> pf_hb p s t = true -> G p s t = true.
  Proof.
    intros H1 H2. rewrite pf_G_unfold, H1, H2. apply orb_true_iff. right. reflexivity.
  Qed.

  Lemma pf_G_cases (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) :
    G p s t = true -> pf_sub p s t = true \/ (pf_abv p s t = true /\ pf_hb p s t = true).
  Proof.
    intro H. rewrite pf_G_unfold in H. apply orb_true_iff in H as [H|H].
    - left. exact H.
    - right. apply andb_true_iff in H. exact H.
  Qed.

  Lemma pf_G_arg (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s u : tm) :
    In u (term_args s) -> G p s u = true.
  Proof.
    intro Hin. apply pf_G_sub. apply (pf_sub_intro p s u u Hin). left. apply pf_teq_refl.
  Qed.

  Lemma pf_G_var (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s : tm) :
    term_head s = None -> forall t, G p s t = false.
  Proof.
    intros H t. destruct (G p s t) eqn:E; [|reflexivity]. exfalso.
    destruct (pf_G_cases p s t E) as [Hs|[_ Hh]].
    - apply pf_sub_elim in Hs as (si & Hin & _).
      destruct s; cbn in H, Hin; first [discriminate | contradiction].
    - apply pf_hb_iff in Hh as (hs & ht & Es & _). rewrite H in Es. discriminate.
  Qed.

  Lemma pf_A_n (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (n : nat) :
    forall s t w, term_size s <= n -> G p s t = true -> In w (term_args t) -> G p s w = true.
  Proof.
    induction n as [|n IH]; intros s t w Hs H Hw.
    - pose proof (pf_size_pos s). lia.
    - destruct (pf_G_cases p s t H) as [Hsub|[Habv Hhb]].
      + apply pf_sub_elim in Hsub as (si & Hin & [E|Gi]).
        * apply pf_teq_eq in E. rewrite E in Hin.
          apply pf_G_sub. apply (pf_sub_intro p s w t Hin). right. apply pf_G_arg. exact Hw.
        * pose proof (pf_sub_lt s si Hin) as Hlt.
          apply pf_G_sub. apply (pf_sub_intro p s w si Hin). right.
          apply (IH si t w); [lia | exact Gi | exact Hw].
      + exact (pf_abv_elim p s t Habv w Hw).
  Qed.

  Lemma pf_trans_n (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (n : nat) :
    forall s t u, term_size s + term_size t + term_size u <= n ->
      G p s t = true -> G p t u = true -> G p s u = true.
  Proof.
    induction n as [|n IH]; intros s t u Hn H1 H2.
    - pose proof (pf_size_pos s). lia.
    - destruct (pf_G_cases p t u H2) as [Hsub2|[Habv2 Hhb2]].
      + apply pf_sub_elim in Hsub2 as (ti & Hin & [E|Gi]).
        * apply pf_teq_eq in E. rewrite E in Hin.
          exact (pf_A_n p (term_size s) s t u (Nat.le_refl _) H1 Hin).
        * pose proof (pf_A_n p (term_size s) s t ti (Nat.le_refl _) H1 Hin) as Gsti.
          pose proof (pf_sub_lt t ti Hin) as Hlt.
          apply (IH s ti u); [lia | exact Gsti | exact Gi].
      + destruct (pf_G_cases p s t H1) as [Hsub1|[Habv1 Hhb1]].
        * apply pf_sub_elim in Hsub1 as (si & Hin & [E|Gi]).
          -- apply pf_teq_eq in E. rewrite E in Hin.
             apply pf_G_sub. apply (pf_sub_intro p s u t Hin). right. exact H2.
          -- pose proof (pf_sub_lt s si Hin) as Hlt.
             apply pf_G_sub. apply (pf_sub_intro p s u si Hin). right.
             apply (IH si t u); [lia | exact Gi | exact H2].
        * apply pf_G_hbabv.
          -- apply pf_abv_intro. intros w Hw.
             pose proof (pf_sub_lt u w Hw) as Hlt.
             apply (IH s t w); [lia | exact H1 | exact (pf_abv_elim p t u Habv2 w Hw)].
          -- apply (pf_hb_trans p s t u); [|exact Hhb1|exact Hhb2].
             intros x y z Hx Hy Hz G1 G2.
             pose proof (pf_sub_lt s x Hx) as L1.
             pose proof (pf_sub_lt t y Hy) as L2.
             pose proof (pf_sub_lt u z Hz) as L3.
             apply (IH x y z); [lia | exact G1 | exact G2].
  Qed.

  Lemma pf_trans (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t u : tm) :
    G p s t = true -> G p t u = true -> G p s u = true.
  Proof. exact (pf_trans_n p _ s t u (Nat.le_refl _)). Qed.

  Lemma pf_lex_irr (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (xs : list tm) :
    (forall x, In x xs -> G p x x = false) -> pf_lex p xs xs = false.
  Proof.
    induction xs as [|x xs IH]; intro H; [reflexivity|].
    rewrite pf_lex_cons, (H x (or_introl eq_refl)), (pf_teq_refl x). cbn.
    apply IH. intros y Hy. apply H. right. exact Hy.
  Qed.

  Lemma pf_irr_n (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (n : nat) :
    forall t, term_size t <= n -> G p t t = false.
  Proof.
    induction n as [|n IH]; intros t Hs; [pose proof (pf_size_pos t); lia|].
    destruct (G p t t) eqn:E; [|reflexivity]. exfalso.
    destruct (pf_G_cases p t t E) as [Hsub|[_ Hhb]].
    - apply pf_sub_elim in Hsub as (si & Hin & [Eq|Gi]).
      + apply pf_teq_eq in Eq. pose proof (pf_sub_lt t si Hin) as Hlt. rewrite Eq in Hlt. lia.
      + pose proof (pf_sub_lt t si Hin) as Hlt.
        pose proof (pf_G_arg p t si Hin) as G1.
        pose proof (pf_trans p si t si Gi G1) as G2.
        rewrite (IH si) in G2; [discriminate | lia].
    - apply pf_hb_iff in Hhb as (hs & ht & Es & Et & [[Heq Harg]|HP]).
      + unfold pf_argc in Harg.
        destruct t as [x|f ss|a s0|k s0|g|sk|o ty]; cbn in Harg; try discriminate.
        * apply andb_true_iff in Harg as [_ Hl]. rewrite pf_lex_irr in Hl; [discriminate|].
          intros x Hx. apply IH. pose proof (pf_in_size ss x Hx). cbn in Hs. lia.
        * rewrite (IH s0) in Harg; [discriminate | cbn in Hs; lia].
        * rewrite (IH s0) in Harg; [discriminate | cbn in Hs; lia].
      + rewrite Es in Et. injection Et as Eh. subst ht.
        rewrite pf_PG_irrefl in HP. discriminate.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Substitution.                                                    *)
  (* ---------------------------------------------------------------- *)

  Local Notation TS := Spec.base_decide_sound.tm_subst.

  Lemma pf_subst_sym (sigma : V -> tm) (f : Sym) (ss : list tm) :
    TS sigma (t_sym f ss) = t_sym f (map (TS sigma) ss).
  Proof.
    induction ss as [|a ss IH]; [reflexivity|].
    first [ (cbn in IH |- *; injection IH as IH; rewrite IH; reflexivity)
          | (simpl in IH |- *; congruence) ].
  Qed.

  Lemma pf_subst_hd (sigma : V -> tm) (t : tm) (h : hd) :
    term_head t = Some h ->
    term_head (TS sigma t) = Some h /\ term_args (TS sigma t) = map (TS sigma) (term_args t).
  Proof.
    destruct t as [x|f ss|a s0|k s0|g|sk|o ty]; intro H.
    - discriminate.
    - rewrite pf_subst_sym. cbn in H |- *. split; [exact H | reflexivity].
    - cbn in H |- *. split; [exact H | reflexivity].
    - cbn in H |- *. split; [exact H | reflexivity].
    - cbn in H |- *. split; [exact H | reflexivity].
    - cbn in H |- *. split; [exact H | reflexivity].
    - cbn in H |- *. split; [exact H | reflexivity].
  Qed.

  Lemma pf_args_head (s x : tm) : In x (term_args s) -> exists h, term_head s = Some h.
  Proof.
    intro H. destruct s; cbn in H |- *; try contradiction; eexists; reflexivity.
  Qed.

  Lemma pf_subst_in_args (sigma : V -> tm) (s x : tm) :
    In x (term_args s) -> In (TS sigma x) (term_args (TS sigma s)).
  Proof.
    intro H. destruct (pf_args_head s x H) as [h Hh].
    destruct (pf_subst_hd sigma s h Hh) as [_ Ha]. rewrite Ha. apply in_map. exact H.
  Qed.

  Lemma pf_lex_map (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (sigma : V -> tm) (xs ys : list tm) :
    (forall x y, In x xs -> In y ys -> G p x y = true -> G p (TS sigma x) (TS sigma y) = true) ->
    pf_lex p xs ys = true -> pf_lex p (map (TS sigma) xs) (map (TS sigma) ys) = true.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros ys Hf H.
    - rewrite pf_lex_nil_l in H. discriminate.
    - destruct ys as [|y ys]; [rewrite pf_lex_nil_r in H; discriminate|].
      rewrite pf_lex_cons in H. cbn [map]. rewrite pf_lex_cons.
      apply orb_true_iff in H as [Hg|Hr]; apply orb_true_iff.
      + left. apply Hf; [left; reflexivity | left; reflexivity | exact Hg].
      + right. apply andb_true_iff in Hr as [E L]. apply pf_teq_eq in E. subst y.
        apply andb_true_iff. split; [apply pf_teq_refl|].
        apply IH; [|exact L].
        intros x' y' Hx' Hy' G1. apply Hf; [right; exact Hx' | right; exact Hy' | exact G1].
  Qed.

  Lemma pf_argc_subst (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (sigma : V -> tm) (s t : tm) :
    (forall x y, In x (term_args s) -> In y (term_args t) -> G p x y = true ->
       G p (TS sigma x) (TS sigma y) = true) ->
    pf_argc p s t = true -> pf_argc p (TS sigma s) (TS sigma t) = true.
  Proof.
    intros Hf H.
    destruct s as [x|f ss|a s0|k s0|g|sk|o ty]; destruct t as [y|f' ts|a' t0|k' t0|g'|sk'|o' ty'];
      cbn in H; try discriminate.
    - rewrite !pf_subst_sym. cbn [pf_argc].
      apply andb_true_iff in H as [L X]. apply andb_true_iff. split.
      + rewrite !length_map. exact L.
      + apply pf_lex_map; [exact Hf | exact X].
    - cbn. apply Hf; [left; reflexivity | left; reflexivity | exact H].
    - cbn. apply Hf; [left; reflexivity | left; reflexivity | exact H].
  Qed.

  Lemma pf_subst_n (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (sigma : V -> tm) (n : nat) :
    forall s t, term_size s + term_size t <= n -> G p s t = true ->
      G p (TS sigma s) (TS sigma t) = true.
  Proof.
    induction n as [|n IH]; intros s t Hn H; [pose proof (pf_size_pos s); lia|].
    destruct (pf_G_cases p s t H) as [Hsub|[Habv Hhb]].
    - apply pf_sub_elim in Hsub as (si & Hin & Hr).
      pose proof (pf_sub_lt s si Hin) as Hlt.
      apply pf_G_sub. apply (pf_sub_intro p (TS sigma s) (TS sigma t) (TS sigma si));
        [apply pf_subst_in_args; exact Hin|].
      destruct Hr as [E|Gi].
      + left. apply pf_teq_eq in E. rewrite E. apply pf_teq_refl.
      + right. apply (IH si t); [lia | exact Gi].
    - apply pf_hb_iff in Hhb as (hs & ht & Es & Et & Hh).
      destruct (pf_subst_hd sigma s hs Es) as [Es' As].
      destruct (pf_subst_hd sigma t ht Et) as [Et' At].
      apply pf_G_hbabv.
      + apply pf_abv_intro. intros w Hw. rewrite At in Hw.
        apply in_map_iff in Hw as (y & <- & Hy).
        pose proof (pf_sub_lt t y Hy) as Hlt.
        apply (IH s y); [lia | exact (pf_abv_elim p s t Habv y Hy)].
      + apply pf_hb_iff. exists hs, ht. split; [exact Es'|]. split; [exact Et'|].
        destruct Hh as [[Heq Harg]|HP]; [|right; exact HP].
        left. split; [exact Heq|].
        apply pf_argc_subst; [|exact Harg].
        intros x y Hx Hy Gxy.
        pose proof (pf_sub_lt s x Hx) as L1. pose proof (pf_sub_lt t y Hy) as L2.
        apply (IH x y); [lia | exact Gxy].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Context.                                                         *)
  (* ---------------------------------------------------------------- *)

  Lemma pf_lex_ctx (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (s t : tm) (H : G p s t = true)
        (l1 l2 : list tm) : pf_lex p (l1 ++ s :: l2) (l1 ++ t :: l2) = true.
  Proof.
    induction l1 as [|x l1 IH].
    - cbn [app]. rewrite pf_lex_cons, H. reflexivity.
    - cbn [app]. rewrite pf_lex_cons. apply orb_true_iff. right.
      apply andb_true_iff. split; [apply pf_teq_refl | exact IH].
  Qed.

  Lemma pf_ctx_att (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (a : Att) (s t : tm) :
    G p s t = true -> G p (t_att a s) (t_att a t) = true.
  Proof.
    intro H. apply pf_G_hbabv.
    - apply pf_abv_intro. intros w Hw. cbn in Hw. destruct Hw as [<-|[]].
      apply pf_G_sub. apply (pf_sub_intro p _ _ s); [left; reflexivity | right; exact H].
    - apply pf_hb_iff. exists (h_att a), (h_att a).
      split; [reflexivity|]. split; [reflexivity|].
      left. split; [reflexivity|]. exact H.
  Qed.

  Lemma pf_ctx_fk (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (k : Fk) (s t : tm) :
    G p s t = true -> G p (t_fk k s) (t_fk k t) = true.
  Proof.
    intro H. apply pf_G_hbabv.
    - apply pf_abv_intro. intros w Hw. cbn in Hw. destruct Hw as [<-|[]].
      apply pf_G_sub. apply (pf_sub_intro p _ _ s); [left; reflexivity | right; exact H].
    - apply pf_hb_iff. exists (h_fk k), (h_fk k).
      split; [reflexivity|]. split; [reflexivity|].
      left. split; [reflexivity|]. exact H.
  Qed.

  Lemma pf_ctx_sym (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (f : Sym) (s t : tm) (l1 l2 : list tm) :
    G p s t = true -> G p (t_sym f (l1 ++ s :: l2)) (t_sym f (l1 ++ t :: l2)) = true.
  Proof.
    intro H. apply pf_G_hbabv.
    - apply pf_abv_intro. intros w Hw. cbn in Hw. apply in_app_or in Hw as [Hw|[Hw|Hw]].
      + apply pf_G_arg. cbn. apply in_or_app. left. exact Hw.
      + subst w. apply pf_G_sub.
        apply (pf_sub_intro p _ _ s); [cbn; apply in_or_app; right; left; reflexivity | right; exact H].
      + apply pf_G_arg. cbn. apply in_or_app. right. right. exact Hw.
    - apply pf_hb_iff. exists (h_sym f), (h_sym f).
      split; [reflexivity|]. split; [reflexivity|].
      left. split; [reflexivity|].
      cbn [pf_argc]. apply andb_true_iff. split.
      + apply Nat.eqb_eq. rewrite !length_app. reflexivity.
      + apply pf_lex_ctx. exact H.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Well-foundedness.                                                *)
  (* ---------------------------------------------------------------- *)

  Definition pf_R (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (u v : tm) : Prop := G p v u = true.

  Definition pf_Rl (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (ys xs : list tm) : Prop :=
    length ys = length xs /\ pf_lex p xs ys = true /\ forall y, In y ys -> Acc (pf_R p) y.

  Definition pf_L (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (u s : tm) : Prop :=
    pf_argc p s u = true /\ forall a, In a (term_args u) -> Acc (pf_R p) a.

  Lemma pf_lex_acc (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (n : nat) :
    forall xs : list tm, length xs = n ->
      (forall x, In x xs -> Acc (pf_R p) x) -> Acc (pf_Rl p) xs.
  Proof.
    induction n as [|n IHn]; intros xs Hl Hacc.
    - destruct xs; [|discriminate]. constructor. intros ys (Hy & H & _).
      cbn in Hy. destruct ys; [|discriminate]. cbn in H. discriminate.
    - destruct xs as [|x xs]; [discriminate|]. cbn in Hl. injection Hl as Hl.
      assert (C : forall x, Acc (pf_R p) x -> forall xs, Acc (pf_Rl p) xs -> length xs = n ->
                (forall y, In y xs -> Acc (pf_R p) y) -> Acc (pf_Rl p) (x :: xs)).
      { intros x0 Hx. induction Hx as [x0 _ IHx]. intros xs0 Hxs'.
        induction Hxs' as [xs0 _ IHxs]. intros Hl0 Hxs0.
        constructor. intros zs (Hlen & Hz & Hzacc).
        destruct zs as [|y ys]; [rewrite pf_lex_nil_r in Hz; discriminate|].
        cbn in Hlen. injection Hlen as Hlen.
        rewrite pf_lex_cons in Hz. apply orb_true_iff in Hz as [Gxy|Hr].
        - assert (Hys : forall y0, In y0 ys -> Acc (pf_R p) y0) by
            (intros y0 Hy0; apply Hzacc; right; exact Hy0).
          assert (Hyacc : Acc (pf_R p) y) by (apply Hzacc; left; reflexivity).
          apply (IHx y Gxy ys (IHn ys (eq_trans Hlen Hl0) Hys)); [exact (eq_trans Hlen Hl0) | exact Hys].
        - apply andb_true_iff in Hr as [E L]. apply pf_teq_eq in E. subst y.
          assert (Hys : forall y0, In y0 ys -> Acc (pf_R p) y0) by
            (intros y0 Hy0; apply Hzacc; right; exact Hy0).
          apply (IHxs ys); [exact (conj Hlen (conj L Hys)) | exact (eq_trans Hlen Hl0) | exact Hys]. }
      apply C.
      + apply Hacc. left. reflexivity.
      + apply IHn; [exact Hl | intros y Hy; apply Hacc; right; exact Hy].
      + exact Hl.
      + intros y Hy. apply Hacc. right. exact Hy.
  Qed.

  Lemma pf_L_acc (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (xs : list tm) :
    Acc (pf_Rl p) xs -> forall s, term_args s = xs ->
      (forall a, In a (term_args s) -> Acc (pf_R p) a) -> Acc (pf_L p) s.
  Proof.
    intro Hacc. induction Hacc as [xs _ IH]. intros s Hs Hargs.
    constructor. intros u (Harg & Hua).
    assert (Hr : pf_Rl p (term_args u) xs).
    { subst xs. unfold pf_Rl. unfold pf_argc in Harg.
      destruct s as [x|f ss|a s0|k s0|g|sk|o ty]; destruct u as [y|f' ts|a' t0|k' t0|g'|sk'|o' ty'];
        cbn in Harg |- *; try discriminate.
      - apply andb_true_iff in Harg as [L X]. apply Nat.eqb_eq in L.
        split; [symmetry; exact L | split; [exact X | exact Hua]].
      - split; [reflexivity|]. split; [|exact Hua].
        first [ (rewrite pf_lex_cons, Harg; reflexivity) | (rewrite Harg; reflexivity) | (cbn; rewrite Harg; reflexivity) ].
      - split; [reflexivity|]. split; [|exact Hua].
        first [ (rewrite pf_lex_cons, Harg; reflexivity) | (rewrite Harg; reflexivity) | (cbn; rewrite Harg; reflexivity) ]. }
    exact (IH (term_args u) Hr u eq_refl Hua).
  Qed.

  Definition pf_fidx (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (h : hd) : nat :=
    match PI p h with Some i => i | None => 0 end.

  Lemma pf_PG_idx (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (h h' : hd) :
    PG p h h' = true -> pf_fidx p h' < pf_fidx p h.
  Proof.
    unfold prec_gt, pf_fidx.
    destruct (PI p h) as [i|]; destruct (PI p h') as [j|]; cbn; try discriminate.
    intro H. apply Nat.ltb_lt in H. exact H.
  Qed.

  Lemma pf_head_acc (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) (n : nat) :
    forall h, pf_fidx p h < n -> Acc (fun h' h0 => PG p h0 h' = true) h.
  Proof.
    induction n as [|n IHn]; intros h Hh; [lia|].
    constructor. intros h' Hh'. apply IHn. pose proof (pf_PG_idx p h h' Hh'). lia.
  Qed.

  Lemma pf_head_wf (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) :
    well_founded (fun h' h0 : hd => PG p h0 h' = true).
  Proof. intro h. apply (pf_head_acc p (S (pf_fidx p h))). lia. Qed.

  Lemma pf_acc_head (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) :
    forall (h : hd) (s : tm), term_head s = Some h ->
      (forall a, In a (term_args s) -> Acc (pf_R p) a) -> Acc (pf_R p) s.
  Proof.
    intro h. induction (pf_head_wf p h) as [h _ IHh]. intros s Hs Hargs.
    assert (Hin : Acc (pf_L p) s).
    { exact (pf_L_acc p (term_args s) (pf_lex_acc p (length (term_args s)) (term_args s) eq_refl Hargs)
               s eq_refl Hargs). }
    revert Hs Hargs. induction Hin as [s _ IHs]. intros Hs Hargs.
    constructor. intros u Gsu.
    assert (key : forall n u, term_size u <= n -> G p s u = true -> Acc (pf_R p) u).
    { induction n as [|n IHn]; intros u0 Hu Hg; [pose proof (pf_size_pos u0); lia|].
      destruct (pf_G_cases p s u0 Hg) as [Hsub|[Habv Hhb]].
      - apply pf_sub_elim in Hsub as (si & Hin & [E|Gi]).
        + apply pf_teq_eq in E. rewrite <- E. apply Hargs. exact Hin.
        + exact (Acc_inv (Hargs si Hin) Gi).
      - apply pf_hb_iff in Hhb as (hs & ht & Es & Et & Hh).
        assert (Hua : forall a, In a (term_args u0) -> Acc (pf_R p) a).
        { intros a Ha. pose proof (pf_sub_lt u0 a Ha) as Hlt.
          apply IHn; [lia | exact (pf_abv_elim p s u0 Habv a Ha)]. }
        rewrite Hs in Es. injection Es as Es. subst hs.
        destruct Hh as [[Heq Harg]|HP].
        + subst ht. apply (IHs u0); [split; [exact Harg | exact Hua] | exact Et | exact Hua].
        + exact (IHh ht HP u0 Et Hua). }
    exact (key (term_size u) u (Nat.le_refl _) Gsu).
  Qed.

  Lemma pf_wf (p : lpo_prec Ty Sym Fk Att Gen Sk Obj) : well_founded (pf_R p).
  Proof.
    assert (H : forall n t, term_size t <= n -> Acc (pf_R p) t).
    { induction n as [|n IHn]; intros t Ht; [pose proof (pf_size_pos t); lia|].
      destruct (term_head t) as [h|] eqn:Eh.
      - apply (pf_acc_head p h t Eh). intros a Ha. apply IHn.
        pose proof (pf_sub_lt t a Ha). lia.
      - constructor. intros u Hu. unfold pf_R in Hu.
        rewrite (pf_G_var p t Eh u) in Hu. discriminate. }
    intro t. exact (H _ t (Nat.le_refl _)).
  Qed.

End Pf.

(* ------------------------------------------------------------------ *)
(* The five propositions.                                              *)
(* ------------------------------------------------------------------ *)

Theorem lpo_irreflexive_proof : lpo_irreflexive.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p t.
  eapply pf_irr_n. apply Nat.le_refl.
Qed.

Theorem lpo_transitive_proof : lpo_transitive.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p s t u H1 H2.
  eapply pf_trans; eassumption.
Qed.

Theorem lpo_well_founded_proof : lpo_well_founded.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p.
  exact (pf_wf V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p).
Qed.

Theorem lpo_closed_under_subst_proof : lpo_closed_under_subst.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p sigma s t H.
  eapply pf_subst_n; [apply Nat.le_refl | exact H].
Qed.

Theorem lpo_closed_under_context_proof : lpo_closed_under_context.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od p s t H.
  split; [|split].
  - intro a. apply pf_ctx_att. exact H.
  - intro k. apply pf_ctx_fk. exact H.
  - intros f l1 l2. apply pf_ctx_sym. exact H.
Qed.

