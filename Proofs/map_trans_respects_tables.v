(* Helpers for piece map-trans-respects (part 1): symbol-table lookups of
   a collage's theory, kb_sort inversion/intro, monotonicity of sorts and
   of provable equality in the list of declared external values.
   Used by Proofs/map_trans_respects_core.v. No axioms. *)

From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_mapping_eqs
  Spec.base_talg Spec.sigma_types_iff Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_decide_sound.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Part 1. Symbol-table lookups of a collage's theory.                  *)
(* ------------------------------------------------------------------ *)

Section Tables.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation seqb := (srt_eqb Tyd End).

  Lemma heqb_eq : forall h g, heqb h g = true -> h = g.
  Proof.
    intros h g; destruct h; destruct g; cbn; try discriminate;
    repeat match goal with
           | |- context [if ?d ?a ?b then _ else _] =>
               destruct (d a b); [|discriminate]
           end; intros _; subst; reflexivity.
  Qed.

  Lemma heqb_refl : forall h, heqb h h = true.
  Proof.
    intros h; destruct h; cbn;
    repeat match goal with
           | |- context [if ?d ?a ?a then _ else _] =>
               destruct (d a a) as [_|C]; [|exfalso; apply C; reflexivity]
           end; reflexivity.
  Qed.

  Lemma lk_app : forall h (l1 l2 : list (hd * (list srt * srt))),
    symlook h (l1 ++ l2) =
    match symlook h l1 with Some e => Some e | None => symlook h l2 end.
  Proof.
    intros h; induction l1 as [|[h' e] l1 IH]; intros l2; cbn; [reflexivity|].
    destruct (heqb h h'); [reflexivity | apply IH].
  Qed.

  Lemma lk_none : forall h (l : list (hd * (list srt * srt))),
    (forall e, In e l -> heqb h (fst e) = false) -> symlook h l = None.
  Proof.
    intros h; induction l as [|[h' e] l IH]; intros H; cbn; [reflexivity|].
    pose proof (H (h', e) (or_introl eq_refl)) as H0; cbn in H0.
    rewrite H0. apply IH.
    intros e' He'. apply H. right. exact He'.
  Qed.

  Lemma lk_in : forall h (l : list (hd * (list srt * srt))) e,
    symlook h l = Some e -> In (h, e) l.
  Proof.
    intros h; induction l as [|[h' e'] l IH]; intros e H; cbn in H;
      [discriminate|].
    destruct (heqb h h') eqn:E.
    - apply heqb_eq in E. subst. injection H as <-. left. reflexivity.
    - right. apply IH, H.
  Qed.

  (* The external values a collage's equations hold. *)
  Definition col_objs (C : col) : list (Obj * Ty) :=
    flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
             (col_eqs C).

  Lemma lk_obj_in : forall (C : col) o ty,
    In (o, ty) (col_objs C) ->
    symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) (kb_syms (col_to_kb C))
    = Some ([], inl ty).
  Proof.
    intros C o ty Hin. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite lk_app.
    assert (Hobj : symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty)
                     (kb_obj_entries C) = Some ([], inl ty)).
    { unfold kb_obj_entries. unfold col_objs in Hin. revert Hin.
      generalize (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
                           (col_eqs C)) as L.
      induction L as [|[p q] L IH]; intros Hin; [destruct Hin|].
      cbn. destruct (Tyd ty q) as [->|Hne].
      - destruct (Objd o p) as [->|Hne2].
        + reflexivity.
        + destruct Hin as [Hin|Hin]; [injection Hin as <- ; contradiction|].
          apply IH, Hin.
      - destruct Hin as [Hin|Hin]; [injection Hin as <- <-; contradiction|].
        apply IH, Hin. }
    rewrite Hobj. reflexivity.
  Qed.

  Lemma lk_obj_out : forall (C : col) o ty e,
    symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) (kb_syms (col_to_kb C))
    = Some e -> e = ([], inl ty) /\ In (o, ty) (col_objs C).
  Proof.
    intros C o ty e H. apply lk_in in H.
    cbn [col_to_kb kb_syms] in H. unfold kb_syms_of in H.
    repeat rewrite in_app_iff in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      try (apply in_map_iff in H; destruct H as [p [Heq _]];
           destruct p as [p1 p2]; cbn in Heq; try discriminate; fail).
    apply in_map_iff in H. destruct H as [[p q] [Heq Hp]].
    cbn in Heq. injection Heq as <- <- <-. split; [reflexivity|].
    unfold kb_obj_entries in *. 
    exact Hp.
  Qed.

  Lemma lk_obj_part_none : forall (C : col) h,
    (forall o ty, heqb h (h_obj Ty Sym Fk Att Gen Sk Obj o ty) = false) ->
    symlook h (kb_obj_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_obj_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma lk_sym_part_none : forall (C : col) h,
    (forall f, heqb h (h_sym Ty Sym Fk Att Gen Sk Obj f) = false) ->
    symlook h (kb_sym_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_sym_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma lk_fk_part_none : forall (C : col) h,
    (forall f, heqb h (h_fk Ty Sym Fk Att Gen Sk Obj f) = false) ->
    symlook h (kb_fk_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_fk_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma lk_att_part_none : forall (C : col) h,
    (forall f, heqb h (h_att Ty Sym Fk Att Gen Sk Obj f) = false) ->
    symlook h (kb_att_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_att_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma lk_gen_part_none : forall (C : col) h, col_gens C = [] ->
    symlook h (kb_gen_entries C) = None.
  Proof. intros C h H. unfold kb_gen_entries. rewrite H. reflexivity. Qed.

  Lemma lk_sk_part_none : forall (C : col) h, col_sks C = [] ->
    symlook h (kb_sk_entries C) = None.
  Proof. intros C h H. unfold kb_sk_entries. rewrite H. reflexivity. Qed.

  Lemma lk_sym : forall (C : col) f,
    col_gens C = [] -> col_sks C = [] ->
    symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) (kb_syms (col_to_kb C)) =
    match assoc_lookup Symd f (sig_syms (col_sig C)) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros C f Hg Hs. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    unfold kb_sym_entries at 1.
    assert (Hm : forall L, symlook (h_sym Ty Sym Fk Att Gen Sk Obj f)
        (map (fun p : Sym * (list Ty * Ty) =>
           (h_sym Ty Sym Fk Att Gen Sk Obj (fst p),
            (map inl (fst (snd p)), inl (snd (snd p))))) L) =
        match assoc_lookup Symd f L with
        | Some (d, c) => Some (map inl d, inl c)
        | None => None
        end).
    { induction L as [|[g [d c]] L IH]; [reflexivity|]. cbn.
      destruct (Symd f g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Symd f (sig_syms (col_sig C))) as [[d c]|];
      [reflexivity|].
    rewrite lk_fk_part_none by reflexivity.
    rewrite lk_att_part_none by reflexivity.
    rewrite lk_gen_part_none by exact Hg.
    rewrite lk_sk_part_none by exact Hs. reflexivity.
  Qed.

  Lemma lk_fk : forall (C : col) k,
    col_gens C = [] -> col_sks C = [] ->
    symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms (col_to_kb C)) =
    match assoc_lookup Fkd k (col_fks C) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros C k Hg Hs. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    unfold kb_fk_entries at 1.
    assert (Hm : forall L, symlook (h_fk Ty Sym Fk Att Gen Sk Obj k)
        (map (fun p : Fk * (En * En) =>
           (h_fk Ty Sym Fk Att Gen Sk Obj (fst p),
            ([inr (fst (snd p))], inr (snd (snd p))))) L) =
        match assoc_lookup Fkd k L with
        | Some (a, b) => Some ([inr a], inr b)
        | None => None
        end).
    { induction L as [|[g [a b]] L IH]; [reflexivity|]. cbn.
      destruct (Fkd k g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Fkd k (col_fks C)) as [[a b]|]; [reflexivity|].
    rewrite lk_att_part_none by reflexivity.
    rewrite lk_gen_part_none by exact Hg.
    rewrite lk_sk_part_none by exact Hs. reflexivity.
  Qed.

  Lemma lk_att : forall (C : col) a,
    col_gens C = [] -> col_sks C = [] ->
    symlook (h_att Ty Sym Fk Att Gen Sk Obj a) (kb_syms (col_to_kb C)) =
    match assoc_lookup Attd a (col_atts C) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros C a Hg Hs. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    unfold kb_att_entries at 1.
    assert (Hm : forall L, symlook (h_att Ty Sym Fk Att Gen Sk Obj a)
        (map (fun p : Att * (En * Ty) =>
           (h_att Ty Sym Fk Att Gen Sk Obj (fst p),
            ([inr (fst (snd p))], inl (snd (snd p))))) L) =
        match assoc_lookup Attd a L with
        | Some (e, t) => Some ([inr e], inl t)
        | None => None
        end).
    { induction L as [|[g [e t]] L IH]; [reflexivity|]. cbn.
      destruct (Attd a g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Attd a (col_atts C)) as [[e t]|]; [reflexivity|].
    rewrite lk_gen_part_none by exact Hg.
    rewrite lk_sk_part_none by exact Hs. reflexivity.
  Qed.

  (* ---- the sort of a term against a symbol table ---- *)

  Lemma seqb_refl : forall s : srt, seqb s s = true.
  Proof.
    intros [a|a]; cbn; [destruct (Tyd a a) as [_|C] | destruct (End a a) as [_|C]];
      try reflexivity; exfalso; apply C; reflexivity.
  Qed.

  Lemma seqb_true : forall s s' : srt, seqb s s' = true -> s = s'.
  Proof.
    intros [a|a] [b|b]; cbn; try discriminate;
      [destruct (Tyd a b) as [E|C] | destruct (End a b) as [E|C]];
      intros H; try (rewrite E; reflexivity); discriminate.
  Qed.

  Fixpoint args_okb (syms : list (hd * (list srt * srt)))
      (c : dp_ctx V Ty En) (ts : list tm) (ss : list srt) {struct ts} : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match ksort syms c u with
        | Some s' => seqb s s' && args_okb syms c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma ksort_sym_unfold : forall syms c f args,
    ksort syms c (t_sym V Ty Sym Fk Att Gen Sk Obj f args) =
    match symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms with
    | Some (ss, r) => if args_okb syms c args ss then Some r else None
    | None => None
    end.
  Proof.
    intros. cbn [kb_sort]. fold ksort.
    destruct (symlook _ syms) as [[ss r]|]; [|reflexivity].
    assert (E : forall args ss,
      (fix args_ok (ts : list tm) (ss : list srt) {struct ts} : bool :=
         match ts, ss with
         | [], [] => true
         | u :: ts', s :: ss' =>
             match ksort syms c u with
             | Some s' => seqb s s' && args_ok ts' ss'
             | None => false
             end
         | _, _ => false
         end) args ss = args_okb syms c args ss).
    { intros args0; induction args0 as [|a args0 IH]; intros [|x ss0]; try reflexivity.
      cbn. destruct (ksort syms c a); [|reflexivity]. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Lemma args_okb_iff : forall syms c args ss,
    args_okb syms c args ss = true <->
    Forall2 (fun a x => ksort syms c a = Some x) args ss.
  Proof.
    intros syms c; induction args as [|a args IH]; intros [|x ss]; cbn;
      try (split; [discriminate | intro H; inversion H]).
    - split; [intros _; constructor | reflexivity].
    - destruct (ksort syms c a) as [s'|] eqn:E.
      + rewrite andb_true_iff, IH. split.
        * intros [H1 H2]. apply seqb_true in H1. subst. constructor; assumption.
        * intro H; inversion H; subst. rewrite E in H3; injection H3 as <-.
          split; [apply seqb_refl | assumption].
      + split; [discriminate | intro H; inversion H; congruence].
  Qed.

  Lemma ksort_sym_inv : forall syms c f args s,
    ksort syms c (t_sym V Ty Sym Fk Att Gen Sk Obj f args) = Some s ->
    exists ss, symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms = Some (ss, s)
      /\ Forall2 (fun a x => ksort syms c a = Some x) args ss.
  Proof.
    intros syms c f args s H. rewrite ksort_sym_unfold in H.
    destruct (symlook _ syms) as [[ss r]|]; [|discriminate].
    destruct (args_okb syms c args ss) eqn:E; [|discriminate].
    injection H as <-. exists ss. split; [reflexivity|].
    apply args_okb_iff, E.
  Qed.

  Lemma ksort_sym_intro : forall syms c f args ss r,
    symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) syms = Some (ss, r) ->
    Forall2 (fun a x => ksort syms c a = Some x) args ss ->
    ksort syms c (t_sym V Ty Sym Fk Att Gen Sk Obj f args) = Some r.
  Proof.
    intros syms c f args ss r H1 H2. rewrite ksort_sym_unfold, H1.
    apply args_okb_iff in H2. rewrite H2. reflexivity.
  Qed.

  Lemma ksort_att_inv : forall syms c a u s,
    ksort syms c (t_att V Ty Sym Fk Att Gen Sk Obj a u) = Some s ->
    exists s0, symlook (h_att Ty Sym Fk Att Gen Sk Obj a) syms = Some ([s0], s)
      /\ ksort syms c u = Some s0.
  Proof.
    intros syms c a u s H. cbn in H.
    destruct (symlook _ syms) as [[[|s0 [|s1 ss]] r]|]; try discriminate.
    destruct (ksort syms c u) as [s'|] eqn:E; [|discriminate].
    destruct (seqb s0 s') eqn:E2; [|discriminate].
    apply seqb_true in E2. subst. injection H as <-.
    exists s'. split; reflexivity.
  Qed.

  Lemma ksort_att_intro : forall syms c a u s0 r,
    symlook (h_att Ty Sym Fk Att Gen Sk Obj a) syms = Some ([s0], r) ->
    ksort syms c u = Some s0 ->
    ksort syms c (t_att V Ty Sym Fk Att Gen Sk Obj a u) = Some r.
  Proof.
    intros syms c a u s0 r H1 H2. cbn. rewrite H1, H2, seqb_refl. reflexivity.
  Qed.

  Lemma ksort_fk_inv : forall syms c k u s,
    ksort syms c (t_fk V Ty Sym Fk Att Gen Sk Obj k u) = Some s ->
    exists s0, symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) syms = Some ([s0], s)
      /\ ksort syms c u = Some s0.
  Proof.
    intros syms c a u s H. cbn in H.
    destruct (symlook _ syms) as [[[|s0 [|s1 ss]] r]|]; try discriminate.
    destruct (ksort syms c u) as [s'|] eqn:E; [|discriminate].
    destruct (seqb s0 s') eqn:E2; [|discriminate].
    apply seqb_true in E2. subst. injection H as <-.
    exists s'. split; reflexivity.
  Qed.

  Lemma ksort_fk_intro : forall syms c k u s0 r,
    symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) syms = Some ([s0], r) ->
    ksort syms c u = Some s0 ->
    ksort syms c (t_fk V Ty Sym Fk Att Gen Sk Obj k u) = Some r.
  Proof.
    intros syms c a u s0 r H1 H2. cbn. rewrite H1, H2, seqb_refl. reflexivity.
  Qed.

  Lemma ksort_obj_inv : forall syms c o ty s,
    ksort syms c (t_obj V Ty Sym Fk Att Gen Sk Obj o ty) = Some s ->
    symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) syms = Some ([], s).
  Proof.
    intros syms c o ty s H. cbn in H.
    destruct (symlook _ syms) as [[[|s0 ss] r]|]; try discriminate.
    injection H as <-. reflexivity.
  Qed.

  Lemma ksort_obj_intro : forall syms c o ty r,
    symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) syms = Some ([], r) ->
    ksort syms c (t_obj V Ty Sym Fk Att Gen Sk Obj o ty) = Some r.
  Proof. intros syms c o ty r H. cbn. rewrite H. reflexivity. Qed.

  Lemma ksort_mono : forall syms1 syms2,
    (forall h e, symlook h syms1 = Some e -> symlook h syms2 = Some e) ->
    forall c t s, ksort syms1 c t = Some s -> ksort syms2 c t = Some s.
  Proof.
    intros syms1 syms2 Hm c.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms1 c t = Some s -> ksort syms2 c t = Some s)
      _ _ _ _ _ _ _).
    - intros x s H. exact H.
    - intros f args HF s H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
      apply (ksort_sym_intro _ _ _ _ ss); [apply Hm, H1|].
      clear H1 H. revert ss H2.
      induction HF as [|a l Ha Hl IHl]; intros ss0 H2; inversion H2; subst;
        constructor; [apply Ha; assumption | apply IHl; assumption].
    - intros a u IHt s H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_att_intro _ _ _ _ s1); [apply Hm, H1 | apply IHt, H2].
    - intros k u IHt s H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_fk_intro _ _ _ _ s1); [apply Hm, H1 | apply IHt, H2].
    - intros g s H. cbn in H.
      destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      cbn. rewrite (Hm _ _ E). exact H.
    - intros g s H. cbn in H.
      destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      cbn. rewrite (Hm _ _ E). exact H.
    - intros o ty s H. apply ksort_obj_inv in H. apply ksort_obj_intro. apply Hm, H.
  Qed.


  (* ---- objects, restriction and monotonicity in the value list ---- *)

  Local Abbreviation hobj := (h_obj Ty Sym Fk Att Gen Sk Obj).

  Lemma Forall2_in_l : forall (A B : Type) (R : A -> B -> Prop) l1 l2 a,
    Forall2 R l1 l2 -> In a l1 -> exists b, R a b.
  Proof.
    intros A B R l1 l2 a H; induction H as [|x y l1' l2' Hxy _ IH];
      intros Hin; [destruct Hin|].
    destruct Hin as [<-|Hin]; [exists y; exact Hxy | apply IH, Hin].
  Qed.

  Lemma ksort_objs_in : forall syms c t s, ksort syms c t = Some s ->
    forall o ty, In (o, ty) (term_objs t) ->
    exists e, symlook (hobj o ty) syms = Some e.
  Proof.
    intros syms c.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms c t = Some s ->
         forall o ty, In (o, ty) (term_objs t) ->
         exists e, symlook (hobj o ty) syms = Some e)
      _ _ _ _ _ _ _).
    - intros x s _ o ty Hin. destruct Hin.
    - intros f args HF s H o ty Hin.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [_ H2]].
      cbn [term_objs] in Hin. apply in_flat_map in Hin.
      destruct Hin as [a [Ha Hin]].
      destruct (Forall2_in_l _ _ _ _ _ _ H2 Ha) as [sa Hsa].
      rewrite Forall_forall in HF. exact (HF a Ha sa Hsa o ty Hin).
    - intros a u IH s H o ty Hin.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [_ H2]].
      exact (IH s1 H2 o ty Hin).
    - intros k u IH s H o ty Hin.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [_ H2]].
      exact (IH s1 H2 o ty Hin).
    - intros g s _ o ty Hin. destruct Hin.
    - intros g s _ o ty Hin. destruct Hin.
    - intros o ty s H o' ty' Hin. destruct Hin as [Hin|[]].
      injection Hin as <- <-. apply ksort_obj_inv in H. eexists; exact H.
  Qed.

  Lemma ksort_restrict : forall syms1 syms2,
    (forall h e, (forall o ty, heqb h (hobj o ty) = false) ->
       symlook h syms1 = Some e -> symlook h syms2 = Some e) ->
    forall c t s, ksort syms1 c t = Some s ->
    (forall o ty e, In (o, ty) (term_objs t) ->
       symlook (hobj o ty) syms1 = Some e -> symlook (hobj o ty) syms2 = Some e) ->
    ksort syms2 c t = Some s.
  Proof.
    intros syms1 syms2 Hm c.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ksort syms1 c t = Some s ->
        (forall o ty e, In (o, ty) (term_objs t) ->
           symlook (hobj o ty) syms1 = Some e -> symlook (hobj o ty) syms2 = Some e) ->
        ksort syms2 c t = Some s)
      _ _ _ _ _ _ _).
    - intros x s H _. exact H.
    - intros f args HF s H Ho.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
      apply (ksort_sym_intro _ _ _ _ ss);
        [apply Hm; [intros; reflexivity | exact H1]|].
      clear H1 H. cbn [term_objs] in Ho. revert ss H2 Ho.
      induction HF as [|a l Ha Hl IHl]; intros ss0 H2 Ho; inversion H2; subst;
        constructor.
      + apply Ha; [assumption|]. intros o ty e Hin. apply Ho.
        cbn. apply in_or_app. left. exact Hin.
      + apply IHl; [assumption|]. intros o ty e Hin. apply Ho.
        cbn. apply in_or_app. right. exact Hin.
    - intros a u IHt s H Ho.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_att_intro _ _ _ _ s1);
        [apply Hm; [intros; reflexivity | exact H1] | apply IHt; [exact H2 | exact Ho]].
    - intros k u IHt s H Ho.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      apply (ksort_fk_intro _ _ _ _ s1);
        [apply Hm; [intros; reflexivity | exact H1] | apply IHt; [exact H2 | exact Ho]].
    - intros g s H _. cbn in H.
      destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      cbn. apply Hm in E; [|intros; reflexivity]. rewrite E. exact H.
    - intros g s H _. cbn in H.
      destruct (symlook _ syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      cbn. apply Hm in E; [|intros; reflexivity]. rewrite E. exact H.
    - intros o ty s H Ho. apply ksort_obj_inv in H. apply ksort_obj_intro.
      apply (Ho o ty); [left; reflexivity | exact H].
  Qed.

  Lemma lk_nonobj_wv : forall (C : col) l h,
    (forall o ty, heqb h (hobj o ty) = false) ->
    symlook h (kb_syms (col_to_kb (with_vals C l))) =
    symlook h (kb_syms (col_to_kb C)).
  Proof.
    intros C l h Hh. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite !(lk_obj_part_none _ h Hh). reflexivity.
  Qed.

  Lemma colobjs_wv : forall (C : col) l p,
    In p (col_objs (with_vals C l)) <-> In p (col_objs C) \/ In p l.
  Proof.
    intros C l p. unfold col_objs, with_vals. cbn [col_eqs].
    rewrite flat_map_app, in_app_iff.
    assert (E : In p (flat_map (fun e : col_eq V Ty En Sym Fk Att Gen Sk Obj =>
                  term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e)) (map val_eq l))
                <-> In p l).
    { rewrite in_flat_map. split.
      - intros [e [He Hp]]. apply in_map_iff in He.
        destruct He as [[o ty] [<- Hq]]. cbn in Hp.
        destruct Hp as [<-|[<-|[]]]; exact Hq.
      - intros Hp. exists (val_eq p). split; [apply in_map, Hp|].
        destruct p; cbn; left; reflexivity. }
    rewrite E. tauto.
  Qed.

  Lemma ks_wv_objs : forall (C : col) l c t s p,
    ksort (kb_syms (col_to_kb (with_vals C l))) c t = Some s ->
    In p (term_objs t) -> In p (col_objs C) \/ In p l.
  Proof.
    intros C l c t s [o ty] H Hin.
    destruct (ksort_objs_in _ _ _ _ H o ty Hin) as [e He].
    apply lk_obj_out in He. apply colobjs_wv, (proj2 He).
  Qed.

  Lemma ks_wv_restrict : forall (C : col) l1 l2 c t s,
    ksort (kb_syms (col_to_kb (with_vals C l1))) c t = Some s ->
    (forall p, In p (term_objs t) -> In p (col_objs C) \/ In p l2) ->
    ksort (kb_syms (col_to_kb (with_vals C l2))) c t = Some s.
  Proof.
    intros C l1 l2 c t s H Ho. eapply ksort_restrict; [| exact H |].
    - intros h e Hh. rewrite !lk_nonobj_wv by exact Hh. auto.
    - intros o ty e Hin He. apply lk_obj_out in He. destruct He as [-> _].
      apply lk_obj_in. apply colobjs_wv. apply Ho, Hin.
  Qed.

  Lemma ks_wv_mono : forall (C : col) l1 l2 c t s, incl l1 l2 ->
    ksort (kb_syms (col_to_kb (with_vals C l1))) c t = Some s ->
    ksort (kb_syms (col_to_kb (with_vals C l2))) c t = Some s.
  Proof.
    intros C l1 l2 c t s Hi H. eapply ks_wv_restrict; [exact H|].
    intros p Hp. destruct (ks_wv_objs _ _ _ _ _ _ H Hp) as [A|A];
      [left; exact A | right; apply Hi, A].
  Qed.

  Lemma eqs_wv_mono : forall (C : col) l1 l2 e, incl l1 l2 ->
    In e (kb_eqs (col_to_kb (with_vals C l1))) ->
    In e (kb_eqs (col_to_kb (with_vals C l2))).
  Proof.
    intros C l1 l2 e Hi. cbn [col_to_kb kb_eqs]. unfold with_vals. cbn [col_eqs].
    rewrite !map_app, !in_app_iff. intros [H|H]; [left; exact H | right].
    rewrite in_map_iff in *. destruct H as [x [<- Hx]].
    exists x. split; [reflexivity|].
    rewrite in_map_iff in *. destruct Hx as [p [<- Hp]].
    exists p. split; [reflexivity | apply Hi, Hp].
  Qed.

  Lemma pv_mono : forall (C : col) l1 l2, incl l1 l2 -> forall c t u,
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals C l1)) c t u ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals C l2)) c t u.
  Proof.
    intros C l1 l2 Hi c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          (col_to_kb (with_vals C l2)) c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | eapply ks_wv_mono; eassumption].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s);
        [eapply eqs_wv_mono; eassumption | exact Hd
        | eapply ks_wv_mono; eassumption | eapply ks_wv_mono; eassumption].
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | eapply ks_wv_mono; eassumption
        | eapply ks_wv_mono; eassumption].
    - apply pv_att with (s := s);
        [exact IH | eapply ks_wv_mono; eassumption | eapply ks_wv_mono; eassumption].
    - apply pv_fk with (s := s);
        [exact IH | eapply ks_wv_mono; eassumption | eapply ks_wv_mono; eassumption].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      eapply ks_wv_mono; [exact Hi|]. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

End Tables.
