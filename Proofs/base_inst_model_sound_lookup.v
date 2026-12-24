(* Helpers for piece base-inst-model-sound: sorts against a
   symbol table (kb_sort) taken apart and put together, and the first
   entry of each head in a collage's symbol table (kb_syms_of) read as
   key_lookup on the collage's lists. Generic in all carriers, so used
   both for the instance's theory and for the type algebra's theory. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_decide_cong Spec.base_collage Spec.base_saturate.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Section Lookup.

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

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Notation srt := (sum Ty En).
  Local Notation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Notation HE := (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Notation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SEQ := (srt_eqb Ty_eq_dec En_eq_dec).

  Lemma lk_srt_eqb_true (s s' : srt) : SEQ s s' = true -> s = s'.
  Proof.
    destruct s, s'; simpl; try discriminate;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      intro H; try discriminate; subst; reflexivity.
  Qed.

  Lemma lk_srt_eqb_refl (s : srt) : SEQ s s = true.
  Proof.
    destruct s; simpl;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  (* ---------------- kb_sort taken apart ---------------- *)

  Lemma ks_att_inv : forall syms c a (u : tm) s,
    KS syms c (t_att a u) = Some s ->
    exists s0, SL (h_att a) syms = Some ([s0], s) /\ KS syms c u = Some s0.
  Proof.
    intros syms c a u s H. cbn [kb_sort] in H.
    destruct (SL (h_att a) syms) as [[[|s0 [|s1 ss]] r]|]; try discriminate.
    destruct (KS syms c u) as [s'|] eqn:E; [|discriminate].
    destruct (SEQ s0 s') eqn:Eq; [|discriminate].
    apply lk_srt_eqb_true in Eq. subst. injection H as <-. exists s'. auto.
  Qed.

  Lemma ks_att_intro : forall syms c a (u : tm) s0 s,
    SL (h_att a) syms = Some ([s0], s) -> KS syms c u = Some s0 ->
    KS syms c (t_att a u) = Some s.
  Proof.
    intros syms c a u s0 s H1 H2. cbn [kb_sort]. rewrite H1, H2, lk_srt_eqb_refl.
    reflexivity.
  Qed.

  Lemma ks_fk_inv : forall syms c k (u : tm) s,
    KS syms c (t_fk k u) = Some s ->
    exists s0, SL (h_fk k) syms = Some ([s0], s) /\ KS syms c u = Some s0.
  Proof.
    intros syms c k u s H. cbn [kb_sort] in H.
    destruct (SL (h_fk k) syms) as [[[|s0 [|s1 ss]] r]|]; try discriminate.
    destruct (KS syms c u) as [s'|] eqn:E; [|discriminate].
    destruct (SEQ s0 s') eqn:Eq; [|discriminate].
    apply lk_srt_eqb_true in Eq. subst. injection H as <-. exists s'. auto.
  Qed.

  Lemma ks_fk_intro : forall syms c k (u : tm) s0 s,
    SL (h_fk k) syms = Some ([s0], s) -> KS syms c u = Some s0 ->
    KS syms c (t_fk k u) = Some s.
  Proof.
    intros syms c k u s0 s H1 H2. cbn [kb_sort]. rewrite H1, H2, lk_srt_eqb_refl.
    reflexivity.
  Qed.

  Lemma ks_gen_iff : forall syms c g s,
    KS syms c (t_gen g) = Some s <-> SL (h_gen g) syms = Some ([], s).
  Proof.
    intros syms c g s. cbn [kb_sort].
    destruct (SL (h_gen g) syms) as [[[|s0 ss] r]|]; split; intro H;
      try discriminate; congruence.
  Qed.

  Lemma ks_sk_iff : forall syms c g s,
    KS syms c (t_sk g) = Some s <-> SL (h_sk g) syms = Some ([], s).
  Proof.
    intros syms c g s. cbn [kb_sort].
    destruct (SL (h_sk g) syms) as [[[|s0 ss] r]|]; split; intro H;
      try discriminate; congruence.
  Qed.

  Lemma ks_obj_iff : forall syms c o ty s,
    KS syms c (t_obj o ty) = Some s <-> SL (h_obj o ty) syms = Some ([], s).
  Proof.
    intros syms c o ty s. cbn [kb_sort].
    destruct (SL (h_obj o ty) syms) as [[[|s0 ss] r]|]; split; intro H;
      try discriminate; congruence.
  Qed.

  Lemma ks_sym_iff : forall syms c f (args : list tm) s,
    KS syms c (t_sym f args) = Some s <->
    exists ss, SL (h_sym f) syms = Some (ss, s) /\
      Forall2 (fun u s0 => KS syms c u = Some s0) args ss.
  Proof.
    intros syms c f args s. cbn [kb_sort].
    destruct (SL (h_sym f) syms) as [[ss r]|].
    2:{ split; [discriminate|]. intros [ss [H _]]. discriminate. }
    match goal with |- ((if ?b then _ else _) = _) <-> _ =>
      assert (Hb : b = true <-> Forall2 (fun u s0 => KS syms c u = Some s0) args ss) end.
    { revert ss. induction args as [|u us IH]; intros [|s0 ss].
      - split; intro H; [constructor|reflexivity].
      - split; intro H; [discriminate|inversion H].
      - split; intro H; [discriminate|inversion H].
      - split; intro H.
        + cbn in H. destruct (KS syms c u) as [s'|] eqn:E; [|discriminate].
          apply andb_prop in H as [H1 H2]. apply lk_srt_eqb_true in H1. subst.
          constructor; [exact E|]. apply IH. exact H2.
        + inversion H as [|u0 s1 us0 ss0 Hu Hus]; subst. cbn.
          rewrite Hu, lk_srt_eqb_refl. cbn. apply IH. exact Hus. }
    split.
    - intro H. match type of H with (if ?b then _ else _) = _ =>
        destruct b eqn:E; [|discriminate] end.
      injection H as <-. exists ss. split; [reflexivity|]. apply Hb. reflexivity.
    - intros [ss' [E H]]. injection E as <- <-.
      apply Hb in H. rewrite H. reflexivity.
  Qed.

  (* ---------------- the symbol table of a collage ---------------- *)

  Lemma sl_app (h : hd) l1 l2 :
    SL h (l1 ++ l2) = match SL h l1 with Some v => Some v | None => SL h l2 end.
  Proof.
    induction l1 as [|[h' v'] l1 IH]; simpl; [reflexivity|].
    destruct (HE h h'); [reflexivity|exact IH].
  Qed.

  Lemma sl_map_none {A : Type} (h : hd) (F : A -> hd * (list srt * srt)) l :
    (forall a, HE h (fst (F a)) = false) -> SL h (map F l) = None.
  Proof.
    intro Hf. induction l as [|a l IH]; simpl; [reflexivity|].
    specialize (Hf a). destruct (F a) as [h' v]. simpl in Hf. rewrite Hf. exact IH.
  Qed.

  Ltac lk_none := first [ unfold kb_obj_entries | unfold kb_sym_entries
    | unfold kb_fk_entries | unfold kb_att_entries | unfold kb_gen_entries
    | unfold kb_sk_entries ]; apply sl_map_none; intros; reflexivity.

  Lemma fk_lk (X : col) k :
    SL (h_fk k) (kb_syms_of X) =
    option_map (fun p : En * En => ([inr (fst p)], inr (snd p)))
               (key_lookup Fk_eq_dec k (col_fks X)).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (Hn1 : SL (h_fk k) (kb_obj_entries X) = None) by lk_none. rewrite Hn1.
    assert (Hn2 : SL (h_fk k) (kb_sym_entries X) = None) by lk_none. rewrite Hn2.
    assert (Hn3 : SL (h_fk k) (kb_att_entries X) = None) by lk_none. rewrite Hn3.
    assert (Hn4 : SL (h_fk k) (kb_gen_entries X) = None) by lk_none. rewrite Hn4.
    assert (Hn5 : SL (h_fk k) (kb_sk_entries X) = None) by lk_none. rewrite Hn5.
    unfold kb_fk_entries. induction (col_fks X) as [|[k' [e1 e2]] l IH];
      [reflexivity|].
    cbn. destruct (Fk_eq_dec k k'); [reflexivity|exact IH].
  Qed.

  Lemma att_lk (X : col) a :
    SL (h_att a) (kb_syms_of X) =
    option_map (fun p : En * Ty => ([inr (fst p)], inl (snd p)))
               (key_lookup Att_eq_dec a (col_atts X)).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (Hn6 : SL (h_att a) (kb_obj_entries X) = None) by lk_none. rewrite Hn6.
    assert (Hn7 : SL (h_att a) (kb_sym_entries X) = None) by lk_none. rewrite Hn7.
    assert (Hn8 : SL (h_att a) (kb_fk_entries X) = None) by lk_none. rewrite Hn8.
    assert (Hn9 : SL (h_att a) (kb_gen_entries X) = None) by lk_none. rewrite Hn9.
    assert (Hn10 : SL (h_att a) (kb_sk_entries X) = None) by lk_none. rewrite Hn10.
    unfold kb_att_entries. induction (col_atts X) as [|[k' [e1 e2]] l IH];
      cbn; [reflexivity|].
    destruct (Att_eq_dec a k'); [reflexivity|].
    match goal with |- match ?e with _ => _ end = _ => destruct e eqn:E end;
      exact IH.
  Qed.

  Lemma gen_lk (X : col) g :
    SL (h_gen g) (kb_syms_of X) =
    option_map (fun e : En => ([], inr e))
               (key_lookup Gen_eq_dec g (col_gens X)).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (Hn11 : SL (h_gen g) (kb_obj_entries X) = None) by lk_none. rewrite Hn11.
    assert (Hn12 : SL (h_gen g) (kb_sym_entries X) = None) by lk_none. rewrite Hn12.
    assert (Hn13 : SL (h_gen g) (kb_fk_entries X) = None) by lk_none. rewrite Hn13.
    assert (Hn14 : SL (h_gen g) (kb_att_entries X) = None) by lk_none. rewrite Hn14.
    assert (Hn15 : SL (h_gen g) (kb_sk_entries X) = None) by lk_none. rewrite Hn15.
    unfold kb_gen_entries. induction (col_gens X) as [|[k' e1] l IH];
      cbn; [reflexivity|].
    destruct (Gen_eq_dec g k'); [reflexivity|].
    match goal with |- match ?e with _ => _ end = _ => destruct e eqn:E end;
      exact IH.
  Qed.

  Lemma sk_lk (X : col) g :
    SL (h_sk g) (kb_syms_of X) =
    option_map (fun ty : Ty => ([], inl ty))
               (key_lookup Sk_eq_dec g (col_sks X)).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (Hn16 : SL (h_sk g) (kb_obj_entries X) = None) by lk_none. rewrite Hn16.
    assert (Hn17 : SL (h_sk g) (kb_sym_entries X) = None) by lk_none. rewrite Hn17.
    assert (Hn18 : SL (h_sk g) (kb_fk_entries X) = None) by lk_none. rewrite Hn18.
    assert (Hn19 : SL (h_sk g) (kb_att_entries X) = None) by lk_none. rewrite Hn19.
    assert (Hn20 : SL (h_sk g) (kb_gen_entries X) = None) by lk_none. rewrite Hn20.
    unfold kb_sk_entries. induction (col_sks X) as [|[k' e1] l IH];
      cbn; [reflexivity|].
    destruct (Sk_eq_dec g k'); [reflexivity|].
    exact IH.
  Qed.

  Lemma sym_lk (X : col) f :
    SL (h_sym f) (kb_syms_of X) =
    option_map (fun p : list Ty * Ty => (map inl (fst p), inl (snd p)))
               (key_lookup Sym_eq_dec f (Spec.base_sig.sig_syms (col_sig X))).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (Hn21 : SL (h_sym f) (kb_obj_entries X) = None) by lk_none. rewrite Hn21.
    unfold kb_sym_entries.
    induction (Spec.base_sig.sig_syms (col_sig X)) as [|[k' e1] l IH]; cbn.
    - assert (Hn22 : SL (h_sym f) (kb_fk_entries X) = None) by lk_none. rewrite Hn22.
      assert (Hn23 : SL (h_sym f) (kb_att_entries X) = None) by lk_none. rewrite Hn23.
      assert (Hn24 : SL (h_sym f) (kb_gen_entries X) = None) by lk_none. rewrite Hn24.
      assert (Hn25 : SL (h_sym f) (kb_sk_entries X) = None) by lk_none. rewrite Hn25.
      reflexivity.
    - destruct (Sym_eq_dec f k'); [reflexivity|]. exact IH.
  Qed.

  Definition col_objs (X : col) : list (Obj * Ty) :=
    flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
             (col_eqs X).

  Lemma obj_lk_in (X : col) o ty :
    In (o, ty) (col_objs X) -> SL (h_obj o ty) (kb_syms_of X) = Some ([], inl ty).
  Proof.
    intro H. unfold kb_syms_of. rewrite sl_app. unfold kb_obj_entries.
    fold (col_objs X).
    induction (col_objs X) as [|[o' ty'] l IH]; [destruct H|].
    cbn. destruct (Ty_eq_dec ty ty') as [<-|N].
    - destruct (Obj_eq_dec o o') as [<-|N]; [reflexivity|].
      destruct H as [E|H]; [injection E as <-; congruence|]. exact (IH H).
    - destruct H as [E|H]; [injection E as _ <-; congruence|]. exact (IH H).
  Qed.

  Lemma obj_lk_some (X : col) o ty e :
    SL (h_obj o ty) (kb_syms_of X) = Some e ->
    e = ([], inl ty) /\ In (o, ty) (col_objs X).
  Proof.
    unfold kb_syms_of. rewrite !sl_app. unfold kb_obj_entries. fold (col_objs X).
    assert (Hn26 : SL (h_obj o ty) (kb_sym_entries X) = None) by lk_none. rewrite Hn26.
    assert (Hn27 : SL (h_obj o ty) (kb_fk_entries X) = None) by lk_none. rewrite Hn27.
    assert (Hn28 : SL (h_obj o ty) (kb_att_entries X) = None) by lk_none. rewrite Hn28.
    assert (Hn29 : SL (h_obj o ty) (kb_gen_entries X) = None) by lk_none. rewrite Hn29.
    assert (Hn30 : SL (h_obj o ty) (kb_sk_entries X) = None) by lk_none. rewrite Hn30.
    induction (col_objs X) as [|[o' ty'] l IH]; cbn; [discriminate|].
    destruct (Ty_eq_dec ty ty') as [<-|N].
    - destruct (Obj_eq_dec o o') as [<-|N].
      + intro H. injection H as <-. auto.
      + intro H. destruct (IH H) as [H1 H2]. auto.
    - intro H. destruct (IH H) as [H1 H2]. auto.
  Qed.

End Lookup.
Arguments col_objs {V Ty En Sym Fk Att Gen Sk Obj} X.
