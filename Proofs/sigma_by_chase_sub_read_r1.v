(* Proof of sbc2_read_r1 (Proofs/sigma_by_chase_iface2.v), a sub-step of
   Spec.sigma_by_chase.sigma_by_chase_iso (piece sigma-by-chase).
   Claim: every entity term p of P (of entity e) has a theta image q in J,
   and q is a term of the T-entity inr e of J.
   Proof: induction on p. A term of an entity sort in a collage is a
   generator or a foreign key applied to such a term (sort inversion). A
   generator g of P is a generator of I, of entity s with M s = e, and its
   image is link_s applied to t's image of g (a term of inl s by the shape);
   link_s is a foreign key of the one schema C from inl s to inr e. A
   foreign key k of T is the foreign key dst k of C. *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_cong Spec.base_instance_check Proofs.base_instance_check
  Proofs.sigma_pres Proofs.sigma_by_chase_step_sig_pres.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------------- generic list lookups ---------------- *)

Section Assoc.
  Context {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y}).

  Lemma r1_assoc_app (k : K) (l1 l2 : list (K * X)) :
    assoc_lookup Kd k (l1 ++ l2) =
    match assoc_lookup Kd k l1 with Some v => Some v | None => assoc_lookup Kd k l2 end.
  Proof.
    induction l1 as [|[k' v] l1 IH]; cbn; [reflexivity|].
    destruct (Kd k k'); [reflexivity|exact IH].
  Qed.

  Lemma r1_assoc_in (k : K) (l : list (K * X)) v :
    assoc_lookup Kd k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (Kd k k') as [->|n]; intro H.
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma r1_assoc_none (k : K) (l : list (K * X)) :
    (forall v, ~ In (k, v) l) -> assoc_lookup Kd k l = None.
  Proof.
    intro H. destruct (assoc_lookup Kd k l) as [v|] eqn:E; [|reflexivity].
    exfalso. exact (H v (r1_assoc_in k l v E)).
  Qed.

  Lemma r1_sbc_lookup_in (k : K) (l : list (K * X)) v :
    sbc_lookup Kd k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (Kd k k') as [->|n]; intro H.
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma r1_in_sbc_lookup (k : K) (l : list (K * X)) v :
    In (k, v) l -> exists v', sbc_lookup Kd k l = Some v'.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [intros []|].
    intros [H|H].
    - injection H as -> ->. destruct (Kd k k) as [_|n]; [eexists; reflexivity|].
      exfalso; apply n; reflexivity.
    - destruct (Kd k k') as [_|n]; [eexists; reflexivity|exact (IH H)].
  Qed.

  Lemma r1_assoc_map_none {K2 X2 : Type} (f : K2 -> K) (G : X2 -> X) (k : K)
      (l : list (K2 * X2)) :
    (forall a, f a <> k) ->
    assoc_lookup Kd k (map (fun p => (f (fst p), G (snd p))) l) = None.
  Proof.
    intro H. induction l as [|[a v] l IH]; cbn; [reflexivity|].
    destruct (Kd k (f a)) as [E|n]; [exfalso; exact (H a (eq_sym E))|exact IH].
  Qed.

  Lemma r1_assoc_map_some {K2 X2 : Type} (K2d : forall x y : K2, {x = y} + {x <> y})
      (f : K2 -> K) (G : X2 -> X) (finj : forall a b, f a = f b -> a = b) (k : K2)
      (l : list (K2 * X2)) :
    assoc_lookup Kd (f k) (map (fun p => (f (fst p), G (snd p))) l)
    = option_map G (assoc_lookup K2d k l).
  Proof.
    induction l as [|[a v] l IH]; cbn; [reflexivity|].
    destruct (Kd (f k) (f a)) as [E|n]; destruct (K2d k a) as [E2|n2]; cbn.
    - reflexivity.
    - exfalso. exact (n2 (finj _ _ E)).
    - exfalso. apply n. rewrite E2. reflexivity.
    - exact IH.
  Qed.
End Assoc.

(* gens of P back to gens of I *)
Lemma r1_gen_back {Gen E1 E2 : Type} (Gd : forall x y : Gen, {x = y} + {x <> y})
    (f : E1 -> option E2) (L1 : list (Gen * E1)) (L2 : list (Gen * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
  forall g e', assoc_lookup Gd g L2 = Some e' ->
  exists e, sbc_lookup Gd g L1 = Some e /\ f e = Some e'.
Proof.
  intro HF.
  induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e' H;
    cbn in H; [discriminate|].
  cbn in Hf, Hm. subst g2. cbn.
  destruct (Gd g g1) as [->|n].
  - injection H as <-. exists e1. split; [reflexivity | exact Hm].
  - exact (IH g e' H).
Qed.

(* ---------------- the links ---------------- *)

Section Links.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma r1_link_entry : forall a b,
    sbc_link_entry En1d M a = inl b ->
    exists e2, map_en_img En1d M a = Some e2 /\
      b = (sbcf_link a, (inl a, inr e2)).
  Proof.
    intros a b H. unfold sbc_link_entry in H.
    destruct (map_en_img En1d M a) as [e2|] eqn:Ea; [|discriminate].
    injection H as <-. exists e2. split; reflexivity.
  Qed.

  Lemma r1_all_cons : forall a ens L,
    sbc_all (sbc_link_entry En1d M) (a :: ens) = inl L ->
    exists b bs, sbc_link_entry En1d M a = inl b /\
      sbc_all (sbc_link_entry En1d M) ens = inl bs /\ L = b :: bs.
  Proof.
    intros a ens L H. cbn [sbc_all] in H.
    destruct (sbc_link_entry En1d M a) as [b|err] eqn:Eb; [|discriminate].
    destruct (sbc_all (sbc_link_entry En1d M) ens) as [bs|err] eqn:E; [|discriminate].
    injection H as <-. exists b, bs. repeat split; reflexivity.
  Qed.

  Lemma r1_links_keys : forall ens L,
    sbc_all (sbc_link_entry En1d M) ens = inl L ->
    forall k v, In (k, v) L -> exists e, k = sbcf_link e.
  Proof.
    induction ens as [|a ens IH]; intros L H k v Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - destruct (r1_all_cons _ _ _ H) as (b & bs & Eb & Ebs & ->).
      destruct (r1_link_entry _ _ Eb) as (e2 & _ & ->).
      destruct Hin as [Hin|Hin].
      + injection Hin as <- _. exists a. reflexivity.
      + exact (IH bs Ebs k v Hin).
  Qed.

  Lemma r1_links_ok : forall ens L,
    sbc_all (sbc_link_entry En1d M) ens = inl L ->
    forall e, In e ens -> exists e2, map_en_img En1d M e = Some e2 /\
      assoc_lookup (sbc_fk_eq_dec En1d Fk1d Fk2d) (sbcf_link e) L
        = Some (inl e, inr e2).
  Proof.
    induction ens as [|a ens IH]; intros L H e Hin; [destruct Hin|].
    destruct (r1_all_cons _ _ _ H) as (b & bs & Eb & Ebs & ->).
    destruct (r1_link_entry _ _ Eb) as (e2 & Ea & ->).
    cbn [assoc_lookup].
    destruct (sbc_fk_eq_dec En1d Fk1d Fk2d (sbcf_link e) (sbcf_link a)) as [Eq|n].
    - injection Eq as Eq. subst a. exists e2. split; [exact Ea|reflexivity].
    - destruct Hin as [->|Hin]; [exfalso; apply n; reflexivity|].
      exact (IH bs Ebs e Hin).
  Qed.
End Links.

(* ---------------- sorts of entity terms in a collage ---------------- *)

Section Sorts.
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

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation LK := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation HEq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
    Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma r1_head_eqb_true (h h' : hd) : HEq h h' = true -> h = h'.
  Proof.
    destruct h as [f|k|a|g|s|o ty], h' as [f'|k'|a'|g'|s'|o' ty']; cbn; try discriminate;
      try (destruct (Symd f f'); [intros _; congruence|discriminate]);
      try (destruct (Fkd k k'); [intros _; congruence|discriminate]);
      try (destruct (Attd a a'); [intros _; congruence|discriminate]);
      try (destruct (Gend g g'); [intros _; congruence|discriminate]);
      try (destruct (Skd s s'); [intros _; congruence|discriminate]).
    destruct (Tyd ty ty'); [|discriminate].
    destruct (Objd o o'); [intros _; congruence|discriminate].
  Qed.

  Lemma r1_head_eqb_refl (h : hd) : HEq h h = true.
  Proof.
    destruct h as [f|k|a|g|s|o ty]; cbn;
      try (destruct (Symd f f); [reflexivity|congruence]);
      try (destruct (Fkd k k); [reflexivity|congruence]);
      try (destruct (Attd a a); [reflexivity|congruence]);
      try (destruct (Gend g g); [reflexivity|congruence]);
      try (destruct (Skd s s); [reflexivity|congruence]).
    destruct (Tyd ty ty); [|congruence].
    destruct (Objd o o); [reflexivity|congruence].
  Qed.

  Lemma r1_lk_in (h : hd) e (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    LK h l = Some e -> In (h, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct (HEq h h') eqn:E.
    - intro H. injection H as <-. left. rewrite (r1_head_eqb_true _ _ E). reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma r1_lk_app (h : hd) l1 l2 :
    LK h (l1 ++ l2) = match LK h l1 with Some e => Some e | None => LK h l2 end.
  Proof.
    induction l1 as [|[h' e] l1 IH]; cbn; [reflexivity|].
    destruct (HEq h h'); [reflexivity|exact IH].
  Qed.

  Lemma r1_lk_none (h : hd) (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    (forall e, In e l -> HEq h (fst e) = false) -> LK h l = None.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; intro H; [reflexivity|].
    pose proof (H (h', e') (or_introl eq_refl)) as H0. cbn in H0. rewrite H0.
    apply IH. intros e He. exact (H e (or_intror He)).
  Qed.

  Lemma r1_ks_gen (C : col) g :
    LK (h_gen g) (kb_syms_of C) =
    match assoc_lookup Gend g (col_gens C) with
    | Some e => Some ([], inr e) | None => None end.
  Proof.
    unfold kb_syms_of. rewrite !r1_lk_app.
    rewrite (r1_lk_none (h_gen g) (kb_obj_entries C)).
    2:{ intros e He. unfold kb_obj_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    rewrite (r1_lk_none (h_gen g) (kb_sym_entries C)).
    2:{ intros e He. unfold kb_sym_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    rewrite (r1_lk_none (h_gen g) (kb_fk_entries C)).
    2:{ intros e He. unfold kb_fk_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    rewrite (r1_lk_none (h_gen g) (kb_att_entries C)).
    2:{ intros e He. unfold kb_att_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    unfold kb_gen_entries at 1.
    assert (Hm : forall L, LK (h_gen g)
        (map (fun p : Gen * En => (h_gen (fst p), ([], inr (snd p)))) L) =
        match assoc_lookup Gend g L with Some e => Some ([], inr e) | None => None end).
    { induction L as [|[g' e] L IH]; [reflexivity|]. cbn.
      destruct (Gend g g'); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Gend g (col_gens C)) as [e|]; [reflexivity|].
    apply r1_lk_none. intros e He. unfold kb_sk_entries in He. apply in_map_iff in He.
    destruct He as [p [<- _]]. reflexivity.
  Qed.

  Lemma r1_ks_fk (C : col) k :
    LK (h_fk k) (kb_syms_of C) =
    match assoc_lookup Fkd k (col_fks C) with
    | Some (a, b) => Some ([inr a], inr b) | None => None end.
  Proof.
    unfold kb_syms_of. rewrite !r1_lk_app.
    rewrite (r1_lk_none (h_fk k) (kb_obj_entries C)).
    2:{ intros e He. unfold kb_obj_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    rewrite (r1_lk_none (h_fk k) (kb_sym_entries C)).
    2:{ intros e He. unfold kb_sym_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    unfold kb_fk_entries at 1.
    assert (Hm : forall L, LK (h_fk k)
        (map (fun p : Fk * (En * En) =>
           (h_fk (fst p), ([inr (fst (snd p))], inr (snd (snd p))))) L) =
        match assoc_lookup Fkd k L with
        | Some (a, b) => Some ([inr a], inr b) | None => None end).
    { induction L as [|[k' [a b]] L IH]; [reflexivity|]. cbn.
      destruct (Fkd k k'); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Fkd k (col_fks C)) as [[a b]|]; [reflexivity|].
    rewrite (r1_lk_none (h_fk k) (kb_att_entries C)).
    2:{ intros e He. unfold kb_att_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    rewrite (r1_lk_none (h_fk k) (kb_gen_entries C)).
    2:{ intros e He. unfold kb_gen_entries in He. apply in_map_iff in He.
        destruct He as [p [<- _]]. reflexivity. }
    apply r1_lk_none. intros e He. unfold kb_sk_entries in He. apply in_map_iff in He.
    destruct He as [p [<- _]]. reflexivity.
  Qed.

  (* the result sort of a lookup that lands on a non-generator, non-fk head
     is a type *)
  Lemma r1_inr_head (C : col) h ss s :
    In (h, (ss, inr s)) (kb_syms_of C) ->
    (exists g, h = h_gen g) \/ (exists k, h = h_fk k).
  Proof.
    intro H. unfold kb_syms_of in H. rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq _]];
      inversion Heq; subst;
      first [ left; eexists; reflexivity | right; eexists; reflexivity ].
  Qed.

  Lemma r1_srt_eqb_refl (s : Ty + En) :
    Spec.base_decide_cong.srt_eqb Tyd End s s = true.
  Proof.
    destruct s as [a|a]; cbn; [destruct (Tyd a a)|destruct (End a a)];
      first [reflexivity|congruence].
  Qed.

  Lemma r1_srt_eqb_true (s s' : Ty + En) :
    Spec.base_decide_cong.srt_eqb Tyd End s s' = true -> s = s'.
  Proof.
    destruct s as [a|a], s' as [b|b]; cbn; try discriminate;
      [destruct (Tyd a b)|destruct (End a b)]; [intros _; congruence|discriminate
        |intros _; congruence|discriminate].
  Qed.

  (* a term of an entity sort *)
  Lemma r1_ent_inv (C : col) (p : tm) (e : En) :
    KS (kb_syms_of C) [] p = Some (inr e) ->
    (exists g, p = t_gen g /\ assoc_lookup Gend g (col_gens C) = Some e) \/
    (exists k u a, p = t_fk k u /\ assoc_lookup Fkd k (col_fks C) = Some (a, e) /\
       KS (kb_syms_of C) [] u = Some (inr a)).
  Proof.
    intro H.
    destruct p as [x|f args|a u|k u|g|s|o ty]; cbn [Spec.base_decide_cong.kb_sort] in H.
    - cbn in H. discriminate.
    - exfalso.
      destruct (LK (h_sym f) (kb_syms_of C)) as [[ss r]|] eqn:E; [|discriminate].
      match type of H with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
      injection H as H1; subst.
      destruct (r1_inr_head C _ _ _ (r1_lk_in _ _ _ E)) as [[g Hg]|[k Hk]]; discriminate.
    - exfalso.
      destruct (LK (h_att a) (kb_syms_of C)) as [[[|s1 [|s2 ss]] r]|] eqn:E; try discriminate.
      destruct (KS (kb_syms_of C) [] u) as [s'|]; [|discriminate].
      destruct (Spec.base_decide_cong.srt_eqb Tyd End s1 s'); [|discriminate].
      injection H as H1; subst.
      destruct (r1_inr_head C _ _ _ (r1_lk_in _ _ _ E)) as [[g Hg]|[k Hk]]; discriminate.
    - right.
      destruct (LK (h_fk k) (kb_syms_of C)) as [[[|s1 [|s2 ss]] r]|] eqn:E; try discriminate.
      destruct (KS (kb_syms_of C) [] u) as [s'|] eqn:Eu; [|discriminate].
      destruct (Spec.base_decide_cong.srt_eqb Tyd End s1 s') eqn:Es; [|discriminate].
      injection H as H1; subst.
      apply r1_srt_eqb_true in Es. subst s'.
      rewrite r1_ks_fk in E.
      destruct (assoc_lookup Fkd k (col_fks C)) as [[a b]|] eqn:Ea; [|discriminate].
      inversion E; subst.
      exists k, u, a. repeat split; [exact Ea|exact Eu].
    - left. exists g. split; [reflexivity|].
      destruct (LK (h_gen g) (kb_syms_of C)) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      injection H as H1; subst.
      rewrite r1_ks_gen in E.
      destruct (assoc_lookup Gend g (col_gens C)) as [b|] eqn:Ea; [|discriminate].
      inversion E; subst. reflexivity.
    - exfalso.
      destruct (LK (h_sk s) (kb_syms_of C)) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      injection H as H1; subst.
      destruct (r1_inr_head C _ _ _ (r1_lk_in _ _ _ E)) as [[g Hg]|[k Hk]]; discriminate.
    - exfalso.
      destruct (LK (h_obj o ty) (kb_syms_of C)) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      injection H as H1; subst.
      destruct (r1_inr_head C _ _ _ (r1_lk_in _ _ _ E)) as [[g Hg]|[k Hk]]; discriminate.
  Qed.

  (* a foreign key applied to a term of its source *)
  Lemma r1_fk_intro (C : col) k (u : tm) a b :
    assoc_lookup Fkd k (col_fks C) = Some (a, b) ->
    KS (kb_syms_of C) [] u = Some (inr a) ->
    KS (kb_syms_of C) [] (t_fk k u) = Some (inr b).
  Proof.
    intros Ha Hu. cbn [Spec.base_decide_cong.kb_sort].
    rewrite r1_ks_fk, Ha, Hu.
    rewrite (r1_srt_eqb_refl (inr a)). reflexivity.
  Qed.
End Sorts.

(* ---------------- the induction ---------------- *)

Section Ind.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Gd : forall x y : G, {x = y} + {x <> y}.
  Variable Sd : forall x y : S, {x = y} + {x <> y}.

  Lemma r1_induction
      (CP : collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (CQ : collage V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
      (gi : Gen -> option (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj))
      (si : Sk -> option (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)) :
    (forall g e, assoc_lookup Gend g (col_gens CP) = Some e ->
       exists q, gi g = Some q /\
         Spec.base_decide_cong.kb_sort Vd Tyd Symd (sbc_fk_eq_dec En1d Fk1d Fk2d)
           (sbc_sum_eq_dec Att1d Att2d) Gd Sd Objd (sbc_sum_eq_dec En1d En2d)
           (kb_syms_of CQ) [] q = Some (inr (inr e))) ->
    (forall k a b, assoc_lookup Fk2d k (col_fks CP) = Some (a, b) ->
       assoc_lookup (sbc_fk_eq_dec En1d Fk1d Fk2d) (sbcf_dst k) (col_fks CQ)
         = Some (inr a, inr b)) ->
    forall p e,
      Spec.base_decide_cong.kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
        (kb_syms_of CP) [] p = Some (inr e) ->
      exists q, sbc2_gsub gi si (sbc_lift_dst (En1 := En1) p) = Some q /\
        Spec.base_decide_cong.kb_sort Vd Tyd Symd (sbc_fk_eq_dec En1d Fk1d Fk2d)
           (sbc_sum_eq_dec Att1d Att2d) Gd Sd Objd (sbc_sum_eq_dec En1d En2d)
           (kb_syms_of CQ) [] q = Some (inr (inr e)).
  Proof.
    intros Hg Hk p. induction p as [x|f args|a u IH|k u IH|g|s|o ty]; intros e H;
      destruct (r1_ent_inv V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d
        Gend Skd Objd En2d CP _ e H) as [[g' [Hp Hg']]|[k' [u' [a' [Hp [Hk' Hu']]]]]];
      try discriminate.
    - injection Hp as <- <-.
      destruct (IH a' Hu') as [q [Hq Hs]].
      exists (t_fk (sbcf_dst k) q). split.
      + unfold sbc_lift_dst in *. cbn [sbc_term_map sbc2_gsub]. rewrite Hq. reflexivity.
      + apply (r1_fk_intro V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj
          Vd Tyd Symd (sbc_fk_eq_dec En1d Fk1d Fk2d) (sbc_sum_eq_dec Att1d Att2d) Gd Sd Objd
          (sbc_sum_eq_dec En1d En2d) CQ (sbcf_dst k) q (inr a') (inr e) (Hk _ _ _ Hk') Hs).
    - injection Hp as <-. destruct (Hg _ _ Hg') as [q [Hq Hs]].
      exists q. split; [exact Hq|exact Hs].
  Qed.
End Ind.

(* ---------------- the one schema's foreign keys ---------------- *)

Section SchemaFks.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj.
  Hypothesis HC : sbc_schema En1d M = inl C.

  Lemma r1_schema_fks :
    exists links, sbc_all (sbc_link_entry En1d M) (sch_ens (map_src M)) = inl links /\
      sch_fks C =
      map (fun p => (@sbcf_src En1 Fk1 Fk2 (fst p),
                     (@inl En1 En2 (fst (snd p)), @inl En1 En2 (snd (snd p)))))
          (sch_fks (map_src M))
      ++ map (fun p => (@sbcf_dst En1 Fk1 Fk2 (fst p),
                     (@inr En1 En2 (fst (snd p)), @inr En1 En2 (snd (snd p)))))
          (sch_fks (map_dst M))
      ++ links.
  Proof.
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1d M) (sch_ens (map_src M))) as [links|err]
      eqn:E; [|discriminate].
    injection HC as <-. exists links. split; reflexivity.
  Qed.

  Lemma r1_C_dst k a b :
    assoc_lookup Fk2d k (sch_fks (map_dst M)) = Some (a, b) ->
    assoc_lookup (sbc_fk_eq_dec En1d Fk1d Fk2d) (sbcf_dst k) (sch_fks C)
      = Some (inr a, inr b).
  Proof.
    intro H. destruct r1_schema_fks as (links & El & Hf). rewrite Hf.
    rewrite r1_assoc_app.
    rewrite (r1_assoc_map_none (sbc_fk_eq_dec En1d Fk1d Fk2d)
      (@sbcf_src En1 Fk1 Fk2)
      (fun v : En1 * En1 => (@inl En1 En2 (fst v), @inl En1 En2 (snd v)))
      (sbcf_dst k) (sch_fks (map_src M))).
    2:{ intros a0 E. discriminate. }
    rewrite r1_assoc_app.
    pose proof (r1_assoc_map_some (sbc_fk_eq_dec En1d Fk1d Fk2d) Fk2d
      (@sbcf_dst En1 Fk1 Fk2)
      (fun v : En2 * En2 => (@inr En1 En2 (fst v), @inr En1 En2 (snd v)))
      (fun a b E => ltac:(injection E as E; exact E)) k
      (sch_fks (map_dst M))) as H1.
    cbn beta in H1. rewrite H1. rewrite H. reflexivity.
  Qed.

  Lemma r1_C_link s e2 :
    In s (sch_ens (map_src M)) ->
    map_en_img En1d M s = Some e2 ->
    assoc_lookup (sbc_fk_eq_dec En1d Fk1d Fk2d) (sbcf_link s) (sch_fks C)
      = Some (inl s, inr e2).
  Proof.
    intros Hin Hm. destruct r1_schema_fks as (links & El & Hf). rewrite Hf.
    rewrite r1_assoc_app.
    rewrite (r1_assoc_map_none (sbc_fk_eq_dec En1d Fk1d Fk2d)
      (@sbcf_src En1 Fk1 Fk2)
      (fun v : En1 * En1 => (@inl En1 En2 (fst v), @inl En1 En2 (snd v)))
      (sbcf_link s) (sch_fks (map_src M))).
    2:{ intros a0 E. discriminate. }
    rewrite r1_assoc_app.
    rewrite (r1_assoc_map_none (sbc_fk_eq_dec En1d Fk1d Fk2d)
      (@sbcf_dst En1 Fk1 Fk2)
      (fun v : En2 * En2 => (@inr En1 En2 (fst v), @inr En1 En2 (snd v)))
      (sbcf_link s) (sch_fks (map_dst M))).
    2:{ intros a0 E. discriminate. }
    destruct (r1_links_ok En1d Fk1d Fk2d M _ _ El s Hin) as (e3 & Hm3 & Hl).
    rewrite Hm in Hm3. injection Hm3 as <-. exact Hl.
  Qed.
End SchemaFks.

(* ---------------- the sub-step ---------------- *)

Theorem sbc2_read_r1_proof : Proofs.sigma_by_chase_iface2.sbc2_read_r1.
Proof.
  unfold Proofs.sigma_by_chase_iface2.sbc2_read_r1.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t Hok.
  set (En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  set (Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  set (Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_ok in Hok.
  destruct Hok as [Hpre _].
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as [Hhyps [HC [_ [Hshape _]]]].
  unfold Proofs.sigma_by_chase_iface.sbc_hyps in Hhyps. cbv zeta in Hhyps.
  destruct Hhyps as (_ & _ & _ & _ & _ & Hsrc & _ & _ & _ & Hichk & _ & Hsig).
  unfold Proofs.sigma_by_chase_iface2.sbc2_shape in Hshape. cbv zeta in Hshape.
  destruct Hshape as (HQsch & Hgens & _).
  destruct (Proofs.sigma_by_chase_step_sig_pres.sbc_step_sig_pres_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o_s d_s fuel_s M I out Hsig) as [Hsp Hdst].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I _) Hsp)
    as (_ & _ & Hfa & _).
  pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec I) Hichk)
    as Hwf.
  destruct Hwf as (_ & _ & Hens & _).
  assert (HcfQ : col_fks (inst_collage (chi_pres J)) = sch_fks C).
  { rewrite <- HQsch. reflexivity. }
  assert (HcfP : col_fks (inst_collage (sgt_out_pres out)) = sch_fks (map_dst M)).
  { rewrite <- Hdst. reflexivity. }
  intros e p Hp.
  unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in Hp.
  assert (Hg : forall g e0, assoc_lookup Gen_eq_dec g (col_gens (inst_collage (sgt_out_pres out))) = Some e0 ->
    exists q, sbc2_ch_gimg Gen_eq_dec I t g = Some q /\
      Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec (kb_syms_of (inst_collage (chi_pres J))) [] q
        = Some (inr (inr e0))).
  { intros g e0 Hl.
    change (col_gens (inst_collage (sgt_out_pres out))) with
      ([] ++ inst_gens (sgt_out_pres out)) in Hl.
    cbn [app] in Hl.
    destruct (r1_gen_back Gen_eq_dec (map_en_img En1_eq_dec M) _ _ Hfa g e0 Hl)
      as (s0 & Hs0 & Hm0).
    pose proof (r1_sbc_lookup_in _ _ _ _ Hs0) as Hin.
    destruct (Hgens g s0 Hin) as (u & Hu & Hpu & _).
    pose proof (Hens g s0 Hin) as Hin'. rewrite Hsrc in Hin'.
    pose proof (r1_C_link En1_eq_dec Fk1_eq_dec Fk2_eq_dec M C HC s0 e0 Hin' Hm0)
      as Hlink.
    exists (t_fk (sbcf_link s0) u). split.
    - unfold sbc2_ch_gimg. rewrite Hs0, Hu. reflexivity.
    - apply (r1_fk_intro V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
        En_eq_dec (inst_collage (chi_pres J)) (sbcf_link s0) u (inl s0) (inr e0)).
      + rewrite HcfQ. exact Hlink.
      + exact Hpu. }
  assert (Hk : forall k a b, assoc_lookup Fk2_eq_dec k (col_fks (inst_collage (sgt_out_pres out))) = Some (a, b) ->
       assoc_lookup Fk_eq_dec (sbcf_dst k) (col_fks (inst_collage (chi_pres J))) = Some (inr a, inr b)).
  { intros k a b Hl. rewrite HcfP in Hl. rewrite HcfQ.
    exact (r1_C_dst En1_eq_dec Fk1_eq_dec Fk2_eq_dec M C HC k a b Hl). }
  destruct (r1_induction V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    G_eq_dec S_eq_dec (inst_collage (sgt_out_pres out)) (inst_collage (chi_pres J))
    (sbc2_ch_gimg Gen_eq_dec I t) (sbc2_ch_simg Sk_eq_dec t) Hg Hk p e Hp)
    as (q & Hq & Hs).
  exists q. split; [exact Hq|exact Hs].
Qed.

Print Assumptions sbc2_read_r1_proof.
