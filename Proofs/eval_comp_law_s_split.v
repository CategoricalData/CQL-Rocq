(* Step ecl_s_split of eval_comp_law: composite tuples <-> families of
   Q1 sub-tuples.  No axioms. *)

From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_query_comp_decl.
Import Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Lookups in association lists.                                       *)
(* ------------------------------------------------------------------ *)

Lemma ecs_lookup_app {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l1 l2 : list (K * X)) :
  Spec.base_term_type.assoc_lookup dec k (l1 ++ l2)
  = match Spec.base_term_type.assoc_lookup dec k l1 with
    | Some x => Some x
    | None => Spec.base_term_type.assoc_lookup dec k l2
    end.
Proof.
  induction l1 as [|[k' v] l1 IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity | exact IH].
Qed.

Lemma ecs_lookup_none {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  ~ In k (map fst l) -> Spec.base_term_type.assoc_lookup dec k l = None.
Proof.
  induction l as [|[k' v] l IH]; simpl; [reflexivity|].
  intro H. destruct (dec k k') as [E|E].
  - exfalso. apply H. left. symmetry. exact E.
  - apply IH. intro H'. apply H. right. exact H'.
Qed.

Lemma ecs_lookup_rev {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (x : X) (l : list (K * X)) :
  NoDup (map fst l) -> In (k, x) l ->
  Spec.base_term_type.assoc_lookup dec k (rev l) = Some x.
Proof.
  induction l as [|[k' v] l IH]; simpl; intros Hn Hi; [destruct Hi|].
  inversion Hn as [|? ? Hk Hn']; subst.
  rewrite ecs_lookup_app. destruct Hi as [Hi|Hi].
  - injection Hi as E1 E2. subst k' v.
    rewrite (ecs_lookup_none dec k (rev l)).
    + simpl. destruct (dec k k) as [_|n]; [reflexivity | contradiction n; reflexivity].
    + rewrite map_rev. intro H. apply Hk. apply in_rev. exact H.
  - rewrite (IH Hn' Hi). reflexivity.
Qed.

(* The cell of a row built from a function on a list of distinct names. *)
Lemma ecs_ca_rev_map {V C : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (f : V -> nat) (N : list V) (w : V) :
  NoDup N -> In w N ->
  ecl_cell_at dec (rev (map (fun u : V => (u, (inl (f u) : nat + C))) N)) w
  = f w.
Proof.
  intros Hn Hi. unfold ecl_cell_at.
  rewrite (ecs_lookup_rev dec w (inl (f w)) (map (fun u : V => (u, (inl (f u) : nat + C))) N)).
  - reflexivity.
  - rewrite map_map. simpl. rewrite map_id. exact Hn.
  - apply in_map_iff. exists w. split; [reflexivity | exact Hi].
Qed.

Lemma ecs_combine_map {A B C : Type} (f : A -> B) (g : B -> C) (N : list A) :
  combine N (map g (map f N)) = map (fun w => (w, g (f w))) N.
Proof. induction N as [|a N IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma ecs_combine_ext {A B C : Type} (N : list A) (xs : list B) (g : B -> C) (f : A -> B) :
  length N = length xs ->
  (forall k x, In (k, x) (combine N xs) -> f k = x) ->
  combine N (map g xs) = map (fun w => (w, g (f w))) N.
Proof.
  revert xs. induction N as [|a N IH]; intros [|x xs] Hl H; simpl in *; try discriminate;
    [reflexivity|].
  injection Hl as Hl.
  assert (Hx : f a = x) by (apply H; left; reflexivity).
  rewrite Hx. f_equal. f_equal.
  apply IH; [exact Hl|]. intros k x' Hk. apply H. right. exact Hk.
Qed.

Lemma ecs_map_fst_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map fst (combine l l') = l.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; simpl in *;
    try discriminate; [reflexivity|].
  rewrite IH; [reflexivity | injection H as H; exact H].
Qed.

Lemma ecs_combine_map_in {A B C : Type} (g : B -> C) (N : list A) (xs : list B) k x :
  In (k, x) (combine N xs) -> In (k, g x) (combine N (map g xs)).
Proof.
  revert xs. induction N as [|a N IH]; intros xs H; [destruct H|].
  destruct xs as [|b xs]; [destruct H|]. simpl in H |- *.
  destruct H as [H|H]; [left; injection H as <- <-; reflexivity | right; apply IH; exact H].
Qed.

Lemma ecs_forall2_map_self {A B : Type} (P : A -> B -> Prop) (f : A -> B) (l : list A) :
  (forall p, In p l -> P p (f p)) -> Forall2 P l (map f l).
Proof.
  induction l as [|a l IH]; simpl; intro H; constructor;
    [apply H; left; reflexivity | apply IH; intros p Hp; apply H; right; exact Hp].
Qed.

(* ------------------------------------------------------------------ *)
(* A full tuple is determined by its cells.                            *)
(* ------------------------------------------------------------------ *)

Section Fits.
  Variables V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Abbreviation CA := (fun r w => (ecl_cell_at V_eq_dec (er_cells r) w)).

  Lemma ecs_fits_claim (F : list (V * (En1 + Ty))) (xs : list nat) :
    Forall2 (fun (p : V * (En1 + Ty)) (x : nat) =>
               exists en, snd p = inl en /\ In x (sat_en En1_eq_dec T en)) F xs ->
    NoDup (map fst F) ->
    forall p, In p F -> exists x en, snd p = inl en /\ In x (sat_en En1_eq_dec T en)
      /\ In (fst p, x) (combine (map fst F) xs).
  Proof.
    intro H. induction H as [|p0 x0 F xs Hp Hr IH]; simpl; intros Hn p Hi; [destruct Hi|].
    inversion Hn as [|? ? Hk Hn']; subst.
    destruct Hi as [<-|Hi].
    - destruct Hp as [en [Hs Hx]]. exists x0, en. repeat split; try assumption.
      left. reflexivity.
    - destruct (IH Hn' p Hi) as [x [en [Hs [Hx Hc]]]].
      exists x, en. repeat split; try assumption. right. exact Hc.
  Qed.

  Lemma ecs_fits_char (F : list (V * (En1 + Ty))) (e : En2)
      (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
    NoDup (map fst F) ->
    ecl_fits En1_eq_dec T F e r <->
    ((forall p, In p F -> exists en, snd p = inl en /\
        In (CA r (fst p)) (sat_en En1_eq_dec T en))
     /\ r = mk_eval_row e (rev (map (fun w => (w,
          (inl (CA r w) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
          (map fst F)))).
  Proof.
    intro Hn. split.
    - intros [xs [HF Hr]].
      pose proof (Forall2_length HF) as Hlen.
      assert (Hlen' : length (map fst F) = length xs)
        by (rewrite length_map; exact Hlen).
      assert (Hnd : NoDup (map fst (combine (map fst F)
        (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))).
      { rewrite ecs_map_fst_combine; [exact Hn | rewrite !length_map; first [exact Hlen | exact Hlen']]. }
      assert (Hca : forall k x, In (k, x) (combine (map fst F) xs) -> CA r k = x).
      { intros k x Hk. rewrite Hr. unfold ecl_cell_at. cbn [er_cells].
        pose proof (ecs_lookup_rev V_eq_dec k (inl x) _ Hnd
                      (ecs_combine_map_in _ _ _ _ _ Hk)) as Hl.
        unfold eval_cell in *. rewrite Hl. reflexivity. }
      split.
      + intros p Hp.
        destruct (ecs_fits_claim F xs HF Hn p Hp) as [x [en [Hs [Hx Hc]]]].
        exists en. split; [exact Hs|]. rewrite (Hca _ _ Hc). exact Hx.
      + rewrite Hr at 1. cbn [er_cells]. f_equal. f_equal.
        rewrite <- (ecs_combine_ext (map fst F) xs
          (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj))
          (fun w => CA r w) Hlen' Hca).
        reflexivity.
    - intros [H1 H2].
      exists (map (fun p => CA r (fst p)) F). split.
      + apply ecs_forall2_map_self. exact H1.
      + rewrite H2 at 1. f_equal. f_equal.
        assert (Hx : map (fun p : V * (En1 + Ty) => CA r (fst p)) F
                     = map (fun w => CA r w) (map fst F))
          by (rewrite map_map; reflexivity).
        rewrite Hx. unfold eval_cell in *.
        rewrite (ecs_combine_map (fun w => CA r w)
          (fun x : nat => (inl x : nat + term V Ty Sym Fk1 Att1 Gen Sk Obj))).
        reflexivity.
  Qed.

End Fits.

(* ------------------------------------------------------------------ *)
(* Lists and positions.                                                *)
(* ------------------------------------------------------------------ *)

Lemma ecs_in_combine_nth {A B : Type} (l : list A) (l' : list B) (i : nat) a b :
  nth_error l i = Some a -> nth_error l' i = Some b -> In (a, b) (combine l l').
Proof.
  revert l' i. induction l as [|x l IH]; intros l' i Ha Hb; [destruct i; discriminate|].
  destruct l' as [|y l']; [destruct i; discriminate|].
  destruct i as [|i]; simpl in *.
  - injection Ha as <-. injection Hb as <-. left. reflexivity.
  - right. exact (IH l' i Ha Hb).
Qed.

Lemma ecs_nth_combine {A B : Type} (l : list A) (l' : list B) a b :
  In (a, b) (combine l l') ->
  exists i, nth_error l i = Some a /\ nth_error l' i = Some b.
Proof.
  revert l'. induction l as [|x l IH]; intros l' H; [destruct H|].
  destruct l' as [|y l']; [destruct H|].
  simpl in H. destruct H as [H|H].
  - injection H as <- <-. exists 0. split; reflexivity.
  - destruct (IH l' H) as [i [H1 H2]]. exists (S i). split; assumption.
Qed.

Lemma ecs_in_nodup_eq {A B : Type} (l : list (A * B)) a b b' :
  NoDup (map fst l) -> In (a, b) l -> In (a, b') l -> b = b'.
Proof.
  induction l as [|[a0 b0] l IH]; simpl; intros Hn H1 H2; [destruct H1|].
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct H1 as [H1|H1], H2 as [H2|H2].
  - congruence.
  - exfalso. injection H1 as E1 E2. apply Hk. first [rewrite <- E1 | rewrite E1]. apply in_map_iff.
    exists (a, b'). split; [reflexivity | exact H2].
  - exfalso. injection H2 as E1 E2. apply Hk. first [rewrite <- E1 | rewrite E1]. apply in_map_iff.
    exists (a, b). split; [reflexivity | exact H1].
  - exact (IH Hn' H1 H2).
Qed.

Lemma ecs_nodup_map_inj {A B : Type} (f : A -> B) (l : list A) :
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros Hf. induction l as [|a l IH]; simpl; intro H; [constructor|].
  inversion H as [|? ? Ha Hl]; subst. constructor.
  - intro Hi. apply in_map_iff in Hi as [x [Hx Hi]]. apply Ha.
    rewrite <- (Hf _ _ Hx). exact Hi.
  - exact (IH Hl).
Qed.

Lemma ecs_fwd_in {V : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (L : list ((V * V) * V)) v u w :
  NoDup (map fst L) -> In ((v, u), w) L ->
  Spec.eval_query_comp.qc_iso_fwd V dec L v u = Some w.
Proof.
  induction L as [|[[a b] w0] L IH]; [intros _ []|].
  intros Hn Hi. simpl in Hn. inversion Hn as [|? ? Hk Hn']; subst.
  simpl. destruct (dec a v) as [E1|E1].
  - subst a. destruct (dec b u) as [E2|E2].
    + subst b. destruct Hi as [Hi|Hi].
      * injection Hi as <-. reflexivity.
      * exfalso. apply Hk. apply in_map_iff. exists ((v, u), w).
        split; [reflexivity | exact Hi].
    + apply IH; [exact Hn'|]. destruct Hi as [Hi|Hi]; [|exact Hi].
      injection Hi as H1 H2. congruence.
  - apply IH; [exact Hn'|]. destruct Hi as [Hi|Hi]; [|exact Hi].
    injection Hi as H1 H2 H3. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Positions of the composite FROM.                                    *)
(* ------------------------------------------------------------------ *)

Section Pos.
  Variables V Ty En1 : Type.
  Variable nm : nat -> V.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable ps : list ((V * V) * (En1 + Ty)).
  Hypothesis Hinj : forall i j, nm i = nm j -> i = j.
  Hypothesis Hps : NoDup (map fst ps).

  Lemma ecs_names_nodup : NoDup (map fst (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)).
  Proof.
    unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
    rewrite ecs_map_fst_combine.
    - apply ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup].
    - rewrite length_map, length_map, length_seq. reflexivity.
  Qed.

  (* Each pair of ps has a fresh name: in the FROM with its sort, and
     found by qc_iso_fwd. *)
  Lemma ecs_pos_fwd v u s :
    In ((v, u), s) ps ->
    exists w, In (w, s) (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)
      /\ Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
           (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u = Some w.
  Proof.
    intro H. destruct (In_nth_error _ _ H) as [i Hi].
    assert (Hn : nth_error (Spec.eval_query_comp.qc_names V nm (length ps)) i = Some (nm i)).
    { unfold Spec.eval_query_comp.qc_names. rewrite nth_error_map.
      assert (Hlt : i < length ps) by (apply nth_error_Some; rewrite Hi; discriminate).
      rewrite nth_error_seq. destruct (Nat.ltb_spec i (length ps)); [|lia].
      simpl. reflexivity. }
    exists (nm i). split.
    - unfold Spec.eval_query_comp.qc_from_of.
      apply (ecs_in_combine_nth _ _ i); [exact Hn|].
      rewrite nth_error_map, Hi. reflexivity.
    - apply ecs_fwd_in.
      + unfold Spec.eval_query_comp.qc_iso_of.
        rewrite map_rev. apply NoDup_rev.
        rewrite ecs_map_fst_combine.
        * exact Hps.
        * unfold Spec.eval_query_comp.qc_names.
          rewrite length_map, length_map, length_seq. reflexivity.
      + unfold Spec.eval_query_comp.qc_iso_of. apply (proj1 (in_rev _ _)).
        apply (ecs_in_combine_nth _ _ i); [|exact Hn].
        rewrite nth_error_map, Hi. reflexivity.
  Qed.

  (* Each name of the FROM is the fresh name of a pair of ps. *)
  Lemma ecs_pos_bwd w s :
    In (w, s) (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps) ->
    exists v u, In ((v, u), s) ps /\
      Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u = Some w.
  Proof.
    intro H. unfold Spec.eval_query_comp.qc_from_of in H.
    destruct (ecs_nth_combine _ _ _ _ H) as [i [Hw Hs]].
    rewrite nth_error_map in Hs.
    destruct (nth_error ps i) as [[[v u] s']|] eqn:Hi; [|discriminate].
    simpl in Hs. injection Hs as <-.
    exists v, u. split; [apply nth_error_In with i; exact Hi|].
    apply ecs_fwd_in.
    - unfold Spec.eval_query_comp.qc_iso_of.
      rewrite map_rev. apply NoDup_rev.
      rewrite ecs_map_fst_combine.
      + exact Hps.
      + unfold Spec.eval_query_comp.qc_names.
        rewrite length_map, length_map, length_seq. reflexivity.
    - unfold Spec.eval_query_comp.qc_iso_of. apply (proj1 (in_rev _ _)).
      apply (ecs_in_combine_nth _ _ i); [|exact Hw].
      rewrite nth_error_map, Hi. reflexivity.
  Qed.
End Pos.

(* ------------------------------------------------------------------ *)
(* FROM lists of blocks: dedup, gens, sorting.                         *)
(* ------------------------------------------------------------------ *)

Lemma ecs_mem_false {V : Type} (dec : forall x y : V, {x = y} + {x <> y}) x (l : list V) :
  ~ In x l -> Spec.base_term_type.mem_dec dec x l = false.
Proof.
  induction l as [|a l IH]; simpl; [reflexivity|].
  intro H. destruct (dec x a) as [E|E].
  - exfalso. apply H. left. symmetry. exact E.
  - apply IH. intro H'. apply H. right. exact H'.
Qed.

Lemma ecs_dedup_id {V X : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (l : list (V * X)) : forall seen,
  NoDup (map fst l) -> (forall x, In x (map fst l) -> ~ In x seen) ->
  Spec.eval_query_comp.qc_dedup dec seen l = l.
Proof.
  induction l as [|[x s] l IH]; simpl; intros seen Hn Hs; [reflexivity|].
  inversion Hn as [|? ? Hk Hn']; subst.
  rewrite (ecs_mem_false dec x seen (Hs x (or_introl eq_refl))).
  f_equal. apply IH; [exact Hn'|].
  intros z Hz [E|E].
  - subst z. apply Hk. exact Hz.
  - exact (Hs z (or_intror Hz) E).
Qed.

Lemma ecs_gens_in {V En Ty : Type} (l : list (V * (En + Ty))) v e' :
  In (v, e') (qb_gens_of l) <-> In (v, inl e') l.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; [tauto| |].
  - split.
    + intros [H|H]; [left; injection H as <- <-; reflexivity | right; apply IH; exact H].
    + intros [H|H]; [left; injection H as <- <-; reflexivity | right; apply IH; exact H].
  - split.
    + intro H. right. apply IH. exact H.
    + intros [H|H]; [discriminate | apply IH; exact H].
Qed.

Lemma ecs_all_inl {V En Ty : Type} (l : list (V * (En + Ty))) :
  qb_sks_of l = [] -> forall p, In p l -> exists en, snd p = inl en.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intros Hs p Hp; [destruct Hp| |discriminate].
  destruct Hp as [<-|Hp]; [exists en; reflexivity | exact (IH Hs p Hp)].
Qed.

Lemma ecs_gens_back {V En Ty : Type} (l : list (V * (En + Ty))) :
  qb_sks_of l = [] ->
  map (fun p : V * En => (fst p, @inl En Ty (snd p))) (qb_gens_of l) = l.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intro Hs; [reflexivity| |discriminate].
  rewrite IH; [reflexivity | exact Hs].
Qed.

Lemma ecs_q1_vars_perm {V Ty En1 Sym Fk1 Att1 Obj : Type}
    (c1 : V * En1 -> V * En1 -> comparison) (cT : V * Ty -> V * Ty -> comparison)
    (dec : forall x y : V, {x = y} + {x <> y})
    (b : q_block V Ty En1 Sym Fk1 Att1 Obj) :
  NoDup (map fst (qb_from b)) -> qb_sks_of (qb_from b) = [] ->
  Permutation (Spec.eval_query_comp.qc_q1_vars c1 cT dec b) (qb_from b).
Proof.
  intros Hn Hs. unfold Spec.eval_query_comp.qc_q1_vars.
  rewrite (ecs_dedup_id dec (qb_from b) [] Hn (fun x _ => @in_nil _ x)).
  rewrite Hs. unfold Spec.eval_query_comp.qc_sort at 2. simpl. rewrite app_nil_r.
  rewrite <- (ecs_gens_back (qb_from b) Hs) at 2.
  apply Permutation_map. apply Proofs.eval_query_comp_decl.qcd_sort_perm.
Qed.

(* ------------------------------------------------------------------ *)
(* The pairs of the composite block.                                   *)
(* ------------------------------------------------------------------ *)

Section Struct.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.

  Lemma ecs_struct (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
      (ps : list ((V * V) * (En1 + Ty))) :
    q_block_of En3_eq_dec Q2 e = Some b2 ->
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    NoDup (map fst (qb_from b2)) -> qb_sks_of (qb_from b2) = [] ->
    exists gbs : list ((V * En2) * q_block V Ty En1 Sym Fk1 Att1 Obj),
      ps = Proofs.eval_query_comp_decl.qcd_psA V Ty En1 Sym Fk1 Att1 En2 Obj
             ent1_cmp entT_cmp V_eq_dec gbs
      /\ NoDup (map (fun pb => fst (fst pb)) gbs)
      /\ (forall pb, In pb gbs ->
            q_block_of En2_eq_dec Q1 (snd (fst pb)) = Some (snd pb)
            /\ In (fst (fst pb), inl (snd (fst pb))) (qb_from b2))
      /\ (forall v e', In (v, inl e') (qb_from b2) ->
            exists b1, In ((v, e'), b1) gbs).
  Proof.
    intros Hb2 Hbp Hn Hs.
    unfold Spec.eval_query_comp.qc_block_pairs in Hbp.
    assert (Hq2 : Spec.eval_query_comp.qc_q2_block V Ty Sym En2 Fk2 Att2 En3 Fk3
                    Att3 Obj Cls En3_eq_dec Q2 e = inl b2).
    { unfold Spec.eval_query_comp.qc_q2_block. rewrite Hb2. reflexivity. }
    rewrite Hq2 in Hbp.
    destruct (Spec.eval_query_comp.qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2
                Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 b2)
      as [gbs|er] eqn:Hgb; [|discriminate].
    destruct (Spec.eval_query_comp.qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
                (fun (_ : unit) (p : V * Ty) => _) tt
                (Spec.eval_query_comp.qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp
                   V_eq_dec b2)) as [t|er] eqn:Hf; [|discriminate].
    injection Hbp as Hps.
    pose proof (ecs_dedup_id V_eq_dec (qb_from b2) [] Hn (fun x _ => @in_nil _ x)) as Hdd.
    assert (Htv : Spec.eval_query_comp.qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp
                    V_eq_dec b2 = []).
    { unfold Spec.eval_query_comp.qc_type_vars. rewrite Hdd, Hs. reflexivity. }
    rewrite Htv in Hps. simpl in Hps. rewrite app_nil_r in Hps.
    unfold Spec.eval_query_comp.qc_gen_blocks in Hgb.
    apply Proofs.eval_query_comp_core.qc_map_forall2 in Hgb.
    set (gs := Spec.eval_query_comp.qc_sort ent2_cmp
                 (qb_gens_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2)))) in *.
    assert (Hkeys : map fst gbs = gs /\ forall pb, In pb gbs ->
              q_block_of En2_eq_dec Q1 (snd (fst pb)) = Some (snd pb)).
    { clear - Hgb. revert gbs Hgb. generalize gs. intros l gbs H.
      induction H as [|p pb l gbs Hp H IH]; [split; [reflexivity | intros pb []]|].
      destruct IH as [IH1 IH2].
      destruct (Spec.eval_query_comp.qc_q1_block V Ty En1 Sym Fk1 Att1 En2 Fk2
                  Att2 En3 Fk3 Att3 Obj Cls En2_eq_dec Q1 (snd p)) as [b1|er] eqn:E;
        [|discriminate Hp].
      injection Hp as <-. split.
      - simpl. rewrite IH1. reflexivity.
      - intros pb' [<-|Hi]; [|exact (IH2 pb' Hi)].
        simpl. unfold Spec.eval_query_comp.qc_q1_block in E.
        destruct (q_block_of En2_eq_dec Q1 (snd p)) as [b1'|]; [|discriminate E].
        injection E as <-. reflexivity. }
    destruct Hkeys as [Hk1 Hk2].
    assert (Hgsin : forall v e', In (v, e') gs <-> In (v, inl e') (qb_from b2)).
    { intros v e'. subst gs. rewrite Hdd. split; intro H.
      - apply ecs_gens_in. eapply Permutation_in;
          [apply Proofs.eval_query_comp_decl.qcd_sort_perm | exact H].
      - eapply Permutation_in; [apply Permutation_sym; apply Proofs.eval_query_comp_decl.qcd_sort_perm|].
        apply ecs_gens_in. exact H. }
    exists gbs. split; [symmetry; exact Hps|]. split.
    - pose proof (Proofs.eval_query_comp_decl.qcd_from_nodup V Ty V_eq_dec
                    ent2_cmp entT_cmp (qb_from b2)) as Hnd.
      cbv zeta in Hnd. set (fr := Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2)) in *.
      apply NoDup_app_remove_r in Hnd.
      assert (Hm : map (fun pb : (V * En2) * q_block V Ty En1 Sym Fk1 Att1 Obj
                          => fst (fst pb)) gbs = map fst gs).
      { rewrite <- Hk1, map_map. reflexivity. }
      rewrite Hm. subst gs fr. exact Hnd.
    - split.
      + intros pb Hpb. split; [exact (Hk2 pb Hpb)|].
        destruct pb as [[v e'] b1]. simpl.
        apply Hgsin. rewrite <- Hk1. apply in_map_iff. exists ((v, e'), b1).
        split; [reflexivity | exact Hpb].
      + intros v e' Hi. apply Hgsin in Hi. rewrite <- Hk1 in Hi.
        apply in_map_iff in Hi as [[[v' e''] b1] [Hx Hpb]].
        simpl in Hx. injection Hx as <- <-. exists b1. exact Hpb.
  Qed.
End Struct.

(* ------------------------------------------------------------------ *)
(* Cells of rows built from combine; sub-rows.                         *)
(* ------------------------------------------------------------------ *)

Lemma ecs_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (x : X) (l : list (K * X)) :
  NoDup (map fst l) -> In (k, x) l ->
  Spec.base_term_type.assoc_lookup dec k l = Some x.
Proof.
  intros Hn Hi.
  pose proof (ecs_lookup_rev dec k x (rev l)) as H.
  rewrite rev_involutive in H. apply H.
  - rewrite map_rev. apply NoDup_rev. exact Hn.
  - apply (proj1 (in_rev _ _)). exact Hi.
Qed.

Lemma ecs_ca_mk {V C : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (ks : list V) (xs : list nat) k x :
  NoDup ks -> length ks = length xs -> In (k, x) (combine ks xs) ->
  ecl_cell_at dec (rev (combine ks (map (fun x : nat => (inl x : nat + C)) xs))) k = x.
Proof.
  intros Hn Hl Hi. unfold ecl_cell_at.
  rewrite (ecs_lookup_rev dec k (inl x)).
  - reflexivity.
  - rewrite ecs_map_fst_combine; [exact Hn | rewrite length_map; exact Hl].
  - apply ecs_combine_map_in. exact Hi.
Qed.

Lemma ecs_f2_combine {N A B X : Type} (Pr : B -> X -> Prop) (h : A -> X)
    (ns : list N) (ps : list (A * B)) :
  length ns = length ps ->
  (forall a b, In (a, b) ps -> Pr b (h a)) ->
  Forall2 (fun p x => Pr (snd p) x) (combine ns (map snd ps)) (map h (map fst ps)).
Proof.
  revert ns. induction ps as [|[a b] ps IH]; intros [|n ns] Hl H; simpl in *;
    try discriminate; [constructor|].
  constructor.
  - simpl. apply H. left. reflexivity.
  - apply IH; [injection Hl as Hl; exact Hl|]. intros a' b' Hi. apply H. right. exact Hi.
Qed.

Lemma ecs_psA_nodup {V X E B : Type} (f : B -> list (V * X)) (gbs : list ((V * E) * B)) :
  NoDup (map (fun pb => fst (fst pb)) gbs) ->
  (forall pb, In pb gbs -> NoDup (map fst (f (snd pb)))) ->
  NoDup (map fst (concat (map (fun pb : (V * E) * B =>
           map (fun q : V * X => ((fst (fst pb), fst q), snd q)) (f (snd pb))) gbs))).
Proof.
  induction gbs as [|pb gbs IH]; simpl; intros Hn Hf; [constructor|].
  inversion Hn as [|? ? Hk Hn']; subst.
  rewrite map_app. apply NoDup_app. 
  - rewrite map_map. simpl.
    pose proof (Hf pb (or_introl eq_refl)) as H1.
    revert H1. generalize (f (snd pb)). intros l Hl.
    induction l as [|[u s] l IHl]; simpl; [constructor|].
    simpl in Hl. inversion Hl as [|? ? Hu Hl']; subst. constructor.
    + intro Hi. apply Hu. apply in_map_iff in Hi as [[u' s'] [Hx Hi]].
      simpl in Hx. inversion Hx. subst u'.
      apply in_map_iff. exists (u, s'). split; [reflexivity | exact Hi].
    + apply IHl. exact Hl'.
  - apply IH; [exact Hn' | intros pb' Hp; apply Hf; right; exact Hp].
  - intros z Hz1 Hz2.
    apply in_map_iff in Hz1 as [[[v1 u1] s1] [Hx1 Hi1]]. simpl in Hx1.
    apply in_map_iff in Hz2 as [[[v2 u2] s2] [Hx2 Hi2]]. simpl in Hx2.
    subst z. injection Hx2 as E1 E2. 
    apply in_concat in Hi2 as [l2 [Hl2 Hi2]].
    apply in_map_iff in Hl2 as [pb2 [Hl2 Hp2]]. subst l2.
    apply in_map_iff in Hi2 as [[u3 s3] [Hx3 Hi3]]. simpl in Hx3.
    injection Hx3 as E3 E4 E5.
    apply in_map_iff in Hi1 as [[u4 s4] [Hx4 Hi4]]. simpl in Hx4.
    injection Hx4 as E6 E7 E8.
    apply Hk. apply in_map_iff. exists pb2. split; [|exact Hp2].
    simpl. congruence.
Qed.

Lemma ecs_psA_in {V X E B : Type} (f : B -> list (V * X)) (gbs : list ((V * E) * B)) v u s :
  In ((v, u), s) (concat (map (fun pb : (V * E) * B =>
           map (fun q : V * X => ((fst (fst pb), fst q), snd q)) (f (snd pb))) gbs)) <->
  exists pb, In pb gbs /\ fst (fst pb) = v /\ In (u, s) (f (snd pb)).
Proof.
  split.
  - intro H. apply in_concat in H as [l [Hl Hi]].
    apply in_map_iff in Hl as [pb [<- Hp]].
    apply in_map_iff in Hi as [[u' s'] [Hx Hi]]. simpl in Hx.
    injection Hx as E1 E2 E3. subst. exists pb. repeat split; [exact Hp | exact Hi].
  - intros [pb [Hp [Hv Hi]]]. apply in_concat. eexists. split.
    + apply in_map_iff. exists pb. split; [reflexivity | exact Hp].
    + apply in_map_iff. exists (u, s). split; [simpl; subst; reflexivity | exact Hi].
Qed.

Section PosGen.
  Variables V Ty En1 : Type.
  Variable nm : nat -> V.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable ps : list ((V * V) * (En1 + Ty)).
  Hypothesis Hinj : forall i j, nm i = nm j -> i = j.
  Hypothesis Hps : NoDup (map fst ps).

  Lemma ecs_pos_fwd_gen {Z : Type} (k : (V * V) * (En1 + Ty) -> Z) v u s :
    In ((v, u), s) ps ->
    exists w, In (w, k ((v, u), s))
                (combine (Spec.eval_query_comp.qc_names V nm (length ps)) (map k ps))
      /\ Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
           (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u = Some w.
  Proof.
    intro H. destruct (In_nth_error _ _ H) as [i Hi].
    assert (Hn : nth_error (Spec.eval_query_comp.qc_names V nm (length ps)) i = Some (nm i)).
    { unfold Spec.eval_query_comp.qc_names. rewrite nth_error_map.
      assert (Hlt : i < length ps) by (apply nth_error_Some; rewrite Hi; discriminate).
      rewrite nth_error_seq. destruct (Nat.ltb_spec i (length ps)); [|lia].
      simpl. reflexivity. }
    exists (nm i). split.
    - apply (ecs_in_combine_nth _ _ i); [exact Hn|].
      rewrite nth_error_map, Hi. reflexivity.
    - apply ecs_fwd_in.
      + unfold Spec.eval_query_comp.qc_iso_of.
        rewrite map_rev. apply NoDup_rev.
        rewrite ecs_map_fst_combine.
        * exact Hps.
        * unfold Spec.eval_query_comp.qc_names.
          rewrite length_map, length_map, length_seq. reflexivity.
      + unfold Spec.eval_query_comp.qc_iso_of. apply (proj1 (in_rev _ _)).
        apply (ecs_in_combine_nth _ _ i); [|exact Hn].
        rewrite nth_error_map, Hi. reflexivity.
  Qed.
End PosGen.

(* ------------------------------------------------------------------ *)
(* The three parts, abstractly.                                        *)
(* ------------------------------------------------------------------ *)

Section Main.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable nm : nat -> V.
  Variable ps : list ((V * V) * (En1 + Ty)).
  Variable F2 : list (V * (En2 + Ty)).
  Hypothesis Hinj : forall i j, nm i = nm j -> i = j.
  Hypothesis Hps : NoDup (map fst ps).
  Hypothesis HF2 : NoDup (map fst F2).
  Hypothesis HQ1 : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
    NoDup (map fst (qb_from b1)) /\ qb_sks_of (qb_from b1) = [].
  Hypothesis HB : forall v e', In (v, inl e') F2 ->
    exists b1, q_block_of En2_eq_dec Q1 e' = Some b1.
  Hypothesis HK : forall v e' b1, In (v, inl e') F2 ->
    q_block_of En2_eq_dec Q1 e' = Some b1 ->
    forall u s, In ((v, u), s) ps <-> In (u, s) (qb_from b1).
  Hypothesis HK2 : forall v u s, In ((v, u), s) ps ->
    exists e' b1, In (v, inl e') F2 /\ q_block_of En2_eq_dec Q1 e' = Some b1
                  /\ In (u, s) (qb_from b1).

  Local Abbreviation FB := (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps).
  Local Abbreviation ISO := (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps).
  Local Abbreviation CA := (fun (r : eval_row V Ty _ Sym Fk1 Att1 Gen Sk Obj) w =>
                              ecl_cell_at V_eq_dec (er_cells r) w).

  Lemma ecs_sub_unfold {E3 : Type} (r : eval_row V Ty E3 Sym Fk1 Att1 Gen Sk Obj)
      v e' b1 :
    q_block_of En2_eq_dec Q1 e' = Some b1 ->
    ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r
    = mk_eval_row e' (rev (map (fun u : V =>
        (u, (inl (ecl_cell_at V_eq_dec (er_cells r)
                    (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u with
                     | Some w => w | None => u end))
             : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst (qb_from b1)))).
  Proof. intro H. unfold ecl_sub_row. rewrite H. reflexivity. Qed.

  Lemma ecs_sub_ca {E3 : Type} (r : eval_row V Ty E3 Sym Fk1 Att1 Gen Sk Obj)
      v e' b1 u :
    q_block_of En2_eq_dec Q1 e' = Some b1 ->
    NoDup (map fst (qb_from b1)) -> In u (map fst (qb_from b1)) ->
    ecl_cell_at V_eq_dec (er_cells (ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r)) u
    = ecl_cell_at V_eq_dec (er_cells r)
        (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u with
         | Some w => w | None => u end).
  Proof.
    intros Hb Hn Hi. rewrite (ecs_sub_unfold r v e' b1 Hb). cbn [er_cells].
    unfold eval_cell in *.
    exact (ecs_ca_rev_map V_eq_dec (fun u0 => ecl_cell_at V_eq_dec (er_cells r)
              (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u0 with
               | Some w => w | None => u0 end)) (map fst (qb_from b1)) u Hn Hi).
  Qed.

  Lemma ecs_sub_form {E3 : Type} (r : eval_row V Ty E3 Sym Fk1 Att1 Gen Sk Obj)
      v e' b1 :
    q_block_of En2_eq_dec Q1 e' = Some b1 ->
    NoDup (map fst (qb_from b1)) ->
    ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r
    = mk_eval_row e' (rev (map (fun w => (w,
        (inl (ecl_cell_at V_eq_dec (er_cells (ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r)) w)
          : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj))) (map fst (qb_from b1)))).
  Proof.
    intros Hb Hn.
    transitivity (mk_eval_row e' (rev (map (fun u : V =>
        (u, (inl (ecl_cell_at V_eq_dec (er_cells r)
                    (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u with
                     | Some w => w | None => u end))
             : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst (qb_from b1))))).
    - exact (ecs_sub_unfold r v e' b1 Hb).
    - f_equal. f_equal. apply map_ext_in. intros w Hw.
      rewrite (ecs_sub_ca r v e' b1 w Hb Hn Hw). reflexivity.
  Qed.

  Lemma ecs_part1 (e : En3) r :
    ecl_fits En1_eq_dec T FB e r ->
    forall v e', In (v, inl e') F2 ->
    exists b1, q_block_of En2_eq_dec Q1 e' = Some b1
      /\ ecl_fits En1_eq_dec T (qb_from b1) e' (ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r).
  Proof using Hinj Hps HF2 HQ1 HB HK HK2.
    intros Hf v e' Hin.
    destruct (HB v e' Hin) as [b1 Hb]. exists b1. split; [exact Hb|].
    destruct (HQ1 e' b1 Hb) as [Hn1 Hs1].
    pose proof (ecs_names_nodup V Ty En1 nm ps Hinj) as Hnd.
    destruct (proj1 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T FB e r Hnd) Hf)
      as [HA HBr].
    apply (proj2 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T (qb_from b1) e' _ Hn1)).
    split.
    - intros [u s] Hp. simpl.
      assert (Hpi : In ((v, u), s) ps) by exact (proj2 (HK v e' b1 Hin Hb u s) Hp).
      destruct (ecs_pos_fwd V Ty En1 nm V_eq_dec ps Hps v u s Hpi) as [w [Hw Hfw]].
      destruct (HA (w, s) Hw) as [en [Hs Hx]]. simpl in Hs, Hx.
      exists en. split; [exact Hs|].
      rewrite (ecs_sub_ca r v e' b1 u Hb Hn1 (in_map fst _ _ Hp)), Hfw. exact Hx.
    - exact (ecs_sub_form r v e' b1 Hb Hn1).
  Qed.

  Lemma ecs_part2 (e : En3) r s :
    ecl_fits En1_eq_dec T FB e r -> ecl_fits En1_eq_dec T FB e s ->
    (forall v e', In (v, inl e') F2 ->
       ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r
       = ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' s) -> r = s.
  Proof using Hinj Hps HF2 HQ1 HB HK HK2.
    intros Hr Hs Hsub.
    pose proof (ecs_names_nodup V Ty En1 nm ps Hinj) as Hnd.
    destruct (proj1 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T FB e r Hnd) Hr)
      as [HAr HBr].
    destruct (proj1 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T FB e s Hnd) Hs)
      as [HAs HBs].
    transitivity (mk_eval_row e (rev (map (fun w => (w,
        (inl (ecl_cell_at V_eq_dec (er_cells r) w) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst FB)))); [exact HBr|].
    symmetry.
    transitivity (mk_eval_row e (rev (map (fun w => (w,
        (inl (ecl_cell_at V_eq_dec (er_cells s) w) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst FB)))); [exact HBs|].
    f_equal. f_equal. apply map_ext_in. intros w Hw.
    apply in_map_iff in Hw as [[w' s0] [Hx Hi]]. simpl in Hx. subst w'.
    destruct (ecs_pos_bwd V Ty En1 nm V_eq_dec ps Hps w s0 Hi) as [v [u [Hpi Hfw]]].
    destruct (HK2 v u s0 Hpi) as [e' [b1 [Hin [Hb Hu]]]].
    destruct (HQ1 e' b1 Hb) as [Hn1 _].
    pose proof (Hsub v e' Hin) as Hq.
    pose proof (f_equal (fun x => ecl_cell_at V_eq_dec (er_cells x) u) Hq) as Hc.
    simpl in Hc.
    rewrite (ecs_sub_ca r v e' b1 u Hb Hn1 (in_map fst _ _ Hu)), Hfw in Hc.
    rewrite (ecs_sub_ca s v e' b1 u Hb Hn1 (in_map fst _ _ Hu)), Hfw in Hc.
    rewrite Hc. reflexivity.
  Qed.

  Lemma ecs_part3 (e : En3)
      (g : V -> En2 -> eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
    (forall v e', In (v, inl e') F2 ->
       exists b1, q_block_of En2_eq_dec Q1 e' = Some b1
         /\ ecl_fits En1_eq_dec T (qb_from b1) e' (g v e')) ->
    exists r : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj,
      ecl_fits En1_eq_dec T FB e r
      /\ forall v e', In (v, inl e') F2 ->
           ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r = g v e'.
  Proof using Hinj Hps HF2 HQ1 HB HK HK2.
    intros Hg.
    pose proof (ecs_names_nodup V Ty En1 nm ps Hinj) as Hnd.
    set (cellv := fun p : V * V =>
      match Spec.base_term_type.assoc_lookup V_eq_dec (fst p) F2 with
      | Some (inl e') => ecl_cell_at V_eq_dec (er_cells (g (fst p) e')) (snd p)
      | _ => 0
      end).
    set (xs := map cellv (map fst ps)).
    assert (Hcv : forall v u e', In (v, inl e') F2 -> cellv (v, u)
                  = ecl_cell_at V_eq_dec (er_cells (g v e')) u).
    { intros v u e' Hin. unfold cellv. simpl.
      rewrite (ecs_lookup_in V_eq_dec v (inl e') F2 HF2 Hin). reflexivity. }
    set (r := mk_eval_row e (rev (combine (map fst FB)
        (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))).
    assert (Hfit : ecl_fits En1_eq_dec T FB e r).
    { exists xs. split; [|reflexivity].
      refine (ecs_f2_combine (fun b x => exists en, b = inl en /\ In x (sat_en En1_eq_dec T en))
                cellv (Spec.eval_query_comp.qc_names V nm (length ps)) ps _ _).
      - unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_seq. reflexivity.
      - intros [v u] s Hi.
        destruct (HK2 v u s Hi) as [e' [b1 [Hin [Hb Hu]]]].
        destruct (Hg v e' Hin) as [b1' [Hb' Hf]].
        assert (E : b1' = b1) by congruence. subst b1'.
        destruct (HQ1 e' b1 Hb) as [Hn1 _].
        destruct (proj1 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T
                    (qb_from b1) e' _ Hn1) Hf) as [HA _].
        destruct (HA (u, s) Hu) as [en [Hs Hx]]. simpl in Hs, Hx.
        exists en. split; [exact Hs|].
        rewrite (Hcv v u e' Hin). exact Hx. }
    exists r. split; [exact Hfit|].
    intros v e' Hin.
    destruct (Hg v e' Hin) as [b1 [Hb Hf]].
    destruct (HQ1 e' b1 Hb) as [Hn1 _].
    destruct (proj1 (ecs_fits_char _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec T
                (qb_from b1) e' _ Hn1) Hf) as [_ HBg].
    rewrite (ecs_sub_unfold r v e' b1 Hb).
    transitivity (mk_eval_row e' (rev (map (fun w => (w,
        (inl (ecl_cell_at V_eq_dec (er_cells (g v e')) w) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst (qb_from b1))))); [|symmetry; exact HBg].
    f_equal. f_equal. apply map_ext_in. intros u Hu.
    apply in_map_iff in Hu as [[u' s] [Hx Hi]]. simpl in Hx. subst u'.
    assert (Hpi : In ((v, u), s) ps) by exact (proj2 (HK v e' b1 Hin Hb u s) Hi).
    destruct (ecs_pos_fwd_gen V Ty En1 nm V_eq_dec ps Hps
                (fun p : (V * V) * (En1 + Ty) => cellv (fst p)) v u s Hpi) as [w [Hw Hfw]].
    rewrite Hfw. simpl in Hw.
    assert (Hca : ecl_cell_at V_eq_dec (er_cells r) w = cellv (v, u)).
    { subst r. cbn [er_cells]. 
      assert (Hmf : map fst FB = Spec.eval_query_comp.qc_names V nm (length ps)).
      { unfold Spec.eval_query_comp.qc_from_of. apply ecs_map_fst_combine.
        unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq. reflexivity. }
      rewrite Hmf. subst xs.
      assert (Hxs : map cellv (map fst ps)
                    = map (fun p : (V * V) * (En1 + Ty) => cellv (fst p)) ps)
        by (rewrite map_map; reflexivity).
      rewrite Hxs.
      refine (ecs_ca_mk V_eq_dec _ _ w (cellv (v, u)) _ _ Hw).
      - rewrite <- Hmf. exact Hnd.
      - unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_seq, length_map. reflexivity. }
    rewrite Hca, (Hcv v u e' Hin). reflexivity.
  Qed.
End Main.

(* ------------------------------------------------------------------ *)
(* Assembly.                                                           *)
(* ------------------------------------------------------------------ *)

Theorem ecl_s_split_proof : ecl_s_split.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 RD YD Hsrc Hinj Hok1 Hok2 Hcomp Hets1 Hets2 Hets3 Hsks HsI Hinst Hans
    Hr0 Hr1 Hrd Hr2 e b b2 ps Hb Hb2 Hbp Hfrom.
  destruct Hok1 as [_ [_ [_ [_ [_ [Hs1 Hn1]]]]]].
  destruct Hok2 as [_ [_ [_ [_ [_ [Hs2 Hn2]]]]]].
  assert (HQ1 : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
            NoDup (map fst (qb_from b1)) /\ qb_sks_of (qb_from b1) = [])
    by (intros e' b1 H; split; [exact (Hn1 e' b1 H) | exact (Hs1 e' b1 H)]).
  pose proof (Hn2 e b2 Hb2) as HF2.
  pose proof (Hs2 e b2 Hb2) as Hsk2.
  destruct (ecs_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
              ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec
              Q1 Q2 e b2 ps Hb2 Hbp HF2 Hsk2)
    as [gbs [Hpsdef [Hgnd [Hgb Hgc]]]].
  set (F2 := qb_from b2) in *.
  (* the Q1 variables of a block, as a list of pairs *)
  assert (Hq1in : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
            forall u s, In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp
                                     V_eq_dec b1) <-> In (u, s) (qb_from b1)).
  { intros e' b1 Hb1 u s. destruct (HQ1 e' b1 Hb1) as [Hn Hs].
    split; intro H.
    - exact (Permutation_in _ (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs) H).
    - exact (Permutation_in _ (Permutation_sym
               (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs)) H). }
  assert (Hps : NoDup (map fst ps)).
  { rewrite Hpsdef. apply ecs_psA_nodup; [exact Hgnd|].
    intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
    destruct (HQ1 _ _ Hq) as [Hn Hs].
    apply (Permutation_NoDup (l := map fst (qb_from (snd pb)))).
    - apply Permutation_map. apply Permutation_sym.
      exact (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec _ Hn Hs).
    - exact Hn. }
  assert (Hpin : forall v u s, In ((v, u), s) ps <->
            exists pb, In pb gbs /\ fst (fst pb) = v /\
              In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec (snd pb))).
  { intros v u s. rewrite Hpsdef. apply ecs_psA_in. }
  assert (HK2 : forall v u s, In ((v, u), s) ps ->
            exists e' b1, In (v, inl e') F2 /\ q_block_of En2_eq_dec Q1 e' = Some b1
                          /\ In (u, s) (qb_from b1)).
  { intros v u s H. apply Hpin in H as [pb [Hp [Hv Hi]]].
    destruct (Hgb pb Hp) as [Hq Hf].
    exists (snd (fst pb)), (snd pb). rewrite Hv in Hf.
    split; [exact Hf|]. split; [exact Hq|].
    exact (proj1 (Hq1in _ _ Hq u s) Hi). }
  assert (HB : forall v e', In (v, inl e') F2 ->
            exists b1, q_block_of En2_eq_dec Q1 e' = Some b1).
  { intros v e' H. destruct (Hgc v e' H) as [b1 Hp].
    exists b1. exact (proj1 (Hgb _ Hp)). }
  assert (HK : forall v e' b1, In (v, inl e') F2 ->
            q_block_of En2_eq_dec Q1 e' = Some b1 ->
            forall u s, In ((v, u), s) ps <-> In (u, s) (qb_from b1)).
  { intros v e' b1 Hin Hb1 u s. split.
    - intro H. apply Hpin in H as [pb [Hp [Hv Hi]]].
      destruct (Hgb pb Hp) as [Hq Hf]. rewrite Hv in Hf.
      assert (Ee : snd (fst pb) = e').
      { pose proof (ecs_in_nodup_eq F2 v (inl (snd (fst pb))) (inl e') HF2 Hf Hin) as E.
        congruence. }
      rewrite Ee in Hq. pose proof Hb1 as Hb1c. rewrite Hq in Hb1c.
      assert (Eb : snd pb = b1) by congruence.
      rewrite Eb in Hi. exact (proj1 (Hq1in _ _ Hb1 u s) Hi).
    - intro H. apply Hpin.
      destruct (Hgc v e' Hin) as [b1' Hp].
      destruct (Hgb _ Hp) as [Hq _]. simpl in Hq.
      assert (Eb : b1' = b1) by congruence. subst b1'.
      exists ((v, e'), b1). split; [exact Hp|]. split; [reflexivity|].
      exact (proj2 (Hq1in _ _ Hb1 u s) H). }
  rewrite Hfrom.
  split; [|split].
  - intros r Hf v e' Hin.
    exact (ecs_part1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Gen Sk Obj V_eq_dec
             En1_eq_dec En2_eq_dec T Q1 nm ps F2 Hinj Hps HF2 HQ1 HB HK HK2 e r Hf v e' Hin).
  - intros r s Hr Hs Hsub.
    exact (ecs_part2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Gen Sk Obj V_eq_dec
             En1_eq_dec En2_eq_dec T Q1 nm ps F2 Hinj Hps HF2 HQ1 HB HK HK2 e r s Hr Hs Hsub).
  - intros g Hg.
    exact (ecs_part3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Gen Sk Obj V_eq_dec
             En1_eq_dec En2_eq_dec T Q1 nm ps F2 Hinj Hps HF2 HQ1 HB HK HK2 e g Hg).
Qed.

Print Assumptions ecl_s_split_proof.
