(* Proofs for Spec/tf_apply_id_comp.v: tf_apply_id, tf_apply_id_total,
   tf_apply_comp, tf_apply_comp_total.
   Status: all four <name>_proof are closed; the file compiles;
   Print Assumptions reports "Closed under the global context" for each.
   Helpers: tm_ind (term induction with Forall), tfl / tfl_copy (the
   list recursion inside tf_apply), lookup lemmas for tf_id, tc_gens,
   tc_sks, and the list and term lemmas for composition. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_transform Spec.base_transform_id_comp.
From CqlCoq Require Import Spec.tf_apply_id_comp.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* Induction on terms with the arguments of a function symbol given as
   a Forall (copy of the pattern in Proofs/base_decide_monoidal_sem.v). *)
Definition tm_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hv : forall x, P (t_var x))
    (Hs : forall f args, Forall P args -> P (t_sym f args))
    (Ha : forall a u, P u -> P (t_att a u))
    (Hf : forall k u, P u -> P (t_fk k u))
    (Hg : forall g, P (t_gen g))
    (Hk : forall s, P (t_sk s))
    (Ho : forall o ty, P (t_obj o ty)) : forall t, P t :=
  fix go (t : term V Ty Sym Fk Att Gen Sk Obj) : P t :=
    match t with
    | t_var x => Hv x
    | t_sym f args =>
        Hs f args ((fix gol (l : list (term V Ty Sym Fk Att Gen Sk Obj))
                      : Forall P l :=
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

(* The list recursion inside tf_apply, named. *)
Fixpoint tfl {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
    : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match tf_apply G1 S1 T x with
      | inr e => inr e
      | inl y =>
          match tfl G1 S1 T xs' with
          | inl ys => inl (y :: ys)
          | inr e => inr e
          end
      end
  end.

(* Verbatim copy of the inner list recursion inside tf_apply (spec
   base_transform.v), so that unfolding tf_apply on t_sym is a
   syntactic match. *)
Definition tfl_copy {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (args : list (term V Ty Sym Fk Att Gen1 Sk1 Obj))
    : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
  (fix go (xs : list (term V Ty Sym Fk Att Gen1 Sk1 Obj))
                 : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
                 match xs with
                 | [] => inl []
                 | x :: xs' =>
                     match tf_apply G1 S1 T x with
                     | inr e => inr e
                     | inl y =>
                         match go xs' with
                         | inl ys => inl (y :: ys)
                         | inr e => inr e
                         end
                     end
                 end) args.

Lemma tfl_copy_eq :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (args : list (term V Ty Sym Fk Att Gen1 Sk1 Obj)),
    tfl_copy G1 S1 T args = tfl G1 S1 T args.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj G1 S1 T args.
  unfold tfl_copy.
  induction args as [|x xs IH]; cbn [tfl].
  - reflexivity.
  - destruct (tf_apply G1 S1 T x) as [y|e]; [|reflexivity].
    cbn. rewrite IH. reflexivity.
Qed.

Lemma tf_apply_sym_unfold :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    f args,
    tf_apply G1 S1 T (t_sym f args)
    = match tfl G1 S1 T args with
      | inl ys => inl (t_sym f ys)
      | inr e => inr e
      end.
Proof.
  intros. rewrite <- tfl_copy_eq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Identity transform.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma tf_id_gen_img :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (g : Gen),
    tf_gen_img G (tf_id I) g
    = assoc_lookup G g
        (map (fun p : Gen * En => (fst p, @t_gen V Ty Sym Fk Att Gen Sk Obj (fst p)))
             (inst_gens I)).
Proof. reflexivity. Qed.

Lemma tf_id_sk_img :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (S : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (s : Sk),
    tf_sk_img S (tf_id I) s
    = assoc_lookup S s
        (map (fun p : Sk * Ty => (fst p, @t_sk V Ty Sym Fk Att Gen Sk Obj (fst p)))
             (inst_sks I)).
Proof. reflexivity. Qed.

Lemma lk_gen_id :
  forall {V Ty Sym Fk Att Gen Sk Obj En : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (gs : list (Gen * En)) (g : Gen) (u : term V Ty Sym Fk Att Gen Sk Obj),
    assoc_lookup G g
      (map (fun p : Gen * En => (fst p, @t_gen V Ty Sym Fk Att Gen Sk Obj (fst p))) gs)
    = Some u ->
    u = @t_gen V Ty Sym Fk Att Gen Sk Obj g.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj En G gs.
  induction gs as [|[a e] rest IH]; intros g u H; cbn in H.
  - discriminate.
  - destruct (G g a) as [->|Hn].
    + injection H as <-. reflexivity.
    + exact (IH g u H).
Qed.

Lemma lk_sk_id :
  forall {V Ty Sym Fk Att Gen Sk Obj En : Type}
    (S : forall x y : Sk, {x = y} + {x <> y})
    (ss : list (Sk * En)) (s : Sk) (u : term V Ty Sym Fk Att Gen Sk Obj),
    assoc_lookup S s
      (map (fun p : Sk * En => (fst p, @t_sk V Ty Sym Fk Att Gen Sk Obj (fst p))) ss)
    = Some u ->
    u = @t_sk V Ty Sym Fk Att Gen Sk Obj s.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj En S ss.
  induction ss as [|[a e] rest IH]; intros s u H; cbn in H.
  - discriminate.
  - destruct (S s a) as [->|Hn].
    + injection H as <-. reflexivity.
    + exact (IH s u H).
Qed.

Lemma has_gen_id :
  forall {V Ty Sym Fk Att Gen Sk Obj En : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (gs : list (Gen * En)) (g : Gen),
    has_key gs g ->
    exists u : term V Ty Sym Fk Att Gen Sk Obj,
      assoc_lookup G g
        (map (fun p : Gen * En => (fst p, @t_gen V Ty Sym Fk Att Gen Sk Obj (fst p))) gs)
      = Some u.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj En G gs.
  induction gs as [|[a e] rest IH]; intros g Hk; unfold has_key in Hk.
  - destruct Hk as [v Hv]. destruct Hv.
  - destruct Hk as [v [Heq|Hin]].
    + injection Heq as Hga _. subst a. cbn. destruct (G g g) as [_|Hn];
        [eexists; reflexivity | exfalso; apply Hn; reflexivity].
    + cbn. destruct (G g a) as [->|Hn].
      * eexists; reflexivity.
      * apply IH. exists v. exact Hin.
Qed.

Lemma has_sk_id :
  forall {V Ty Sym Fk Att Gen Sk Obj En : Type}
    (S : forall x y : Sk, {x = y} + {x <> y})
    (ss : list (Sk * En)) (s : Sk),
    has_key ss s ->
    exists u : term V Ty Sym Fk Att Gen Sk Obj,
      assoc_lookup S s
        (map (fun p : Sk * En => (fst p, @t_sk V Ty Sym Fk Att Gen Sk Obj (fst p))) ss)
      = Some u.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj En S ss.
  induction ss as [|[a e] rest IH]; intros s Hk; unfold has_key in Hk.
  - destruct Hk as [v Hv]. destruct Hv.
  - destruct Hk as [v [Heq|Hin]].
    + injection Heq as Hsa _. subst a. cbn. destruct (S s s) as [_|Hn];
        [eexists; reflexivity | exfalso; apply Hn; reflexivity].
    + cbn. destruct (S s a) as [->|Hn].
      * eexists; reflexivity.
      * apply IH. exists v. exact Hin.
Qed.

(* A list of names, read as a Forall. *)
Lemma names_sym_forall :
  forall {V Ty Sym Fk Att Gen Sk Obj En : Type} (gs : list (Gen * En)) (ss : list (Sk * Ty))
    f (args : list (term V Ty Sym Fk Att Gen Sk Obj)),
    tm_names_in gs ss (t_sym f args) ->
    Forall (tm_names_in gs ss) args.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj En gs ss f args.
  unfold tm_names_in. cbn [term_fold].
  induction args as [|a r IH]; intros H; cbn in H.
  - constructor.
  - destruct H as [Ha Hr]. constructor; [exact Ha | exact (IH Hr)].
Qed.

(* The list version of the identity claim (the inner recursion of
   tf_apply on a function symbol). *)
Lemma tfl_id_names_aux :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (S : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (args : list (inst_term V Ty Sym Fk Att Gen Sk Obj)),
    Forall (fun x => tm_names_in (inst_gens I) (inst_sks I) x ->
                     tf_apply G S (tf_id I) x = inl x) args ->
    Forall (tm_names_in (inst_gens I) (inst_sks I)) args ->
    tfl G S (tf_id I) args = inl args.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj G S I args.
  induction args as [|x xs IHl]; intros HP HN; [reflexivity|].
  inversion HP as [|? ? Hx Hr]; subst.
  inversion HN as [|? ? Hnx Hnr]; subst.
  cbn [tfl]. rewrite (Hx Hnx). rewrite (IHl Hr Hnr). reflexivity.
Qed.

(* The identity: a term whose names are declared in I comes back. *)
Lemma tf_apply_id_names_aux :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (S : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (x : inst_term V Ty Sym Fk Att Gen Sk Obj),
    tm_names_in (inst_gens I) (inst_sks I) x ->
    tf_apply G S (tf_id I) x = inl x.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj G S I.
  induction x as [v|f args IHa|a u IH|k u IH|g|s|o ty] using tm_ind;
    intro Hn.
  - reflexivity.
  - assert (Hf : Forall (tm_names_in (inst_gens I) (inst_sks I)) args)
      by exact (names_sym_forall _ _ f args Hn).
    rewrite tf_apply_sym_unfold.
    rewrite (tfl_id_names_aux G S I args IHa Hf). reflexivity.
  - cbn [tm_names_in term_fold] in Hn. cbn [tf_apply]. rewrite (IH Hn). reflexivity.
  - cbn [tm_names_in term_fold] in Hn. cbn [tf_apply]. rewrite (IH Hn). reflexivity.
  - cbn [tm_names_in term_fold] in Hn. destruct (@has_gen_id V Ty Sym Fk Att Gen Sk Obj En G (inst_gens I) g Hn) as [u Hu].
    cbn [tf_apply]. rewrite tf_id_gen_img. rewrite Hu.
    rewrite (lk_gen_id _ _ _ _ Hu). reflexivity.
  - cbn [tm_names_in term_fold] in Hn. destruct (@has_sk_id V Ty Sym Fk Att Gen Sk Obj Ty S (inst_sks I) s Hn) as [u Hu].
    cbn [tf_apply]. rewrite tf_id_sk_img. rewrite Hu.
    rewrite (lk_sk_id _ _ _ _ Hu). reflexivity.
  - reflexivity.
Qed.

(* The identity, in the non-total form. *)
Lemma tfl_id_eq_aux :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (S : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (args : list (inst_term V Ty Sym Fk Att Gen Sk Obj)) (ys : list (inst_term V Ty Sym Fk Att Gen Sk Obj)),
    Forall (fun x => forall y, tf_apply G S (tf_id I) x = inl y -> y = x) args ->
    tfl G S (tf_id I) args = inl ys ->
    ys = args.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj G S I args.
  induction args as [|x xs IHl]; intros ys HP H.
  - cbn in H. injection H as <-. reflexivity.
  - inversion HP as [|? ? Hx Hr]; subst.
    cbn [tfl] in H.
    destruct (tf_apply G S (tf_id I) x) as [y|e] eqn:Hy; [|discriminate].
    destruct (tfl G S (tf_id I) xs) as [zs|e] eqn:Hz; [|discriminate].
    injection H as <-.
    rewrite (Hx y eq_refl). rewrite (IHl zs Hr eq_refl). reflexivity.
Qed.

Lemma tf_apply_id_eq_aux :
  forall {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (G : forall x y : Gen, {x = y} + {x <> y})
    (S : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (x : inst_term V Ty Sym Fk Att Gen Sk Obj) (y : inst_term V Ty Sym Fk Att Gen Sk Obj),
    tf_apply G S (tf_id I) x = inl y -> y = x.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj G S I.
  induction x as [v|f args IHa|a u IH|k u IH|g|s|o ty] using tm_ind;
    intros y H.
  - cbn [tf_apply] in H. injection H as <-. reflexivity.
  - rewrite tf_apply_sym_unfold in H.
    destruct (tfl G S (tf_id I) args) as [ys|e] eqn:Hl; [|discriminate].
    injection H as <-.
    rewrite (tfl_id_eq_aux G S I args ys IHa Hl). reflexivity.
  - cbn [tf_apply] in H.
    destruct (tf_apply G S (tf_id I) u) as [b|e] eqn:Hb; [|discriminate].
    injection H as <-. rewrite (IH b eq_refl). reflexivity.
  - cbn [tf_apply] in H.
    destruct (tf_apply G S (tf_id I) u) as [b|e] eqn:Hb; [|discriminate].
    injection H as <-. rewrite (IH b eq_refl). reflexivity.
  - cbn [tf_apply] in H. rewrite tf_id_gen_img in H.
    destruct (assoc_lookup G g
        (map (fun p : Gen * En => (fst p, @t_gen V Ty Sym Fk Att Gen Sk Obj (fst p)))
             (inst_gens I))) as [u|] eqn:Hu; [|discriminate].
    injection H as <-. rewrite (lk_gen_id _ _ _ _ Hu). reflexivity.
  - cbn [tf_apply] in H. rewrite tf_id_sk_img in H.
    destruct (assoc_lookup S s
        (map (fun p : Sk * Ty => (fst p, @t_sk V Ty Sym Fk Att Gen Sk Obj (fst p)))
             (inst_sks I))) as [u|] eqn:Hu; [|discriminate].
    injection H as <-. rewrite (lk_sk_id _ _ _ _ Hu). reflexivity.
  - cbn [tf_apply] in H. injection H as <-. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Composition.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma assoc_hit :
  forall {K X : Type} (KD : forall x y : K, {x = y} + {x <> y})
    (k : K) (w : X) (l : list (K * X)),
    assoc_lookup KD k ((k, w) :: l) = Some w.
Proof.
  intros K X KD k w l. cbn. destruct (KD k k) as [_|Hn].
  - reflexivity.
  - exfalso. apply Hn. reflexivity.
Qed.

Lemma assoc_miss :
  forall {K X : Type} (KD : forall x y : K, {x = y} + {x <> y})
    (k k' : K) (w : X) (l : list (K * X)),
    k <> k' -> assoc_lookup KD k ((k', w) :: l) = assoc_lookup KD k l.
Proof.
  intros K X KD k k' w l Hn. cbn. destruct (KD k k') as [Heq|_].
  - exfalso. apply Hn. exact Heq.
  - reflexivity.
Qed.

(* Reading the output of tc_gens: each entry is t's image, pushed
   through u. *)
Lemma tc_gens_inv :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (gs : list (Gen1 * En))
    (out : list (Gen1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)),
    tc_gens G1 G2 S2 t u gs = inl out ->
    forall g y, assoc_lookup G1 g out = Some y ->
      exists v, tf_gen_img G1 t g = Some v /\ tf_apply G2 S2 u v = inl y.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u gs.
  induction gs as [|[g0 e0] rest IH]; intros out H g y Hy.
  - cbn [tc_gens] in H. injection H as <-. cbn in Hy. discriminate.
  - cbn [tc_gens] in H.
    destruct (tf_gen_img G1 t g0) as [v|] eqn:Hv; [|discriminate].
    destruct (tf_apply G2 S2 u v) as [w|m'] eqn:Hw; [|discriminate].
    destruct (tc_gens G1 G2 S2 t u rest) as [l|e] eqn:Hl; [|discriminate].
    injection H as <-.
    destruct (G1 g g0) as [Heq|Hn].
    + subst g0. rewrite assoc_hit in Hy. injection Hy as <-.
      exists v. split; assumption.
    + rewrite (assoc_miss G1 g g0 w l Hn) in Hy.
      exact (IH l eq_refl g y Hy).
Qed.

Lemma tc_sks_inv :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (ss : list (Sk1 * Ty))
    (out : list (Sk1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)),
    tc_sks S1 G2 S2 t u ss = inl out ->
    forall s y, assoc_lookup S1 s out = Some y ->
      exists v, tf_sk_img S1 t s = Some v /\ tf_apply G2 S2 u v = inl y.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u ss.
  induction ss as [|[s0 e0] rest IH]; intros out H s y Hy.
  - cbn [tc_sks] in H. injection H as <-. cbn in Hy. discriminate.
  - cbn [tc_sks] in H.
    destruct (tf_sk_img S1 t s0) as [v|] eqn:Hv; [|discriminate].
    destruct (tf_apply G2 S2 u v) as [w|m'] eqn:Hw; [|discriminate].
    destruct (tc_sks S1 G2 S2 t u rest) as [l|e] eqn:Hl; [|discriminate].
    injection H as <-.
    destruct (S1 s s0) as [Heq|Hn].
    + subst s0. rewrite assoc_hit in Hy. injection Hy as <-.
      exists v. split; assumption.
    + rewrite (assoc_miss S1 s s0 w l Hn) in Hy.
      exact (IH l eq_refl s y Hy).
Qed.

(* Reading the output of tc_gens the other way: every generator of the
   source that has an image gets an entry. *)
Lemma tc_gens_has :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (gs : list (Gen1 * En))
    (out : list (Gen1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)),
    tc_gens G1 G2 S2 t u gs = inl out ->
    forall g, has_key gs g ->
      exists v w, tf_gen_img G1 t g = Some v /\ tf_apply G2 S2 u v = inl w /\
        assoc_lookup G1 g out = Some w.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u gs.
  induction gs as [|[g0 e0] rest IH]; intros out H g Hk; unfold has_key in Hk.
  - destruct Hk as [v Hv]. destruct Hv.
  - cbn [tc_gens] in H.
    destruct (tf_gen_img G1 t g0) as [v|] eqn:Hv; [|discriminate].
    destruct (tf_apply G2 S2 u v) as [w|m'] eqn:Hw; [|discriminate].
    destruct (tc_gens G1 G2 S2 t u rest) as [l|e] eqn:Hl; [|discriminate].
    injection H as <-.
    destruct (G1 g g0) as [Heq|Hn].
    + subst g0. exists v, w. split; [exact Hv | split; [exact Hw | apply assoc_hit]].
    + destruct Hk as [v0 [Heq|Hin]].
      * injection Heq as Heq' _. exfalso. apply Hn. symmetry. exact Heq'.
      * assert (Hk' : has_key rest g) by (unfold has_key; exists v0; exact Hin).
        destruct (IH l eq_refl g Hk') as [v' [w' [A [B C]]]].
        exists v', w'. split; [exact A | split; [exact B|]].
        rewrite (assoc_miss G1 g g0 w l Hn). exact C.
Qed.

Lemma tc_sks_has :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (ss : list (Sk1 * Ty))
    (out : list (Sk1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)),
    tc_sks S1 G2 S2 t u ss = inl out ->
    forall s, has_key ss s ->
      exists v w, tf_sk_img S1 t s = Some v /\ tf_apply G2 S2 u v = inl w /\
        assoc_lookup S1 s out = Some w.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u ss.
  induction ss as [|[s0 e0] rest IH]; intros out H s Hk; unfold has_key in Hk.
  - destruct Hk as [v Hv]. destruct Hv.
  - cbn [tc_sks] in H.
    destruct (tf_sk_img S1 t s0) as [v|] eqn:Hv; [|discriminate].
    destruct (tf_apply G2 S2 u v) as [w|m'] eqn:Hw; [|discriminate].
    destruct (tc_sks S1 G2 S2 t u rest) as [l|e] eqn:Hl; [|discriminate].
    injection H as <-.
    destruct (S1 s s0) as [Heq|Hn].
    + subst s0. exists v, w. split; [exact Hv | split; [exact Hw | apply assoc_hit]].
    + destruct Hk as [v0 [Heq|Hin]].
      * injection Heq as Heq' _. exfalso. apply Hn. symmetry. exact Heq'.
      * assert (Hk' : has_key rest s) by (unfold has_key; exists v0; exact Hin).
        destruct (IH l eq_refl s Hk') as [v' [w' [A [B C]]]].
        exists v', w'. split; [exact A | split; [exact B|]].
        rewrite (assoc_miss S1 s s0 w l Hn). exact C.
Qed.

Lemma tf_comp_inv :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (P2 : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj),
    tf_comp G1 S1 G2 S2 P2 t u = inl c ->
    tc_gens G1 G2 S2 t u (inst_gens (tf_src t)) = inl (tf_gens c) /\
    tc_sks S1 G2 S2 t u (inst_sks (tf_src t)) = inl (tf_sks c).
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 P2 t u c H.
  unfold tf_comp in H.
  destruct (P2 (tf_dst t) (tf_src u)) as [Heq|Hne]; [|discriminate].
  destruct (tc_gens G1 G2 S2 t u (inst_gens (tf_src t))) as [gs|e] eqn:Hg;
    [|discriminate].
  destruct (tc_sks S1 G2 S2 t u (inst_sks (tf_src t))) as [ss|e] eqn:Hs;
    [|discriminate].
  injection H as <-. cbn [tf_gens tf_sks]. split; reflexivity.
Qed.

(* The non-total composition, on lists (the inner recursion of tf_apply
   on a function symbol). *)
Lemma tfl_comp_aux :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
    (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
    (ys : list (inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)),
    Forall (fun x => forall y, tf_apply G1 S1 c x = inl y ->
                      exists x', tf_apply G1 S1 t x = inl x' /\
                                 tf_apply G2 S2 u x' = inl y) args ->
    tfl G1 S1 c args = inl ys ->
    exists xs', tfl G1 S1 t args = inl xs' /\ tfl G2 S2 u xs' = inl ys.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u c args.
  induction args as [|x xs IH]; intros ys HP H.
  - cbn [tfl] in H. injection H as <-. exists []. split; reflexivity.
  - inversion HP as [|? ? Hx Hr]; subst.
    cbn [tfl] in H.
    destruct (tf_apply G1 S1 c x) as [y|e] eqn:Hy; [|discriminate].
    destruct (tfl G1 S1 c xs) as [zs|e] eqn:Hz; [|discriminate].
    injection H as <-.
    destruct (Hx y eq_refl) as [x' [Ha Hb]].
    destruct (IH zs Hr eq_refl) as [xs' [Hc Hd]].
    exists (x' :: xs'). split.
    + cbn [tfl]. rewrite Ha. rewrite Hc. reflexivity.
    + cbn [tfl]. rewrite Hb. rewrite Hd. reflexivity.
Qed.

(* The total composition, on lists. *)
Lemma tfl_comp_total_aux :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
    (gs : list (Gen1 * En)) (ss : list (Sk1 * Ty))
    (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)),
    Forall (fun x => tm_names_in gs ss x ->
      exists x' y, tf_apply G1 S1 t x = inl x' /\
                   tf_apply G2 S2 u x' = inl y /\
                   tf_apply G1 S1 c x = inl y) args ->
    Forall (tm_names_in gs ss) args ->
    exists xs' ys, tfl G1 S1 t args = inl xs' /\
                   tfl G2 S2 u xs' = inl ys /\
                   tfl G1 S1 c args = inl ys.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u c gs ss args.
  induction args as [|x xs IH]; intros HP HN.
  - exists [], []. repeat split; reflexivity.
  - inversion HP as [|? ? Hx Hr]; subst.
    inversion HN as [|? ? Hnx Hnr]; subst.
    destruct (Hx Hnx) as [x' [y [A [B C]]]].
    destruct (IH Hr Hnr) as [xs' [ys' [D [E F]]]].
    exists (x' :: xs'), (y :: ys'). repeat split.
    + cbn [tfl]. rewrite A. rewrite D. reflexivity.
    + cbn [tfl]. rewrite B. rewrite E. reflexivity.
    + cbn [tfl]. rewrite C. rewrite F. reflexivity.
Qed.

(* The non-total composition, for terms. *)
Lemma comp_aux :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj),
    tc_gens G1 G2 S2 t u (inst_gens (tf_src t)) = inl (tf_gens c) ->
    tc_sks S1 G2 S2 t u (inst_sks (tf_src t)) = inl (tf_sks c) ->
    forall (x : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj) (y : inst_term V Ty Sym Fk Att Gen3 Sk3 Obj),
      tf_apply G1 S1 c x = inl y ->
      exists x', tf_apply G1 S1 t x = inl x' /\ tf_apply G2 S2 u x' = inl y.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u c Hg Hs x.
  induction x as [v|f args IHa|a w IH|k w IH|g|s|o ty] using tm_ind;
    intros y H.
  - cbn [tf_apply] in H. injection H as <-.
    exists (t_var v). split; reflexivity.
  - rewrite tf_apply_sym_unfold in H.
    destruct (tfl G1 S1 c args) as [ys|e] eqn:Hl; [|discriminate].
    injection H as <-.
    destruct (tfl_comp_aux G1 S1 G2 S2 t u c args ys IHa Hl) as [xs' [D E]].
    exists (t_sym f xs'). split.
    + rewrite tf_apply_sym_unfold, D. reflexivity.
    + rewrite tf_apply_sym_unfold, E. reflexivity.
  - cbn [tf_apply] in H.
    destruct (tf_apply G1 S1 c w) as [b|e] eqn:Hb; [|discriminate].
    injection H as <-.
    destruct (IH b eq_refl) as [x' [A B]].
    exists (t_att a x'). split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + cbn [tf_apply]. rewrite B. reflexivity.
  - cbn [tf_apply] in H.
    destruct (tf_apply G1 S1 c w) as [b|e] eqn:Hb; [|discriminate].
    injection H as <-.
    destruct (IH b eq_refl) as [x' [A B]].
    exists (t_fk k x'). split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + cbn [tf_apply]. rewrite B. reflexivity.
  - cbn [tf_apply] in H.
    destruct (tf_gen_img G1 c g) as [w|] eqn:Hc; [|discriminate].
    injection H as Hwy.
    assert (Hc' : assoc_lookup G1 g (tf_gens c) = Some w) by exact Hc.
    destruct (tc_gens_inv G1 S1 G2 S2 t u _ _ Hg g w Hc') as [v [Hv Hw]].
    exists v. split.
    + cbn [tf_apply]. rewrite Hv. reflexivity.
    + rewrite <- Hwy. exact Hw.
  - cbn [tf_apply] in H.
    destruct (tf_sk_img S1 c s) as [w|] eqn:Hc; [|discriminate].
    injection H as Hwy.
    assert (Hc' : assoc_lookup S1 s (tf_sks c) = Some w) by exact Hc.
    destruct (tc_sks_inv G1 S1 G2 S2 t u _ _ Hs s w Hc') as [v [Hv Hw]].
    exists v. split.
    + cbn [tf_apply]. rewrite Hv. reflexivity.
    + rewrite <- Hwy. exact Hw.
  - cbn [tf_apply] in H. injection H as <-. exists (t_obj o ty). split; reflexivity.
Qed.

(* The total composition, for terms whose names are declared in t's
   source. *)
Lemma comp_total_aux :
  forall {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj),
    tc_gens G1 G2 S2 t u (inst_gens (tf_src t)) = inl (tf_gens c) ->
    tc_sks S1 G2 S2 t u (inst_sks (tf_src t)) = inl (tf_sks c) ->
    forall (x : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj),
      tm_names_in (inst_gens (tf_src t)) (inst_sks (tf_src t)) x ->
      exists x' y, tf_apply G1 S1 t x = inl x' /\
                   tf_apply G2 S2 u x' = inl y /\
                   tf_apply G1 S1 c x = inl y.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1 S1 G2 S2 t u c Hg Hs x.
  induction x as [v|f args IHa|a w IH|k w IH|g|s|o ty] using tm_ind;
    intros Hn.
  - exists (t_var v), (t_var v). repeat split; reflexivity.
  - assert (Hf : Forall (tm_names_in (inst_gens (tf_src t)) (inst_sks (tf_src t))) args)
      by exact (names_sym_forall _ _ f args Hn).
    destruct (tfl_comp_total_aux G1 S1 G2 S2 t u c (inst_gens (tf_src t))
                (inst_sks (tf_src t)) args IHa Hf) as [xs' [ys [A [B C]]]].
    exists (t_sym f xs'), (t_sym f ys). repeat split.
    + rewrite tf_apply_sym_unfold, A. reflexivity.
    + rewrite tf_apply_sym_unfold, B. reflexivity.
    + rewrite tf_apply_sym_unfold, C. reflexivity.
  - destruct (IH Hn) as [x' [y [A [B C]]]].
    exists (t_att a x'), (t_att a y). repeat split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + cbn [tf_apply]. rewrite B. reflexivity.
    + cbn [tf_apply]. rewrite C. reflexivity.
  - destruct (IH Hn) as [x' [y [A [B C]]]].
    exists (t_fk k x'), (t_fk k y). repeat split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + cbn [tf_apply]. rewrite B. reflexivity.
    + cbn [tf_apply]. rewrite C. reflexivity.
  - unfold tm_names_in in Hn. cbn [term_fold] in Hn.
    destruct (tc_gens_has G1 S1 G2 S2 t u (inst_gens (tf_src t)) (tf_gens c) Hg g Hn)
      as [v [w [A [B C]]]].
    exists v, w. repeat split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + exact B.
    + cbn [tf_apply]. change (tf_gen_img G1 c g) with (assoc_lookup G1 g (tf_gens c)).
      rewrite C. reflexivity.
  - unfold tm_names_in in Hn. cbn [term_fold] in Hn.
    destruct (tc_sks_has G1 S1 G2 S2 t u (inst_sks (tf_src t)) (tf_sks c) Hs s Hn)
      as [v [w [A [B C]]]].
    exists v, w. repeat split.
    + cbn [tf_apply]. rewrite A. reflexivity.
    + exact B.
    + cbn [tf_apply]. change (tf_sk_img S1 c s) with (assoc_lookup S1 s (tf_sks c)).
      rewrite C. reflexivity.
  - exists (t_obj o ty), (t_obj o ty). repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The four named propositions of Spec/tf_apply_id_comp.v.              *)
(* ------------------------------------------------------------------ *)

Lemma tf_apply_id_proof : tf_apply_id.
Proof.
  unfold tf_apply_id.
  intros V Ty En Sym Fk Att Gen Sk Obj Gen_eq_dec Sk_eq_dec I x y H.
  exact (tf_apply_id_eq_aux Gen_eq_dec Sk_eq_dec I x y H).
Qed.

Lemma tf_apply_id_total_proof : tf_apply_id_total.
Proof.
  unfold tf_apply_id_total.
  intros V Ty En Sym Fk Att Gen Sk Obj Gen_eq_dec Sk_eq_dec I x Hn.
  exact (tf_apply_id_names_aux Gen_eq_dec Sk_eq_dec I x Hn).
Qed.

Lemma tf_apply_comp_proof : tf_apply_comp.
Proof.
  unfold tf_apply_comp.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u c x y Hc Hy.
  destruct (tf_comp_inv Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u c Hc)
    as [Hg Hs].
  exact (comp_aux Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec t u c Hg Hs x y Hy).
Qed.

Lemma tf_apply_comp_total_proof : tf_apply_comp_total.
Proof.
  unfold tf_apply_comp_total.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u c x Hc Hn.
  destruct (tf_comp_inv Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u c Hc)
    as [Hg Hs].
  destruct (comp_total_aux Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec t u c Hg Hs x Hn)
    as [x' [y [A [B C]]]].
  exists x', y. split; [exact A | split; [exact B | exact C]].
Qed.
