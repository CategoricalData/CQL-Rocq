(* Proofs for piece base-transform-id-comp. Statements: Spec/base_transform_id_comp.v
  . For each proposition <thm> of the spec, a closed proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_transform Spec.base_transform_id_comp.

(* Implicit type arguments of the term constructors, as in base_transform.v. *)
Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* Equality deciders, abbreviated. *)
Definition EqD (A : Type) := forall x y : A, {x = y} + {x <> y}.

(* ------------------------------------------------------------------ *)
(* Association lists.                                                  *)
(* ------------------------------------------------------------------ *)

Lemma aa_map_some {K E X : Type} (eqd : EqD K) (f : K -> X) (k : K)
  (L : list (K * E)) :
  (exists e, In (k, e) L) ->
  assoc_lookup eqd k (map (fun p => (fst p, f (fst p))) L) = Some (f k).
Proof.
  induction L as [|[k' e'] L IH]; intros [e He]; simpl.
  - simpl in He. contradiction.
  - destruct (eqd k k') as [eq|n].
    + subst k'. reflexivity.
    + apply IH. destruct He as [He|He].
      * injection He as Hk _. exfalso. apply n. exact (eq_sym Hk).
      * exists e. exact He.
Qed.

Lemma aa_map_none {K E X : Type} (eqd : EqD K) (f : K -> X) (k : K)
  (L : list (K * E)) :
  ~ (exists e, In (k, e) L) ->
  assoc_lookup eqd k (map (fun p => (fst p, f (fst p))) L) = None.
Proof.
  induction L as [|[k' e'] L IH]; intro H; simpl.
  - reflexivity.
  - destruct (eqd k k') as [eq|n].
    + exfalso. apply H. exists e'. simpl. left. congruence.
    + apply IH. intros [e He]. apply H. exists e. simpl. right. exact He.
Qed.

(* ------------------------------------------------------------------ *)
(* Folds of tm_names_in.                                               *)
(* ------------------------------------------------------------------ *)

Lemma fr_in {A : Type} (P : A -> Prop) (xs : list A) :
  fold_right and True (map P xs) -> forall x, In x xs -> P x.
Proof.
  induction xs as [|a xs IH]; intros H x Hx; simpl in *.
  - contradiction.
  - destruct H as [Ha Hr]. destruct Hx as [<-|Hx].
    + exact Ha.
    + exact (IH Hr x Hx).
Qed.

Lemma fr_all {A : Type} (P : A -> Prop) (xs : list A) :
  (forall x, In x xs -> P x) -> fold_right and True (map P xs).
Proof.
  induction xs as [|a xs IH]; intro H; simpl.
  - exact I.
  - split.
    + apply H. left. reflexivity.
    + apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma tm_sym_all {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (f : Sym)
  (args : list (inst_term V Ty Sym Fk Att Gen Sk Obj)) :
  tm_names_in gs ss (t_sym f args) ->
  forall x, In x args -> tm_names_in gs ss x.
Proof.
  intros H x Hx. exact (fr_in (fun y => tm_names_in gs ss y) args H x Hx).
Qed.

Lemma tm_sym_intro {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (f : Sym)
  (ys : list (inst_term V Ty Sym Fk Att Gen Sk Obj)) :
  (forall y, In y ys -> tm_names_in gs ss y) -> tm_names_in gs ss (t_sym f ys).
Proof.
  intro H. exact (fr_all (fun y => tm_names_in gs ss y) ys H).
Qed.

(* ------------------------------------------------------------------ *)
(* The identity transform.                                             *)
(* ------------------------------------------------------------------ *)

Lemma tf_id_gen_some {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Gd : EqD Gen) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (g : Gen) :
  has_key (inst_gens I) g -> tf_gen_img Gd (tf_id I) g = Some (t_gen g).
Proof.
  intro H. unfold tf_gen_img, tf_id. cbn [tf_gens].
  exact (aa_map_some Gd (fun k => t_gen k) g (inst_gens I) H).
Qed.

Lemma tf_id_gen_none {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Gd : EqD Gen) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (g : Gen) :
  ~ has_key (inst_gens I) g -> tf_gen_img Gd (tf_id I) g = None.
Proof.
  intro H. unfold tf_gen_img, tf_id. cbn [tf_gens].
  exact (aa_map_none Gd (fun k => t_gen k) g (inst_gens I) H).
Qed.

Lemma tf_id_sk_some {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Sd : EqD Sk) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (s : Sk) :
  has_key (inst_sks I) s -> tf_sk_img Sd (tf_id I) s = Some (t_sk s).
Proof.
  intro H. unfold tf_sk_img, tf_id. cbn [tf_sks].
  exact (aa_map_some Sd (fun k => t_sk k) s (inst_sks I) H).
Qed.

Lemma tf_id_sk_none {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Sd : EqD Sk) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (s : Sk) :
  ~ has_key (inst_sks I) s -> tf_sk_img Sd (tf_id I) s = None.
Proof.
  intro H. unfold tf_sk_img, tf_id. cbn [tf_sks].
  exact (aa_map_none Sd (fun k => t_sk k) s (inst_sks I) H).
Qed.

Lemma tf_id_images_proof : tf_id_images.
Proof.
  unfold tf_id_images.
  intros V Ty En Sym Fk Att Gen Sk Obj Gd Sd I.
  split; [reflexivity|]. split; [reflexivity|].
  split; [intros g H; exact (tf_id_gen_some Gd I g H)|].
  split; [intros g H; exact (tf_id_gen_none Gd I g H)|].
  split; [intros s H; exact (tf_id_sk_some Sd I s H)|].
  intros s H; exact (tf_id_sk_none Sd I s H).
Qed.

(* ------------------------------------------------------------------ *)
(* Applying a transform: equations and single-step facts.              *)
(* tfa_list is tf_apply's inline list loop, named.                     *)
(* ------------------------------------------------------------------ *)

Fixpoint tfa_list {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
  : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match tf_apply G1d S1d T x with
      | inr e => inr e
      | inl y =>
          match tfa_list G1d S1d T xs' with
          | inl ys => inl (y :: ys)
          | inr e => inr e
          end
      end
  end.

Lemma tfa_eq_fk {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (k : Fk)
  (a : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj) :
  tf_apply G1d S1d T (t_fk k a)
  = match tf_apply G1d S1d T a with
    | inl b => inl (t_fk k b)
    | inr e => inr e
    end.
Proof. reflexivity. Qed.

Lemma tfa_eq_att {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (a : Att)
  (arg : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj) :
  tf_apply G1d S1d T (t_att a arg)
  = match tf_apply G1d S1d T arg with
    | inl b => inl (t_att a b)
    | inr e => inr e
    end.
Proof. reflexivity. Qed.

Lemma tfa_go_eq {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)) :
  (fix go (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
       : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
     match xs with
     | [] => inl []
     | x :: xs' =>
         match tf_apply G1d S1d T x with
         | inr e => inr e
         | inl y =>
             match go xs' with
             | inl ys => inl (y :: ys)
             | inr e => inr e
             end
         end
     end) args = tfa_list G1d S1d T args.
Proof.
  induction args as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma tfa_eq_sym {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (f : Sym)
  (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)) :
  tf_apply G1d S1d T (t_sym f args)
  = match tfa_list G1d S1d T args with
    | inl ys => inl (t_sym f ys)
    | inr e => inr e
    end.
Proof.
  cbn [tf_apply]. rewrite tfa_go_eq. reflexivity.
Qed.

Lemma tfa_list_cons_eq {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (x : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
  (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)) :
  tfa_list G1d S1d T (x :: xs)
  = match tf_apply G1d S1d T x with
    | inr e => inr e
    | inl y =>
        match tfa_list G1d S1d T xs with
        | inl ys => inl (y :: ys)
        | inr e => inr e
        end
    end.
Proof. reflexivity. Qed.

Lemma tfa_gen_of {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (g : Gen1)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_gen_img G1d T g = Some y -> tf_apply G1d S1d T (t_gen g) = inl y.
Proof.
  intro H. cbn [tf_apply]. rewrite H.
  all: try reflexivity.
Qed.

Lemma tfa_gen_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (g : Gen1)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T (t_gen g) = inl y -> tf_gen_img G1d T g = Some y.
Proof.
  cbn [tf_apply]. destruct (tf_gen_img G1d T g) as [z|] eqn:E.
  - intro H. cbn in H. injection H as <-. reflexivity.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_sk_of {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (s : Sk1)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_sk_img S1d T s = Some y -> tf_apply G1d S1d T (t_sk s) = inl y.
Proof.
  intro H. cbn [tf_apply]. rewrite H.
  all: try reflexivity.
Qed.

Lemma tfa_sk_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (s : Sk1)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T (t_sk s) = inl y -> tf_sk_img S1d T s = Some y.
Proof.
  cbn [tf_apply]. destruct (tf_sk_img S1d T s) as [z|] eqn:E.
  - intro H. cbn in H. injection H as <-. reflexivity.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_fk_cong {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (k : Fk)
  (a : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
  (b : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T a = inl b -> tf_apply G1d S1d T (t_fk k a) = inl (t_fk k b).
Proof.
  intro H. rewrite tfa_eq_fk, H. reflexivity.
Qed.

Lemma tfa_att_cong {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (a : Att)
  (arg : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
  (b : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T arg = inl b -> tf_apply G1d S1d T (t_att a arg) = inl (t_att a b).
Proof.
  intro H. rewrite tfa_eq_att, H. reflexivity.
Qed.

Lemma tfa_sym_cong {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (f : Sym)
  (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
  (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
  tfa_list G1d S1d T args = inl ys -> tf_apply G1d S1d T (t_sym f args) = inl (t_sym f ys).
Proof.
  intro H. rewrite tfa_eq_sym, H. reflexivity.
Qed.

Lemma tfa_list_cons_cong {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (x : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj) (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
  tf_apply G1d S1d T x = inl y -> tfa_list G1d S1d T xs = inl ys ->
  tfa_list G1d S1d T (x :: xs) = inl (y :: ys).
Proof.
  intros H1 H2. rewrite tfa_list_cons_eq, H1, H2. reflexivity.
Qed.

Lemma tfa_fk_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (k : Fk)
  (a : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T (t_fk k a) = inl y ->
  exists b, tf_apply G1d S1d T a = inl b /\ y = t_fk k b.
Proof.
  intro H. rewrite tfa_eq_fk in H. revert H.
  destruct (tf_apply G1d S1d T a) as [b|e] eqn:E.
  - intro H. cbn in H. exists b. split; [reflexivity|]. injection H as <-. reflexivity.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_att_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (a : Att)
  (arg : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T (t_att a arg) = inl y ->
  exists b, tf_apply G1d S1d T arg = inl b /\ y = t_att a b.
Proof.
  intro H. rewrite tfa_eq_att in H. revert H.
  destruct (tf_apply G1d S1d T arg) as [b|e] eqn:E.
  - intro H. cbn in H. exists b. split; [reflexivity|]. injection H as <-. reflexivity.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_sym_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (f : Sym)
  (args : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
  (y : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) :
  tf_apply G1d S1d T (t_sym f args) = inl y ->
  exists ys, tfa_list G1d S1d T args = inl ys /\ y = t_sym f ys.
Proof.
  intro H. rewrite tfa_eq_sym in H. revert H.
  destruct (tfa_list G1d S1d T args) as [ys|e] eqn:E.
  - intro H. cbn in H. exists ys. split; [reflexivity|]. injection H as <-. reflexivity.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_list_cons_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (x : inst_term V Ty Sym Fk Att Gen1 Sk1 Obj) (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
  (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
  tfa_list G1d S1d T (x :: xs) = inl ys ->
  exists y ys', ys = y :: ys' /\ tf_apply G1d S1d T x = inl y /\ tfa_list G1d S1d T xs = inl ys'.
Proof.
  intro H. rewrite tfa_list_cons_eq in H. revert H.
  destruct (tf_apply G1d S1d T x) as [y|e] eqn:Ex.
  - destruct (tfa_list G1d S1d T xs) as [ys'|e'] eqn:Exs.
    + intro H. cbn in H. exists y, ys'. injection H as <-. split; [reflexivity|].
      split; [reflexivity|reflexivity].
    + intro H. cbn in H. discriminate H.
  - intro H. cbn in H. discriminate H.
Qed.

Lemma tfa_list_nil_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1)
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
  tfa_list G1d S1d T [] = inl ys -> ys = [].
Proof.
  intro H. cbn in H. injection H as <-. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The composite's image lists (tc_gens, tc_sks).                      *)
(* ------------------------------------------------------------------ *)


Lemma has_key_dec {K E : Type} (eqd : EqD K) (l : list (K * E)) (k : K) :
  has_key l k \/ ~ has_key l k.
Proof.
  induction l as [|[k' e'] l IH].
  - right. intros [e []].
  - destruct (eqd k k') as [->|n].
    + left. exists e'. left. reflexivity.
    + destruct IH as [[e He]|H].
      * left. exists e. right. exact He.
      * right. intros [e [He|He]].
        -- injection He as Hk _. exact (n (eq_sym Hk)).
        -- apply H. exists e. exact He.
Qed.

(* ------------------------------------------------------------------ *)
(* Induction on terms with the argument list.                          *)
(* ------------------------------------------------------------------ *)

Section TermInd.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable P : term V Ty Sym Fk Att Gen Sk Obj -> Prop.
  Variable Hvar : forall x, P (t_var x).
  Variable Hsym : forall f args, (forall a, In a args -> P a) -> P (t_sym f args).
  Variable Hatt : forall a arg, P arg -> P (t_att a arg).
  Variable Hfk : forall k arg, P arg -> P (t_fk k arg).
  Variable Hgen : forall g, P (t_gen g).
  Variable Hsk : forall s, P (t_sk s).
  Variable Hobj : forall o ty, P (t_obj o ty).

  Fixpoint term_ind2 (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
    match t with
    | t_var x => Hvar x
    | t_sym f args => Hsym f args
        (proj1 (Forall_forall P args)
          ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | x :: l' => Forall_cons x (term_ind2 x) (go l')
              end) args))
    | t_att a arg => Hatt a arg (term_ind2 arg)
    | t_fk k arg => Hfk k arg (term_ind2 arg)
    | t_gen g => Hgen g
    | t_sk s => Hsk s
    | t_obj o ty => Hobj o ty
    end.
End TermInd.

Lemma tm_fk_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (k : Fk)
  (a : inst_term V Ty Sym Fk Att Gen Sk Obj) :
  tm_names_in gs ss (t_fk k a) -> tm_names_in gs ss a.
Proof. intro H. exact H. Qed.

Lemma tm_att_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (k : Att)
  (a : inst_term V Ty Sym Fk Att Gen Sk Obj) :
  tm_names_in gs ss (t_att k a) -> tm_names_in gs ss a.
Proof. intro H. exact H. Qed.

Lemma tm_fk_intro {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (k : Fk)
  (a : inst_term V Ty Sym Fk Att Gen Sk Obj) :
  tm_names_in gs ss a -> tm_names_in gs ss (t_fk k a).
Proof. intro H. exact H. Qed.

Lemma tm_att_intro {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (k : Att)
  (a : inst_term V Ty Sym Fk Att Gen Sk Obj) :
  tm_names_in gs ss a -> tm_names_in gs ss (t_att k a).
Proof. intro H. exact H. Qed.

Lemma tm_gen_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (g : Gen) :
  tm_names_in (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Obj:=Obj) gs ss (t_gen g) = has_key gs g.
Proof. reflexivity. Qed.

Lemma tm_sk_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (gs : list (Gen * En)) (ss : list (Sk * Ty)) (s : Sk) :
  tm_names_in (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Obj:=Obj) gs ss (t_sk s) = has_key ss s.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* tfa_list facts.                                                     *)
(* ------------------------------------------------------------------ *)

Section TfaList.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variables (G1d : EqD Gen1) (S1d : EqD Sk1).
  Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Lemma tfa_list_exists (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)) :
    (forall x, In x xs -> exists y, tf_apply G1d S1d T x = inl y) ->
    exists ys, tfa_list G1d S1d T xs = inl ys.
  Proof.
    induction xs as [|x xs IH]; intro H.
    - exists []. reflexivity.
    - destruct (H x (or_introl eq_refl)) as [y Hy].
      destruct (IH (fun x' Hx' => H x' (or_intror Hx'))) as [ys Hys].
      exists (y :: ys). apply tfa_list_cons_cong; assumption.
  Qed.

  Lemma tfa_list_in (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
    (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
    tfa_list G1d S1d T xs = inl ys ->
    forall y, In y ys -> exists x, In x xs /\ tf_apply G1d S1d T x = inl y.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros ys H y Hy.
    - apply tfa_list_nil_inv in H. subst. contradiction.
    - destruct (tfa_list_cons_inv _ _ _ _ _ _ H) as [y0 [ys' [-> [H1 H2]]]].
      destruct Hy as [<-|Hy].
      + exists x. split; [left; reflexivity|exact H1].
      + destruct (IH ys' H2 y Hy) as [x' [Hx' Hx'2]].
        exists x'. split; [right; exact Hx'|exact Hx'2].
  Qed.

  Lemma tfa_list_of_in (xs : list (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj))
    (ys : list (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj)) :
    tfa_list G1d S1d T xs = inl ys ->
    length xs = length ys.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros ys H.
    - apply tfa_list_nil_inv in H. subst. reflexivity.
    - destruct (tfa_list_cons_inv _ _ _ _ _ _ H) as [y0 [ys' [-> [H1 H2]]]].
      simpl. f_equal. exact (IH ys' H2).
  Qed.
End TfaList.

(* ------------------------------------------------------------------ *)
(* The composite's image lists.                                        *)
(* ------------------------------------------------------------------ *)

Section CompLists.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.
  Variables (G1d : EqD Gen1) (S1d : EqD Sk1) (G2d : EqD Gen2) (S2d : EqD Sk2).
  Variable t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.

  Lemma tcg_ok (gs : list (Gen1 * En)) (L : list (Gen1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)) :
    tc_gens G1d G2d S2d t u gs = inl L ->
    (forall g, has_key gs g -> exists v w, tf_gen_img G1d t g = Some v /\
        tf_apply G2d S2d u v = inl w /\ assoc_lookup G1d g L = Some w) /\
    (forall g, ~ has_key gs g -> assoc_lookup G1d g L = None).
  Proof.
    revert L. induction gs as [|[g0 e0] gs IH]; intros L H; simpl in H.
    - injection H as <-. split.
      + intros g [e []].
      + intros g _. reflexivity.
    - destruct (tf_gen_img G1d t g0) as [v0|] eqn:E1; [|discriminate].
      destruct (tf_apply G2d S2d u v0) as [w0|m] eqn:E2; [|discriminate].
      destruct (tc_gens G1d G2d S2d t u gs) as [l|e] eqn:E3; [|discriminate].
      injection H as <-.
      destruct (IH l eq_refl) as [IH1 IH2].
      split.
      + intros g [e Hin]. simpl.
        destruct (G1d g g0) as [->|n].
        * exists v0, w0. repeat split; assumption.
        * destruct Hin as [Hin|Hin].
          -- injection Hin as Hg _. exfalso. apply n. symmetry. exact Hg.
          -- apply IH1. exists e. exact Hin.
      + intros g Hn. simpl.
        destruct (G1d g g0) as [->|n].
        * exfalso. apply Hn. exists e0. left. reflexivity.
        * apply IH2. intros [e Hin]. apply Hn. exists e. right. exact Hin.
  Qed.

  Lemma tcg_exists (gs : list (Gen1 * En)) :
    (forall g, has_key gs g -> exists v w, tf_gen_img G1d t g = Some v /\
        tf_apply G2d S2d u v = inl w) ->
    exists L, tc_gens G1d G2d S2d t u gs = inl L.
  Proof.
    induction gs as [|[g0 e0] gs IH]; intro H.
    - exists []. reflexivity.
    - destruct (H g0 (ex_intro _ e0 (or_introl eq_refl))) as [v0 [w0 [E1 E2]]].
      destruct (IH (fun g Hg => H g (match Hg with ex_intro _ e He =>
                 ex_intro _ e (or_intror He) end))) as [l El].
      exists ((g0, w0) :: l). simpl. rewrite E1, E2, El. reflexivity.
  Qed.

  Lemma tcg_err_ne (gs : list (Gen1 * En)) e :
    tc_gens G1d G2d S2d t u gs = inr e -> e <> tce_mismatch.
  Proof.
    induction gs as [|[g0 e0] gs IH]; intro H; simpl in H.
    - discriminate.
    - destruct (tf_gen_img G1d t g0) as [v0|]; [|injection H as <-; discriminate].
      destruct (tf_apply G2d S2d u v0) as [w0|m]; [|injection H as <-; discriminate].
      destruct (tc_gens G1d G2d S2d t u gs) as [l|e'] eqn:E3; [discriminate|].
      injection H as <-. exact (IH eq_refl).
  Qed.

  Lemma tcs_ok (ss : list (Sk1 * Ty)) (L : list (Sk1 * inst_term V Ty Sym Fk Att Gen3 Sk3 Obj)) :
    tc_sks S1d G2d S2d t u ss = inl L ->
    (forall s, has_key ss s -> exists v w, tf_sk_img S1d t s = Some v /\
        tf_apply G2d S2d u v = inl w /\ assoc_lookup S1d s L = Some w) /\
    (forall s, ~ has_key ss s -> assoc_lookup S1d s L = None).
  Proof.
    revert L. induction ss as [|[g0 e0] ss IH]; intros L H; simpl in H.
    - injection H as <-. split.
      + intros g [e []].
      + intros g _. reflexivity.
    - destruct (tf_sk_img S1d t g0) as [v0|] eqn:E1; [|discriminate].
      destruct (tf_apply G2d S2d u v0) as [w0|m] eqn:E2; [|discriminate].
      destruct (tc_sks S1d G2d S2d t u ss) as [l|e] eqn:E3; [|discriminate].
      injection H as <-.
      destruct (IH l eq_refl) as [IH1 IH2].
      split.
      + intros g [e Hin]. simpl.
        destruct (S1d g g0) as [->|n].
        * exists v0, w0. repeat split; assumption.
        * destruct Hin as [Hin|Hin].
          -- injection Hin as Hg _. exfalso. apply n. symmetry. exact Hg.
          -- apply IH1. exists e. exact Hin.
      + intros g Hn. simpl.
        destruct (S1d g g0) as [->|n].
        * exfalso. apply Hn. exists e0. left. reflexivity.
        * apply IH2. intros [e Hin]. apply Hn. exists e. right. exact Hin.
  Qed.

  Lemma tcs_exists (ss : list (Sk1 * Ty)) :
    (forall s, has_key ss s -> exists v w, tf_sk_img S1d t s = Some v /\
        tf_apply G2d S2d u v = inl w) ->
    exists L, tc_sks S1d G2d S2d t u ss = inl L.
  Proof.
    induction ss as [|[g0 e0] ss IH]; intro H.
    - exists []. reflexivity.
    - destruct (H g0 (ex_intro _ e0 (or_introl eq_refl))) as [v0 [w0 [E1 E2]]].
      destruct (IH (fun g Hg => H g (match Hg with ex_intro _ e He =>
                 ex_intro _ e (or_intror He) end))) as [l El].
      exists ((g0, w0) :: l). simpl. rewrite E1, E2, El. reflexivity.
  Qed.

  Lemma tcs_err_ne (ss : list (Sk1 * Ty)) e :
    tc_sks S1d G2d S2d t u ss = inr e -> e <> tce_mismatch.
  Proof.
    induction ss as [|[g0 e0] ss IH]; intro H; simpl in H.
    - discriminate.
    - destruct (tf_sk_img S1d t g0) as [v0|]; [|injection H as <-; discriminate].
      destruct (tf_apply G2d S2d u v0) as [w0|m]; [|injection H as <-; discriminate].
      destruct (tc_sks S1d G2d S2d t u ss) as [l|e'] eqn:E3; [discriminate|].
      injection H as <-. exact (IH eq_refl).
  Qed.
End CompLists.

(* ------------------------------------------------------------------ *)
(* tf_comp: inversion and construction.                                *)
(* ------------------------------------------------------------------ *)

Section TfCompFacts.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.
  Variables (G1d : EqD Gen1) (S1d : EqD Sk1) (G2d : EqD Gen2) (S2d : EqD Sk2).
  Variable Pd : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J}.
  Variable t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.

  Lemma tfc_inv (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    tf_dst t = tf_src u /\
    exists gs ss, tc_gens G1d G2d S2d t u (inst_gens (tf_src t)) = inl gs /\
      tc_sks S1d G2d S2d t u (inst_sks (tf_src t)) = inl ss /\
      c = Build_transform (tf_src t) (tf_dst u) gs ss.
  Proof.
    unfold tf_comp. destruct (Pd (tf_dst t) (tf_src u)) as [e|n]; [|discriminate].
    destruct (tc_gens G1d G2d S2d t u (inst_gens (tf_src t))) as [gs|e1] eqn:E1; [|discriminate].
    destruct (tc_sks S1d G2d S2d t u (inst_sks (tf_src t))) as [ss|e2] eqn:E2; [|discriminate].
    intro H. injection H as <-. split; [exact e|].
    exists gs, ss. repeat split; reflexivity.
  Qed.

  Lemma tfc_intro gs ss :
    tf_dst t = tf_src u ->
    tc_gens G1d G2d S2d t u (inst_gens (tf_src t)) = inl gs ->
    tc_sks S1d G2d S2d t u (inst_sks (tf_src t)) = inl ss ->
    tf_comp G1d S1d G2d S2d Pd t u = inl (Build_transform (tf_src t) (tf_dst u) gs ss).
  Proof.
    intros Hd H1 H2. unfold tf_comp.
    destruct (Pd (tf_dst t) (tf_src u)) as [e|n]; [|exfalso; exact (n Hd)].
    rewrite H1, H2. reflexivity.
  Qed.

  Lemma tfc_none_gen (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) g :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    ~ has_key (inst_gens (tf_src t)) g -> tf_gen_img G1d c g = None.
  Proof.
    intros H Hn. destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 ->]]]]].
    unfold tf_gen_img. simpl. exact (proj2 (tcg_ok G1d G2d S2d t u _ _ E1) g Hn).
  Qed.

  Lemma tfc_none_sk (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) s :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    ~ has_key (inst_sks (tf_src t)) s -> tf_sk_img S1d c s = None.
  Proof.
    intros H Hn. destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 ->]]]]].
    unfold tf_sk_img. simpl. exact (proj2 (tcs_ok S1d G2d S2d t u _ _ E2) s Hn).
  Qed.

  Lemma tfc_img_gen (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) g :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    has_key (inst_gens (tf_src t)) g ->
    exists v w, tf_gen_img G1d t g = Some v /\ tf_apply G2d S2d u v = inl w /\
                tf_gen_img G1d c g = Some w.
  Proof.
    intros H Hk. destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 ->]]]]].
    unfold tf_gen_img at 2. simpl.
    exact (proj1 (tcg_ok G1d G2d S2d t u _ _ E1) g Hk).
  Qed.

  Lemma tfc_img_sk (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) s :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    has_key (inst_sks (tf_src t)) s ->
    exists v w, tf_sk_img S1d t s = Some v /\ tf_apply G2d S2d u v = inl w /\
                tf_sk_img S1d c s = Some w.
  Proof.
    intros H Hk. destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 ->]]]]].
    unfold tf_sk_img at 2. simpl.
    exact (proj1 (tcs_ok S1d G2d S2d t u _ _ E2) s Hk).
  Qed.

  Lemma tfc_src_dst (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    tf_src c = tf_src t /\ tf_dst c = tf_dst u.
  Proof.
    intro H. destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 ->]]]]]. split; reflexivity.
  Qed.

  Lemma tfc_back_gen (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) g y :
    tf_comp G1d S1d G2d S2d Pd t u = inl c ->
    tf_gen_img G1d c g = Some y ->
    exists x, tf_gen_img G1d t g = Some x /\ tf_apply G2d S2d u x = inl y.
  Proof.
    intros H Hy.
    destruct (tfc_inv c H) as [_ [gs [ss [E1 [E2 Ec]]]]].
    destruct (has_key_dec G1d (inst_gens (tf_src t)) g) as [Hk|Hn].
    - destruct (tfc_img_gen c g H Hk) as [v [w [A [B C]]]].
      rewrite Hy in C. injection C as <-. exists v. split; assumption.
    - rewrite (tfc_none_gen c g H Hn) in Hy. discriminate.
  Qed.
End TfCompFacts.

Lemma tfc_back_sk {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  (G1d : EqD Gen1) (S1d : EqD Sk1) (G2d : EqD Gen2) (S2d : EqD Sk2)
  (Pd : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J})
  (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
  (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) s y :
  tf_comp G1d S1d G2d S2d Pd t u = inl c ->
  tf_sk_img S1d c s = Some y ->
  exists x, tf_sk_img S1d t s = Some x /\ tf_apply G2d S2d u x = inl y.
Proof.
  intros H Hy.
  destruct (has_key_dec S1d (inst_sks (tf_src t)) s) as [Hk|Hn].
  - destruct (tfc_img_sk G1d S1d G2d S2d Pd t u c s H Hk) as [v [w [A [B C]]]].
    rewrite Hy in C. injection C as <-. exists v. split; assumption.
  - rewrite (tfc_none_sk G1d S1d G2d S2d Pd t u c s H Hn) in Hy. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Term-level facts.                                                   *)
(* ------------------------------------------------------------------ *)

Section TermFacts.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variables (G1d : EqD Gen1) (S1d : EqD Sk1).
  Variable u : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Lemma tm_apply_exists (gs : list (Gen1 * En)) (ss : list (Sk1 * Ty)) :
    (forall g, has_key gs g -> exists w, tf_gen_img G1d u g = Some w) ->
    (forall s, has_key ss s -> exists w, tf_sk_img S1d u s = Some w) ->
    forall v, tm_names_in gs ss v -> exists w, tf_apply G1d S1d u v = inl w.
  Proof.
    intros Hg Hs v. induction v using term_ind2.
    - intros _. exists (t_var x). reflexivity.
    - intro Hn.
      destruct (tfa_list_exists G1d S1d u args) as [ys Hys].
      + intros x Hx. exact (H x Hx (tm_sym_all gs ss f args Hn x Hx)).
      + exists (t_sym f ys). apply tfa_sym_cong. exact Hys.
    - intro Hn. destruct (IHv (tm_att_in _ _ _ _ Hn)) as [b Hb].
      exists (t_att a b). apply tfa_att_cong. exact Hb.
    - intro Hn. destruct (IHv (tm_fk_in _ _ _ _ Hn)) as [b Hb].
      exists (t_fk k b). apply tfa_fk_cong. exact Hb.
    - intro Hn. destruct (Hg g Hn) as [w Hw]. exists w. apply tfa_gen_of. exact Hw.
    - intro Hn. destruct (Hs s Hn) as [w Hw]. exists w. apply tfa_sk_of. exact Hw.
    - intros _. exists (t_obj o ty). reflexivity.
  Qed.

  Lemma tm_apply_names
    (gs : list (Gen1 * En)) (ss : list (Sk1 * Ty))
    (G : list (Gen2 * En)) (S : list (Sk2 * Ty)) :
    (forall g w, has_key gs g -> tf_gen_img G1d u g = Some w -> tm_names_in G S w) ->
    (forall s w, has_key ss s -> tf_sk_img S1d u s = Some w -> tm_names_in G S w) ->
    forall v w, tm_names_in gs ss v -> tf_apply G1d S1d u v = inl w -> tm_names_in G S w.
  Proof.
    intros Hg Hs v. induction v using term_ind2; intros w Hn Ha.
    - injection Ha as <-. exact I.
    - destruct (tfa_sym_inv _ _ _ _ _ _ Ha) as [ys [Hys ->]].
      apply tm_sym_intro. intros y Hy.
      destruct (tfa_list_in _ _ _ _ _ Hys y Hy) as [x [Hx Hxa]].
      exact (H x Hx y (tm_sym_all gs ss f args Hn x Hx) Hxa).
    - destruct (tfa_att_inv _ _ _ _ _ _ Ha) as [b [Hb ->]].
      apply tm_att_intro. exact (IHv b (tm_att_in _ _ _ _ Hn) Hb).
    - destruct (tfa_fk_inv _ _ _ _ _ _ Ha) as [b [Hb ->]].
      apply tm_fk_intro. exact (IHv b (tm_fk_in _ _ _ _ Hn) Hb).
    - exact (Hg g w Hn (tfa_gen_inv _ _ _ _ _ Ha)).
    - exact (Hs s w Hn (tfa_sk_inv _ _ _ _ _ Ha)).
    - injection Ha as <-. exact I.
  Qed.
End TermFacts.

Section IdApply.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (Gd : EqD Gen) (Sd : EqD Sk).
  Variable J : inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Lemma tm_apply_id : forall v, tm_names_in (inst_gens J) (inst_sks J) v ->
    tf_apply Gd Sd (tf_id J) v = inl v.
  Proof.
    intro v. induction v using term_ind2; intro Hn.
    - reflexivity.
    - assert (Hl : forall xs : list (inst_term V Ty Sym Fk Att Gen Sk Obj),
                (forall x, In x xs -> tf_apply Gd Sd (tf_id J) x = inl x) ->
                tfa_list Gd Sd (tf_id J) xs = inl xs).
      { induction xs as [|x xs IH]; intro Hx; [reflexivity|].
        apply tfa_list_cons_cong.
        - apply Hx. left. reflexivity.
        - apply IH. intros y Hy. apply Hx. right. exact Hy. }
      apply tfa_sym_cong. apply Hl. intros x Hx.
      exact (H x Hx (tm_sym_all _ _ f args Hn x Hx)).
    - apply tfa_att_cong. exact (IHv (tm_att_in _ _ _ _ Hn)).
    - apply tfa_fk_cong. exact (IHv (tm_fk_in _ _ _ _ Hn)).
    - apply tfa_gen_of. apply tf_id_gen_some. exact Hn.
    - apply tfa_sk_of. apply tf_id_sk_some. exact Hn.
    - reflexivity.
  Qed.
End IdApply.

Section ApplyComp.
  Context {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Gen4 Sk4 Obj : Type}.
  Variables (G2d : EqD Gen2) (S2d : EqD Sk2) (G3d : EqD Gen3) (S3d : EqD Sk3).
  Variable u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.
  Variable w : transform V Ty En Sym Fk Att Gen3 Sk3 Gen4 Sk4 Obj.
  Variable uw : transform V Ty En Sym Fk Att Gen2 Sk2 Gen4 Sk4 Obj.
  Variable Hg : forall g y, tf_gen_img G2d uw g = Some y ->
    exists x, tf_gen_img G2d u g = Some x /\ tf_apply G3d S3d w x = inl y.
  Variable Hs : forall s y, tf_sk_img S2d uw s = Some y ->
    exists x, tf_sk_img S2d u s = Some x /\ tf_apply G3d S3d w x = inl y.

  Lemma apply_comp : forall v b' c b,
    tf_apply G2d S2d uw v = inl b' -> tf_apply G2d S2d u v = inl c ->
    tf_apply G3d S3d w c = inl b -> b' = b.
  Proof.
    intro v. induction v using term_ind2; intros b' c b H1 H2 H3.
    - injection H1 as <-. injection H2 as <-. injection H3 as <-. reflexivity.
    - destruct (tfa_sym_inv _ _ _ _ _ _ H1) as [ys [Hys ->]].
      destruct (tfa_sym_inv _ _ _ _ _ _ H2) as [ws [Hws ->]].
      destruct (tfa_sym_inv _ _ _ _ _ _ H3) as [zs [Hzs ->]].
      f_equal.
      clear H1 H2 H3.
      revert ys ws zs Hys Hws Hzs H.
      induction args as [|x xs IH]; intros ys ws zs Hys Hws Hzs HH.
      + apply tfa_list_nil_inv in Hys. apply tfa_list_nil_inv in Hws.
        subst. apply tfa_list_nil_inv in Hzs. symmetry. exact Hzs.
      + destruct (tfa_list_cons_inv _ _ _ _ _ _ Hys) as [y [ys' [-> [A1 A2]]]].
        destruct (tfa_list_cons_inv _ _ _ _ _ _ Hws) as [w0 [ws' [-> [B1 B2]]]].
        destruct (tfa_list_cons_inv _ _ _ _ _ _ Hzs) as [z [zs' [-> [C1 C2]]]].
        f_equal.
        * exact (HH x (or_introl eq_refl) y w0 z A1 B1 C1).
        * exact (IH ys' ws' zs' A2 B2 C2 (fun a Ha => HH a (or_intror Ha))).
    - destruct (tfa_att_inv _ _ _ _ _ _ H1) as [b1 [A ->]].
      destruct (tfa_att_inv _ _ _ _ _ _ H2) as [b2 [B ->]].
      destruct (tfa_att_inv _ _ _ _ _ _ H3) as [b3 [C ->]].
      f_equal. exact (IHv _ _ _ A B C).
    - destruct (tfa_fk_inv _ _ _ _ _ _ H1) as [b1 [A ->]].
      destruct (tfa_fk_inv _ _ _ _ _ _ H2) as [b2 [B ->]].
      destruct (tfa_fk_inv _ _ _ _ _ _ H3) as [b3 [C ->]].
      f_equal. exact (IHv _ _ _ A B C).
    - apply tfa_gen_inv in H1. apply tfa_gen_inv in H2.
      destruct (Hg _ _ H1) as [x [Hx Hxa]].
      rewrite H2 in Hx. injection Hx as <-. rewrite H3 in Hxa.
      injection Hxa as <-. reflexivity.
    - apply tfa_sk_inv in H1. apply tfa_sk_inv in H2.
      destruct (Hs _ _ H1) as [x [Hx Hxa]].
      rewrite H2 in Hx. injection Hx as <-. rewrite H3 in Hxa.
      injection Hxa as <-. reflexivity.
    - injection H1 as <-. injection H2 as <-. injection H3 as <-. reflexivity.
  Qed.
End ApplyComp.

(* ------------------------------------------------------------------ *)
(* The untyped theorems.                                               *)
(* ------------------------------------------------------------------ *)

Lemma tf_comp_needs_match_proof : tf_comp_needs_match.
Proof.
  unfold tf_comp_needs_match.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1d S1d G2d S2d Pd t u c H.
  exact (proj1 (tfc_inv G1d S1d G2d S2d Pd t u c H)).
Qed.

Lemma tf_comp_mismatch_iff_proof : tf_comp_mismatch_iff.
Proof.
  unfold tf_comp_mismatch_iff.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1d S1d G2d S2d Pd t u.
  split.
  - intro H. unfold tf_comp in H.
    destruct (Pd (tf_dst t) (tf_src u)) as [e|n]; [|exact n].
    exfalso.
    destruct (tc_gens G1d G2d S2d t u (inst_gens (tf_src t))) as [gs|e1] eqn:E1.
    + destruct (tc_sks S1d G2d S2d t u (inst_sks (tf_src t))) as [ss|e2] eqn:E2;
        [discriminate|].
      injection H as ->. exact (tcs_err_ne S1d G2d S2d t u _ _ E2 eq_refl).
    + injection H as ->. exact (tcg_err_ne G1d G2d S2d t u _ _ E1 eq_refl).
  - intro Hd. unfold tf_comp.
    destruct (Pd (tf_dst t) (tf_src u)) as [e|n]; [exfalso; exact (Hd e)|reflexivity].
Qed.

Lemma tf_comp_images_proof : tf_comp_images.
Proof.
  unfold tf_comp_images.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1d S1d G2d S2d Pd t u c H.
  destruct (tfc_src_dst G1d S1d G2d S2d Pd t u c H) as [A B].
  split; [exact A|]. split; [exact B|]. split.
  - intros g Hk. exact (tfc_img_gen G1d S1d G2d S2d Pd t u c g H Hk).
  - intros s Hk. exact (tfc_img_sk G1d S1d G2d S2d Pd t u c s H Hk).
Qed.

Lemma tf_comp_defined_proof : tf_comp_defined.
Proof.
  unfold tf_comp_defined.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj G1d S1d G2d S2d Pd t u
    Hd [Htg Hts] [Hng Hns] [Hug Hus].
  assert (Hxg : forall g, has_key (inst_gens (tf_src t)) g ->
            exists v w, tf_gen_img G1d t g = Some v /\ tf_apply G2d S2d u v = inl w).
  { intros g Hk. destruct (Htg g Hk) as [v Hv].
    assert (Hn := Hng g v Hk Hv). rewrite Hd in Hn.
    destruct (tm_apply_exists G2d S2d u (inst_gens (tf_src u)) (inst_sks (tf_src u)) Hug Hus v Hn)
      as [w Hw].
    exists v, w. split; assumption. }
  assert (Hxs : forall s, has_key (inst_sks (tf_src t)) s ->
            exists v w, tf_sk_img S1d t s = Some v /\ tf_apply G2d S2d u v = inl w).
  { intros s Hk. destruct (Hts s Hk) as [v Hv].
    assert (Hn := Hns s v Hk Hv). rewrite Hd in Hn.
    destruct (tm_apply_exists G2d S2d u (inst_gens (tf_src u)) (inst_sks (tf_src u)) Hug Hus v Hn)
      as [w Hw].
    exists v, w. split; assumption. }
  destruct (tcg_exists G1d G2d S2d t u _ Hxg) as [gs Hgs].
  destruct (tcs_exists S1d G2d S2d t u _ Hxs) as [ss Hss].
  pose proof (tfc_intro G1d S1d G2d S2d Pd t u gs ss Hd Hgs Hss) as Hc.
  remember (Build_transform (tf_src t) (tf_dst u) gs ss) as c eqn:Ec.
  destruct (tfc_src_dst G1d S1d G2d S2d Pd t u c Hc) as [Hsrc Hdst].
  exists c. split; [exact Hc|]. split.
  - split.
    + intros g Hk. rewrite Hsrc in Hk. destruct (tfc_img_gen G1d S1d G2d S2d Pd t u c g Hc Hk) as [v [w [A [B C]]]].
      exists w. exact C.
    + intros s Hk. rewrite Hsrc in Hk. destruct (tfc_img_sk G1d S1d G2d S2d Pd t u c s Hc Hk) as [v [w [A [B C]]]].
      exists w. exact C.
  - intros [Hdg Hds].
    split.
    + intros g v Hk Hv. rewrite Hdst.
      rewrite Hsrc in Hk.
      destruct (tfc_img_gen G1d S1d G2d S2d Pd t u c g Hc Hk) as [v0 [w [A [B C]]]].
      rewrite Hv in C. injection C as <-.
      assert (Hn := Hng g v0 Hk A). rewrite Hd in Hn.
      exact (tm_apply_names G2d S2d u _ _ _ _ Hdg Hds v0 v Hn B).
    + intros s v Hk Hv. rewrite Hdst.
      rewrite Hsrc in Hk.
      destruct (tfc_img_sk G1d S1d G2d S2d Pd t u c s Hc Hk) as [v0 [w [A [B C]]]].
      rewrite Hv in C. injection C as <-.
      assert (Hn := Hns s v0 Hk A). rewrite Hd in Hn.
      exact (tm_apply_names G2d S2d u _ _ _ _ Hdg Hds v0 v Hn B).
Qed.

Lemma tf_comp_id_left_proof : tf_comp_id_left.
Proof.
  unfold tf_comp_id_left.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Gd Sd Pd t [Htg Hts].
  set (I := tf_src t).
  assert (Hxg : forall g, has_key (inst_gens (tf_src (tf_id I))) g ->
            exists v w, tf_gen_img Gd (tf_id I) g = Some v /\ tf_apply Gd Sd t v = inl w).
  { intros g Hk. destruct (Htg g Hk) as [w Hw].
    exists (t_gen g), w. split.
    - exact (tf_id_gen_some Gd I g Hk).
    - exact (tfa_gen_of _ _ _ _ _ Hw). }
  assert (Hxs : forall s, has_key (inst_sks (tf_src (tf_id I))) s ->
            exists v w, tf_sk_img Sd (tf_id I) s = Some v /\ tf_apply Gd Sd t v = inl w).
  { intros s Hk. destruct (Hts s Hk) as [w Hw].
    exists (t_sk s), w. split.
    - exact (tf_id_sk_some Sd I s Hk).
    - exact (tfa_sk_of _ _ _ _ _ Hw). }
  destruct (tcg_exists Gd Gd Sd (tf_id I) t _ Hxg) as [gs Hgs].
  destruct (tcs_exists Sd Gd Sd (tf_id I) t _ Hxs) as [ss Hss].
  pose proof (tfc_intro Gd Sd Gd Sd Pd (tf_id I) t gs ss eq_refl Hgs Hss) as Hc.
  remember (Build_transform (tf_src (tf_id I)) (tf_dst t) gs ss) as c eqn:Ec.
  exists c. split; [exact Hc|].
  destruct (tfc_src_dst Gd Sd Gd Sd Pd (tf_id I) t c Hc) as [Hsrc Hdst].
  split; [exact Hsrc|]. split; [exact Hdst|]. split.
  - intros g Hk. rewrite Hsrc in Hk.
    destruct (tfc_img_gen Gd Sd Gd Sd Pd (tf_id I) t c g Hc Hk) as [v [w [A [B C]]]].
    rewrite (tf_id_gen_some Gd I g Hk) in A. injection A as <-.
    rewrite C. symmetry. exact (tfa_gen_inv _ _ _ _ _ B).
  - intros s Hk. rewrite Hsrc in Hk.
    destruct (tfc_img_sk Gd Sd Gd Sd Pd (tf_id I) t c s Hc Hk) as [v [w [A [B C]]]].
    rewrite (tf_id_sk_some Sd I s Hk) in A. injection A as <-.
    rewrite C. symmetry. exact (tfa_sk_inv _ _ _ _ _ B).
Qed.

Lemma tf_comp_id_right_proof : tf_comp_id_right.
Proof.
  unfold tf_comp_id_right.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj G1d S1d G2d S2d Pd t [Htg Hts] [Hng Hns].
  set (J := tf_dst t).
  assert (Hxg : forall g, has_key (inst_gens (tf_src t)) g ->
            exists v w, tf_gen_img G1d t g = Some v /\ tf_apply G2d S2d (tf_id J) v = inl w).
  { intros g Hk. destruct (Htg g Hk) as [v Hv].
    exists v, v. split; [exact Hv|].
    exact (tm_apply_id G2d S2d J v (Hng g v Hk Hv)). }
  assert (Hxs : forall s, has_key (inst_sks (tf_src t)) s ->
            exists v w, tf_sk_img S1d t s = Some v /\ tf_apply G2d S2d (tf_id J) v = inl w).
  { intros s Hk. destruct (Hts s Hk) as [v Hv].
    exists v, v. split; [exact Hv|].
    exact (tm_apply_id G2d S2d J v (Hns s v Hk Hv)). }
  destruct (tcg_exists G1d G2d S2d t (tf_id J) _ Hxg) as [gs Hgs].
  destruct (tcs_exists S1d G2d S2d t (tf_id J) _ Hxs) as [ss Hss].
  pose proof (tfc_intro G1d S1d G2d S2d Pd t (tf_id J) gs ss eq_refl Hgs Hss) as Hc.
  remember (Build_transform (tf_src t) (tf_dst (tf_id J)) gs ss) as c eqn:Ec.
  exists c. split; [exact Hc|].
  destruct (tfc_src_dst G1d S1d G2d S2d Pd t (tf_id J) c Hc) as [Hsrc Hdst].
  split; [exact Hsrc|]. split; [exact Hdst|]. split.
  - intros g Hk. rewrite Hsrc in Hk.
    destruct (tfc_img_gen G1d S1d G2d S2d Pd t (tf_id J) c g Hc Hk) as [v [w [A [B C]]]].
    rewrite (tm_apply_id G2d S2d J v) in B.
    + injection B as <-. rewrite C. symmetry. exact A.
    + exact (Hng g v Hk A).
  - intros s Hk. rewrite Hsrc in Hk.
    destruct (tfc_img_sk G1d S1d G2d S2d Pd t (tf_id J) c s Hc Hk) as [v [w [A [B C]]]].
    rewrite (tm_apply_id G2d S2d J v) in B.
    + injection B as <-. rewrite C. symmetry. exact A.
    + exact (Hns s v Hk A).
Qed.

Lemma tf_comp_assoc_proof : tf_comp_assoc.
Proof.
  unfold tf_comp_assoc.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Gen4 Sk4 Obj
    G1d S1d G2d S2d G3d S3d P2 P3 t u v tu uv l r Htu Hl Huv Hr.
  destruct (tfc_src_dst G1d S1d G2d S2d P2 t u tu Htu) as [Stu Dtu].
  destruct (tfc_src_dst G1d S1d G3d S3d P3 tu v l Hl) as [Sl Dl].
  destruct (tfc_src_dst G2d S2d G3d S3d P3 u v uv Huv) as [Suv Duv].
  destruct (tfc_src_dst G1d S1d G2d S2d P2 t uv r Hr) as [Sr Dr].
  assert (Hg : forall g y, tf_gen_img G2d uv g = Some y ->
            exists x, tf_gen_img G2d u g = Some x /\ tf_apply G3d S3d v x = inl y)
    by (intros g y Hy; exact (tfc_back_gen G2d S2d G3d S3d P3 u v uv g y Huv Hy)).
  assert (Hs : forall s y, tf_sk_img S2d uv s = Some y ->
            exists x, tf_sk_img S2d u s = Some x /\ tf_apply G3d S3d v x = inl y)
    by (intros s y Hy; exact (tfc_back_sk G2d S2d G3d S3d P3 u v uv s y Huv Hy)).
  unfold tf_same.
  split; [rewrite Sl, Stu, Sr; reflexivity|].
  split; [rewrite Dl, Dr, Duv; reflexivity|].
  split.
  - intros g Hk.
    pose proof Hk as Hk1. rewrite Sl in Hk1.
    pose proof Hk1 as Hk0. rewrite Stu in Hk0.
    destruct (tfc_img_gen G1d S1d G2d S2d P2 t u tu g Htu Hk0) as [v0 [w0 [A1 [A2 A3]]]].
    destruct (tfc_img_gen G1d S1d G3d S3d P3 tu v l g Hl Hk1) as [a [b [B1 [B2 B3]]]].
    destruct (tfc_img_gen G1d S1d G2d S2d P2 t uv r g Hr Hk0) as [v1 [b' [D1 [D2 D3]]]].
    rewrite A3 in B1. injection B1 as <-.
    rewrite A1 in D1. injection D1 as <-.
    rewrite B3, D3.
    f_equal. symmetry.
    exact (apply_comp G2d S2d G3d S3d u v uv Hg Hs v0 b' w0 b D2 A2 B2).
  - intros s Hk.
    pose proof Hk as Hk1. rewrite Sl in Hk1.
    pose proof Hk1 as Hk0. rewrite Stu in Hk0.
    destruct (tfc_img_sk G1d S1d G2d S2d P2 t u tu s Htu Hk0) as [v0 [w0 [A1 [A2 A3]]]].
    destruct (tfc_img_sk G1d S1d G3d S3d P3 tu v l s Hl Hk1) as [a [b [B1 [B2 B3]]]].
    destruct (tfc_img_sk G1d S1d G2d S2d P2 t uv r s Hr Hk0) as [v1 [b' [D1 [D2 D3]]]].
    rewrite A3 in B1. injection B1 as <-.
    rewrite A1 in D1. injection D1 as <-.
    rewrite B3, D3.
    f_equal. symmetry.
    exact (apply_comp G2d S2d G3d S3d u v uv Hg Hs v0 b' w0 b D2 A2 B2).
Qed.

(* ------------------------------------------------------------------ *)
(* The typed theorems.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma ttfc_inv {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  (IEd : EqD IE) (G1d : EqD Gen1) (S1d : EqD Sk1) (G2d : EqD Gen2) (S2d : EqD Sk2)
  (Pd : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J})
  (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
  (c : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
  ttf_comp IEd G1d S1d G2d S2d Pd t u = inl c ->
  ttf_dst_exp t = ttf_src_exp u /\
  exists c0, tf_comp G1d S1d G2d S2d Pd (ttf_tf t) (ttf_tf u) = inl c0 /\
    c = Build_ttf (ttf_src_exp t) (ttf_dst_exp u) c0.
Proof.
  unfold ttf_comp. destruct (IEd (ttf_dst_exp t) (ttf_src_exp u)) as [e|n]; [|discriminate].
  destruct (tf_comp G1d S1d G2d S2d Pd (ttf_tf t) (ttf_tf u)) as [c0|e0] eqn:E; [|discriminate].
  intro H. injection H as <-. split; [exact e|]. exists c0. split; reflexivity.
Qed.

Lemma ttf_comp_typing_proof : ttf_comp_typing.
Proof.
  unfold ttf_comp_typing.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj IEd G1d S1d G2d S2d Pd t u H.
  unfold ttf_comp. destruct (IEd (ttf_dst_exp t) (ttf_src_exp u)) as [e|n];
    [exfalso; exact (H e)|reflexivity].
Qed.

Lemma ttf_comp_eval_proof : ttf_comp_eval.
Proof.
  unfold ttf_comp_eval.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj IEd G1d S1d G2d S2d Pd t u H.
  unfold ttf_comp. destruct (IEd (ttf_dst_exp t) (ttf_src_exp u)) as [e|n];
    [reflexivity|exfalso; exact (n H)].
Qed.

Lemma ttf_comp_mismatch_iff_proof : ttf_comp_mismatch_iff.
Proof.
  unfold ttf_comp_mismatch_iff.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj IEd G1d S1d G2d S2d Pd t u.
  unfold ttf_comp. destruct (IEd (ttf_dst_exp t) (ttf_src_exp u)) as [e|n].
  - split.
    + intro H.
      destruct (tf_comp G1d S1d G2d S2d Pd (ttf_tf t) (ttf_tf u)) as [c|e0] eqn:E;
        [discriminate|].
      injection H as ->. right.
      exact (proj1 (tf_comp_mismatch_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ G1d S1d G2d S2d Pd
                      (ttf_tf t) (ttf_tf u)) E).
    + intros [Hn|Hd]; [exfalso; exact (Hn e)|].
      rewrite (proj2 (tf_comp_mismatch_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ G1d S1d G2d S2d Pd
                      (ttf_tf t) (ttf_tf u)) Hd).
      reflexivity.
  - split; [intros _; left; exact n|intros _; reflexivity].
Qed.

Lemma ttf_comp_id_left_proof : ttf_comp_id_left.
Proof.
  unfold ttf_comp_id_left.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj IEd G1d S1d Pd t Ht.
  destruct (tf_comp_id_left_proof _ _ _ _ _ _ _ _ _ _ _ G1d S1d Pd (ttf_tf t) Ht)
    as [c [Hc Hs]].
  exists (Build_ttf (ttf_src_exp t) (ttf_dst_exp t) c).
  split.
  - unfold ttf_comp, ttf_id. cbn [ttf_dst_exp ttf_src_exp ttf_tf].
    destruct (IEd (ttf_src_exp t) (ttf_src_exp t)) as [_|n]; [|exfalso; exact (n eq_refl)].
    rewrite Hc. reflexivity.
  - unfold ttf_same. cbn [ttf_dst_exp ttf_src_exp ttf_tf].
    split; [reflexivity|]. split; [reflexivity|]. exact Hs.
Qed.

Lemma ttf_comp_id_right_proof : ttf_comp_id_right.
Proof.
  unfold ttf_comp_id_right.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj IEd G1d S1d G2d S2d Pd t Ht Hn.
  destruct (tf_comp_id_right_proof _ _ _ _ _ _ _ _ _ _ _ G1d S1d G2d S2d Pd (ttf_tf t) Ht Hn)
    as [c [Hc Hs]].
  exists (Build_ttf (ttf_src_exp t) (ttf_dst_exp t) c).
  split.
  - unfold ttf_comp, ttf_id. cbn [ttf_dst_exp ttf_src_exp ttf_tf].
    destruct (IEd (ttf_dst_exp t) (ttf_dst_exp t)) as [_|n]; [|exfalso; exact (n eq_refl)].
    rewrite Hc. reflexivity.
  - unfold ttf_same. cbn [ttf_dst_exp ttf_src_exp ttf_tf].
    split; [reflexivity|]. split; [reflexivity|]. exact Hs.
Qed.

Lemma ttf_comp_assoc_proof : ttf_comp_assoc.
Proof.
  unfold ttf_comp_assoc.
  intros IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Gen4 Sk4 Obj
    IEd G1d S1d G2d S2d G3d S3d P2 P3 t u v tu uv l r H1 H2 H3 H4.
  destruct (ttfc_inv IEd G1d S1d G2d S2d P2 _ _ _ H1) as [D1 [c1 [E1 ->]]].
  destruct (ttfc_inv IEd G1d S1d G3d S3d P3 _ _ _ H2) as [D2 [c2 [E2 ->]]].
  destruct (ttfc_inv IEd G2d S2d G3d S3d P3 _ _ _ H3) as [D3 [c3 [E3 ->]]].
  destruct (ttfc_inv IEd G1d S1d G2d S2d P2 _ _ _ H4) as [D4 [c4 [E4 ->]]].
  unfold ttf_same. cbn [ttf_src_exp ttf_dst_exp ttf_tf].
  split; [reflexivity|]. split; [reflexivity|].
  exact (tf_comp_assoc_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1d S1d G2d S2d G3d S3d P2 P3
           (ttf_tf t) (ttf_tf u) (ttf_tf v) c1 c3 c2 c4 E1 E2 E3 E4).
Qed.
