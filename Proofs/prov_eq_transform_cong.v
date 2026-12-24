(* Proofs for piece prov-eq-transform-cong. Statements: Spec/prov_eq_transform_cong.v.
   prov_eq_transform_cong_proof and prov_eq_transform_same_proof are
   proved, with no axioms.
   The file also holds helper lemmas: term_ind' (term induction), and in Section
   Transport: ks / lk / kb_args, ks_sym / ks_gen / ks_sk / ks_obj, tf_args, tf_apply_sym. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_term_type
  Spec.base_instance Spec.base_collage Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_transform Spec.base_transform_check Spec.base_saturate_correct.
From CqlCoq Require Import Spec.prov_eq_transform_cong.
Set Warnings "-register-all".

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

(* ------------------------------------------------------------------ *)
(* Induction over terms, with the argument list of t_sym as Forall.    *)
(* ------------------------------------------------------------------ *)

Fixpoint term_ind' {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hvar : forall x, P (t_var x))
    (Hsym : forall f args, Forall P args -> P (t_sym f args))
    (Hatt : forall a u, P u -> P (t_att a u))
    (Hfk : forall k u, P u -> P (t_fk k u))
    (Hgen : forall g, P (t_gen g))
    (Hsk : forall s, P (t_sk s))
    (Hobj : forall o ty, P (t_obj o ty))
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
  match t with
  | t_var x => Hvar x
  | t_sym f args =>
      Hsym f args
        ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) {struct l}
            : Forall P l :=
          match l with
          | [] => Forall_nil P
          | u :: l' => Forall_cons u (term_ind' P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u) (go l')
          end) args)
  | t_att a u => Hatt a u (term_ind' P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | t_fk k u => Hfk k u (term_ind' P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | t_gen g => Hgen g
  | t_sk s => Hsk s
  | t_obj o ty => Hobj o ty
  end.

Scheme provable_mut := Induction for provable Sort Prop
  with provable_args_mut := Induction for provable_args Sort Prop.
Combined Scheme provable_comb from provable_mut, provable_args_mut.

(* ------------------------------------------------------------------ *)
(* Transport of sorts along a transform.                               *)
(* Source table syms1 (over Gen1 Sk1), target table syms2 (Gen2 Sk2). *)
(* Each definition below is the kb_sort / tf_apply of the specs *)
(* with the generator and labelled-null types passed explicitly.       *)
(* ------------------------------------------------------------------ *)

Section Transport.

Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
        {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
        {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
        {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
        {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
        {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
        {Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y}}
        {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
        {Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}}
        {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
        {En_eq_dec : forall x y : En, {x = y} + {x <> y}}.

Definition ks {Gen Sk : Type} (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
    (c : dp_ctx V Ty En) (t : term V Ty Sym Fk Att Gen Sk Obj) : option (Ty + En) :=
  kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec En_eq_dec syms c t.

Definition lk {Gen Sk : Type} (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (h : head Ty Sym Fk Att Gen Sk Obj)
    (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
    : option (list (Ty + En) * (Ty + En)) :=
  @sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec h syms.

(* the argument check of kb_sort's t_sym case (same shape as its inner fix) *)
Definition kb_args {Gen Sk : Type} (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
    (c : dp_ctx V Ty En) (args : list (term V Ty Sym Fk Att Gen Sk Obj))
    (ss : list (Ty + En)) : bool :=
  (fix args_ok (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) (ss : list (Ty + En))
       {struct ts} : bool :=
     match ts, ss with
     | [], [] => true
     | u :: ts', s :: ss' =>
         match kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                 Obj_eq_dec En_eq_dec syms c u with
         | Some s' => srt_eqb Ty_eq_dec En_eq_dec s s' && args_ok ts' ss'
         | None => false
         end
     | _, _ => false
     end) args ss.

Lemma ks_sym : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c f args,
  ks gd sd syms c (t_sym f args) =
  match lk gd sd (h_sym f) syms with
  | Some (ss, r) => if kb_args gd sd syms c args ss then Some r else None
  | None => None
  end.
Proof. intros. unfold ks, lk, kb_args. reflexivity. Qed.

Lemma ks_gen : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c g,
  ks gd sd syms c (t_gen g) =
  match lk gd sd (h_gen g) syms with
  | Some ([], r) => Some r
  | _ => None
  end.
Proof. intros. unfold ks, lk. reflexivity. Qed.

Lemma ks_sk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c s,
  ks gd sd syms c (t_sk s) =
  match lk gd sd (h_sk s) syms with
  | Some ([], r) => Some r
  | _ => None
  end.
Proof. intros. unfold ks, lk. reflexivity. Qed.

Lemma ks_obj : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c o ty,
  ks gd sd syms c (t_obj o ty) =
  match lk gd sd (h_obj o ty) syms with
  | Some ([], r) => Some r
  | _ => None
  end.
Proof. intros. unfold ks, lk. reflexivity. Qed.

(* the target translation of a list of arguments (same shape as tf_apply's inner fix) *)
Definition tf_args (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (args : list (term V Ty Sym Fk Att Gen1 Sk1 Obj))
    : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
  (fix go (xs : list (term V Ty Sym Fk Att Gen1 Sk1 Obj)) {struct xs}
     : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
     match xs with
     | [] => inl []
     | x :: xs' =>
         match tf_apply Gen1_eq_dec Sk1_eq_dec T x with
         | inr e => inr e
         | inl y =>
             match go xs' with
             | inl ys => inl (y :: ys)
             | inr e => inr e
             end
         end
     end) args.

Lemma tf_apply_sym : forall T f args,
  tf_apply Gen1_eq_dec Sk1_eq_dec T (t_sym f args) =
  match tf_args T args with
  | inl ys => inl (t_sym f ys)
  | inr e => inr e
  end.
Proof. intros. unfold tf_args. reflexivity. Qed.


Lemma ks_var : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c x,
  ks gd sd syms c (t_var x) = ctx_lookup V Ty En V_eq_dec x c.
Proof. intros. reflexivity. Qed.

Lemma ks_att : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c a u,
  ks gd sd syms c (t_att a u) =
  match lk gd sd (h_att a) syms with
  | Some ([s], r) =>
      match ks gd sd syms c u with
      | Some s' => if srt_eqb Ty_eq_dec En_eq_dec s s' then Some r else None
      | None => None
      end
  | _ => None
  end.
Proof. intros. reflexivity. Qed.

Lemma ks_fk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c k u,
  ks gd sd syms c (t_fk k u) =
  match lk gd sd (h_fk k) syms with
  | Some ([s], r) =>
      match ks gd sd syms c u with
      | Some s' => if srt_eqb Ty_eq_dec En_eq_dec s s' then Some r else None
      | None => None
      end
  | _ => None
  end.
Proof. intros. reflexivity. Qed.

Lemma kb_args_nil : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c,
  kb_args gd sd syms c [] [] = true.
Proof. intros. reflexivity. Qed.

Lemma kb_args_nil_cons : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c s ss,
  kb_args gd sd syms c [] (s :: ss) = false.
Proof. intros. reflexivity. Qed.

Lemma kb_args_cons_nil : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c u us,
  kb_args gd sd syms c (u :: us) [] = false.
Proof. intros. reflexivity. Qed.

Lemma kb_args_cons : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms c u us s ss,
  kb_args gd sd syms c (u :: us) (s :: ss) =
  match ks gd sd syms c u with
  | Some s' => srt_eqb Ty_eq_dec En_eq_dec s s' && kb_args gd sd syms c us ss
  | None => false
  end.
Proof. intros. reflexivity. Qed.

Lemma tf_args_nil : forall T, tf_args T [] = inl [].
Proof. intros. reflexivity. Qed.

Lemma tf_args_cons : forall T x xs,
  tf_args T (x :: xs) =
  match tf_apply Gen1_eq_dec Sk1_eq_dec T x with
  | inr e => inr e
  | inl y => match tf_args T xs with inl ys => inl (y :: ys) | inr e => inr e end
  end.
Proof. intros. reflexivity. Qed.

Lemma tf_apply_att : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) a u,
  tf_apply Gen1_eq_dec Sk1_eq_dec T (t_att a u) =
  match tf_apply Gen1_eq_dec Sk1_eq_dec T u with inl b => inl (t_att a b) | inr e => inr e end.
Proof. intros. reflexivity. Qed.

Lemma tf_apply_fk : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) a u,
  tf_apply Gen1_eq_dec Sk1_eq_dec T (t_fk a u) =
  match tf_apply Gen1_eq_dec Sk1_eq_dec T u with inl b => inl (t_fk a b) | inr e => inr e end.
Proof. intros. reflexivity. Qed.

(* substitution on the symbol case is a map *)
Lemma tm_subst_sym : forall {Gen Sk : Type} (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) f args,
  tm_subst sigma (t_sym f args) = t_sym f (map (tm_subst sigma) args).
Proof.
  intros. reflexivity.
Qed.

Lemma tm_subst_att : forall {Gen Sk : Type} (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) a u,
  tm_subst sigma (t_att a u) = t_att a (tm_subst sigma u).
Proof. intros. reflexivity. Qed.

Lemma tm_subst_fk : forall {Gen Sk : Type} (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) a u,
  tm_subst sigma (t_fk a u) = t_fk a (tm_subst sigma u).
Proof. intros. reflexivity. Qed.

(* ground terms keep their sort in any context *)
Lemma ks_ground : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms
    (t : term V Ty Sym Fk Att Gen Sk Obj) c s,
  ks gd sd syms [] t = Some s -> ks gd sd syms c t = Some s.
Proof.
  intros Gen Sk gd sd syms t c.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros s H.
  - rewrite ks_var in H. simpl in H. discriminate.
  - rewrite ks_sym in H |- *.
    destruct (lk gd sd (h_sym f) syms) as [[ss r]|]; [|exact H].
    destruct (kb_args gd sd syms [] args ss) eqn:E; [|discriminate].
    assert (Hk : forall ss, kb_args gd sd syms [] args ss = true -> kb_args gd sd syms c args ss = true).
    { clear E H. revert IH. induction args as [|u us IHa]; intros IH ss0 Hs.
      - exact Hs.
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in Hs; discriminate|].
        rewrite kb_args_cons in Hs |- *.
        revert Hs; case_eq (ks gd sd syms [] u); [intros s' Eu Hs|intros _ Hs; discriminate].
        rewrite (IHu s' Eu).
        apply andb_true_iff in Hs as [H1 H2]. rewrite H1. simpl. exact (IHa IHus ss1 H2). }
    rewrite (Hk ss E). exact H.
  - rewrite ks_att in H |- *.
    destruct (lk gd sd (h_att a) syms) as [[[|s1 [|s2 l]] r]|]; try exact H.
    revert H; case_eq (ks gd sd syms [] u); [intros s' Eu H|intros _ H; discriminate].
    rewrite (IH s' Eu). exact H.
  - rewrite ks_fk in H |- *.
    destruct (lk gd sd (h_fk k) syms) as [[[|s1 [|s2 l]] r]|]; try exact H.
    revert H; case_eq (ks gd sd syms [] u); [intros s' Eu H|intros _ H; discriminate].
    rewrite (IH s' Eu). exact H.
  - exact H.
  - exact H.
  - exact H.
Qed.

(* substitution keeps sorts *)
Lemma ks_subst : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms
    (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) (t : term V Ty Sym Fk Att Gen Sk Obj) theta gamma s,
  (forall x s0, ctx_lookup V Ty En V_eq_dec x theta = Some s0 -> ks gd sd syms gamma (sigma x) = Some s0) ->
  ks gd sd syms theta t = Some s -> ks gd sd syms gamma (tm_subst sigma t) = Some s.
Proof.
  intros Gen Sk gd sd syms sigma t theta gamma.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros s Hm H.
  - rewrite ks_var in H. simpl. exact (Hm x s H).
  - rewrite tm_subst_sym. rewrite ks_sym in H |- *.
    destruct (lk gd sd (h_sym f) syms) as [[ss r]|]; [|exact H].
    destruct (kb_args gd sd syms theta args ss) eqn:E; [|discriminate].
    assert (Hk : forall ss, kb_args gd sd syms theta args ss = true ->
                  kb_args gd sd syms gamma (map (tm_subst sigma) args) ss = true).
    { clear E H. revert IH. induction args as [|u us IHa]; intros IH ss0 Hs.
      - exact Hs.
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in Hs; discriminate|].
        simpl map. rewrite kb_args_cons in Hs |- *.
        revert Hs; case_eq (ks gd sd syms theta u); [intros s' Eu Hs|intros _ Hs; discriminate].
        rewrite (IHu s' Hm Eu).
        apply andb_true_iff in Hs as [H1 H2]. rewrite H1. simpl. exact (IHa IHus ss1 H2). }
    rewrite (Hk ss E). exact H.
  - rewrite tm_subst_att. rewrite ks_att in H |- *.
    destruct (lk gd sd (h_att a) syms) as [[[|s1 [|s2 l]] r]|]; try exact H.
    revert H; case_eq (ks gd sd syms theta u); [intros s' Eu H|intros _ H; discriminate].
    rewrite (IH s' Hm Eu). exact H.
  - rewrite tm_subst_fk. rewrite ks_fk in H |- *.
    destruct (lk gd sd (h_fk k) syms) as [[[|s1 [|s2 l]] r]|]; try exact H.
    revert H; case_eq (ks gd sd syms theta u); [intros s' Eu H|intros _ H; discriminate].
    rewrite (IH s' Hm Eu). exact H.
  - exact H.
  - exact H.
  - exact H.
Qed.

(* ground terms are untouched by substitution *)
Lemma subst_ground : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms
    (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) (t : term V Ty Sym Fk Att Gen Sk Obj) s,
  ks gd sd syms [] t = Some s -> tm_subst sigma t = t.
Proof.
  intros Gen Sk gd sd syms sigma t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros s H.
  - rewrite ks_var in H. simpl in H. discriminate.
  - rewrite tm_subst_sym. f_equal.
    rewrite ks_sym in H.
    destruct (lk gd sd (h_sym f) syms) as [[ss r]|]; [|discriminate].
    destruct (kb_args gd sd syms [] args ss) eqn:E; [|discriminate].
    clear H. revert ss E. induction args as [|u us IHa]; intros ss E; [reflexivity|].
    inversion IH as [|? ? IHu IHus]; subst.
    destruct ss as [|s1 ss1]; [rewrite kb_args_cons_nil in E; discriminate|].
    rewrite kb_args_cons in E.
    revert E; case_eq (ks gd sd syms [] u); [intros s' Eu E|intros _ E; discriminate].
    apply andb_true_iff in E as [_ E2].
    simpl. f_equal; [exact (IHu s' Eu)|exact (IHa IHus ss1 E2)].
  - rewrite tm_subst_att. f_equal. rewrite ks_att in H.
    destruct (lk gd sd (h_att a) syms) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert H; case_eq (ks gd sd syms [] u); [intros s' Eu H|intros _ H; discriminate].
    exact (IH s' Eu).
  - rewrite tm_subst_fk. f_equal. rewrite ks_fk in H.
    destruct (lk gd sd (h_fk k) syms) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert H; case_eq (ks gd sd syms [] u); [intros s' Eu H|intros _ H; discriminate].
    exact (IH s' Eu).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.


(* What the two symbol tables must satisfy for sorts to transport along T. *)
Definition TrHyp (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (S1 : list (head Ty Sym Fk Att Gen1 Sk1 Obj * (list (Ty + En) * (Ty + En))))
  (S2 : list (head Ty Sym Fk Att Gen2 Sk2 Obj * (list (Ty + En) * (Ty + En)))) : Prop :=
  (forall f, lk Gen1_eq_dec Sk1_eq_dec (h_sym f) S1 = lk Gen2_eq_dec Sk2_eq_dec (h_sym f) S2) /\
  (forall k, lk Gen1_eq_dec Sk1_eq_dec (h_fk k) S1 = lk Gen2_eq_dec Sk2_eq_dec (h_fk k) S2) /\
  (forall a, lk Gen1_eq_dec Sk1_eq_dec (h_att a) S1 = lk Gen2_eq_dec Sk2_eq_dec (h_att a) S2) /\
  (forall o ty e, lk Gen1_eq_dec Sk1_eq_dec (h_obj o ty) S1 = Some e ->
                  lk Gen2_eq_dec Sk2_eq_dec (h_obj o ty) S2 = Some e) /\
  (forall g ss r, lk Gen1_eq_dec Sk1_eq_dec (h_gen g) S1 = Some (ss, r) ->
     ss = [] /\ exists u, tf_gen_img Gen1_eq_dec T g = Some u /\
  ks Gen2_eq_dec Sk2_eq_dec S2 [] u = Some r) /\
  (forall s ss r, lk Gen1_eq_dec Sk1_eq_dec (h_sk s) S1 = Some (ss, r) ->
     ss = [] /\ exists u, tf_sk_img Sk1_eq_dec T s = Some u /\
  ks Gen2_eq_dec Sk2_eq_dec S2 [] u = Some r).

Lemma transport : forall T S1 S2, TrHyp T S1 S2 ->
  forall (t : term V Ty Sym Fk Att Gen1 Sk1 Obj) c s,
    ks Gen1_eq_dec Sk1_eq_dec S1 c t = Some s ->
    exists u, tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u /\
  ks Gen2_eq_dec Sk2_eq_dec S2 c u = Some s.
Proof.
  intros T S1 S2 H. destruct H as (Hsym & Hfk & Hatt & Hobj & Hgen & Hsk).
  intro t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros c s Hs.
  - exists (t_var x). split; [reflexivity|]. exact Hs.
  - rewrite ks_sym in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_sym f) S1) as [[ss r]|] eqn:El; [|discriminate].
    destruct (kb_args Gen1_eq_dec Sk1_eq_dec S1 c args ss) eqn:E; [|discriminate].
    assert (Ha : forall ss, kb_args Gen1_eq_dec Sk1_eq_dec S1 c args ss = true ->
       exists ys, tf_args T args = inl ys /\ kb_args Gen2_eq_dec Sk2_eq_dec S2 c ys ss = true).
    { clear E Hs El. revert IH. induction args as [|u us IHa]; intros IH ss0 Hs.
      - destruct ss0 as [|s1 ss1]; [|rewrite kb_args_nil_cons in Hs; discriminate].
        exists []. split; [reflexivity|reflexivity].
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in Hs; discriminate|].
        rewrite kb_args_cons in Hs.
        revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
        apply andb_true_iff in Hs as [H1 H2].
        destruct (IHu c s' Eu) as [w [Hw Kw]].
        destruct (IHa IHus ss1 H2) as [ys [Hys Kys]].
        exists (w :: ys). split.
        + rewrite tf_args_cons, Hw, Hys. reflexivity.
        + rewrite kb_args_cons, Kw, H1, Kys. reflexivity. }
    destruct (Ha ss E) as [ys [Hys Kys]].
    exists (t_sym f ys). split.
    + rewrite tf_apply_sym, Hys. reflexivity.
    + rewrite ks_sym, <- Hsym, El, Kys. exact Hs.
  - rewrite ks_att in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_att a) S1) as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH c s' Eu) as [w [Hw Kw]].
    exists (t_att a w). split.
    + rewrite tf_apply_att, Hw. reflexivity.
    + rewrite ks_att, <- Hatt, El, Kw. exact Hs.
  - rewrite ks_fk in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_fk k) S1) as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH c s' Eu) as [w [Hw Kw]].
    exists (t_fk k w). split.
    + rewrite tf_apply_fk, Hw. reflexivity.
    + rewrite ks_fk, <- Hfk, El, Kw. exact Hs.
  - rewrite ks_gen in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_gen g) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hgen g [] s El) as [_ [u [Hu Ku]]].
    exists u. split.
    + simpl. rewrite Hu. reflexivity.
    + apply ks_ground. exact Ku.
  - rewrite ks_sk in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_sk s0) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hsk s0 [] s El) as [_ [u [Hu Ku]]].
    exists u. split.
    + simpl. rewrite Hu. reflexivity.
    + apply ks_ground. exact Ku.
  - rewrite ks_obj in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_obj o ty) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    exists (t_obj o ty). split; [reflexivity|].
    rewrite ks_obj. rewrite (Hobj o ty _ El). reflexivity.
Qed.

(* applying T commutes with substitution *)
Lemma tf_subst : forall T S1 S2, TrHyp T S1 S2 ->
  forall (sigma : V -> term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (sigma' : V -> term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (t : term V Ty Sym Fk Att Gen1 Sk1 Obj) theta s u,
    (forall x s0, ctx_lookup V Ty En V_eq_dec x theta = Some s0 ->
       tf_apply Gen1_eq_dec Sk1_eq_dec T (sigma x) = inl (sigma' x)) ->
    ks Gen1_eq_dec Sk1_eq_dec S1 theta t = Some s ->
    tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
    tf_apply Gen1_eq_dec Sk1_eq_dec T (tm_subst sigma t) = inl (tm_subst sigma' u).
Proof.
  intros T S1 S2 H sigma sigma' t. pose proof H as H0.
  destruct H as (Hsym & Hfk & Hatt & Hobj & Hgen & Hsk).
  induction t as [x|f args IH|a u0 IH|k u0 IH|g|s0|o ty] using term_ind'; intros theta s u Hm Hs Hu.
  - simpl in Hu. injection Hu as <-. exact (Hm x s Hs).
  - rewrite tm_subst_sym. rewrite tf_apply_sym in Hu.
    destruct (tf_args T args) as [ys|e] eqn:Hys; [|discriminate].
    injection Hu as <-. rewrite tm_subst_sym, tf_apply_sym.
    rewrite ks_sym in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_sym f) S1) as [[ss r]|]; [|discriminate].
    destruct (kb_args Gen1_eq_dec Sk1_eq_dec S1 theta args ss) eqn:E; [|discriminate].
    assert (Ha : forall ss ys, kb_args Gen1_eq_dec Sk1_eq_dec S1 theta args ss = true ->
       tf_args T args = inl ys ->
       tf_args T (map (tm_subst sigma) args) = inl (map (tm_subst sigma') ys)).
    { clear E Hs Hys ys. revert IH. induction args as [|u1 us IHa]; intros IH ss0 ys Hs Hy.
      - simpl. rewrite tf_args_nil in Hy. injection Hy as <-. reflexivity.
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in Hs; discriminate|].
        rewrite kb_args_cons in Hs.
        revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 theta u1); [intros s' Eu Hs|intros _ Hs; discriminate].
        apply andb_true_iff in Hs as [H1 H2].
        rewrite tf_args_cons in Hy.
        destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u1) as [w|e] eqn:Hw; [|discriminate].
        destruct (tf_args T us) as [ys1|e] eqn:Hys1; [|discriminate].
        injection Hy as <-.
        simpl map. rewrite tf_args_cons.
        rewrite (IHu theta s' w Hm Eu ltac:(first [exact Hw | reflexivity])).
        rewrite (IHa IHus ss1 ys1 H2 ltac:(first [exact Hys1 | reflexivity])). reflexivity. }
    rewrite (Ha ss ys E Hys). reflexivity.
  - rewrite tm_subst_att. rewrite tf_apply_att in Hu.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [w|e] eqn:Hw; [|discriminate].
    injection Hu as <-. rewrite tm_subst_att, tf_apply_att.
    rewrite ks_att in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_att a) S1) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 theta u0); [intros s' Eu Hs|intros _ Hs; discriminate].
    rewrite (IH theta s' w Hm Eu ltac:(first [exact Hw | reflexivity])). reflexivity.
  - rewrite tm_subst_fk. rewrite tf_apply_fk in Hu.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [w|e] eqn:Hw; [|discriminate].
    injection Hu as <-. rewrite tm_subst_fk, tf_apply_fk.
    rewrite ks_fk in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_fk k) S1) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec S1 theta u0); [intros s' Eu Hs|intros _ Hs; discriminate].
    rewrite (IH theta s' w Hm Eu ltac:(first [exact Hw | reflexivity])). reflexivity.
  - rewrite ks_gen in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_gen g) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hgen g [] s El) as [_ [u1 [Hu1 Ku1]]].
    simpl in Hu |- *. rewrite Hu1 in Hu |- *. injection Hu as <-.
    rewrite (subst_ground _ _ _ sigma' _ _ Ku1). reflexivity.
  - rewrite ks_sk in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_sk s0) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hsk s0 [] s El) as [_ [u1 [Hu1 Ku1]]].
    simpl in Hu |- *. rewrite Hu1 in Hu |- *. injection Hu as <-.
    rewrite (subst_ground _ _ _ sigma' _ _ Ku1). reflexivity.
  - simpl in Hu |- *. injection Hu as <-. reflexivity.
Qed.


(* ------------------------------------------------------------------ *)
(* Looking things up in the symbol table of a collage.                 *)
(* ------------------------------------------------------------------ *)

Lemma lk_app : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) h
    (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))),
  lk gd sd h (l1 ++ l2) = match lk gd sd h l1 with Some e => Some e | None => lk gd sd h l2 end.
Proof.
  intros. induction l1 as [|[h' e] l1 IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec gd sd
              Obj_eq_dec h h'); [reflexivity|exact IH].
Qed.

Lemma lk_before : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) h
    (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))),
  lk gd sd h l1 = None -> lk gd sd h (l1 ++ l2) = lk gd sd h l2.
Proof. intros. rewrite lk_app, H. reflexivity. Qed.

Lemma lk_after : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) h
    (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))),
  lk gd sd h l2 = None -> lk gd sd h (l1 ++ l2) = lk gd sd h l1.
Proof. intros. rewrite lk_app, H. destruct (lk gd sd h l1); reflexivity. Qed.

Lemma lk_app_none : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) h
    (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))),
  lk gd sd h l1 = None -> lk gd sd h l2 = None -> lk gd sd h (l1 ++ l2) = None.
Proof. intros. rewrite lk_app, H. exact H0. Qed.

Lemma lk_none_map : forall {Gen Sk A : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) h
    (g : A -> head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))) (L : list A),
  (forall x, lk gd sd h [g x] = None) -> lk gd sd h (map g L) = None.
Proof.
  intros. induction L as [|a L IH]; [reflexivity|].
  change (lk gd sd h (map g (a :: L))) with (lk gd sd h ([g a] ++ map g L)).
  rewrite lk_app, (H a). exact IH.
Qed.

Lemma lk_map_sym : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) {X : Type} (G : X -> list (Ty + En) * (Ty + En))
    (L : list (Sym * X)) f,
  lk gd sd (h_sym f) (map (fun p => (h_sym (fst p), G (snd p))) L)
  = option_map G (assoc_lookup Sym_eq_dec f L).
Proof.
  intros. induction L as [|[k v] L IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (Sym_eq_dec f k); [reflexivity|exact IH].
Qed.

Lemma lk_map_fk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) {X : Type} (G : X -> list (Ty + En) * (Ty + En))
    (L : list (Fk * X)) f,
  lk gd sd (h_fk f) (map (fun p => (h_fk (fst p), G (snd p))) L)
  = option_map G (assoc_lookup Fk_eq_dec f L).
Proof.
  intros. induction L as [|[k v] L IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (Fk_eq_dec f k); [reflexivity|exact IH].
Qed.

Lemma lk_map_att : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) {X : Type} (G : X -> list (Ty + En) * (Ty + En))
    (L : list (Att * X)) f,
  lk gd sd (h_att f) (map (fun p => (h_att (fst p), G (snd p))) L)
  = option_map G (assoc_lookup Att_eq_dec f L).
Proof.
  intros. induction L as [|[k v] L IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (Att_eq_dec f k); [reflexivity|exact IH].
Qed.

Lemma lk_map_gen : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) {X : Type} (G : X -> list (Ty + En) * (Ty + En))
    (L : list (Gen * X)) f,
  lk gd sd (h_gen f) (map (fun p => (h_gen (fst p), G (snd p))) L)
  = option_map G (assoc_lookup gd f L).
Proof.
  intros. induction L as [|[k v] L IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (gd f k); [reflexivity|exact IH].
Qed.

Lemma lk_map_sk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) {X : Type} (G : X -> list (Ty + En) * (Ty + En))
    (L : list (Sk * X)) f,
  lk gd sd (h_sk f) (map (fun p => (h_sk (fst p), G (snd p))) L)
  = option_map G (assoc_lookup sd f L).
Proof.
  intros. induction L as [|[k v] L IH]; [reflexivity|].
  unfold lk in *. simpl.
  destruct (sd f k); [reflexivity|exact IH].
Qed.

Ltac lk_none :=
  unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries, kb_gen_entries, kb_sk_entries;
  repeat first [ apply lk_app_none | (apply lk_none_map; intros; reflexivity) ].

Lemma lk_syms_sym : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) f,
  lk gd sd (h_sym f) (kb_syms_of C) =
  option_map (fun v : list Ty * Ty => (map inl (fst v), inl (snd v)))
             (assoc_lookup Sym_eq_dec f (sig_syms (col_sig C))).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_before by lk_none.
  rewrite lk_after by lk_none.
  exact (lk_map_sym gd sd (fun v : list Ty * Ty => (map inl (fst v), inl (snd v))) _ f).
Qed.

Lemma lk_syms_fk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) k,
  lk gd sd (h_fk k) (kb_syms_of C) =
  option_map (fun v : En * En => ([inr (fst v)], inr (snd v)))
             (assoc_lookup Fk_eq_dec k (col_fks C)).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_after by lk_none.
  exact (lk_map_fk gd sd (fun v : En * En => ([inr (fst v)], inr (snd v))) _ k).
Qed.

Lemma lk_syms_att : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) a,
  lk gd sd (h_att a) (kb_syms_of C) =
  option_map (fun v : En * Ty => ([inr (fst v)], inl (snd v)))
             (assoc_lookup Att_eq_dec a (col_atts C)).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_after by lk_none.
  exact (lk_map_att gd sd (fun v : En * Ty => ([inr (fst v)], inl (snd v))) _ a).
Qed.

Lemma lk_syms_gen : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) g,
  lk gd sd (h_gen g) (kb_syms_of C) =
  option_map (fun v : En => ([], inr v)) (assoc_lookup gd g (col_gens C)).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_after by lk_none.
  exact (lk_map_gen gd sd (fun v : En => ([], inr v)) _ g).
Qed.

Lemma lk_syms_sk : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) s,
  lk gd sd (h_sk s) (kb_syms_of C) =
  option_map (fun v : Ty => ([], inl v)) (assoc_lookup sd s (col_sks C)).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  rewrite lk_before by lk_none.
  exact (lk_map_sk gd sd (fun v : Ty => ([], inl v)) _ s).
Qed.

(* external values *)
Definition objg {Gen Sk : Type} (p : Obj * Ty)
  : head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)) :=
  (h_obj (fst p) (snd p), ([], inl (snd p))).

Lemma lk_map_obj : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (L : list (Obj * Ty)) o ty e,
  lk gd sd (h_obj o ty) (map (@objg Gen Sk) L) = Some e -> In (o, ty) L /\ e = ([], inl ty).
Proof.
  intros Gen Sk gd sd L o ty e. induction L as [|[o' ty'] L IH]; intro H; [discriminate|].
  unfold lk in H. simpl in H.
  destruct (Ty_eq_dec ty ty') as [->|n].
  - destruct (Obj_eq_dec o o') as [->|n].
    + injection H as <-. split; [left; reflexivity|reflexivity].
    + destruct (IH H) as [H1 H2]. split; [right; exact H1|exact H2].
  - destruct (IH H) as [H1 H2]. split; [right; exact H1|exact H2].
Qed.

Lemma lk_map_obj_in : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (L : list (Obj * Ty)) o ty,
  In (o, ty) L -> lk gd sd (h_obj o ty) (map (@objg Gen Sk) L) = Some ([], inl ty).
Proof.
  intros Gen Sk gd sd L o ty. induction L as [|[o' ty'] L IH]; intro H; [destruct H|].
  unfold lk. simpl.
  destruct (Ty_eq_dec ty ty') as [->|n].
  - destruct (Obj_eq_dec o o') as [->|n].
    + reflexivity.
    + destruct H as [H|H]; [inversion H; congruence|exact (IH H)].
  - destruct H as [H|H]; [inversion H; congruence|exact (IH H)].
Qed.

Definition objs_of {Gen Sk : Type} (C : collage V Ty En Sym Fk Att Gen Sk Obj) : list (Obj * Ty) :=
  flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e)) (col_eqs C).

Lemma lk_syms_obj : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) (C : collage V Ty En Sym Fk Att Gen Sk Obj) o ty,
  lk gd sd (h_obj o ty) (kb_syms_of C) = lk gd sd (h_obj o ty) (map (@objg Gen Sk) (objs_of C)).
Proof.
  intros. unfold kb_syms_of.
  rewrite lk_after by lk_none.
  reflexivity.
Qed.

(* maps_to and assoc_lookup *)
Lemma maps_to_assoc : forall {K X : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v, maps_to l k v -> assoc_lookup kd k l = Some v.
Proof.
  intros K X kd l k v [l1 [l2 [-> Hn]]].
  induction l1 as [|[k' v'] l1 IH]; simpl.
  - destruct (kd k k) as [_|n]; [reflexivity|contradiction].
  - destruct (kd k k') as [e|n].
    + subst. exfalso. apply (Hn v'). left. reflexivity.
    + apply IH. intros v0 Hin. apply (Hn v0). right. exact Hin.
Qed.

Lemma assoc_maps_to : forall {K X : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v, assoc_lookup kd k l = Some v -> maps_to l k v.
Proof.
  intros K X kd l k v. induction l as [|[k' v'] l IH]; intro H; [discriminate|].
  simpl in H. destruct (kd k k') as [->|n].
  - injection H as ->. exists [], l. split; [reflexivity|intros v0 []].
  - destruct (IH H) as [l1 [l2 [E Hn]]].
    exists ((k', v') :: l1), l2. split.
    + simpl. rewrite E. reflexivity.
    + intros v0 [Hv|Hv]; [injection Hv as H1 H2; symmetry in H1; contradiction|exact (Hn v0 Hv)].
Qed.


(* ------------------------------------------------------------------ *)
(* Provable terms are well sorted.                                     *)
(* ------------------------------------------------------------------ *)

Lemma prov_ws : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y})
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) c t t',
  provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec gd sd Obj_eq_dec En_eq_dec th c t t' ->
  exists s, ks gd sd (kb_syms th) c t = Some s /\ ks gd sd (kb_syms th) c t' = Some s.
Proof.
  intros Gen Sk gd sd th c t t' H. revert c t t' H.
  refine (proj1 (provable_comb V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec gd sd Obj_eq_dec En_eq_dec th
    (fun c t t' _ => exists s, ks gd sd (kb_syms th) c t = Some s /\ ks gd sd (kb_syms th) c t' = Some s)
    (fun _ _ _ _ => True) _ _ _ _ _ _ _ _ _ _)).
  - intros c t s c0 e. exists s. split; exact e.
  - intros c t t' p [s [h1 h2]]. exists s. split; assumption.
  - intros c t t' t'' p [s [h1 h2]] p0 [s2 [h3 h4]]. exists s. split; [exact h1|].
    rewrite h2 in h3. injection h3 as <-. exact h4.
  - intros c l r s i c0 e e0. exists s. split; assumption.
  - intros c f ts us s c0 p _ e e0. exists s. split; assumption.
  - intros c a u u' s p _ e e0. exists s. split; assumption.
  - intros c a u u' s p _ e e0. exists s. split; assumption.
  - intros gamma theta t t' sigma p [s [h1 h2]] c0 hm. exists s. split.
    + apply (ks_subst gd sd _ sigma t theta gamma s); [|exact h1].
      intros x s0 Hx. apply hm. exact Hx.
    + apply (ks_subst gd sd _ sigma t' theta gamma s); [|exact h2].
      intros x s0 Hx. apply hm. exact Hx.
  - intros. exact I.
  - intros. exact I.
Qed.

(* external values of a well-sorted term have symbol-table entries *)
Lemma ks_objs_in : forall {Gen Sk : Type} (gd : forall x y : Gen, {x = y} + {x <> y})
    (sd : forall x y : Sk, {x = y} + {x <> y}) syms
    (t : term V Ty Sym Fk Att Gen Sk Obj) c s,
  ks gd sd syms c t = Some s ->
  forall o ty, In (o, ty) (term_objs t) -> exists e, lk gd sd (h_obj o ty) syms = Some e.
Proof.
  intros Gen Sk gd sd syms t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros c s H o0 ty0 Hin.
  - destruct Hin.
  - rewrite ks_sym in H.
    destruct (lk gd sd (h_sym f) syms) as [[ss r]|]; [|discriminate].
    destruct (kb_args gd sd syms c args ss) eqn:E; [|discriminate].
    clear H. revert ss E Hin. induction args as [|u us IHa]; intros ss E Hin.
    + destruct Hin.
    + inversion IH as [|? ? IHu IHus]; subst.
      destruct ss as [|s1 ss1]; [rewrite kb_args_cons_nil in E; discriminate|].
      rewrite kb_args_cons in E.
      revert E; case_eq (ks gd sd syms c u); [intros s' Eu E|intros _ E; discriminate].
      apply andb_true_iff in E as [E1 E2].
      simpl in Hin. apply in_app_iff in Hin as [Hin|Hin].
      * exact (IHu c s' Eu o0 ty0 Hin).
      * exact (IHa IHus ss1 E2 Hin).
  - rewrite ks_att in H.
    destruct (lk gd sd (h_att a) syms) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert H; case_eq (ks gd sd syms c u); [intros s' Eu H|intros _ H; discriminate].
    exact (IH c s' Eu o0 ty0 Hin).
  - rewrite ks_fk in H.
    destruct (lk gd sd (h_fk k) syms) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert H; case_eq (ks gd sd syms c u); [intros s' Eu H|intros _ H; discriminate].
    exact (IH c s' Eu o0 ty0 Hin).
  - destruct Hin.
  - destruct Hin.
  - simpl in Hin. destruct Hin as [Hin|[]]. injection Hin as <- <-.
    rewrite ks_obj in H.
    destruct (lk gd sd (h_obj o ty) syms) as [e|] eqn:El; [exists e; reflexivity|discriminate].
Qed.

(* applying a transform keeps the external values *)
Lemma tf_objs : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (t : term V Ty Sym Fk Att Gen1 Sk1 Obj) u,
  tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
  forall o ty, In (o, ty) (term_objs t) -> In (o, ty) (term_objs u).
Proof.
  intros T t.
  induction t as [x|f args IH|a u0 IH|k u0 IH|g|s0|o ty] using term_ind'; intros u H o0 ty0 Hin.
  - destruct Hin.
  - rewrite tf_apply_sym in H.
    destruct (tf_args T args) as [ys|] eqn:E; [|discriminate].
    injection H as <-. simpl.
    revert ys E Hin. induction args as [|a us IHa]; intros ys E Hin.
    + destruct Hin.
    + inversion IH as [|? ? IHu IHus]; subst.
      rewrite tf_args_cons in E.
      destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T a) as [w|] eqn:Ew; [|discriminate].
      destruct (tf_args T us) as [ys'|] eqn:Eys; [|discriminate].
      injection E as <-. simpl in Hin |- *.
      apply in_app_iff in Hin as [Hin|Hin]; apply in_app_iff.
      * left. exact (IHu w eq_refl o0 ty0 Hin).
      * right. exact (IHa IHus ys' eq_refl Hin).
  - rewrite tf_apply_att in H.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [b|] eqn:E; [|discriminate].
    injection H as <-. exact (IH b eq_refl o0 ty0 Hin).
  - rewrite tf_apply_fk in H.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [b|] eqn:E; [|discriminate].
    injection H as <-. exact (IH b eq_refl o0 ty0 Hin).
  - destruct Hin.
  - destruct Hin.
  - simpl in H. injection H as <-. exact Hin.
Qed.



Lemma flat_map_map_objs : forall {Fk0 Att0 Gen Sk Fk0' Att0' Gen' Sk' : Type}
    (args : list (term V Ty Sym Fk0 Att0 Gen Sk Obj))
    (lift : term V Ty Sym Fk0 Att0 Gen Sk Obj -> term V Ty Sym Fk0' Att0' Gen' Sk' Obj),
  Forall (fun t => term_objs (lift t) = term_objs t) args ->
  flat_map term_objs (map lift args) = flat_map term_objs args.
Proof.
  intros Fk0 Att0 Gen Sk Fk0' Att0' Gen' Sk' args lift H. induction H; [reflexivity|].
  simpl. rewrite H, IHForall. reflexivity.
Qed.

Lemma objs_sch_lift : forall (G S : Type) (t : base_schema.sch_term V Ty Sym Fk Att Obj),
  term_objs (@col_sch_lift V Ty Sym Fk Att G S Obj t) = term_objs t.
Proof.
  intros G S t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; simpl.
  - reflexivity.
  - apply (flat_map_map_objs args (@col_sch_lift V Ty Sym Fk Att G S Obj) IH).
  - exact IH.
  - exact IH.
  - destruct g.
  - destruct s0.
  - reflexivity.
Qed.

Lemma objs_ts_lift : forall (G S : Type) (t : base_typeside.ts_term V Ty Sym Obj),
  term_objs (@col_ts_lift V Ty Sym Fk Att G S Obj t) = term_objs t.
Proof.
  intros G S t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; simpl.
  - reflexivity.
  - apply (flat_map_map_objs args (@col_ts_lift V Ty Sym Fk Att G S Obj) IH).
  - destruct a.
  - destruct k.
  - destruct g.
  - destruct s0.
  - reflexivity.
Qed.


Lemma tf_args_lifted : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) {A : Type}
    (args : list A)
    (l1 : A -> term V Ty Sym Fk Att Gen1 Sk1 Obj) (l2 : A -> term V Ty Sym Fk Att Gen2 Sk2 Obj),
  (forall a, In a args -> tf_apply Gen1_eq_dec Sk1_eq_dec T (l1 a) = inl (l2 a)) ->
  tf_args T (map l1 args) = inl (map l2 args).
Proof.
  intros T A args l1 l2 H. induction args as [|a args IH]; [reflexivity|].
  simpl map. rewrite tf_args_cons, (H a (or_introl eq_refl)).
  rewrite (IH (fun b Hb => H b (or_intror Hb))). reflexivity.
Qed.

Lemma tf_sch_lift : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (t : base_schema.sch_term V Ty Sym Fk Att Obj),
  tf_apply Gen1_eq_dec Sk1_eq_dec T (@col_sch_lift V Ty Sym Fk Att Gen1 Sk1 Obj t)
  = inl (@col_sch_lift V Ty Sym Fk Att Gen2 Sk2 Obj t).
Proof.
  intros T t. induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'.
  - reflexivity.
  - cbn [col_sch_lift]. rewrite tf_apply_sym.
    pose proof (tf_args_lifted T args (@col_sch_lift V Ty Sym Fk Att Gen1 Sk1 Obj)
      (@col_sch_lift V Ty Sym Fk Att Gen2 Sk2 Obj) (fun a Ha => proj1 (Forall_forall _ _) IH a Ha)) as Hy.
    exact (f_equal (fun r => match r with inl ys => inl (t_sym f ys) | inr e => inr e end) Hy).
  - cbn [col_sch_lift]. rewrite tf_apply_att, IH. reflexivity.
  - cbn [col_sch_lift]. rewrite tf_apply_fk, IH. reflexivity.
  - destruct g.
  - destruct s0.
  - reflexivity.
Qed.

Lemma tf_ts_lift : forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (t : base_typeside.ts_term V Ty Sym Obj),
  tf_apply Gen1_eq_dec Sk1_eq_dec T (@col_ts_lift V Ty Sym Fk Att Gen1 Sk1 Obj t)
  = inl (@col_ts_lift V Ty Sym Fk Att Gen2 Sk2 Obj t).
Proof.
  intros T t. induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'.
  - reflexivity.
  - cbn [col_ts_lift]. rewrite tf_apply_sym.
    pose proof (tf_args_lifted T args (@col_ts_lift V Ty Sym Fk Att Gen1 Sk1 Obj)
      (@col_ts_lift V Ty Sym Fk Att Gen2 Sk2 Obj) (fun a Ha => proj1 (Forall_forall _ _) IH a Ha)) as Hy.
    exact (f_equal (fun r => match r with inl ys => inl (t_sym f ys) | inr e => inr e end) Hy).
  - destruct a.
  - destruct k.
  - destruct g.
  - destruct s0.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* A valid transform over one schema satisfies the transport           *)
(* hypotheses between the two collage symbol tables.                   *)
(* ------------------------------------------------------------------ *)

Section Valid.

Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
Variable hsch : inst_sch (tf_src T) = inst_sch (tf_dst T).
Variable hval : ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
   Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec T.

Let Cd := inst_collage (tf_src T).
Let Ci := inst_collage (tf_dst T).

Lemma valid_sig : col_sig Cd = col_sig Ci.
Proof. subst Cd Ci. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.
Lemma valid_fks : col_fks Cd = col_fks Ci.
Proof. subst Cd Ci. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.
Lemma valid_atts : col_atts Cd = col_atts Ci.
Proof. subst Cd Ci. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.
Lemma valid_ens : col_ens Cd = col_ens Ci.
Proof. subst Cd Ci. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.

Lemma valid_objs : forall o ty, In (o, ty) (objs_of Cd) -> In (o, ty) (objs_of Ci).
Proof.
  intros o ty Hin. unfold objs_of in Hin |- *.
  apply in_flat_map in Hin as [e [He Hy]].
  subst Cd. unfold inst_collage in He. simpl in He.
  apply in_app_iff in He as [He|He].
  - apply in_app_iff in He as [He|He]; apply in_map_iff in He as [se [<- Hse]].
    + apply in_flat_map. exists (sch_eq_to_col se). split.
      * subst Ci. unfold inst_collage. simpl. rewrite <- hsch. apply in_app_iff. left.
        apply in_app_iff. left.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_sch_lift in Hy |- *. exact Hy.
    + apply in_flat_map. exists (ts_eq_to_col se). split.
      * subst Ci. unfold inst_collage. simpl. rewrite <- hsch. apply in_app_iff. left.
        apply in_app_iff. right.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_ts_lift in Hy |- *. exact Hy.
  - apply in_map_iff in He as [ie [<- Hie]].
    destruct hval as (_ & _ & Hq).
    destruct (Hq ie Hie) as [l [r [[Hl Hr] Hp]]].
    destruct (prov_ws Gen2_eq_dec Sk2_eq_dec _ _ _ _ Hp) as [s [Hsl Hsr]].
    simpl in Hy. apply in_app_iff in Hy as [Hy|Hy].
    + pose proof (tf_objs T _ l Hl o ty Hy) as Hy'.
      destruct (ks_objs_in Gen2_eq_dec Sk2_eq_dec _ l _ s Hsl o ty Hy') as [e El].
      assert (El' : lk Gen2_eq_dec Sk2_eq_dec (h_obj o ty) (kb_syms_of Ci) = Some e) by exact El.
      rewrite lk_syms_obj in El'.
      destruct (lk_map_obj _ _ _ _ _ _ El') as [Hin _]. exact Hin.
    + pose proof (tf_objs T _ r Hr o ty Hy) as Hy'.
      destruct (ks_objs_in Gen2_eq_dec Sk2_eq_dec _ r _ s Hsr o ty Hy') as [e El].
      assert (El' : lk Gen2_eq_dec Sk2_eq_dec (h_obj o ty) (kb_syms_of Ci) = Some e) by exact El.
      rewrite lk_syms_obj in El'.
      destruct (lk_map_obj _ _ _ _ _ _ El') as [Hin _]. exact Hin.
Qed.

Lemma valid_trhyp : TrHyp T (kb_syms_of Cd) (kb_syms_of Ci).
Proof.
  destruct hval as (Hg & Hs & Hq).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intro f. rewrite lk_syms_sym, lk_syms_sym, valid_sig. reflexivity.
  - intro k. rewrite lk_syms_fk, lk_syms_fk, valid_fks. reflexivity.
  - intro a. rewrite lk_syms_att, lk_syms_att, valid_atts. reflexivity.
  - intros o ty e El. rewrite lk_syms_obj in El.
    destruct (lk_map_obj _ _ _ _ _ _ El) as [Hin ->].
    rewrite lk_syms_obj. apply lk_map_obj_in. apply valid_objs. exact Hin.
  - intros g0 ss r El. rewrite lk_syms_gen in El.
    destruct (assoc_lookup Gen1_eq_dec g0 (col_gens Cd)) as [en|] eqn:E; [|discriminate].
    simpl in El. injection El as <- <-.
    change (assoc_lookup Gen1_eq_dec g0 (inst_gens (tf_src T)) = Some en) in E.
    destruct (Hg g0 en (assoc_maps_to _ _ _ _ E)) as [u [Hu Ku]].
    split; [reflexivity|]. exists u. split; [exact Hu|exact Ku].
  - intros g0 ss r El. rewrite lk_syms_sk in El.
    destruct (assoc_lookup Sk1_eq_dec g0 (col_sks Cd)) as [en|] eqn:E; [|discriminate].
    simpl in El. injection El as <- <-.
    change (assoc_lookup Sk1_eq_dec g0 (inst_sks (tf_src T)) = Some en) in E.
    destruct (Hs g0 en (assoc_maps_to _ _ _ _ E)) as [u [Hu Ku]].
    split; [reflexivity|]. exists u. split; [exact Hu|exact Ku].
Qed.

Lemma valid_sch_in : forall se, In se (base_schema.sch_eqs (inst_sch (tf_src T))) ->
  In (@sch_eq_to_col V Ty En Sym Fk Att Gen2 Sk2 Obj se) (col_eqs Ci).
Proof.
  intros se H. subst Ci. unfold inst_collage. simpl. rewrite <- hsch.
  apply in_app_iff. left. apply in_app_iff. left. apply in_map_iff.
  exists se. split; [reflexivity|exact H].
Qed.

Lemma valid_ts_in : forall se, In se (base_typeside.ts_eqs (base_schema.sch_ts (inst_sch (tf_src T)))) ->
  In (@ts_eq_to_col V Ty En Sym Fk Att Gen2 Sk2 Obj se) (col_eqs Ci).
Proof.
  intros se H. subst Ci. unfold inst_collage. simpl. rewrite <- hsch.
  apply in_app_iff. left. apply in_app_iff. right. apply in_map_iff.
  exists se. split; [reflexivity|exact H].
Qed.

Lemma valid_tys : kb_tys (col_theory Cd) = kb_tys (col_theory Ci).
Proof.
  change (kb_tys_of Cd = kb_tys_of Ci). unfold kb_tys_of.
  rewrite valid_sig, valid_ens. reflexivity.
Qed.

Lemma valid_decl : forall c, ctx_declared (col_theory Cd) c -> ctx_declared (col_theory Ci) c.
Proof.
  intros c H x s Hin. rewrite <- valid_tys. exact (H x s Hin).
Qed.

Local Abbreviation th1 := (col_theory Cd).
Local Abbreviation th2 := (col_theory Ci).
Local Abbreviation prv1 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
   Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
Local Abbreviation prv2 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
   Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
Local Abbreviation pra2 := (provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
   Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).

Lemma main_cong : forall c t t' (p : prv1 th1 c t t') u u',
  tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
  tf_apply Gen1_eq_dec Sk1_eq_dec T t' = inl u' ->
  prv2 th2 c u u'.
Proof.
  pose proof valid_trhyp as HT.
  intros c t t' p. revert c t t' p.
  refine (proj1 (provable_comb V Ty En Sym Fk Att Gen1 Sk1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec th1
    (fun c t t' _ => forall u u', tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
        tf_apply Gen1_eq_dec Sk1_eq_dec T t' = inl u' -> prv2 th2 c u u')
    (fun c ts us _ => forall ys ys', tf_args T ts = inl ys -> tf_args T us = inl ys' ->
        pra2 th2 c ys ys') _ _ _ _ _ _ _ _ _ _)).
  - (* refl *)
    intros c t s c0 e u u' H1 H2.
    destruct (transport T _ _ HT t c s e) as [w [Hw Kw]].
    rewrite Hw in H1, H2. injection H1 as H1. injection H2 as H2. subst u u'.
    eapply pv_refl; [apply valid_decl; exact c0|exact Kw].
  - intros c t t' p IH u u' H1 H2. apply pv_symm. exact (IH u' u H2 H1).
  - intros c t t' t'' p IH1 p0 IH2 u u'' H1 H3.
    destruct (prov_ws Gen1_eq_dec Sk1_eq_dec _ _ _ _ p) as [s [_ Hs]].
    destruct (transport T _ _ HT t' c s Hs) as [w [Hw _]].
    eapply pv_trans; [exact (IH1 u w H1 Hw)|exact (IH2 w u'' Hw H3)].
  - (* ax *)
    intros c l r s i c0 e e0 u u' H1 H2.
    destruct (transport T _ _ HT l c s e) as [wl [Hwl Kwl]].
    destruct (transport T _ _ HT r c s e0) as [wr [Hwr Kwr]].
    rewrite Hwl in H1. rewrite Hwr in H2. injection H1 as H1. injection H2 as H2. subst wl wr.
    change (In (c, l, r) (map col_eq_to_kb (col_eqs Cd))) in i.
    apply in_map_iff in i as [ce [Hce Hin]].
    assert (Hin' : In ce ((map sch_eq_to_col (base_schema.sch_eqs (inst_sch (tf_src T)))
        ++ map ts_eq_to_col (base_typeside.ts_eqs (base_schema.sch_ts (inst_sch (tf_src T)))))
        ++ map inst_eq_to_col (inst_eqs (tf_src T)))) by exact Hin.
    apply in_app_iff in Hin' as [Hin'|Hin'].
    + apply in_app_iff in Hin' as [Hin'|Hin'];
        apply in_map_iff in Hin' as [se [<- Hse]]; simpl in Hce; inversion Hce; subst.
      * rewrite tf_sch_lift in Hwl. injection Hwl as Eu. subst u.
        rewrite tf_sch_lift in Hwr. injection Hwr as Eu. subst u'.
        eapply pv_ax; [|apply valid_decl; exact c0|exact Kwl|exact Kwr].
        exact (in_map col_eq_to_kb _ _ (valid_sch_in se Hse)).
      * rewrite tf_ts_lift in Hwl. injection Hwl as Eu. subst u.
        rewrite tf_ts_lift in Hwr. injection Hwr as Eu. subst u'.
        eapply pv_ax; [|apply valid_decl; exact c0|exact Kwl|exact Kwr].
        exact (in_map col_eq_to_kb _ _ (valid_ts_in se Hse)).
    + apply in_map_iff in Hin' as [ie [<- Hie]]. simpl in Hce. inversion Hce; subst.
      destruct hval as (_ & _ & Hq).
      destruct (Hq ie Hie) as [l' [r' [[Hl Hr] Hp]]].
      change (tf_apply Gen1_eq_dec Sk1_eq_dec T (ieq_lhs ie) = inl l') in Hl.
      change (tf_apply Gen1_eq_dec Sk1_eq_dec T (ieq_rhs ie) = inl r') in Hr.
      rewrite Hl in Hwl. injection Hwl as Eu. subst u.
      rewrite Hr in Hwr. injection Hwr as Eu. subst u'.
      exact Hp.
  - (* sym *)
    intros c f ts us s c0 p IHp e e0 u u' H1 H2.
    destruct (transport T _ _ HT (t_sym f ts) c s e) as [wl [Hwl Kwl]].
    destruct (transport T _ _ HT (t_sym f us) c s e0) as [wr [Hwr Kwr]].
    rewrite Hwl in H1. rewrite Hwr in H2. injection H1 as H1. injection H2 as H2. subst wl wr.
    rewrite tf_apply_sym in Hwl, Hwr.
    destruct (tf_args T ts) as [ys|] eqn:Ey; [|discriminate].
    destruct (tf_args T us) as [ys'|] eqn:Ey'; [|discriminate].
    injection Hwl as Hwl. injection Hwr as Hwr. subst u u'.
    eapply pv_sym; [apply valid_decl; exact c0|exact (IHp ys ys' eq_refl eq_refl)|exact Kwl|exact Kwr].
  - (* att *)
    intros c a u1 u1' s p IH e e0 u u' H1 H2.
    destruct (transport T _ _ HT (t_att a u1) c s e) as [wl [Hwl Kwl]].
    destruct (transport T _ _ HT (t_att a u1') c s e0) as [wr [Hwr Kwr]].
    rewrite Hwl in H1. rewrite Hwr in H2. injection H1 as H1. injection H2 as H2. subst wl wr.
    rewrite tf_apply_att in Hwl, Hwr.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u1) as [b|] eqn:Eb; [|discriminate].
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u1') as [b'|] eqn:Eb'; [|discriminate].
    injection Hwl as Hwl. injection Hwr as Hwr. subst u u'.
    eapply pv_att; [exact (IH b b' eq_refl eq_refl)|exact Kwl|exact Kwr].
  - (* fk *)
    intros c a u1 u1' s p IH e e0 u u' H1 H2.
    destruct (transport T _ _ HT (t_fk a u1) c s e) as [wl [Hwl Kwl]].
    destruct (transport T _ _ HT (t_fk a u1') c s e0) as [wr [Hwr Kwr]].
    rewrite Hwl in H1. rewrite Hwr in H2. injection H1 as H1. injection H2 as H2. subst wl wr.
    rewrite tf_apply_fk in Hwl, Hwr.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u1) as [b|] eqn:Eb; [|discriminate].
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u1') as [b'|] eqn:Eb'; [|discriminate].
    injection Hwl as Hwl. injection Hwr as Hwr. subst u u'.
    eapply pv_fk; [exact (IH b b' eq_refl eq_refl)|exact Kwl|exact Kwr].
  - (* subst *)
    intros gamma theta t t' sigma p IH c0 hm u u' H1 H2.
    destruct (prov_ws Gen1_eq_dec Sk1_eq_dec _ _ _ _ p) as [s [Hs Hs']].
    destruct (transport T _ _ HT t theta s Hs) as [a [Ha Ka]].
    destruct (transport T _ _ HT t' theta s Hs') as [a' [Ha' Ka']].
    set (sigma' := fun x => match tf_apply Gen1_eq_dec Sk1_eq_dec T (sigma x) with
                            | inl w => w | inr _ => t_var x end).
    assert (Hsig : forall x s0, ctx_lookup V Ty En V_eq_dec x theta = Some s0 ->
       tf_apply Gen1_eq_dec Sk1_eq_dec T (sigma x) = inl (sigma' x) /\
       ks Gen2_eq_dec Sk2_eq_dec (kb_syms_of Ci) gamma (sigma' x) = Some s0).
    { intros x s0 Hx.
      destruct (transport T _ _ HT (sigma x) gamma s0 (hm x s0 Hx)) as [w [Hw Kw]].
      unfold sigma'. rewrite Hw. split; [reflexivity|exact Kw]. }
    rewrite (tf_subst T _ _ HT sigma sigma' t theta s a (fun x s0 Hx => proj1 (Hsig x s0 Hx)) Hs Ha) in H1.
    rewrite (tf_subst T _ _ HT sigma sigma' t' theta s a' (fun x s0 Hx => proj1 (Hsig x s0 Hx)) Hs' Ha') in H2.
    injection H1 as H1. injection H2 as H2. subst u u'.
    eapply pv_subst; [exact (IH a a' Ha Ha')|apply valid_decl; exact c0|].
    intros x s0 Hx. exact (proj2 (Hsig x s0 Hx)).
  - (* nil *)
    intros c ys ys' H1 H2. rewrite tf_args_nil in H1, H2.
    injection H1 as <-. injection H2 as <-. apply pa_nil.
  - (* cons *)
    intros c t u ts us p IHp pa IHpa ys ys' H1 H2.
    rewrite tf_args_cons in H1, H2.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T t) as [y|] eqn:Ey; [|discriminate].
    destruct (tf_args T ts) as [zs|] eqn:Ez; [|discriminate].
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u) as [y'|] eqn:Ey'; [|discriminate].
    destruct (tf_args T us) as [zs'|] eqn:Ez'; [|discriminate].
    injection H1 as <-. injection H2 as <-.
    apply pa_cons; [exact (IHp y y' eq_refl eq_refl)|exact (IHpa zs zs' eq_refl eq_refl)].
Qed.

Lemma cong_final : forall t t',
  prv1 th1 [] t t' ->
  exists u u', tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u /\
               tf_apply Gen1_eq_dec Sk1_eq_dec T t' = inl u' /\ prv2 th2 [] u u'.
Proof.
  intros t t' p.
  destruct (prov_ws Gen1_eq_dec Sk1_eq_dec _ _ _ _ p) as [s [Hs Hs']].
  destruct (transport T _ _ valid_trhyp t [] s Hs) as [u [Hu _]].
  destruct (transport T _ _ valid_trhyp t' [] s Hs') as [u' [Hu' _]].
  exists u, u'. split; [exact Hu|]. split; [exact Hu'|].
  exact (main_cong [] t t' p u u' Hu Hu').
Qed.

End Valid.


(* ------------------------------------------------------------------ *)
(* Claim 2: two valid transforms agreeing on generators and nulls.     *)
(* ------------------------------------------------------------------ *)

Lemma same_main : forall (T1 T2 : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
  tf_src T1 = tf_src T2 -> tf_dst T1 = tf_dst T2 ->
  inst_sch (tf_src T1) = inst_sch (tf_dst T1) ->
  ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec T1 ->
  ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec T2 ->
  ptc_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec T1 T2 ->
  forall (t : term V Ty Sym Fk Att Gen1 Sk1 Obj) s,
    ks Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] t = Some s ->
    exists u1 u2, tf_apply Gen1_eq_dec Sk1_eq_dec T1 t = inl u1 /\
                  tf_apply Gen1_eq_dec Sk1_eq_dec T2 t = inl u2 /\
                  provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
                    (col_theory (inst_collage (tf_dst T1))) [] u1 u2.
Proof.
  intros T1 T2 hsrc hdst hsch hv1 hv2 hsame.
  assert (hsch2 : inst_sch (tf_src T2) = inst_sch (tf_dst T2)) by (rewrite <- hsrc, <- hdst; exact hsch).
  pose proof (valid_trhyp T1 hsch hv1) as HT1.
  pose proof (valid_trhyp T2 hsch2 hv2) as HT2.
  rewrite <- hsrc, <- hdst in HT2.
  assert (Hsorts : forall t s, ks Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] t = Some s ->
    exists w1 w2, tf_apply Gen1_eq_dec Sk1_eq_dec T1 t = inl w1 /\
      ks Gen2_eq_dec Sk2_eq_dec (kb_syms_of (inst_collage (tf_dst T1))) [] w1 = Some s /\
      tf_apply Gen1_eq_dec Sk1_eq_dec T2 t = inl w2 /\
      ks Gen2_eq_dec Sk2_eq_dec (kb_syms_of (inst_collage (tf_dst T1))) [] w2 = Some s).
  { intros t s Hs.
    destruct (transport T1 _ _ HT1 t [] s Hs) as [w1 [Hw1 K1]].
    destruct (transport T2 _ _ HT2 t [] s Hs) as [w2 [Hw2 K2]].
    exists w1, w2. exact (conj Hw1 (conj K1 (conj Hw2 K2))). }
  assert (Hdecl : ctx_declared (col_theory (inst_collage (tf_dst T1))) []).
  { intros x s0 Hin. destruct Hin. }
  intro t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using term_ind'; intros s Hs.
  - rewrite ks_var in Hs. simpl in Hs. discriminate.
  - destruct (Hsorts _ _ Hs) as [w1 [w2 [Hw1 [K1 [Hw2 K2]]]]].
    rewrite ks_sym in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_sym f) (kb_syms_of (inst_collage (tf_src T1)))) as [[ss r]|]; [|discriminate].
    destruct (kb_args Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] args ss) eqn:E; [|discriminate].
    assert (Ha : forall ss, kb_args Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] args ss = true ->
      exists ys1 ys2, tf_args T1 args = inl ys1 /\ tf_args T2 args = inl ys2 /\
        provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
          Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (col_theory (inst_collage (tf_dst T1))) [] ys1 ys2).
    { clear E Hs Hw1 Hw2 K1 K2. revert IH. induction args as [|u us IHa]; intros IH ss0 Hs.
      - destruct ss0 as [|s1 ss1]; [|rewrite kb_args_nil_cons in Hs; discriminate].
        exists [], []. refine (conj _ (conj _ _)); [reflexivity|reflexivity|apply pa_nil].
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in Hs; discriminate|].
        rewrite kb_args_cons in Hs.
        revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] u);
          [intros s' Eu Hs|intros _ Hs; discriminate].
        apply andb_true_iff in Hs as [H1 H2].
        destruct (IHu s' Eu) as [y1 [y2 [Hy1 [Hy2 Hyp]]]].
        destruct (IHa IHus ss1 H2) as [ys1 [ys2 [Hs1 [Hs2 Hsp]]]].
        exists (y1 :: ys1), (y2 :: ys2). refine (conj _ (conj _ _)).
        + rewrite tf_args_cons, Hy1, Hs1. reflexivity.
        + rewrite tf_args_cons, Hy2, Hs2. reflexivity.
        + apply pa_cons; assumption. }
    destruct (Ha ss E) as [ys1 [ys2 [Hs1 [Hs2 Hsp]]]].
    exists (t_sym f ys1), (t_sym f ys2). refine (conj _ (conj _ _)).
    + rewrite tf_apply_sym, Hs1. reflexivity.
    + rewrite tf_apply_sym, Hs2. reflexivity.
    + rewrite tf_apply_sym, Hs1 in Hw1. injection Hw1 as <-.
      rewrite tf_apply_sym, Hs2 in Hw2. injection Hw2 as <-.
      eapply pv_sym; [exact Hdecl|exact Hsp|exact K1|exact K2].
  - destruct (Hsorts _ _ Hs) as [w1 [w2 [Hw1 [K1 [Hw2 K2]]]]].
    rewrite ks_att in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_att a) (kb_syms_of (inst_collage (tf_src T1)))) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] u);
      [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH s' Eu) as [u1 [u2 [H1 [H2 Hp]]]].
    exists (t_att a u1), (t_att a u2). refine (conj _ (conj _ _)).
    + rewrite tf_apply_att, H1. reflexivity.
    + rewrite tf_apply_att, H2. reflexivity.
    + rewrite tf_apply_att, H1 in Hw1. injection Hw1 as <-.
      rewrite tf_apply_att, H2 in Hw2. injection Hw2 as <-.
      eapply pv_att; [exact Hp|exact K1|exact K2].
  - destruct (Hsorts _ _ Hs) as [w1 [w2 [Hw1 [K1 [Hw2 K2]]]]].
    rewrite ks_fk in Hs.
    destruct (lk Gen1_eq_dec Sk1_eq_dec (h_fk k) (kb_syms_of (inst_collage (tf_src T1)))) as [[[|s1 [|s2 l]] r]|]; try discriminate.
    revert Hs; case_eq (ks Gen1_eq_dec Sk1_eq_dec (kb_syms_of (inst_collage (tf_src T1))) [] u);
      [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH s' Eu) as [u1 [u2 [H1 [H2 Hp]]]].
    exists (t_fk k u1), (t_fk k u2). refine (conj _ (conj _ _)).
    + rewrite tf_apply_fk, H1. reflexivity.
    + rewrite tf_apply_fk, H2. reflexivity.
    + rewrite tf_apply_fk, H1 in Hw1. injection Hw1 as <-.
      rewrite tf_apply_fk, H2 in Hw2. injection Hw2 as <-.
      eapply pv_fk; [exact Hp|exact K1|exact K2].
  - rewrite ks_gen, lk_syms_gen in Hs.
    destruct (assoc_lookup Gen1_eq_dec g (col_gens (inst_collage (tf_src T1)))) as [en|] eqn:E; [|discriminate].
    change (assoc_lookup Gen1_eq_dec g (inst_gens (tf_src T1)) = Some en) in E.
    destruct hsame as [Hg _].
    destruct (Hg g en (assoc_maps_to _ _ _ _ E)) as [u1 [u2 [H1 [H2 Hp]]]].
    exists u1, u2. refine (conj _ (conj _ _)).
    + simpl. rewrite H1. reflexivity.
    + simpl. rewrite H2. reflexivity.
    + exact Hp.
  - rewrite ks_sk, lk_syms_sk in Hs.
    destruct (assoc_lookup Sk1_eq_dec s0 (col_sks (inst_collage (tf_src T1)))) as [en|] eqn:E; [|discriminate].
    change (assoc_lookup Sk1_eq_dec s0 (inst_sks (tf_src T1)) = Some en) in E.
    destruct hsame as [_ Hg].
    destruct (Hg s0 en (assoc_maps_to _ _ _ _ E)) as [u1 [u2 [H1 [H2 Hp]]]].
    exists u1, u2. refine (conj _ (conj _ _)).
    + simpl. rewrite H1. reflexivity.
    + simpl. rewrite H2. reflexivity.
    + exact Hp.
  - destruct (Hsorts _ _ Hs) as [w1 [w2 [Hw1 [K1 [Hw2 K2]]]]].
    simpl in Hw1, Hw2. injection Hw1 as <-. injection Hw2 as <-.
    exists (t_obj o ty), (t_obj o ty). refine (conj _ (conj _ _)).
    + reflexivity.
    + reflexivity.
    + eapply pv_refl; [exact Hdecl|exact K1].
Qed.

End Transport.

Theorem prov_eq_transform_cong_proof : prov_eq_transform_cong.
Proof.
  unfold prov_eq_transform_cong.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h hsch hval t t' Hp.
  destruct (cong_final h hsch hval t t' Hp) as [u [u' [H1 [H2 H3]]]].
  exists u, u'. exact (conj H1 (conj H2 H3)).
Qed.

Theorem prov_eq_transform_same_proof : prov_eq_transform_same.
Proof.
  unfold prov_eq_transform_same.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h1 h2 hsrc hdst hsch hv1 hv2 hsame t s Hs.
  destruct (same_main h1 h2 hsrc hdst hsch hv1 hv2 hsame t s Hs) as [u1 [u2 [H1 [H2 H3]]]].
  exists u1, u2. exact (conj H1 (conj H2 H3)).
Qed.

