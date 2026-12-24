(* Proofs for piece base-consistency. Statements: Spec/base_consistency.v
  . For each proposition <thm> of the spec, a term <thm>_proof: <thm>.
   Helper lemmas are above the proofs; no axioms. *)

From Stdlib Require Import List Bool PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify
  Spec.base_typeside Spec.base_collage Spec.base_consistency.
From CqlCoq Require Import Proofs.base_term.

Set Warnings "-register-all".

(* talg_term_eqb answers true exactly on equal terms (term_eqb_correct,
   specialised to the talg term type). *)
Lemma cons_talg_eqb_iff {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (t u : talg_term V Ty Sym Sk Att Obj) :
    talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
                  t u = true <-> t = u.
Proof.
  unfold talg_term_eqb.
  apply (term_eqb_correct_proof V Ty Sym Empty_set Empty_set Empty_set
           (talg_gen Sk Att) Obj V_eq_dec Ty_eq_dec Sym_eq_dec empty_set_eq_dec
           empty_set_eq_dec empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
           Obj_eq_dec t u).
Qed.

(* A context that a match reads as [] (with the other branch false). *)
Lemma cons_ctx_nil_of {A : Type} (ctx : list A) (f : bool) :
    (match ctx with [] => f | _ :: _ => false end) = true -> ctx = [].
Proof.
  intro H. destruct ctx as [|c cs].
  - reflexivity.
  - discriminate H.
Qed.

(* One typeside equation, read as a membership test on a type-algebra
   equation (l, r). *)
Lemma cons_has_eq_iff {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    (e : talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj) :
    cons_ts_has_eq V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
                   ts e = true
    <-> exists q, In q (Spec.base_typeside.ts_eqs ts)
                  /\ Spec.base_typeside.ts_eq_ctx q = []
                  /\ fst e = cons_ts_term (Sk := Sk) (Att := Att)
                               (Spec.base_typeside.ts_eq_lhs q)
                  /\ snd e = cons_ts_term (Sk := Sk) (Att := Att)
                               (Spec.base_typeside.ts_eq_rhs q).
Proof.
  unfold cons_ts_has_eq. rewrite existsb_exists. split.
  - intros [q [Hq Hf]].
    exists q. split; [exact Hq|].
    pose proof (cons_ctx_nil_of _ _ Hf) as Hc.
    rewrite Hc in Hf. cbn in Hf.
    apply andb_prop in Hf as [H1 H2].
    split; [exact Hc|].
    split.
    + apply (proj1 (cons_talg_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                      Sk_eq_dec Obj_eq_dec _ _)). exact H1.
    + apply (proj1 (cons_talg_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                      Sk_eq_dec Obj_eq_dec _ _)). exact H2.
  - intros [q [Hq [Hc [H1 H2]]]].
    exists q. split; [exact Hq|].
    rewrite Hc. cbn.
    apply andb_true_iff. split.
    + apply (proj2 (cons_talg_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                      Sk_eq_dec Obj_eq_dec _ _)). exact H1.
    + apply (proj2 (cons_talg_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                      Sk_eq_dec Obj_eq_dec _ _)). exact H2.
Qed.

(* The syntactic test as a statement about each equation. *)
Lemma cons_has_free_iff {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    (A : talg V Ty Sym Sk Att Obj) :
    has_free_type_algebra V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec ts A = true
    <-> (forall l r, In (l, r) (talg_eqs A) ->
          exists q, In q (Spec.base_typeside.ts_eqs ts)
                    /\ Spec.base_typeside.ts_eq_ctx q = []
                    /\ l = cons_ts_term (Sk := Sk) (Att := Att)
                             (Spec.base_typeside.ts_eq_lhs q)
                    /\ r = cons_ts_term (Sk := Sk) (Att := Att)
                             (Spec.base_typeside.ts_eq_rhs q)).
Proof.
  unfold has_free_type_algebra. rewrite forallb_forall. split.
  - intros H l r Hin.
    specialize (H (l, r) Hin).
    apply (proj1 (cons_has_eq_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                    Sk_eq_dec Obj_eq_dec ts (l, r))) in H.
    exact H.
  - intros H e Hin.
    destruct e as [l r].
    apply (proj2 (cons_has_eq_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                    Sk_eq_dec Obj_eq_dec ts (l, r))).
    exact (H l r Hin).
Qed.

Lemma orb_false_pair (b c : bool) : b = false -> c = false -> (b || c) = false.
Proof. intros -> ->. reflexivity. Qed.

(* The typeside term read as a type-algebra term has no occurrence of any
   generator. The argument list of a function symbol is handled by an inner
   fixpoint, as in Proofs.base_term. *)
Fixpoint cons_lift_occ {V Ty Sym Sk Att Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (y : talg_gen Sk Att) (t : Spec.base_typeside.ts_term V Ty Sym Obj)
    {struct t}
    : Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y
        (@Spec.base_collage.col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
           (talg_gen Sk Att) Obj t) = false :=
  match t as t0 return
    Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y
      (@Spec.base_collage.col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
         (talg_gen Sk Att) Obj t0) = false
  with
  | t_var _ _ _ _ _ _ _ _ x => eq_refl
  | t_sym _ _ _ _ _ _ _ _ f args =>
      (fix G (l : list (Spec.base_typeside.ts_term V Ty Sym Obj)) {struct l}
           : existsb (Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y)
               (map (@Spec.base_collage.col_ts_lift V Ty Sym Empty_set Empty_set
                       Empty_set (talg_gen Sk Att) Obj) l) = false :=
         match l as l0 return
           existsb (Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y)
             (map (@Spec.base_collage.col_ts_lift V Ty Sym Empty_set Empty_set
                     Empty_set (talg_gen Sk Att) Obj) l0) = false
         with
         | [] => eq_refl
         | a :: l' => orb_false_pair _ _ (cons_lift_occ Att_eq_dec Sk_eq_dec y a)
                                         (G l')
         end) args
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  | t_sk _ _ _ _ _ _ _ _ s => match s with end
  | t_obj _ _ _ _ _ _ _ _ o ty => eq_refl
  end.

(* A type-algebra equation that holds a generator y on one side is never
   one of the typeside's equations, so the syntactic test fails on it. *)
Lemma cons_has_free_false {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (l r : talg_term V Ty Sym Sk Att Obj)
    (y : talg_gen Sk Att) :
    In (l, r) (talg_eqs A) ->
    (Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y l = true
     \/ Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y r = true) ->
    has_free_type_algebra V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec ts A = false.
Proof.
  intros Hin Hocc.
  destruct (has_free_type_algebra V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
              Sk_eq_dec Obj_eq_dec ts A) eqn:Hf; [|reflexivity].
  exfalso.
  pose proof (proj1 (cons_has_free_iff V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
                  Sk_eq_dec Obj_eq_dec ts A) Hf) as HF.
  destruct (HF l r Hin) as [q [_ [_ [H1 H2]]]].
  destruct Hocc as [Ho | Ho].
  - rewrite H1 in Ho. unfold cons_ts_term in Ho.
    rewrite (cons_lift_occ Att_eq_dec Sk_eq_dec y) in Ho. discriminate Ho.
  - rewrite H2 in Ho. unfold cons_ts_term in Ho.
    rewrite (cons_lift_occ Att_eq_dec Sk_eq_dec y) in Ho. discriminate Ho.
Qed.

(* ------------------------------------------------------------------ *)
(* The proofs.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma has_free_type_algebra_spec_proof : has_free_type_algebra_spec.
Proof.
  intros V Ty Sym Sk Att Obj Vd Tyd Symd Attd Skd Objd ts A.
  apply cons_has_free_iff.
Qed.

Lemma consistency_check_spec_proof : consistency_check_spec.
Proof.
  intros V Ty Sym Sk Att Obj Vd Tyd Symd Attd Skd Objd require fast ts A.
  unfold consistency_check.
  destruct require eqn:Hr;
    destruct (talg_is_cons Vd Tyd Symd Attd Skd Objd fast ts A) eqn:Hc;
    try cbn.
  all: split.
  all: try split.
  all: first
    [ (intro H; first [ reflexivity | discriminate H | (left; reflexivity)
                      | (right; reflexivity) ])
    | (intros [E | E]; first [ discriminate E | reflexivity | contradiction ])
    | (intros A' H; first [ discriminate H | (injection H as E; symmetry; exact E) ]) ].
Qed.

Lemma talg_is_cons_no_ts_eqs_proof : talg_is_cons_no_ts_eqs.
Proof.
  intros V Ty Sym Sk Att Obj Vd Tyd Symd Attd Skd Objd fast ts A Hts.
  unfold talg_is_cons.
  rewrite Hts.
  destruct fast; destruct (talg_eqs A); reflexivity.
Qed.

Lemma talg_is_cons_slow_unchecked_proof : talg_is_cons_slow_unchecked.
Proof.
  intros V Ty Sym Sk Att Obj Vd Tyd Symd Attd Skd Objd ts A Ha Ht.
  unfold talg_is_cons.
  destruct (talg_eqs A) as [|e es] eqn:E1.
  - exfalso. apply Ha. reflexivity.
  - destruct (Spec.base_typeside.ts_eqs ts) as [|q qs] eqn:E2.
    + exfalso. apply Ht. reflexivity.
    + reflexivity.
Qed.

Lemma consistency_null_eq_refused_proof : consistency_null_eq_refused.
Proof.
  intros V Ty Sym Sk Att Obj Vd Tyd Symd Attd Skd Objd ts A l r y Hin Hocc.
  assert (Htc : talg_is_cons Vd Tyd Symd Attd Skd Objd true ts A
                = has_free_type_algebra Vd Tyd Symd Attd Skd Objd ts A) by reflexivity.
  assert (Hf : has_free_type_algebra Vd Tyd Symd Attd Skd Objd ts A = false)
    by (exact (cons_has_free_false Vd Tyd Symd Attd Skd Objd ts A l r y Hin Hocc)).
  unfold consistency_check.
  rewrite Htc, Hf.
  reflexivity.
Qed.
