(* dlt-h-ax-ent: generic core (helper file for Proofs/dlt_h_ax_ent.v).
   Lookups in a collage's symbol table; the foreign-key walk. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_cong
  Spec.base_decide_free Spec.base_collage Spec.pi_inst.
Set Warnings "-register-all".

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Syms.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation SLk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HEq := (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma head_eqb_true (h h' : hd) : HEq h h' = true -> h = h'.
  Proof.
    destruct h as [f|k|a|g|s|o ty], h' as [f'|k'|a'|g'|s'|o' ty']; cbn; try discriminate;
      try (destruct (Sym_eq_dec f f'); [intros _; congruence|discriminate]);
      try (destruct (Fk_eq_dec k k'); [intros _; congruence|discriminate]);
      try (destruct (Att_eq_dec a a'); [intros _; congruence|discriminate]);
      try (destruct (Gen_eq_dec g g'); [intros _; congruence|discriminate]);
      try (destruct (Sk_eq_dec s s'); [intros _; congruence|discriminate]).
    destruct (Ty_eq_dec ty ty'); [|discriminate].
    destruct (Obj_eq_dec o o'); [intros _; congruence|discriminate].
  Qed.

  Lemma look_in (h : hd) (e : list (Ty + En) * (Ty + En))
      (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    SLk h l = Some e -> In (h, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct (HEq h h') eqn:E.
    - intro H. injection H as <-. left. rewrite (head_eqb_true _ _ E). reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma look_app (h : hd) (A R : list (hd * (list (Ty + En) * (Ty + En)))) :
    SLk h (A ++ R) = match SLk h A with Some e => Some e | None => SLk h R end.
  Proof.
    induction A as [|[h' e] A IH]; cbn; [reflexivity|].
    destruct (HEq h h'); [reflexivity|exact IH].
  Qed.

  Definition objf (p : Obj * Ty) : hd * (list (Ty + En) * (Ty + En)) :=
    (h_obj (fst p) (snd p), ([], inl (snd p))).

  Lemma look_objf_none (h : hd) (L : list (Obj * Ty)) :
    (forall o ty, h <> h_obj o ty) -> SLk h (map objf L) = None.
  Proof.
    intro Hn. induction L as [|[o ty] L IH]; cbn; [reflexivity|].
    destruct h as [f|k|a|g|s|o' ty']; cbn; try exact IH.
    exfalso. exact (Hn o' ty' eq_refl).
  Qed.

  (* Entries of a collage's symbol table: the result sort. *)
  Lemma syms_res (C : collage V Ty En Sym Fk Att Gen Sk Obj) h ss r :
    In (h, (ss, r)) (kb_syms_of C) ->
    match h with
    | h_gen _ | h_fk _ => True
    | _ => exists ty, r = inl ty
    end.
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|(p & Hp & _)]]]]];
      injection Hp as <- <- <-; cbn; try exact I; eexists; reflexivity.
  Qed.

  Lemma syms_fk (C : collage V Ty En Sym Fk Att Gen Sk Obj) k s r :
    In (h_fk k, ([s], r)) (kb_syms_of C) ->
    exists e1 e2, s = inr e1 /\ r = inr e2.
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|(p & Hp & _)]]]]];
      try discriminate Hp.
    injection Hp as <- <- <-. eexists; eexists; split; reflexivity.
  Qed.

  (* Declaring values changes only the external-value entries. *)
  Lemma look_declare (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (js : list (Obj * Ty)) (h : hd) :
    (forall o ty, h <> h_obj o ty) ->
    SLk h (kb_syms_of (pi_declare C js)) = SLk h (kb_syms_of C).
  Proof.
    intro Hn. unfold kb_syms_of.
    change (kb_obj_entries (pi_declare C js)) with
      (map objf (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
         (col_eqs (pi_declare C js)))).
    change (kb_obj_entries C) with
      (map objf (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
         (col_eqs C))).
    rewrite !look_app, !look_objf_none by exact Hn. reflexivity.
  Qed.
End Syms.
