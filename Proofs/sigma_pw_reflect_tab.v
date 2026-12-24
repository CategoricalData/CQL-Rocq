(* Helpers for piece sigma-pw-reflect (part 2): the symbol table of a
   collage's theory with literal entries appended. Which heads give an
   entity sort, lookups unchanged by literal entries, monotonicity of
   sorts and of provable equality in the literal list. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_collage
  Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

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

Section Tab.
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
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  (* Literal entries: only heads h_obj o ty, of sort inl ty. *)
  Definition objlits (X : list entry) : Prop :=
    forall h ss r, In (h, (ss, r)) X -> exists o ty, h = h_obj o ty /\ ss = [] /\ r = inl ty.

  Lemma objlits_nil : objlits [].
  Proof. intros h ss r []. Qed.

  Lemma objlits_map : forall L : list (Obj * Ty),
    objlits (map (fun p : Obj * Ty =>
            (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk)
               (fst p) (snd p),
             (@nil (Ty + En), @inl Ty En (snd p)))) L).
  Proof.
    intros L h ss r H. apply in_map_iff in H. destruct H as [[o ty] [E _]].
    injection E as <- <- <-. exists o, ty. auto.
  Qed.

  Lemma shape_inr : forall (C : col) X h ss e, objlits X ->
    In (h, (ss, inr e)) (kb_syms (col_to_kb C) ++ X) ->
    (exists g, h = h_gen g /\ ss = [] /\ In (g, e) (col_gens C)) \/
    (exists k e1, h = h_fk k /\ ss = [inr e1] /\ In (k, (e1, e)) (col_fks C)).
  Proof.
    intros C X h ss e HX H. apply in_app_iff in H. destruct H as [H|H].
    - cbn [col_to_kb kb_syms] in H. unfold kb_syms_of in H.
      rewrite !in_app_iff in H.
      unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
        kb_gen_entries, kb_sk_entries in H.
      destruct H as [H|[H|[H|[H|[H|H]]]]];
        apply in_map_iff in H; destruct H as [p [Heq Hp]];
        inversion Heq; subst.
      + right. destruct p as [k [a b]]. exists k, a. cbn. auto.
      + left. destruct p as [g a]. exists g. cbn. auto.
    - destruct (HX _ _ _ H) as [o [ty [_ [_ E]]]]. discriminate.
  Qed.

  Lemma lk_lits : forall (base X : list entry) h, objlits X ->
    (forall o ty, h <> h_obj o ty) ->
    symlook h (base ++ X) = symlook h base.
  Proof.
    intros base X h HX Hh. rewrite lk_app.
    destruct (symlook h base); [reflexivity|].
    destruct (symlook h X) as [[ss r]|] eqn:E; [|reflexivity].
    apply lk_in in E. destruct (HX _ _ _ E) as [o [ty [-> _]]].
    exfalso. exact (Hh o ty eq_refl).
  Qed.

  Lemma lk_fk_lits : forall (C : col) X k, objlits X ->
    symlook (h_fk k) (kb_syms (col_to_kb C) ++ X) =
    match assoc_lookup Fkd k (col_fks C) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros C X k HX. rewrite lk_lits by (exact HX || discriminate).
    apply ks_fk.
  Qed.

  Lemma lk_gen_lits : forall (C : col) X g, objlits X ->
    symlook (h_gen g) (kb_syms (col_to_kb C) ++ X) =
    match assoc_lookup Gend g (col_gens C) with
    | Some e => Some ([], inr e)
    | None => None
    end.
  Proof.
    intros C X g HX. rewrite lk_lits by (exact HX || discriminate).
    apply ks_gen.
  Qed.

  (* Monotonicity of the literal list. *)
  Definition litmap (L : list (Obj * Ty)) : list entry :=
    map (fun p : Obj * Ty =>
            (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk)
               (fst p) (snd p),
             (@nil (Ty + En), @inl Ty En (snd p)))) L.

  Lemma lk_litmap_in : forall L o ty, In (o, ty) L ->
    symlook (h_obj o ty) (litmap L) = Some ([], inl ty).
  Proof.
    induction L as [|[o' ty'] L IH]; intros o ty H; [destruct H|].
    change (symlook (h_obj o ty) (litmap ((o', ty') :: L))) with
      (if heqb (h_obj o ty) (h_obj o' ty')
       then Some (@nil (Ty + En), @inl Ty En ty')
       else symlook (h_obj o ty) (litmap L)).
    destruct (heqb (h_obj o ty) (h_obj o' ty')) eqn:E.
    - apply heqb_eq in E. injection E as <- <-. reflexivity.
    - destruct H as [H|H].
      + injection H as -> ->. rewrite heqb_refl in E. discriminate.
      + exact (IH _ _ H).
  Qed.

  Lemma lk_lits_mono : forall (base : list entry) (L1 L2 : list (Obj * Ty)),
    incl L1 L2 -> forall h e,
    symlook h (base ++ litmap L1) = Some e ->
    symlook h (base ++ litmap L2) = Some e.
  Proof.
    intros base L1 L2 Hi h e H. rewrite lk_app in *.
    destruct (symlook h base) as [e0|]; [exact H|].
    apply lk_in in H. unfold litmap in H.
    apply in_map_iff in H. destruct H as [[o ty] [E Hin]]. cbn in E.
    injection E as <- <-. apply lk_litmap_in, Hi, Hin.
  Qed.

End Tab.
