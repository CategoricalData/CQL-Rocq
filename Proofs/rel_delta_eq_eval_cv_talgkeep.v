(* Step rdec_step_talg_keep (Proofs/rel_delta_eq_eval_cv_iface.v): rde_up
   keeps types. Own file; no use of
   Proofs/rel_delta_eq_eval_cv_talgfwd.v. *)

From Stdlib Require Import List Permutation ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.eval_coeval_pres Spec.rel_delta_eq_eval
  Proofs.base_term.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1: renaming along rde_up keeps sorts.                          *)
(* ------------------------------------------------------------------ *)

Definition tk_aok {X S : Type} (eqs : S -> S -> bool) (sf : X -> option S)
    : list X -> list S -> bool :=
  fix go (ts : list X) (ss : list S) {struct ts} : bool :=
  match ts, ss with
  | [], [] => true
  | u :: ts', s :: ss' =>
      match sf u with
      | Some s' => eqs s s' && go ts' ss'
      | None => false
      end
  | _, _ => false
  end.

Section KbSortSym.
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

  Lemma tk_kb_sort_sym syms c f (args : list (term V Ty Sym Fk Att Gen Sk Obj)) :
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c (t_sym f args)
    = match Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                (h_sym f) syms with
      | Some (ss, r) =>
          if tk_aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec)
               (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En_eq_dec syms c) args ss
          then Some r else None
      | None => None
      end.
  Proof. reflexivity. Qed.
End KbSortSym.

Section Gen.
  Variables V Ty Sym En' Fk' Att' Sk Att Obj En2 : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En'_eq_dec : forall x y : En', {x = y} + {x <> y}.
  Variable Fk'_eq_dec : forall x y : Fk', {x = y} + {x <> y}.
  Variable Att'_eq_dec : forall x y : Att', {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.

  Local Abbreviation GP := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation KP := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att).
  Local Abbreviation TG := (talg_gen Sk Att).
  Local Abbreviation tA := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tP := (term V Ty Sym Fk' Att' GP KP Obj).
  Local Abbreviation up := (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk' Att' En2 Sk Att Obj).
  Local Abbreviation thA := (Spec.base_decide_free.kb_theory V Ty Empty_set Sym
     Empty_set Empty_set Empty_set TG Obj).
  Local Abbreviation thP := (Spec.base_decide_free.kb_theory V Ty En' Sym Fk' Att' GP KP Obj).
  Local Abbreviation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att_eq_dec).

  Definition tk_su (s : Ty + Empty_set) : Ty + En' :=
    match s with inl ty => inl ty | inr e => match e with end end.

  Definition tk_cu (c : dp_ctx V Ty Empty_set) : dp_ctx V Ty En' :=
    map (fun p => (fst p, tk_su (snd p))) c.

  Lemma tk_up_var x : up (t_var x) = t_var x.
  Proof. reflexivity. Qed.

  Lemma tk_up_sym f args : up (t_sym f args) = t_sym f (map up args).
  Proof.
    unfold Spec.rel_delta_eq_eval.rde_up. simpl. f_equal.

  Qed.

  Lemma tk_up_sk y : up (t_sk y) = t_sk (inr y).
  Proof. reflexivity. Qed.

  Lemma tk_up_obj o ty : up (t_obj o ty) = t_obj o ty.
  Proof. reflexivity. Qed.

  Lemma tk_ctx_lookup x c s :
    Spec.base_decide_cong.ctx_lookup _ _ _ V_eq_dec x c = Some s ->
    Spec.base_decide_cong.ctx_lookup _ _ _ V_eq_dec x (tk_cu c) = Some (tk_su s).
  Proof.
    induction c as [|[y s0] c IH]; simpl; [discriminate|].
    destruct (V_eq_dec x y); [intro H; injection H as <-; reflexivity|exact IH].
  Qed.

  Lemma tk_srt_eqb s s' :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec Spec.base_talg.empty_set_eq_dec s s' = true ->
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En'_eq_dec (tk_su s) (tk_su s') = true.
  Proof.
    destruct s as [a|e]; [|destruct e]. destruct s' as [b|e']; [|destruct e'].
    simpl. intro H. destruct (Ty_eq_dec a b); [reflexivity|discriminate].
  Qed.

  Section Sorts.
    Variable A : thA.
    Variable P : thP.
    Let LA := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec h
      (Spec.base_decide_free.kb_syms A).
    Let LP := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Fk'_eq_dec Att'_eq_dec GD KD Obj_eq_dec h
      (Spec.base_decide_free.kb_syms P).
    Let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec A.
    Let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk'_eq_dec Att'_eq_dec GD KD Obj_eq_dec En'_eq_dec P.

    Hypothesis HSym : forall f ss r, LA (h_sym f) = Some (ss, r) ->
      LP (h_sym f) = Some (map tk_su ss, tk_su r).
    Hypothesis HSk : forall y ss r, LA (h_sk y) = Some (ss, r) ->
      LP (h_sk (inr y)) = Some (map tk_su ss, tk_su r).
    Hypothesis HObj : forall o ty ss r, LA (h_obj o ty) = Some (ss, r) ->
      LP (h_obj o ty) = Some (map tk_su ss, tk_su r).

    Lemma tk_aok_map c (args : list tA) ss :
      Forall (fun t => forall c s, SA c t = Some s ->
                SP (tk_cu c) (up t) = Some (tk_su s)) args ->
      tk_aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec Spec.base_talg.empty_set_eq_dec)
        (SA c) args ss = true ->
      tk_aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec En'_eq_dec)
        (SP (tk_cu c)) (map up args) (map tk_su ss) = true.
    Proof.
      revert ss. induction args as [|a args IH]; intros ss HF H.
      - destruct ss; [reflexivity|discriminate].
      - destruct ss as [|s ss]; [discriminate|].
        inversion HF as [|? ? Ha HF']; subst.
        simpl in H |- *.
        destruct (SA c a) as [s'|] eqn:Ea; [|discriminate].
        rewrite (Ha c s' Ea).
        apply andb_true_iff in H as [H1 H2].
        rewrite (tk_srt_eqb _ _ H1), (IH ss HF' H2). reflexivity.
    Qed.

    Lemma tk_sort_up : forall (t : tA) c s, SA c t = Some s ->
      SP (tk_cu c) (up t) = Some (tk_su s).
    Proof.
      intro t.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
                Empty_set TG Obj
                (fun t => forall c s, SA c t = Some s ->
                   SP (tk_cu c) (up t) = Some (tk_su s)) _ _ _ _ _ _ _ t);
        clear t.
      - intros x c s H. rewrite tk_up_var.
        unfold SA, SP, Spec.base_decide_sound.sort_of in *.
        simpl in *. apply tk_ctx_lookup. exact H.
      - intros f args IH c s0 H. rewrite tk_up_sym.
        unfold SA, Spec.base_decide_sound.sort_of in H.
        unfold SP, Spec.base_decide_sound.sort_of.
        rewrite (tk_kb_sort_sym V Ty Empty_set Sym Empty_set Empty_set Empty_set TG Obj
                   V_eq_dec Ty_eq_dec Sym_eq_dec
                   Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                   Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
                   Obj_eq_dec Spec.base_talg.empty_set_eq_dec) in H.
        rewrite (tk_kb_sort_sym V Ty En' Sym Fk' Att' GP KP Obj
                   V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk'_eq_dec Att'_eq_dec GD KD Obj_eq_dec En'_eq_dec).
        destruct (LA (h_sym f)) as [[ss r]|] eqn:E;
          [|exfalso; unfold LA in E; rewrite E in H; discriminate].
        pose proof (HSym _ _ _ E) as E2. unfold LP in E2. cbv beta in E2.
        unfold LA in E. rewrite E in H. rewrite E2.
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
        simpl in H. injection H as <-.
        pose proof (tk_aok_map c args ss IH Eb) as K.
        assert (K2 : tk_aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec En'_eq_dec)
          (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk'_eq_dec
             Att'_eq_dec GD KD Obj_eq_dec En'_eq_dec
             (Spec.base_decide_free.kb_syms P) (tk_cu c))
          (map up args) (map tk_su ss) = true) by exact K.
        rewrite K2. reflexivity.
      - intros a arg _ c s H. destruct a.
      - intros k arg _ c s H. destruct k.
      - intros g c s H. destruct g.
      - intros y c s0 H. rewrite tk_up_sk.
        unfold SA, Spec.base_decide_sound.sort_of in H.
        unfold SP, Spec.base_decide_sound.sort_of.
        simpl in H |- *.
        destruct (LA (h_sk y)) as [[ss r]|] eqn:E;
          [|exfalso; unfold LA in E; rewrite E in H; discriminate].
        pose proof (HSk _ _ _ E) as E2.
        unfold LA in E. rewrite E in H.
        change (match LP (h_sk (inr y)) with
                | Some ([], r0) => Some r0 | _ => None end = Some (tk_su s0)).
        rewrite E2.
        destruct ss; [|discriminate]. simpl. injection H as <-. reflexivity.
      - intros o ty c s0 H. rewrite tk_up_obj.
        unfold SA, Spec.base_decide_sound.sort_of in H.
        unfold SP, Spec.base_decide_sound.sort_of.
        simpl in H |- *.
        destruct (LA (h_obj o ty)) as [[ss r]|] eqn:E;
          [|exfalso; unfold LA in E; rewrite E in H; discriminate].
        pose proof (HObj _ _ _ _ E) as E2.
        unfold LA in E. rewrite E in H.
        change (match LP (h_obj o ty) with
                | Some ([], r0) => Some r0 | _ => None end = Some (tk_su s0)).
        rewrite E2.
        destruct ss; [|discriminate]. simpl. injection H as <-. reflexivity.
    Qed.
  End Sorts.
End Gen.

(* ------------------------------------------------------------------ *)
(* Part 2: first-entry lookups in the symbol table of a collage.        *)
(* ------------------------------------------------------------------ *)

Fixpoint tk_kfirst {K Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (L : list (K * Y)) : option Y :=
  match L with
  | [] => None
  | (k', y) :: L' => if dec k k' then Some y else tk_kfirst dec k L'
  end.

Lemma tk_kfirst_app_some {K Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    k (L1 L2 : list (K * Y)) v :
  tk_kfirst dec k L1 = Some v -> tk_kfirst dec k (L1 ++ L2) = Some v.
Proof.
  induction L1 as [|[k' y] L1 IH]; simpl; [discriminate|].
  destruct (dec k k'); [exact (fun H => H) | exact IH].
Qed.

Section Lookups.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation HE := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation entry := (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))%type.

  Lemma tk_lk_app h (l1 l2 : list entry) :
    SL h (l1 ++ l2) = match SL h l1 with Some e => Some e | None => SL h l2 end.
  Proof.
    induction l1 as [|[h' e] l1 IH]; simpl; [reflexivity|].
    destruct (HE h h'); [reflexivity|exact IH].
  Qed.

  Lemma tk_lk_none h (l : list entry) :
    (forall e, In e l -> HE h (fst e) = false) -> SL h l = None.
  Proof.
    induction l as [|[h' e] l IH]; simpl; [reflexivity|].
    intro H. pose proof (H (h', e) (or_introl eq_refl)) as Hh. simpl in Hh.
    rewrite Hh.
    apply IH. intros e0 Hin. apply H. right. exact Hin.
  Qed.

  Lemma tk_lk_sym_map f (L : list (Sym * (list Ty * Ty))) :
    SL (h_sym f)
      (map (fun p : Sym * (list Ty * Ty) =>
              (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p)))))
           L : list entry)
    = option_map (fun e : list Ty * Ty => (map inl (fst e), inl (snd e)))
        (tk_kfirst Sym_eq_dec f L).
  Proof.
    induction L as [|[g e] L IH]; simpl; [reflexivity|].
    destruct (Sym_eq_dec f g); [reflexivity|exact IH].
  Qed.

  Lemma tk_lk_sk_map s (L : list (Sk * Ty)) :
    SL (h_sk s) (map (fun p : Sk * Ty => (h_sk (fst p), ([], inl (snd p))))
                     L : list entry)
    = option_map (fun ty : Ty => ([], inl ty)) (tk_kfirst Sk_eq_dec s L).
  Proof.
    induction L as [|[g e] L IH]; simpl; [reflexivity|].
    destruct (Sk_eq_dec s g); [reflexivity|exact IH].
  Qed.

  Lemma tk_lk_obj_map o ty (L : list (Obj * Ty)) :
    SL (h_obj o ty) (map (fun p : Obj * Ty => (h_obj (fst p) (snd p), ([], inl (snd p))))
                     L : list entry)
    = match existsb (fun p => if Ty_eq_dec ty (snd p)
                              then (if Obj_eq_dec o (fst p) then true else false)
                              else false) L with
      | true => Some ([], inl ty) | false => None end.
  Proof.
    induction L as [|[o' t'] L IH]; simpl; [reflexivity|].
    destruct (Ty_eq_dec ty t') as [->|n]; simpl.
    - destruct (Obj_eq_dec o o'); [reflexivity|exact IH].
    - exact IH.
  Qed.
End Lookups.
