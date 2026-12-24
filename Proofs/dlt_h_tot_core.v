(* dlt-h-tot, helper: the generic induction behind TOT.
   For any symbol table `syms`, any readings (FK, GE, SKV, AT) and any
   validity predicate `valid`: if every symbol kind of the table is
   "total and valid" (the hypotheses H...), then every term with a sort in
   the table has a valid reading. Pure induction on the term; no use of
   the DLT data. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_cong Spec.dlt_model Proofs.base_term.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Gen.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tmD := (Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj).
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.
  Variable valid : (Ty + En)%type -> (nat + tmD)%type -> Prop.
  Variable syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))).
  Variable c : list (V * (Ty + En)).
  Variable E : V -> (nat + tmD)%type.

  Local Abbreviation LK := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                              Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                              Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation INT := (dm_interp FK GE SKV AT E).

  Hypothesis Hvar : forall x s, ctx_lookup V Ty En V_eq_dec x c = Some s -> valid s (E x).
  Hypothesis Hty : forall ty w, valid (inl ty) w -> exists a, w = inr a.
  Hypothesis Hen : forall en w, valid (inr en) w -> exists x, w = inl x.
  Hypothesis Hsymv : forall f ss r, LK (h_sym f) syms = Some (ss, r) ->
    forall rs : list tmD, Forall2 (fun a s => valid s (inr a)) rs ss ->
      valid r (inr (Spec.base_term.t_sym f rs)).
  Hypothesis Hattv : forall a en r, LK (h_att a) syms = Some ([inr en], r) ->
    forall x, valid (inr en) (inl x) -> valid r (inr (AT a x)).
  Hypothesis Hfkv : forall k en en', LK (h_fk k) syms = Some ([inr en], inr en') ->
    forall x, valid (inr en) (inl x) ->
      exists y, FK k x = Some y /\ valid (inr en') (inl y).
  Hypothesis Hgenv : forall g r, LK (h_gen g) syms = Some ([], r) ->
    exists x, GE g = Some x /\ valid r (inl x).
  Hypothesis Hskv : forall s r, LK (h_sk s) syms = Some ([], r) ->
    exists w, SKV s = Some w /\ valid r w.
  Hypothesis Hobjv : forall o ty r, LK (h_obj o ty) syms = Some ([], r) ->
    valid r (inr (Spec.base_term.t_obj o ty)).

  Lemma srt_eqb_true' (s s' : Ty + En) :
    srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s as [a|a], s' as [b|b]; cbn [srt_eqb]; try discriminate.
    - destruct (Ty_eq_dec a b) as [->|]; [reflexivity|discriminate].
    - destruct (En_eq_dec a b) as [->|]; [reflexivity|discriminate].
  Qed.

  (* the argument check of kb_sort's t_sym case, and the reading loop of
     dm_interp's t_sym case, as named fixpoints (the same bodies) *)
  Fixpoint args_ok (ts : list tm) (ss : list (Ty + En)) {struct ts} : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match KS syms c u with
        | Some s' => srt_eqb Ty_eq_dec En_eq_dec s s' && args_ok ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Fixpoint go (ts : list tm) : option (list tmD) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match INT u, go us with
        | Some (inr a), Some r => Some (a :: r)
        | _, _ => None
        end
    end.

  Hypothesis Hsymshape : forall f ss r, LK (h_sym f) syms = Some (ss, r) ->
    Forall (fun s => exists ty, s = inl ty) ss.

  Hypothesis Hattshape : forall a s0 r, LK (h_att a) syms = Some ([s0], r) ->
    exists en, s0 = inr en.
  Hypothesis Hfkshape : forall k s0 r, LK (h_fk k) syms = Some ([s0], r) ->
    exists en en', s0 = inr en /\ r = inr en'.

  Lemma go_ok (args : list tm) :
    Forall (fun u => forall srt, KS syms c u = Some srt ->
              exists w, INT u = Some w /\ valid srt w) args ->
    forall ss, Forall (fun s => exists ty, s = inl ty) ss ->
    args_ok args ss = true ->
    exists rs, go args = Some rs /\ Forall2 (fun a s => valid s (inr a)) rs ss.
  Proof.
    induction 1 as [|u us Hu Hus IH]; intros [|s ss] Hsh Hok; cbn [args_ok] in Hok;
      try discriminate.
    - exists []. split; [reflexivity|constructor].
    - inversion Hsh as [|? ? [ty ->] Hsh']; subst.
      destruct (KS syms c u) as [s'|] eqn:Eu; [|discriminate].
      apply Bool.andb_true_iff in Hok. destruct Hok as [Hs Hok].
      apply srt_eqb_true' in Hs. subst s'.
      destruct (Hu _ eq_refl) as (w & Hw & Hv).
      destruct (IH _ Hsh' Hok) as (rs & Hrs & HF).
      destruct (Hty _ _ Hv) as (a & ->).
      exists (a :: rs). split.
      + cbn [go]. rewrite Hw, Hrs. reflexivity.
      + constructor; assumption.
  Qed.

  Lemma tot_gen (u : tm) :
    forall srt, KS syms c u = Some srt ->
      exists w, INT u = Some w /\ valid srt w.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun u => forall srt, KS syms c u = Some srt ->
         exists w, INT u = Some w /\ valid srt w) _ _ _ _ _ _ _ u).
    - intros x srt Hs. cbn in Hs. exists (E x).
      split; [reflexivity|exact (Hvar _ _ Hs)].
    - intros f args IH srt Hs.
      change (KS syms c (t_sym f args)) with
        (match LK (h_sym f) syms with
         | Some (ss, r) => if args_ok args ss then Some r else None
         | None => None end) in Hs.
      destruct (LK (h_sym f) syms) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct (args_ok args ss) eqn:Ha; [|discriminate].
      injection Hs as <-.
      destruct (go_ok args IH ss (Hsymshape _ _ _ Hl) Ha) as (rs & Hg & HF).
      exists (inr (t_sym f rs)). split.
      + change (INT (t_sym f args)) with
          (match go args with Some r => Some (@inr nat tmD (t_sym f r)) | None => None end).
        rewrite Hg. reflexivity.
      + exact (Hsymv _ _ _ Hl rs HF).
    - intros a arg IH srt Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_att a) syms) as [[[|s0 [|s1 ss]] r]|] eqn:Hl;
        try discriminate.
      destruct (KS syms c arg) as [s'|] eqn:Ea; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 s') eqn:Eq; [|discriminate].
      apply srt_eqb_true' in Eq. subst s'. injection Hs as <-.
      destruct (IH _ eq_refl) as (w & Hw & Hv).
      destruct (Hattshape _ _ _ Hl) as (en & ->).
      destruct (Hen _ _ Hv) as (x & ->).
      exists (inr (AT a x)). split.
      + cbn [dm_interp]. rewrite Hw. reflexivity.
      + exact (Hattv _ _ _ Hl x Hv).
    - intros k arg IH srt Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_fk k) syms) as [[[|s0 [|s1 ss]] r]|] eqn:Hl;
        try discriminate.
      destruct (KS syms c arg) as [s'|] eqn:Ea; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 s') eqn:Eq; [|discriminate].
      apply srt_eqb_true' in Eq. subst s'. injection Hs as <-.
      destruct (IH _ eq_refl) as (w & Hw & Hv).
      destruct (Hfkshape _ _ _ Hl) as (en & en' & -> & ->).
      destruct (Hen _ _ Hv) as (x & ->).
      destruct (Hfkv _ _ _ Hl x Hv) as (y & Hy & Hvy).
      exists (inl y). split.
      + cbn [dm_interp]. rewrite Hw, Hy. reflexivity.
      + exact Hvy.
    - intros g srt Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_gen g) syms) as [[[|s0 ss] r]|] eqn:Hl; try discriminate.
      injection Hs as <-.
      destruct (Hgenv _ _ Hl) as (x & Hx & Hv).
      exists (inl x). split; [cbn [dm_interp]; rewrite Hx; reflexivity|exact Hv].
    - intros sk srt Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_sk sk) syms) as [[[|s0 ss] r]|] eqn:Hl; try discriminate.
      injection Hs as <-.
      destruct (Hskv _ _ Hl) as (w & Hw & Hv).
      exists w. split; [exact Hw|exact Hv].
    - intros o ty srt Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_obj o ty) syms) as [[[|s0 ss] r]|] eqn:Hl; try discriminate.
      injection Hs as <-.
      exists (inr (t_obj o ty)). split; [reflexivity|exact (Hobjv _ _ _ Hl)].
  Qed.
End Gen.
