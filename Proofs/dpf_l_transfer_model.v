(* dpf-l-transfer, helper: a generic model argument.
   Closed terms of a source theory are read in a model whose entity
   values are row numbers and whose type values are terms of a target
   presentation, related by an equivalence eqD. Provable equality in the
   source implies related readings, given the four premises TOT, AX,
   SYMC, SUBST. Adapted from Proofs/sigma_talg_presents_repr_ffwd.v
   (SOUND), made generic over the target. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables.
From CqlCoq Require Import Proofs.base_decide_sound.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Model.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tmD := (term V Ty Sym FkD AttD GenD SkD Obj).

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.

  Definition mval : Type := (nat + tmD)%type.

  Fixpoint interp (E : V -> mval) (t : tm) {struct t} : option mval :=
    match t with
    | t_var x => Some (E x)
    | t_sym f args =>
        let fix go (ts : list tm) : option (list tmD) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match interp E u, go us with
              | Some (inr a), Some r => Some (a :: r)
              | _, _ => None
              end
          end in
        match go args with
        | Some r => Some (inr (t_sym f r))
        | None => None
        end
    | t_att a u =>
        match interp E u with
        | Some (inl x) => Some (inr (AT a x))
        | _ => None
        end
    | t_fk k u =>
        match interp E u with
        | Some (inl x) =>
            match FK k x with Some y => Some (inl y) | None => None end
        | _ => None
        end
    | t_obj o ty => Some (inr (t_obj o ty))
    | t_gen g => match GE g with Some x => Some (inl x) | None => None end
    | t_sk s => SKV s
    end.

  Fixpoint interps (E : V -> mval) (ts : list tm) : option (list tmD) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match interp E u, interps E us with
        | Some (inr a), Some r => Some (a :: r)
        | _, _ => None
        end
    end.

  Lemma interp_sym E f l :
    interp E (t_sym f l) =
    match interps E l with Some r => Some (inr (t_sym f r)) | None => None end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (interp E a) as [[x|w]|]; [reflexivity| |reflexivity].
    destruct (interps E l) as [ws|];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Variable eqD : tmD -> tmD -> Prop.
  Variable eqD_symm : forall a b, eqD a b -> eqD b a.
  Variable eqD_trans : forall a b d, eqD a b -> eqD b d -> eqD a d.
  Variable valid : (Ty + En)%type -> mval -> Prop.

  Definition Rel (w w' : mval) : Prop :=
    match w, w' with
    | inl x, inl x' => x = x'
    | inr a, inr b => eqD a b
    | _, _ => False
    end.

  Variable Rel_refl : forall s w, valid s w -> Rel w w.

  Definition RelT (E : V -> mval) (t t' : tm) : Prop :=
    exists w w', interp E t = Some w /\ interp E t' = Some w' /\ Rel w w'.

  Definition sortY c (t : tm) :=
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t.

  Definition good (c : list (V * (Ty + En))) (E : V -> mval) : Prop :=
    forall x s, ctx_lookup V Ty En Vd x c = Some s -> valid s (E x).

  Lemma Rel_symm w w' : Rel w w' -> Rel w' w.
  Proof. destruct w, w'; simpl; auto. Qed.

  Lemma Rel_trans w w' w'' : Rel w w' -> Rel w' w'' -> Rel w w''.
  Proof.
    destruct w, w', w''; simpl; try tauto; [congruence|]. apply eqD_trans.
  Qed.

  Variable TOT : forall c t s E, good c E -> sortY c t = Some s ->
    exists w, interp E t = Some w /\ valid s w.

  Variable AX : forall c lhs rhs s, In (c, lhs, rhs) (kb_eqs th) ->
    ctx_declared th c -> sortY c lhs = Some s -> sortY c rhs = Some s ->
    forall E, good c E -> RelT E lhs rhs.

  Variable SYMC : forall c f ts us s E as1 as2, good c E ->
    sortY c (t_sym f ts) = Some s -> sortY c (t_sym f us) = Some s ->
    interps E ts = Some as1 -> interps E us = Some as2 ->
    Forall2 eqD as1 as2 -> eqD (t_sym f as1) (t_sym f as2).

  Variable SUBST : forall theta (t : tm) s (sg : V -> tm) E E',
    sortY theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> interp E (sg x) = Some (E' x)) ->
    interp E (tm_subst sg t) = interp E' t.

  Lemma interps_rel E ts us as1 as2 :
    Forall2 (RelT E) ts us -> interps E ts = Some as1 -> interps E us = Some as2 ->
    Forall2 eqD as1 as2.
  Proof.
    intro H. revert as1 as2. induction H as [|t u ts us [w [w' [H1 [H2 HR]]]] _ IH];
      intros as1 as2 E1 E2.
    - simpl in *. injection E1 as <-. injection E2 as <-. constructor.
    - simpl in E1, E2. rewrite H1 in E1. rewrite H2 in E2.
      destruct w as [x|a]; [discriminate|]. destruct w' as [x'|b]; [discriminate|].
      destruct (interps E ts) as [r1|]; [|discriminate].
      destruct (interps E us) as [r2|]; [|discriminate].
      injection E1 as <-. injection E2 as <-. constructor; [exact HR|].
      apply IH; reflexivity.
  Qed.

  Lemma SOUND : forall c t t',
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t t' ->
    forall E, good c E -> RelT E t t'.
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c lhs rhs s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma Hp IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        forall E, good c E -> Forall2 (RelT E) ts us);
      intros E HE.
    - destruct (TOT c t s E HE Hs) as [w [Hw Hv]].
      exists w, w. split; [exact Hw|]. split; [exact Hw|]. eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      exists w', w. split; [exact A2|]. split; [exact A1|]. apply Rel_symm, A3.
    - destruct (IH1 E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (IH2 E HE) as [v1 [v2 [B1 [B2 B3]]]].
      rewrite A2 in B1. injection B1 as <-.
      exists w, v2. split; [exact A1|]. split; [exact B2|]. eapply Rel_trans; eassumption.
    - eapply AX; eassumption.
    - destruct (TOT c _ s E HE H1) as [w [Hw _]].
      destruct (TOT c _ s E HE H2) as [w' [Hw' _]].
      rewrite interp_sym in Hw, Hw'.
      destruct (interps E ts) as [as1|] eqn:Ea; [|discriminate].
      destruct (interps E us) as [as2|] eqn:Eb; [|discriminate].
      injection Hw as <-. injection Hw' as <-.
      exists (inr (t_sym f as1)), (inr (t_sym f as2)).
      split; [rewrite interp_sym, Ea; reflexivity|].
      split; [rewrite interp_sym, Eb; reflexivity|].
      simpl. apply (SYMC c f ts us s E as1 as2 HE H1 H2 Ea Eb).
      eapply interps_rel; [apply IH; exact HE | exact Ea | exact Eb].
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT c _ s E HE H1) as [x [Hx Hv]].
      destruct (TOT c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT c _ s E HE H1) as [x [Hx Hv]].
      destruct (TOT c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      eapply Rel_refl; exact Hv.
    - set (E' := fun x => match interp E (sigma x) with Some w => w | None => E x end).
      assert (HE' : forall x s', ctx_lookup V Ty En Vd x theta = Some s' ->
                interp E (sigma x) = Some (E' x) /\ valid s' (E' x)).
      { intros x s' Hx.
        assert (Hs : sortY gamma (sigma x) = Some s') by (apply Hm; exact Hx).
        destruct (TOT gamma _ _ E HE Hs) as [w [Hw Hv]].
        unfold E'. rewrite Hw. split; [reflexivity|exact Hv]. }
      destruct (IH E') as [w [w' [A1 [A2 A3]]]].
      { intros x s' Hx. apply (HE' x s' Hx). }
      destruct (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ Hp) as [_ [s0 [S1 S2]]].
      exists w, w'.
      rewrite (SUBST theta t s0 sigma E E'); [| exact S1 | intros x s' Hx; apply (HE' x s' Hx)].
      rewrite (SUBST theta t' s0 sigma E E'); [| exact S2 | intros x s' Hx; apply (HE' x s' Hx)].
      auto.
    - constructor.
    - constructor; [apply IH; exact HE | apply IH2; exact HE].
  Qed.
End Model.

(* SUBST holds in every such model: substituting then reading equals
   reading under the read substitution, for terms with a sort in theta. *)
Section ModelSubst.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tmD := (term V Ty Sym FkD AttD GenD SkD Obj).
  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.
  Local Abbreviation I := (interp FK GE SKV AT).
  Local Abbreviation Is := (interps FK GE SKV AT).

  Lemma model_subst : forall theta (t : tm) s (sg : V -> tm) E E',
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> I E (sg x) = Some (E' x)) ->
    I E (tm_subst sg t) = I E' t.
  Proof.
    intros theta t s sg E E' Hs Hsg. revert t s Hs.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y s Hs. unfold sort_of in Hs.
      cbn [kb_sort] in Hs. cbn [tm_subst]. rewrite (Hsg y s Hs). reflexivity.
    - intros f args IH s Hs. unfold sort_of in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
      rewrite tm_subst_sym, !interp_sym.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l0, Forall Q l0 -> forall d0, Forall2 R l0 d0 ->
        Is E (map (tm_subst sg) l0) = Is E' l0)
      end end.
      { clear Hargs IH. intros l0 Hl. induction Hl as [|a l0 Ha Hl IHl];
          intros d0 H2; inversion H2; subst; [reflexivity|].
        cbn [map interps].
        match goal with H3 : kb_sort _ _ _ _ _ _ _ _ _ _ _ a = _ |- _ =>
          rewrite (Ha _ H3) end.
        match goal with H5 : Forall2 _ l0 _ |- _ => rewrite (IHl _ H5) end.
        reflexivity. }
      rewrite (Haux args IH ss Hargs). reflexivity.
    - intros a u IHu s Hs. unfold sort_of in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst interp]. rewrite (IHu s0 Hu). reflexivity.
    - intros a u IHu s Hs. unfold sort_of in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
      cbn [tm_subst interp]. rewrite (IHu s0 Hu). reflexivity.
    - intros g s Hs. reflexivity.
    - intros k s Hs. reflexivity.
    - intros o0 ty s Hs. reflexivity.
  Qed.
End ModelSubst.
