(* sigma-talg-presents-repr, faithfulness, forward direction (eqS => eqI).
   A model argument: an S-term in context is read in the rows of T (for
   entity sorts) and in type-algebra terms (for type sorts); provable
   equality in the schema theory implies equal rows, resp. talg_equal. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.base_talg.
From CqlCoq Require Import Proofs.base_decide_sound.
From CqlCoq Require Proofs.sigma_types_iff_base.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section FFwd.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.

  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation ttm :=
    (term V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj).

  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.

  Definition val : Type := (nat + ttm)%type.

  Fixpoint interp (E : V -> val) (t : stm) {struct t} : option val :=
    match t with
    | t_var x => Some (E x)
    | t_sym f args =>
        let fix go (ts : list stm) : option (list ttm) :=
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
        | Some (inl x) => Some (inr (t_sk (inr (x, a))))
        | _ => None
        end
    | t_fk k u =>
        match interp E u with
        | Some (inl x) =>
            match sat_fk Fkd T k x with Some y => Some (inl y) | None => None end
        | _ => None
        end
    | t_obj o ty => Some (inr (t_obj o ty))
    | t_gen _ | t_sk _ => None
    end.

  Fixpoint interps (E : V -> val) (ts : list stm) : option (list ttm) :=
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

  Definition th (l : list (Obj * Ty)) :=
    col_to_kb (with_vals (sch_col S) l).
  Definition provS l c (t t' : stm) : Prop :=
    provable Vd Tyd Symd Fkd Attd esd esd Objd End (th l) c t t'.
  Definition sortS l c (t : stm) :=
    sort_of Vd Tyd Symd Fkd Attd esd esd Objd End (th l) c t.

  Definition eqA (a b : ttm) : Prop :=
    talg_equal Vd Tyd Symd Attd Skd Objd (sch_ts S) A a b.

  Definition valid (s : Ty + En) (w : val) : Prop :=
    match s, w with
    | inr en, inl x => exists r, In (x, (en, r)) (sat_rows T)
    | inl ty, inr a => talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts S) A a = Some (inl ty)
    | _, _ => False
    end.

  Definition good (c : list (V * (Ty + En))) (E : V -> val) : Prop :=
    forall x s, ctx_lookup V Ty En Vd x c = Some s -> valid s (E x).

  Definition Rel (w w' : val) : Prop :=
    match w, w' with
    | inl x, inl x' => x = x'
    | inr a, inr b => eqA a b
    | _, _ => False
    end.

  Definition RelT (E : V -> val) (t t' : stm) : Prop :=
    exists w w', interp E t = Some w /\ interp E t' = Some w' /\ Rel w w'.

  (* ---- properties of eqA ---- *)
  Lemma eqA_symm a b : eqA a b -> eqA b a.
  Proof. intros [l H]. exists l. apply pv_symm, H. Qed.

  Lemma eqA_trans a b d : eqA a b -> eqA b d -> eqA a d.
  Proof.
    intros [l1 H1] [l2 H2]. exists (l1 ++ l2).
    eapply pv_trans.
    - eapply pv_mono; [|exact H1]. intros x Hx; apply in_or_app; left; exact Hx.
    - eapply pv_mono; [|exact H2]. intros x Hx; apply in_or_app; right; exact Hx.
  Qed.

  Lemma Rel_symm w w' : Rel w w' -> Rel w' w.
  Proof.
    destruct w, w'; simpl; auto. apply eqA_symm.
  Qed.

  Lemma Rel_trans w w' w'' : Rel w w' -> Rel w' w'' -> Rel w w''.
  Proof.
    destruct w, w', w''; simpl; try tauto; [congruence|]. apply eqA_trans.
  Qed.

  Lemma Rel_refl s w : valid s w -> Rel w w.
  Proof.
    destruct s as [ty|en], w as [x|a]; simpl; try tauto.
    intro H. unfold talg_sort, vals_sort in H.
    unfold eqA, talg_equal, vals_eq. exists (term_objs a). eapply pv_refl; [|exact H].
    intros x s' Hx. destruct Hx.
  Qed.

  (* ---- the premises still to discharge ---- *)
  Variable TOT : forall l c t s E, good c E -> sortS l c t = Some s ->
    exists w, interp E t = Some w /\ valid s w.

  Variable AX : forall l c lhs rhs, In (c, lhs, rhs) (kb_eqs (th l)) ->
    forall E, good c E -> RelT E lhs rhs.

  Variable SYMC : forall l c f ts us s E as1 as2, good c E ->
    sortS l c (t_sym f ts) = Some s -> sortS l c (t_sym f us) = Some s ->
    interps E ts = Some as1 -> interps E us = Some as2 ->
    Forall2 eqA as1 as2 -> eqA (t_sym f as1) (t_sym f as2).

  Variable SUBST : forall l theta (t : stm) s (sg : V -> stm) E E',
    sortS l theta t = Some s ->
    (forall x s', ctx_lookup V Ty En Vd x theta = Some s' -> interp E (sg x) = Some (E' x)) ->
    interp E (tm_subst sg t) = interp E' t.

  Lemma interps_rel E ts us as1 as2 :
    Forall2 (RelT E) ts us -> interps E ts = Some as1 -> interps E us = Some as2 ->
    Forall2 eqA as1 as2.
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

  Lemma SOUND : forall l c t t', provS l c t t' ->
    forall E, good c E -> RelT E t t'.
  Proof.
    intros l c t t' H. unfold provS in H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c lhs rhs s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma Hp IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        forall E, good c E -> Forall2 (RelT E) ts us);
      intros E HE.
    - destruct (TOT l c t s E HE Hs) as [w [Hw Hv]].
      exists w, w. split; [exact Hw|]. split; [exact Hw|]. eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      exists w', w. split; [exact A2|]. split; [exact A1|]. apply Rel_symm, A3.
    - destruct (IH1 E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (IH2 E HE) as [v1 [v2 [B1 [B2 B3]]]].
      rewrite A2 in B1. injection B1 as <-.
      exists w, v2. split; [exact A1|]. split; [exact B2|]. eapply Rel_trans; eassumption.
    - eapply AX; eassumption.
    - destruct (TOT l c _ s E HE H1) as [w [Hw _]].
      destruct (TOT l c _ s E HE H2) as [w' [Hw' _]].
      rewrite interp_sym in Hw, Hw'.
      destruct (interps E ts) as [as1|] eqn:Ea; [|discriminate].
      destruct (interps E us) as [as2|] eqn:Eb; [|discriminate].
      injection Hw as <-. injection Hw' as <-.
      exists (inr (t_sym f as1)), (inr (t_sym f as2)).
      split; [rewrite interp_sym, Ea; reflexivity|].
      split; [rewrite interp_sym, Eb; reflexivity|].
      simpl. apply (SYMC l c f ts us s E as1 as2 HE H1 H2 Ea Eb).
      eapply interps_rel; [apply IH; exact HE | exact Ea | exact Eb].
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT l c _ s E HE H1) as [x [Hx _]].
      destruct (TOT l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOT l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      eapply Rel_refl; exact Hv.
    - destruct (IH E HE) as [w [w' [A1 [A2 A3]]]].
      destruct (TOT l c _ s E HE H1) as [x [Hx _]].
      destruct (TOT l c _ s E HE H2) as [x' [Hx' _]].
      simpl in Hx, Hx'. rewrite A1 in Hx. rewrite A2 in Hx'.
      destruct w as [y|]; [|discriminate]. destruct w' as [y'|]; [|discriminate].
      simpl in A3. subst y'.
      exists x, x'. simpl. rewrite A1, A2. split; [exact Hx|]. split; [exact Hx'|].
      rewrite Hx in Hx'. injection Hx' as <-.
      destruct (TOT l c _ s E HE H1) as [x0 [Hx0 Hv]].
      simpl in Hx0. rewrite A1, Hx in Hx0. injection Hx0 as <-.
      eapply Rel_refl; exact Hv.
    - set (E' := fun x => match interp E (sigma x) with Some w => w | None => E x end).
      assert (HE' : forall x s', ctx_lookup V Ty En Vd x theta = Some s' ->
                interp E (sigma x) = Some (E' x) /\ valid s' (E' x)).
      { intros x s' Hx.
        assert (Hs : sortS l gamma (sigma x) = Some s') by (apply Hm; exact Hx).
        destruct (TOT l gamma _ _ E HE Hs) as [w [Hw Hv]].
        unfold E'. rewrite Hw. split; [reflexivity|exact Hv]. }
      destruct (IH E') as [w [w' [A1 [A2 A3]]]].
      { intros x s' Hx. apply (HE' x s' Hx). }
      destruct (well_sorted_gen V Ty En Sym Fk Att Empty_set Empty_set Obj Vd Tyd Symd Fkd Attd esd esd Objd End _ _ _ _ Hp) as [_ [s0 [S1 S2]]].
      exists w, w'.
      rewrite (SUBST l theta t s0 sigma E E'); [| exact S1 | intros x s' Hx; apply (HE' x s' Hx)].
      rewrite (SUBST l theta t' s0 sigma E E'); [| exact S2 | intros x s' Hx; apply (HE' x s' Hx)].
      auto.
    - constructor.
    - constructor; [apply IH; exact HE | apply IH2; exact HE].
  Qed.

  (* ---- the reading at the generator ---- *)
  Variable v : V.
  Variable c : En.
  Variable g : Gen.
  Variable x0 : nat.
  Variable Hx0 : sat_gen Fkd Gend T g = Some x0.
  Variable Hrow : exists r, In (x0, (c, r)) (sat_rows T).

  Definition rd (t : stm) : term V Ty Sym Fk Att Gen Sk Obj :=
    subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
      (col_sch_lift (Gen := Gen) (Sk := Sk) t).

  Definition E0 (y : V) : val :=
    if Vd y v then inl x0 else inr (t_var y).

  Definition LQ (t : stm) : Prop :=
    (forall s, trans_x Fkd Gend T (rd t) = ta_ok s -> interp E0 t = Some (inr s)) /\
    (forall y, talg_nf Fkd Gend T (rd t) = Some y -> interp E0 t = Some (inl y)).

  Lemma link_args : forall args, Forall LQ args -> forall ss,
    Proofs.sigma_types_iff_base.trans_xs Fkd Gend T (map rd args) = ta_ok ss ->
    interps E0 args = Some ss.
  Proof.
    intros args H. induction H as [|a l [Ha _] _ IH]; intros ss Hs.
    - simpl in Hs. injection Hs as <-. reflexivity.
    - simpl in Hs.
      destruct (trans_x Fkd Gend T (rd a)) as [a'|w] eqn:Ea; [|discriminate].
      destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T (map rd l)) as [r|w];
        [|discriminate].
      injection Hs as <-. simpl. rewrite (Ha a' eq_refl), (IH r eq_refl). reflexivity.
  Qed.

  Lemma rd_sym f args : rd (t_sym f args) = t_sym f (map rd args).
  Proof.
    unfold rd. cbn [col_sch_lift subst1]. f_equal.
    induction args as [|a l IH]; [reflexivity|]. cbn. f_equal. exact IH.
  Qed.

  Lemma LINK : forall t, LQ t.
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj LQ).
    - intros y. unfold LQ, rd. cbn [col_sch_lift subst1]. unfold E0. simpl.
      destruct (Vd y v) as [->|n]; split.
      + intros s Hs. discriminate.
      + intros z Hz. simpl in Hz. rewrite Hx0 in Hz. injection Hz as <-. reflexivity.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
    - intros f args IH. unfold LQ. split.
      + intros s Hs. rewrite rd_sym in Hs.
        rewrite Proofs.sigma_types_iff_base.trans_x_sym in Hs.
        destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T (map rd args))
          as [ss|w] eqn:Es; [|discriminate].
        injection Hs as <-. rewrite interp_sym.
        rewrite (link_args args IH ss Es). reflexivity.
      + intros z Hz. discriminate.
    - intros a u [IH1 IH2]. unfold LQ. split.
      + intros s Hs. unfold rd in Hs. cbn [col_sch_lift subst1 trans_x] in Hs.
        destruct (talg_nf Fkd Gend T (subst1 Vd v (t_gen g) (col_sch_lift u)))
          as [y|] eqn:Ey; [|discriminate].
        injection Hs as <-. simpl. rewrite (IH2 y Ey). reflexivity.
      + intros z Hz. discriminate.
    - intros k u [IH1 IH2]. unfold LQ. split.
      + intros s Hs. discriminate.
      + intros z Hz. unfold rd in Hz. cbn [col_sch_lift subst1 talg_nf] in Hz.
        destruct (talg_nf Fkd Gend T (subst1 Vd v (t_gen g) (col_sch_lift u)))
          as [y|] eqn:Ey; [|discriminate].
        simpl. rewrite (IH2 y Ey). rewrite Hz. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o ty. unfold LQ, rd. split.
      + intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
      + intros z Hz. discriminate.
  Qed.

  Lemma good_E0 : good [(v, inr c)] E0.
  Proof.
    intros x s Hx. simpl in Hx. unfold E0.
    destruct (Vd x v) as [->|n]; [|discriminate].
    injection Hx as <-. exact Hrow.
  Qed.

  Lemma ffwd_core : forall (t t' : stm) s s',
    trans_x Fkd Gend T (rd t) = ta_ok s ->
    trans_x Fkd Gend T (rd t') = ta_ok s' ->
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) [(v, inr c)] t t' ->
    eqA s s'.
  Proof.
    intros t t' s s' Hs Hs' [l Hp].
    destruct (SOUND l _ t t' Hp E0 good_E0) as [w [w' [A1 [A2 A3]]]].
    rewrite (proj1 (LINK t) s Hs) in A1. rewrite (proj1 (LINK t') s' Hs') in A2.
    injection A1 as <-. injection A2 as <-. exact A3.
  Qed.
End FFwd.
