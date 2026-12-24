(* Helper file for sub-step sbc4_back_hom (piece sigma-by-chase).
   A generic transfer of provable equality along a partial term map:
   given two kb theories th1 (source) and th2 (target, read with accepted
   literals lok), a partial entity map eb and a partial term map back,
   and the local facts
     HD   every sort of th1 has an image that is a sort of th2;
     HS   a th1-sorted term (in a declared context) reads back to a term
          with the image sort (lit_sort over th2);
     HAX  each axiom of th1 reads back to a lit_provable equation;
     HSYM / HATT / HFK  back is a congruence for the three head kinds;
     HSUB back commutes with substitution on sorted terms,
   every provable equation of th1 in a context c reads back to a
   lit_provable equation of th2 in the image context.
   Induction on provable / provable_args (Proofs.lit_bridge_b3.lb3_pv_mut). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.sigma_pointwise.
From CqlCoq Require Spec.lit_bridge Proofs.lit_bridge Proofs.lit_bridge_b3
  Proofs.base_decide_sound.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

Section LitSubst.
  (* lit_provable is closed under substitution along a context morphism
     whose images have lit_sorts. *)
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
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
  Local Abbreviation KT := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SO := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation LP := (lit_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation LS := (lit_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma sbh_var_in (th : KT) (c : dp_ctx V Ty En) x s :
    SO th c (t_var x) = Some s -> In x (map fst c).
  Proof.
    unfold sort_of. cbn [kb_sort].
    induction c as [|[y s0] c IH]; cbn; intro H; [discriminate|].
    destruct (Vd x y) as [->|_]; [left; reflexivity | right; exact (IH H)].
  Qed.

  Lemma sbh_var_any (th th' : KT) (c : dp_ctx V Ty En) x :
    SO th c (t_var x) = SO th' c (t_var x).
  Proof. reflexivity. Qed.

  Lemma sbh_collect (th : KT) (lok : Obj * Ty -> Prop) (theta gamma : dp_ctx V Ty En)
      (sg : V -> tm) (xs : list V) :
    (forall x s, In x xs -> SO th theta (t_var x) = Some s -> LS th lok gamma (sg x) s) ->
    exists L, Forall lok L /\
      forall x s, In x xs -> SO th theta (t_var x) = Some s ->
        SO (with_lits th L) gamma (sg x) = Some s.
  Proof.
    induction xs as [|y ys IH]; intro H.
    - exists []. split; [constructor|]. intros x s [].
    - destruct (IH (fun x s Hx Hs => H x s (or_intror Hx) Hs)) as [L2 [HL2 P2]].
      destruct (SO th theta (t_var y)) as [s0|] eqn:Ey.
      + destruct (H y s0 (or_introl eq_refl) Ey) as [L1 [HL1 P1]].
        exists (L1 ++ L2). split; [apply Forall_app; split; assumption|].
        intros x s [<-|Hx] Hs.
        * rewrite Ey in Hs. injection Hs as <-.
          eapply Proofs.lit_bridge_b3.lb3_wl_sort_mono; [|exact P1].
          apply incl_appl, incl_refl.
        * eapply Proofs.lit_bridge_b3.lb3_wl_sort_mono; [|exact (P2 x s Hx Hs)].
          apply incl_appr, incl_refl.
      + exists L2. split; [exact HL2|].
        intros x s [<-|Hx] Hs.
        * rewrite Ey in Hs. discriminate.
        * exact (P2 x s Hx Hs).
  Qed.

  Lemma sbh_lp_subst (th : KT) (lok : Obj * Ty -> Prop) (theta gamma : dp_ctx V Ty En)
      (l r : tm) (sg : V -> tm) :
    LP th lok theta l r ->
    ctx_declared th gamma ->
    (forall x s, SO th theta (t_var x) = Some s -> LS th lok gamma (sg x) s) ->
    LP th lok gamma (tm_subst sg l) (tm_subst sg r).
  Proof.
    intros [L0 [HL0 HP]] Hd Hv.
    destruct (sbh_collect th lok theta gamma sg (map fst theta)
                (fun x s _ Hs => Hv x s Hs)) as [L1 [HL1 P1]].
    exists (L0 ++ L1). split; [apply Forall_app; split; assumption|].
    apply pv_subst with (theta := theta).
    - eapply Proofs.lit_bridge_b3.lb3_wl_mono; [|exact HP]. apply incl_appl, incl_refl.
    - exact Hd.
    - intros x s Hx.
      rewrite (sbh_var_any _ th) in Hx.
      eapply Proofs.lit_bridge_b3.lb3_wl_sort_mono; [|exact (P1 x s (sbh_var_in _ _ _ _ Hx) Hx)].
      apply incl_appr, incl_refl.
  Qed.

End LitSubst.

Section Transfer.
  Variables V Ty Sym Obj : Type.
  Variables E1 Fk1 Att1 G1 S1 : Type.
  Variables E2 Fk2 Att2 G2 S2 : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable E1d  : forall x y : E1,  {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable G1d  : forall x y : G1,  {x = y} + {x <> y}.
  Variable S1d  : forall x y : S1,  {x = y} + {x <> y}.
  Variable E2d  : forall x y : E2,  {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable G2d  : forall x y : G2,  {x = y} + {x <> y}.
  Variable S2d  : forall x y : S2,  {x = y} + {x <> y}.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 G1 S1 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 G2 S2 Obj).
  Local Abbreviation SO1 := (sort_of Vd Tyd Symd Fk1d Att1d G1d S1d Objd E1d).
  Local Abbreviation SO2 := (sort_of Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d).
  Local Abbreviation PV1 := (provable Vd Tyd Symd Fk1d Att1d G1d S1d Objd E1d).
  Local Abbreviation LP2 := (lit_provable Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d).
  Local Abbreviation LS2 := (lit_sort Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d).

  Variable th1 : kb_theory V Ty E1 Sym Fk1 Att1 G1 S1 Obj.
  Variable th2 : kb_theory V Ty E2 Sym Fk2 Att2 G2 S2 Obj.
  Variable lok : Obj * Ty -> Prop.
  Variable eb : E1 -> option E2.
  Variable back : tm1 -> option tm2.

  Definition sbh_sb (s : Ty + E1) : option (Ty + E2) :=
    match s with
    | inl ty => Some (inl ty)
    | inr e => option_map (@inr Ty E2) (eb e)
    end.

  Fixpoint sbh_cb (c : dp_ctx V Ty E1) : option (dp_ctx V Ty E2) :=
    match c with
    | [] => Some []
    | (x, s) :: c' =>
        match sbh_sb s, sbh_cb c' with
        | Some s', Some r => Some ((x, s') :: r)
        | _, _ => None
        end
    end.

  Definition sbh_rel (c' : dp_ctx V Ty E2) (t u : tm1) : Prop :=
    exists l r, back t = Some l /\ back u = Some r /\ LP2 th2 lok c' l r.

  Hypothesis HD : forall s, In s (kb_tys th1) ->
    exists s', sbh_sb s = Some s' /\ In s' (kb_tys th2).
  Hypothesis HS : forall c c' t s,
    ctx_declared th1 c -> sbh_cb c = Some c' -> SO1 th1 c t = Some s ->
    exists p s', back t = Some p /\ sbh_sb s = Some s' /\ LS2 th2 lok c' p s'.
  Hypothesis HAX : forall c l r s,
    In (c, l, r) (kb_eqs th1) -> ctx_declared th1 c ->
    SO1 th1 c l = Some s -> SO1 th1 c r = Some s ->
    forall c', sbh_cb c = Some c' -> sbh_rel c' l r.
  Hypothesis HSYM : forall c c' f ts us s,
    ctx_declared th1 c -> sbh_cb c = Some c' ->
    SO1 th1 c (t_sym f ts) = Some s -> SO1 th1 c (t_sym f us) = Some s ->
    Forall2 (sbh_rel c') ts us -> sbh_rel c' (t_sym f ts) (t_sym f us).
  Hypothesis HATT : forall c c' a u u' s,
    ctx_declared th1 c -> sbh_cb c = Some c' ->
    SO1 th1 c (t_att a u) = Some s -> SO1 th1 c (t_att a u') = Some s ->
    sbh_rel c' u u' -> sbh_rel c' (t_att a u) (t_att a u').
  Hypothesis HFK : forall c c' k u u' s,
    ctx_declared th1 c -> sbh_cb c = Some c' ->
    SO1 th1 c (t_fk k u) = Some s -> SO1 th1 c (t_fk k u') = Some s ->
    sbh_rel c' u u' -> sbh_rel c' (t_fk k u) (t_fk k u').
  Hypothesis HSUB : forall theta t s (sg : V -> tm1) (sg' : V -> tm2) p,
    SO1 th1 theta t = Some s ->
    (forall x s0, SO1 th1 theta (t_var x) = Some s0 -> back (sg x) = Some (sg' x)) ->
    back t = Some p -> back (tm_subst sg t) = Some (tm_subst sg' p).

  Lemma sbh_cb_decl c c' :
    ctx_declared th1 c -> sbh_cb c = Some c' -> ctx_declared th2 c'.
  Proof.
    revert c'. induction c as [|[x s] c IH]; intros c' Hd Hc; cbn in Hc.
    - injection Hc as <-. intros y s0 [].
    - destruct (sbh_sb s) as [s'|] eqn:Es; [|discriminate].
      destruct (sbh_cb c) as [r|] eqn:Er; [|discriminate].
      injection Hc as <-.
      intros y s0 [E|Hin].
      + injection E as <- <-.
        destruct (HD s (Hd x s (or_introl eq_refl))) as [s'' [Ea Eb]].
        rewrite Es in Ea. injection Ea as <-. exact Eb.
      + refine (IH r (fun z s1 Hz => Hd z s1 (or_intror Hz)) eq_refl y s0 Hin).
  Qed.

  Lemma sbh_cb_ex c : ctx_declared th1 c -> exists c', sbh_cb c = Some c'.
  Proof.
    induction c as [|[x s] c IH]; intro Hd; cbn.
    - exists []. reflexivity.
    - destruct (HD s (Hd x s (or_introl eq_refl))) as [s' [Ea _]]. rewrite Ea.
      destruct (IH (fun z s1 Hz => Hd z s1 (or_intror Hz))) as [r Er]. rewrite Er.
      exists ((x, s') :: r). reflexivity.
  Qed.

  Lemma sbh_cb_var c c' x s' :
    sbh_cb c = Some c' -> SO2 th2 c' (t_var x) = Some s' ->
    exists s, SO1 th1 c (t_var x) = Some s /\ sbh_sb s = Some s'.
  Proof.
    unfold sort_of. cbn [kb_sort].
    revert c'. induction c as [|[y s] c IH]; intros c' Hc Hx; cbn in Hc.
    - injection Hc as <-. cbn in Hx. discriminate.
    - destruct (sbh_sb s) as [s0|] eqn:Es; [|discriminate].
      destruct (sbh_cb c) as [r|] eqn:Er; [|discriminate].
      injection Hc as <-. cbn in Hx |- *.
      destruct (Vd x y) as [_|_].
      + injection Hx as <-. exists s. split; [reflexivity | exact Es].
      + exact (IH r eq_refl Hx).
  Qed.

  Lemma sbh_ws c t u : PV1 th1 c t u ->
    ctx_declared th1 c /\ exists s, SO1 th1 c t = Some s /\ SO1 th1 c u = Some s.
  Proof.
    intro H.
    exact (Proofs.base_decide_sound.well_sorted_gen _ _ _ _ _ _ _ _ _
      Vd Tyd Symd Fk1d Att1d G1d S1d Objd E1d _ _ _ _ H).
  Qed.

  Lemma sbh_main : forall c t u, PV1 th1 c t u ->
    forall c', sbh_cb c = Some c' -> sbh_rel c' t u.
  Proof.
    refine (Proofs.lit_bridge_b3.lb3_pv_mut V Ty E1 Sym Fk1 Att1 G1 S1 Obj
      Vd Tyd Symd Fk1d Att1d G1d S1d Objd E1d th1
      (fun c t u _ => forall c', sbh_cb c = Some c' -> sbh_rel c' t u)
      (fun c ts us _ => forall c', sbh_cb c = Some c' -> Forall2 (sbh_rel c') ts us)
      _ _ _ _ _ _ _ _ _ _).
    - (* refl *)
      intros c t s Hd Hs c' Hc.
      destruct (HS c c' t s Hd Hc Hs) as [p [s' [Ep [_ Hls]]]].
      exists p, p. split; [exact Ep|]. split; [exact Ep|].
      exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d th2 lok c' p s'
        (sbh_cb_decl c c' Hd Hc) Hls).
    - (* symm *)
      intros c t t' _ IH c' Hc.
      destruct (IH c' Hc) as [l [r [El [Er H]]]].
      exists r, l. split; [exact Er|]. split; [exact El|].
      exact (Proofs.lit_bridge.lit_provable_sym_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d th2 lok c' l r H).
    - (* trans *)
      intros c t t' t'' _ IH1 _ IH2 c' Hc.
      destruct (IH1 c' Hc) as [l [m [El [Em H1]]]].
      destruct (IH2 c' Hc) as [m' [r [Em' [Er H2]]]].
      rewrite Em in Em'. injection Em' as <-.
      exists l, r. split; [exact El|]. split; [exact Er|].
      exact (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d th2 lok c' l m r H1 H2).
    - (* ax *)
      intros c l r s Hin Hd Hl Hr c' Hc. exact (HAX c l r s Hin Hd Hl Hr c' Hc).
    - (* sym *)
      intros c f ts us s Hd _ IH Hl Hr c' Hc.
      exact (HSYM c c' f ts us s Hd Hc Hl Hr (IH c' Hc)).
    - (* att *)
      intros c a u u' s H IH Hl Hr c' Hc.
      destruct (sbh_ws c u u' H) as [Hd _].
      exact (HATT c c' a u u' s Hd Hc Hl Hr (IH c' Hc)).
    - (* fk *)
      intros c k u u' s H IH Hl Hr c' Hc.
      destruct (sbh_ws c u u' H) as [Hd _].
      exact (HFK c c' k u u' s Hd Hc Hl Hr (IH c' Hc)).
    - (* subst *)
      intros gamma theta t t' sg H IH Hdg Hm c' Hc.
      destruct (sbh_ws theta t t' H) as [Hdt [s [Hs1 Hs2]]].
      destruct (sbh_cb_ex theta Hdt) as [theta' Ht'].
      destruct (IH theta' Ht') as [l [r [El [Er HLP]]]].
      set (sg' := fun x => match back (sg x) with Some p => p | None => t_var x end).
      assert (Hsg : forall x s0, SO1 th1 theta (t_var x) = Some s0 ->
                      back (sg x) = Some (sg' x)).
      { intros x s0 Hx.
        destruct (HS gamma c' (sg x) s0 Hdg Hc (Hm x s0 Hx)) as [p [_ [Ep _]]].
        unfold sg'. rewrite Ep. reflexivity. }
      exists (tm_subst sg' l), (tm_subst sg' r).
      split; [exact (HSUB theta t s sg sg' l Hs1 Hsg El)|].
      split; [exact (HSUB theta t' s sg sg' r Hs2 Hsg Er)|].
      apply (sbh_lp_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d
               th2 lok theta' c' l r sg' HLP (sbh_cb_decl gamma c' Hdg Hc)).
      intros x s' Hx.
      destruct (sbh_cb_var theta theta' x s' Ht' Hx) as [s0 [Hx0 Es0]].
      destruct (HS gamma c' (sg x) s0 Hdg Hc (Hm x s0 Hx0)) as [p [s'' [Ep [Es'' Hls]]]].
      rewrite Es0 in Es''. injection Es'' as <-.
      unfold sg'. rewrite Ep. exact Hls.
    - (* nil *)
      intros c c' _. constructor.
    - (* cons *)
      intros c t u ts us _ IH1 _ IH2 c' Hc.
      constructor; [exact (IH1 c' Hc) | exact (IH2 c' Hc)].
  Qed.

End Transfer.
