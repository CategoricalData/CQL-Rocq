(* Helper for ecl_w2_lhs_iff: every foreign-key entry of the tables made
   by saturation is for a foreign key whose source is the row's entity
   (sat_presents alone does not say this).  Invariant FI of the loop,
   following base_saturate_correct's XInv / add_x. *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_collage Spec.base_saturate
  Proofs.base_saturate Proofs.base_saturate_correct.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section FIs.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable sc : schema V Ty En Sym Fk Att Obj.

Definition ecl_FI (st : SS) : Prop :=
  forall x m, In (x, m) (st_fks st) -> exists e t, In (x, (e, t)) (st_rows st) /\
    forall fk y, In (fk, y) m -> exists e2,
      key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e, e2).

Definition ecl_GrR (st st' : SS) : Prop :=
  forall r, In r (st_rows st) -> In r (st_rows st').

Lemma ecl_FI_grow (st st' : SS) :
  ecl_FI st -> st_rows st' = st_rows st -> st_fks st' = st_fks st -> ecl_FI st'.
Proof.
  intros H R F x m Hin. rewrite F in Hin. rewrite R.
  exact (H x m Hin).
Qed.

Lemma ecl_FI_init (fuel : nat) : ecl_FI (mk_sat_state [] [] [] 0 fuel).
Proof. intros x m H. destruct H. Qed.

Definition ecl_AddF (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    ecl_FI st -> ecl_FI st' /\ ecl_GrR st st'.

Lemma ecl_go_f (q : QF) (n' : nat) (IH : ecl_AddF q n') (t : TM) (en0 : En) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs -> key_lookup Fk_eq_dec fk (sch_fks sc) = Some (en0, e)) ->
    ecl_FI st ->
    (forall fk y, In (fk, y) acc -> exists e2, key_lookup Fk_eq_dec fk (sch_fks sc) = Some (en0, e2)) ->
    ecl_FI st3 /\ ecl_GrR st st3 /\
    (forall fk y, In (fk, y) m -> exists e2, key_lookup Fk_eq_dec fk (sch_fks sc) = Some (en0, e2)).
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs HX Hacc.
  - rewrite go_nil in H. inversion H; subst.
    refine (conj HX (conj (fun r h => h) _)).
    intros fk y Hy. apply (Hacc fk y). apply in_rev. exact Hy.
  - rewrite go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b Ea HX) as [HX1 G1].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct (nf0_x En_eq_dec Fk_eq_dec Gen_eq_dec _ _ _ _ _ _ Enf) as (R2 & F2 & L2 & N2 & Y2).
    pose proof (ecl_FI_grow st1 st2 HX1 R2 F2) as HX2.
    assert (Hacc2 : forall fk0 y0, In (fk0, y0) ((fk, y) :: acc) ->
                exists e2, key_lookup Fk_eq_dec fk0 (sch_fks sc) = Some (en0, e2)).
    { intros fk0 y0 [Hh|Hh].
      - injection Hh as <- <-. exists e. apply Hfs. left. reflexivity.
      - exact (Hacc fk0 y0 Hh). }
    destruct (IHfs st2 ((fk, y) :: acc) st3 m H
                (fun fk0 e0 h => Hfs fk0 e0 (or_intror h)) HX2 Hacc2)
      as [HX3 [G3 M3]].
    refine (conj HX3 (conj _ M3)).
    intros r h. apply G3. rewrite R2. apply G1. exact h.
Qed.

Lemma ecl_add_f (q : QF) : forall n, ecl_AddF q n.
Proof.
  induction n as [|n' IH]; unfold ecl_AddF; intros st en t st' b H HX.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    assert (HX0 : ecl_FI (dec1 st k)) by exact HX.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + destruct (nf0_x En_eq_dec Fk_eq_dec Gen_eq_dec _ _ _ _ _ _ E1) as (R1 & F1 & L1 & N1 & _).
      inversion H; subst.
      split; [exact (ecl_FI_grow _ _ HX0 R1 F1)|].
      intros r h. rewrite R1. exact h.
    + destruct (nf0_x En_eq_dec Fk_eq_dec Gen_eq_dec _ _ _ _ _ _ E1) as (R1 & F1 & L1 & N1 & _).
      pose proof (ecl_FI_grow _ _ HX0 R1 F1) as HX1.
      assert (G1 : ecl_GrR st st1).
      { intros r h. rewrite R1. exact h. }
      revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst.
      assert (HXn : ecl_FI (newst st1 en t)).
      { intros x m0 Hin. unfold newst in Hin. cbn [st_fks] in Hin.
        destruct (HX1 x m0 Hin) as (e0 & t0 & Hr & Hm).
        exists e0, t0. split; [|exact Hm].
        unfold newst. cbn [st_rows]. apply in_or_app. left. exact Hr. }
      assert (Gn : ecl_GrR st1 (newst st1 en t)).
      { intros r h. unfold newst. cbn [st_rows]. apply in_or_app. left. exact h. }
      destruct (ecl_go_f q n' IH t en _ _ _ _ _ E3
                  (fun fk e h => fks_from_key En_eq_dec Fk_eq_dec sc en e fk h) HXn
                  (fun fk y (h : In (fk, y) []) => False_ind _ h)) as [HX3 [G3 M3]].
      assert (Hrow : In (st_fresh st1, (en, t)) (st_rows st3)).
      { apply G3. unfold newst; cbn [st_rows].
        apply in_or_app. right. left. reflexivity. }
      split.
      * intros x m0 Hin. unfold finst in Hin. cbn [st_fks] in Hin.
        apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
        -- destruct (HX3 x m0 Hin) as (e0 & t0 & Hr & Hm).
           exists e0, t0. split; [unfold finst; cbn [st_rows]; exact Hr|exact Hm].
        -- inversion Hin; subst. exists en, t. split; [unfold finst; cbn [st_rows]; exact Hrow|exact M3].
      * intros r h. unfold finst; cbn [st_rows].
        apply G3. apply Gn. apply G1. exact h.
Qed.

End FIs.

Section FIsat.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).

Lemma ecl_sat_fk_src
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  forall x m, In (x, m) (sat_fks T) -> exists e t, In (x, (e, t)) (sat_rows T) /\
    forall fk y, In (fk, y) m -> exists e2,
      key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e, e2).
Proof.
  intro H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w]; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why]; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro H; discriminate H].
  intro H. inversion H; subst T. cbn [sat_rows sat_fks sat_nfs].
  clear H.
  assert (Hloop : forall rounds (st0 st' : sat_state V Ty En Sym Fk Att Gen Sk Obj),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel rounds st0 = run_ok st' ->
    ecl_FI Fk_eq_dec sc st0 -> ecl_FI Fk_eq_dec sc st').
  { intro rounds. induction rounds as [|r IHr]; intros st0 st' H' HP.
    - rewrite sat_loop_zero in H'. discriminate H'.
    - rewrite sat_loop_succ in H'. revert H'.
      destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel st0)
        as [[st1 b]|w] eqn:Es; intro H'; try discriminate H'.
      assert (HP1 : ecl_FI Fk_eq_dec sc st1).
      { rewrite saturate1_eq in Es. revert Es.
        destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel
                    (first_keys Gen_eq_dec (col_gens C)) st0 false)
          as [[sta cha]|w'] eqn:Eg; intro Es; [|discriminate Es].
        (* lg: gens *)
        assert (HLG : forall gs (s0 : sat_state V Ty En Sym Fk Att Gen Sk Obj) ch s1 ch1,
                  lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel gs s0 ch = run_ok (s1, ch1) ->
                  ecl_FI Fk_eq_dec sc s0 -> ecl_FI Fk_eq_dec sc s1).
        { intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros s0 ch s1 ch1 Hl HP0.
          - rewrite lg_nil in Hl. inversion Hl; subst. exact HP0.
          - rewrite lg_cons in Hl. revert Hl.
            destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel s0 e0 (t_gen g0))
              as [[s2 b2]|w2] eqn:Ea; intro Hl; [|discriminate Hl].
            pose proof (proj1 (ecl_add_f En_eq_dec Fk_eq_dec Gen_eq_dec sc q fuel s0 e0 _ s2 b2 Ea HP0)) as HP2.
            exact (IHgs s2 (orb ch b2) s1 ch1 Hl HP2). }
        pose proof (HLG _ _ _ _ _ Eg HP) as HPa.
        assert (HLR : forall fk e2 rs (s0 : sat_state V Ty En Sym Fk Att Gen Sk Obj) ch s1 ch1,
                  lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel fk e2 rs s0 ch = run_ok (s1, ch1) ->
                  ecl_FI Fk_eq_dec sc s0 -> ecl_FI Fk_eq_dec sc s1).
        { intros fk e2 rs. induction rs as [|[x0 r0] rs' IHrs]; intros s0 ch s1 ch1 Hl HP0.
          - rewrite lr_nil in Hl. inversion Hl; subst. exact HP0.
          - rewrite lr_cons in Hl. revert Hl.
            destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel s0 e2 (t_fk fk r0))
              as [[s2 b2]|w2] eqn:Ea; intro Hl; [|discriminate Hl].
            pose proof (proj1 (ecl_add_f En_eq_dec Fk_eq_dec Gen_eq_dec sc q fuel s0 e2 _ s2 b2 Ea HP0)) as HP2.
            exact (IHrs s2 (orb ch b2) s1 ch1 Hl HP2). }
        assert (HLF : forall fs (s0 : sat_state V Ty En Sym Fk Att Gen Sk Obj) ch s1 ch1,
                  lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel fs s0 ch = run_ok (s1, ch1) ->
                  ecl_FI Fk_eq_dec sc s0 -> ecl_FI Fk_eq_dec sc s1).
        { intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros s0 ch s1 ch1 Hl HP0.
          - rewrite lf_nil in Hl. inversion Hl; subst. exact HP0.
          - rewrite lf_cons in Hl. revert Hl.
            destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel fk e2
                        (rows_of En_eq_dec (st_rows s0) e1) s0 ch)
              as [[s2 c2]|w2] eqn:Er; intro Hl; [|discriminate Hl].
            exact (IHfs s2 c2 s1 ch1 Hl (HLR _ _ _ _ _ _ _ Er HP0)). }
        exact (HLF _ _ _ _ _ Es HPa). }
      destruct b.
      + exact (IHr st1 st' H' HP1).
      + inversion H'; subst. exact HP1. }
  exact (Hloop _ _ _ EL (ecl_FI_init Fk_eq_dec sc fuel)).
Qed.

End FIsat.
