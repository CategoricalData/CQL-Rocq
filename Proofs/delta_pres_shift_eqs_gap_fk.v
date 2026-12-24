(* Gap D1 of piece delta-pres-shift-eqs:
   dpse_gap_fk of Proofs/delta_pres_shift_eqs_reduce.v.
   Route: (1) a new saturation invariant: the keys of a row's entry in
   sat_fks are foreign keys of S out of that row's entity (the map is
   built by add's go over fks_from); (2) one step of the tables: if
   y(tm)'s tables send xm along k2 to ym, then y(t)'s tables send
   dpse_row xm along k2 to dpse_row ym (path terms, the transform
   tt:= ks(tt) of ytab_nf_compose_b, row-distinctness of y(t));
   (3) induction on M's path for the foreign key. M need not be well
   formed. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate.
From CqlCoq Require Spec.base_term_type Spec.base_schema_check
  Spec.base_mapping Spec.base_talg Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.delta_inst
  Spec.pi_repr Spec.pi_inst Spec.pi_universal Spec.pi_fk_path_comp
  Spec.prov_eq_cong_declared Spec.delta_pres_shift_eqs.
From CqlCoq Require Proofs.base_saturate Proofs.base_saturate_correct
  Proofs.pi_repr Proofs.prov_eq_transform_cong Proofs.ytab_nf_compose_b
  Proofs.delta_pres_shift_eqs_reduce.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* 1. The saturation invariant: fks entries are keyed by fks_from.     *)
(* ------------------------------------------------------------------ *)

Section SatF.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable sc : schema V Ty En Sym Fk Att Obj.

Definition FI (st : SS) : Prop :=
  forall x m, In (x, m) (st_fks st) -> exists e t, In (x, (e, t)) (st_rows st) /\
    forall fk y, In (fk, y) m -> In fk (map fst (fks_from En_eq_dec Fk_eq_dec sc e)).

Definition RS (st st' : SS) : Prop :=
  forall r, In r (st_rows st) -> In r (st_rows st').

Lemma FI_grow (st st' : SS) :
  FI st -> RS st st' -> st_fks st' = st_fks st -> FI st'.
Proof.
  intros H R F x m Hin. rewrite F in Hin.
  destruct (H x m Hin) as (e & t & Hr & Hm).
  exists e, t. split; [apply R; exact Hr|exact Hm].
Qed.

Lemma nf0_rf (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  st_rows st' = st_rows st /\ st_fks st' = st_fks st.
Proof.
  rewrite Proofs.base_saturate.nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|].
  - intro H. inversion H; subst. split; reflexivity.
  - destruct (Proofs.base_saturate.scan_ref q t (rows_of En_eq_dec (st_rows st) en))
      as [[x|]|w];
      intro H; try discriminate H; inversion H; subst; split; reflexivity.
Qed.

Definition AddF (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    FI st -> FI st' /\ RS st st'.

Lemma go_f (q : QF) (n' : nat) (IH : AddF q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc
      = run_ok (st3, m) ->
    FI st ->
    FI st3 /\ RS st st3 /\
    (forall fk y, In (fk, y) m -> In fk (map fst acc) \/ In fk (map fst fs)).
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H HF.
  - rewrite Proofs.base_saturate.go_nil in H. inversion H; subst.
    refine (conj HF (conj (fun r h => h) _)).
    intros fk y Hy. left. apply in_rev in Hy. apply (in_map fst) in Hy. exact Hy.
  - rewrite Proofs.base_saturate.go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b Ea HF) as [HF1 R1].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct (nf0_rf _ _ _ _ _ _ Enf) as [R2 F2].
    assert (R12 : RS st1 st2) by (intros r h; rewrite R2; exact h).
    pose proof (FI_grow st1 st2 HF1 R12 F2) as HF2.
    destruct (IHfs st2 ((fk, y) :: acc) st3 m H HF2) as [HF3 [R3 M3]].
    refine (conj HF3 (conj (fun r h => R3 r (R12 r (R1 r h))) _)).
    intros fk0 y0 Hy. destruct (M3 fk0 y0 Hy) as [[Hh|Hh]|Hh].
    + right. left. exact Hh.
    + left. exact Hh.
    + right. right. exact Hh.
Qed.

Lemma add_f (q : QF) : forall n, AddF q n.
Proof.
  induction n as [|n' IH]; unfold AddF; intros st en t st' b H HF.
  - rewrite Proofs.base_saturate.add_zero in H. discriminate H.
  - rewrite Proofs.base_saturate.add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (Proofs.base_saturate.dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + destruct (nf0_rf _ _ _ _ _ _ E1) as [R1 F1].
      inversion H; subst.
      assert (R : RS st st') by (intros r h; rewrite R1; exact h).
      exact (conj (FI_grow st st' HF R F1) R).
    + destruct (nf0_rf _ _ _ _ _ _ E1) as [R1 F1].
      assert (R01 : RS st st1) by (intros r h; rewrite R1; exact h).
      pose proof (FI_grow st st1 HF R01 F1) as HF1.
      revert H.
      destruct (Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en)
                  (Proofs.base_saturate.newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst.
      assert (Rn : RS st1 (Proofs.base_saturate.newst st1 en t)).
      { intros r h. unfold Proofs.base_saturate.newst; cbn [st_rows].
        apply in_or_app. left. exact h. }
      assert (HFn : FI (Proofs.base_saturate.newst st1 en t)).
      { apply (FI_grow st1 _ HF1 Rn). reflexivity. }
      destruct (go_f q n' IH t _ _ _ _ _ E3 HFn) as [HF3 [R3 M3]].
      assert (Hrow : In (st_fresh st1, (en, t)) (st_rows st3)).
      { apply R3. unfold Proofs.base_saturate.newst; cbn [st_rows].
        apply in_or_app. right. left. reflexivity. }
      split.
      * intros x m0 Hin. unfold Proofs.base_saturate.finst in Hin; cbn [st_fks] in Hin.
        unfold Proofs.base_saturate.finst; cbn [st_rows].
        apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
        -- exact (HF3 x m0 Hin).
        -- inversion Hin; subst. exists en, t. split; [exact Hrow|].
           intros fk y Hy. destruct (M3 fk y Hy) as [[]|Hh]. exact Hh.
      * intros r h. unfold Proofs.base_saturate.finst; cbn [st_rows].
        exact (R3 r (Rn r (R01 r h))).
Qed.

Lemma lg_f (q : QF) (n : nat) :
  forall gs (st : SS) ch st' ch',
    Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n gs st ch
      = run_ok (st', ch') ->
    FI st -> FI st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H HP.
  - rewrite Proofs.base_saturate.lg_nil in H. inversion H; subst. exact HP.
  - rewrite Proofs.base_saturate.lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IHgs st1 (orb ch b) st' ch' H (proj1 (add_f q n st e0 _ st1 b Ea HP))).
Qed.

Lemma lr_f (q : QF) (n : nat) (fk : Fk) (e2 : En) :
  forall rs (st : SS) ch st' ch',
    Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 rs st ch
      = run_ok (st', ch') ->
    FI st -> FI st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H HP.
  - rewrite Proofs.base_saturate.lr_nil in H. inversion H; subst. exact HP.
  - rewrite Proofs.base_saturate.lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IHrs st1 (orb ch b) st' ch' H (proj1 (add_f q n st e2 _ st1 b Ea HP))).
Qed.

Lemma lf_f (q : QF) (n : nat) :
  forall fs (st : SS) ch st' ch',
    Proofs.base_saturate.lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fs st ch
      = run_ok (st', ch') ->
    FI st -> FI st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H HP.
  - rewrite Proofs.base_saturate.lf_nil in H. inversion H; subst. exact HP.
  - rewrite Proofs.base_saturate.lf_cons in H. revert H.
    destruct (Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    exact (IHfs st1 ch1 st' ch' H (lr_f q n fk e2 _ st ch st1 ch1 Er HP)).
Qed.

Lemma loop_f (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    FI st -> FI st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HP.
  - rewrite Proofs.base_saturate.sat_loop_zero in H. discriminate H.
  - rewrite Proofs.base_saturate.sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    assert (HP1 : FI st1).
    { rewrite Proofs.base_saturate.saturate1_eq in Es. revert Es.
      destruct (Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n
                  (first_keys Gen_eq_dec (col_gens C)) st false)
        as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
      exact (lf_f q n _ sta cha st1 b Es (lg_f q n _ st false sta cha Eg HP)). }
    destruct b.
    + exact (IHr st1 st' H HP1).
    + inversion H; subst. exact HP1.
Qed.

Lemma sat_f
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  forall x m, In (x, m) (sat_fks T) -> exists e t, In (x, (e, t)) (sat_rows T) /\
    forall fk y, In (fk, y) m -> In fk (map fst (fks_from En_eq_dec Fk_eq_dec sc e)).
Proof.
  intro H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w]; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why]; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro H; discriminate H].
  intro H. inversion H; subst T. cbn [sat_rows sat_fks].
  apply (loop_f q C fuel _ _ _ EL).
  intros x m Hin. destruct Hin.
Qed.

End SatF.

Print Assumptions sat_f.

(* ------------------------------------------------------------------ *)
(* 2. One step of the tables of y(tm) and y(t).                        *)
(* ------------------------------------------------------------------ *)

Module YB := Proofs.ytab_nf_compose_b.
Import Spec.pi_repr.

Section Step.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
Local Abbreviation COL := (collage V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Variable d : decider V Ty En Sym Fk Att unit Empty_set Obj COL.
Variable fuel : nat.
Variables (S : SCH) (t tm : En) (YT YTm : TAB) (ks : list Fk).

Hypothesis HT : Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t
                = Spec.pi_repr.rr_ok YT.
Hypothesis HTm : Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tm
                 = Spec.pi_repr.rr_ok YTm.
Hypothesis SP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec En_eq_dec
  (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT.
Hypothesis SPm : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec En_eq_dec
  (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm) YTm.
Hypothesis Hks : Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm.

(* dpse_row, unfolded. *)
Definition st_row (xm : nat) : option nat :=
  match sat_repr YTm xm with
  | None => None
  | Some rep => Spec.base_talg.talg_nf Fk_eq_dec ud YT
                  (Spec.pi_fk_path_comp.pfc_shift ks rep)
  end.

(* The keys of a row's fks entry in y(tm)'s tables are foreign keys of
   S out of the row's entity. *)
Lemma st_fk_src (xm ym : nat) (e : En) (r : TM) (k2 : Fk) :
  In (xm, (e, r)) (sat_rows YTm) ->
  sat_fk Fk_eq_dec YTm k2 xm = Some ym ->
  exists e2, key_lookup Fk_eq_dec k2 (sch_fks S) = Some (e, e2).
Proof.
  intros Hin H.
  destruct (Proofs.pi_repr.pr_ok_sat En_eq_dec Fk_eq_dec ud d fuel S tt tm YTm HTm)
    as [_ Hs].
  unfold saturate_inst in Hs.
  pose proof (sat_f En_eq_dec Fk_eq_dec ud _ d fuel _ YTm Hs) as FIm.
  unfold sat_fk in H.
  destruct (key_lookup Nat.eq_dec xm (sat_fks YTm)) as [m|] eqn:Em; [|discriminate H].
  apply Proofs.base_saturate.key_lookup_in in Em.
  apply Proofs.base_saturate.key_lookup_in in H.
  destruct (FIm xm m Em) as (e0 & t0 & Hr0 & Hm).
  destruct SPm as [ND _].
  pose proof (Proofs.base_saturate_correct.nodup_fun _ _ _ _ ND Hr0 Hin) as E0.
  injection E0 as -> ->.
  pose proof (Hm k2 ym H) as Hk. cbn [Spec.pi_repr.repr_pres inst_sch] in Hk.
  apply in_map_iff in Hk. destruct Hk as [[k e2] [Ek Hk]]. cbn [fst] in Ek. subst k.
  exists e2. exact (Proofs.base_saturate_correct.fks_from_key En_eq_dec Fk_eq_dec
                      S e e2 k2 Hk).
Qed.

Lemma st_step (k2 : Fk) (xm ym x : nat) :
  sat_fk Fk_eq_dec YTm k2 xm = Some ym ->
  st_row xm = Some x ->
  exists y, sat_fk Fk_eq_dec YT k2 x = Some y /\ st_row ym = Some y.
Proof.
  intros Hf Hx. unfold st_row in Hx.
  destruct (sat_repr YTm xm) as [rep|] eqn:Er; [|discriminate Hx].
  destruct (YB.yb_repr_in V Ty En Sym Fk Att Obj YTm xm rep Er) as [e Hin].
  destruct (YB.yb_path_row V Ty En Sym Fk Att Obj Fk_eq_dec En_eq_dec d fuel
              S tm YTm xm e rep HTm Hin) as [p [-> Hp]].
  destruct (st_fk_src xm ym e _ k2 Hin Hf) as [e2 Hk2].
  assert (Hp2 : Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec S tm (p ++ [k2]) = Some e2).
  { rewrite YB.yb_fpe_app, Hp. cbn [Spec.pi_repr.fk_path_end]. rewrite Hk2.
    destruct (En_eq_dec e e) as [_|N]; [reflexivity|exfalso; apply N; reflexivity]. }
  pose proof (YB.yb_sort V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S tm (p ++ [k2]) e2 Hp2)
    as Hs2.
  rewrite Proofs.pi_repr.pr_fk_path_snoc in Hs2.
  pose proof SPm as [NDm [_ [_ [_ [Fm _]]]]].
  destruct (Fm xm e e2 _ k2 Hin Hs2) as [y0 [r' [Hy0 [Hin' Hpr]]]].
  rewrite Hf in Hy0. injection Hy0 as <-.
  destruct (YB.yb_path_row V Ty En Sym Fk Att Obj Fk_eq_dec En_eq_dec d fuel
              S tm YTm ym e2 r' HTm Hin') as [p' [-> Hp']].
  assert (Er' : sat_repr YTm ym = Some (fk_path p' gen)).
  { unfold sat_repr. rewrite (YB.yb_kl_in _ _ _ NDm Hin'). reflexivity. }
  unfold st_row. rewrite Er'.
  rewrite YB.yb_shift in Hx |- *.
  (* the y(tm) equation, carried to y(t) *)
  rewrite <- Proofs.pi_repr.pr_fk_path_snoc in Hpr.
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En Sym
              Fk Att unit Empty_set unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec ud ed ud ed Obj_eq_dec En_eq_dec
              (YB.yb_tf V Ty En Sym Fk Att Obj S t tm ks) eq_refl
              (YB.yb_tf_valid V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t tm ks Hks)
              _ _ Hpr) as [u [u' [Hu [Hu' Huu]]]].
  rewrite YB.yb_tf_apply in Hu, Hu'. injection Hu as <-. injection Hu' as <-.
  cbn [YB.yb_tf Spec.base_transform.tf_dst] in Huu.
  (* the left side: sat_fk YT k2 x is the row of ks ++ p ++ [k2] *)
  assert (EL : sat_fk Fk_eq_dec YT k2 x
               = Spec.base_talg.talg_nf Fk_eq_dec ud YT (fk_path (ks ++ p ++ [k2]) gen)).
  { rewrite app_assoc, Proofs.pi_repr.pr_fk_path_snoc. cbn [Spec.base_talg.talg_nf].
    rewrite Hx. reflexivity. }
  rewrite EL.
  assert (HL : Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ p ++ [k2])
               = Some e2).
  { rewrite YB.yb_fpe_app, Hks. exact Hp2. }
  assert (HR : Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ p') = Some e2).
  { rewrite YB.yb_fpe_app, Hks. exact Hp'. }
  destruct SP as [_ [_ [Tt [Dist _]]]].
  destruct (Tt e2 _ (YB.yb_sort V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                       Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t _ e2 HL))
    as [x1 [r1 [Hx1 [Hin1 Hp1]]]].
  destruct (Tt e2 _ (YB.yb_sort V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                       Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t _ e2 HR))
    as [x2 [r2 [Hx2 [Hin2 Hp2']]]].
  assert (E12 : x1 = x2).
  { apply (Dist x1 x2 e2 e2 r1 r2 Hin1 Hin2).
    unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact Hp1|].
    eapply Spec.base_decide_sound.pv_trans; [exact Huu|exact Hp2']. }
  rewrite <- YB.yb_nf in Hx1, Hx2. rewrite Hx1, Hx2, E12.
  exists x2. split; reflexivity.
Qed.


Lemma st_path (En1 Fk1 Att1 : Type) (p : list Fk) :
  forall (xm ym x : nat),
    Spec.delta_inst.delta_path V Ty Sym En1 Fk1 Att1 En Fk Att unit Empty_set Obj
      Fk_eq_dec YTm p xm = Spec.delta_inst.dl_ok ym ->
    st_row xm = Some x ->
    exists y,
      Spec.delta_inst.delta_path V Ty Sym En1 Fk1 Att1 En Fk Att unit Empty_set Obj
        Fk_eq_dec YT p x = Spec.delta_inst.dl_ok y /\ st_row ym = Some y.
Proof.
  induction p as [|k p IH]; intros xm ym x Hp Hx.
  - cbn [Spec.delta_inst.delta_path] in Hp |- *. injection Hp as <-.
    exists x. split; [reflexivity|exact Hx].
  - cbn [Spec.delta_inst.delta_path] in Hp |- *.
    destruct (sat_fk Fk_eq_dec YTm k xm) as [zm|] eqn:Ez; [|discriminate Hp].
    destruct (st_step k xm zm x Ez Hx) as [z [Ez' Hz]].
    rewrite Ez'. exact (IH zm ym z Hp Hz).
Qed.

End Step.


Print Assumptions st_step.

(* ------------------------------------------------------------------ *)
(* 3. D1.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma dpse_gap_fk_proof : Proofs.delta_pres_shift_eqs_reduce.dpse_gap_fk.
Proof.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_gap_fk,
    Proofs.delta_pres_shift_eqs_reduce.dpse_fk_at,
    Proofs.delta_pres_shift_eqs_reduce.dpse_hyps.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm
    (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks)
    r r' en e2 k x x' Hr Hk Hf Hx Hx'.
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ t YT HT Hans) as SP.
  pose proof (YB.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                _ tm YTm HTm Hansm) as SPm.
  rewrite YB.yb_pend in Hks.
  unfold Spec.delta_inst.delta_fk in Hf |- *.
  destruct (Spec.base_mapping.map_fk_img Fk1_eq_dec M k) as [[a p]|];
    [|discriminate Hf].
  destruct (Spec.delta_inst.delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
              Empty_set Obj Fk2_eq_dec YTm p (snd r)) as [ym|w] eqn:Ep;
    cbn [Spec.delta_inst.dl_bind] in Hf; [|discriminate Hf].
  destruct (key_lookup Fk1_eq_dec k (sch_fks (Spec.base_mapping.map_src M)))
    as [[e1 en']|] eqn:Ek; [|discriminate Hf].
  injection Hf as <-. cbn [snd fst] in Hx' |- *.
  destruct (st_path V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel _ t tm YT YTm
              ks HTm SP SPm Hks En1 Fk1 Att1 p (snd r) ym x Ep Hx)
    as [y [Ey Hy]].
  rewrite Ey. cbn [Spec.delta_inst.dl_bind].
  change (st_row V Ty En2 Sym Fk2 Att2 Obj Fk2_eq_dec YT YTm ks ym = Some x') in Hx'.
  rewrite Hy in Hx'. injection Hx' as ->. reflexivity.
Qed.

Print Assumptions dpse_gap_fk_proof.
