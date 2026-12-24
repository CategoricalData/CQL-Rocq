(* Helper for rdec_sh_m_genval: in the tables of saturation, the first
   generator of the collage gets row 0, which is the first entry of both
   sat_rows and sat_nfs. Only the Ext monotonicity of saturation steps. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.base_talg
  Proofs.base_term.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section ExtSat.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable sc : schema V Ty En Sym Fk Att Obj.

Lemma nf0_ext (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) -> Ext st st'.
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - intro H. inversion H; subst. apply Ext_refl.
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w];
      intro H; try discriminate H; inversion H; subst.
    + unfold Ext; cbn [st_rows st_fks st_nfs st_fresh].
      split; [|split; [|split]].
      * exists []. rewrite app_nil_r. reflexivity.
      * exists [(t, x)]. reflexivity.
      * exists []. rewrite app_nil_r. reflexivity.
      * apply le_n.
    + apply Ext_refl.
Qed.

Lemma ext_dec1 (st : SS) k : Ext st (dec1 st k).
Proof.
  unfold Ext, dec1; cbn [st_rows st_fks st_nfs st_fresh].
  split; [|split; [|split]].
  - exists []. rewrite app_nil_r. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - apply le_n.
Qed.

Lemma ext_newst (st : SS) en t : Ext st (newst st en t).
Proof.
  unfold Ext, newst; cbn [st_rows st_fks st_nfs st_fresh].
  split; [|split; [|split]].
  - eexists. reflexivity.
  - eexists. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - lia.
Qed.

Lemma ext_finst (st : SS) x m : Ext st (finst st x m).
Proof.
  unfold Ext, finst; cbn [st_rows st_fks st_nfs st_fresh].
  split; [|split; [|split]].
  - exists []. rewrite app_nil_r. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - eexists. reflexivity.
  - apply le_n.
Qed.

Definition AddE (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    Ext st st'.

Lemma go_ext (q : QF) (n' : nat) (IH : AddE q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc = run_ok (st3, m) ->
    Ext st st3.
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H.
  - rewrite go_nil in H. inversion H; subst. apply Ext_refl.
  - rewrite go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (IH _ _ _ _ _ Ea) as E1.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    pose proof (nf0_ext _ _ _ _ _ _ Enf) as E2.
    exact (Ext_trans _ _ _ E1 (Ext_trans _ _ _ E2 (IHfs _ _ _ _ H))).
Qed.

Lemma add_ext (q : QF) : forall n, AddE q n.
Proof.
  induction n as [|n' IH]; unfold AddE; intros st en t st' b H.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + inversion H; subst.
      exact (Ext_trans _ _ _ (ext_dec1 st k) (nf0_ext _ _ _ _ _ _ E1)).
    + revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst.
      pose proof (go_ext q n' IH t _ _ _ _ _ E3) as G.
      exact (Ext_trans _ _ _ (ext_dec1 st k)
        (Ext_trans _ _ _ (nf0_ext _ _ _ _ _ _ E1)
          (Ext_trans _ _ _ (ext_newst st1 en t)
            (Ext_trans _ _ _ G (ext_finst st3 (st_fresh st1) m))))).
Qed.

Lemma lg_ext (q : QF) (n : nat) (HA : AddE q n) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n gs st ch = run_ok (st', ch') ->
    Ext st st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H.
  - rewrite lg_nil in H. inversion H; subst. apply Ext_refl.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (Ext_trans _ _ _ (HA _ _ _ _ _ Ea) (IHgs _ _ _ _ H)).
Qed.

Lemma lr_ext (q : QF) (n : nat) (HA : AddE q n) (fk : Fk) (e2 : En) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 rs st ch = run_ok (st', ch') ->
    Ext st st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H.
  - rewrite lr_nil in H. inversion H; subst. apply Ext_refl.
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (Ext_trans _ _ _ (HA _ _ _ _ _ Ea) (IHrs _ _ _ _ H)).
Qed.

Lemma lf_ext (q : QF) (n : nat) (HA : AddE q n) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fs st ch = run_ok (st', ch') ->
    Ext st st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H.
  - rewrite lf_nil in H. inversion H; subst. apply Ext_refl.
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    exact (Ext_trans _ _ _ (lr_ext q n HA fk e2 _ _ _ _ _ Er) (IHfs _ _ _ _ H)).
Qed.

Lemma s1_ext (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddE q n) (st st1 : SS) (b : bool) :
  saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st = run_ok (st1, b) ->
  Ext st st1.
Proof.
  rewrite saturate1_eq. 
  destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n
              (first_keys Gen_eq_dec (col_gens C)) st false)
    as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
  exact (Ext_trans _ _ _ (lg_ext q n HA _ _ _ _ _ Eg)
           (lf_ext q n HA _ _ _ _ _ Es)).
Qed.

Lemma loop_ext (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddE q n) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    Ext st st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    pose proof (s1_ext q C n HA _ _ _ Es) as E1.
    destruct b.
    + exact (Ext_trans _ _ _ E1 (IHr st1 st' H)).
    + inversion H; subst. exact E1.
Qed.

(* add on the empty state makes row 0 the first row and first nfs entry. *)
Lemma add_first (q : QF) (n : nat) (k : nat) (en : En) (t : TM) (st' : SS) (b : bool) :
  add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n (mk_sat_state [] [] [] 0 k) en t
    = run_ok (st', b) ->
  (exists a, st_rows st' = (0, (en, t)) :: a) /\
  (exists c, st_nfs st' = (t, 0) :: c).
Proof.
  destruct n as [|n'].
  - rewrite add_zero. intro H. discriminate H.
  - rewrite add_succ. cbn [st_steps].
    destruct k as [|k]; [intro H; discriminate H|].
    unfold dec1; cbn [st_rows st_fks st_nfs st_fresh].
    rewrite nf0_unfold. cbn [st_rows st_nfs nfs_lookup rows_of filter map].
    unfold scan_ref. cbn [st_nfs nfs_lookup].
    destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                (fks_from En_eq_dec Fk_eq_dec sc en)
                (newst (mk_sat_state [] [] [] 0 k) en t) [])
      as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
    inversion H; subst.
    pose proof (go_ext q n' (add_ext q n') t _ _ _ _ _ E3) as G.
    destruct G as [[a Ra] [[c Nc] _]].
    unfold finst; cbn [st_rows st_nfs].
    unfold newst in Ra, Nc; cbn [st_rows st_nfs st_fresh] in Ra, Nc.
    split; [exists a|exists c]; [rewrite Ra|rewrite Nc]; reflexivity.
Qed.

Lemma ext_cons_rows (st st' : SS) x a :
  Ext st st' -> st_rows st = x :: a -> exists a', st_rows st' = x :: a'.
Proof.
  intros [[r R] _] H. rewrite R, H. exists (a ++ r). reflexivity.
Qed.

Lemma ext_cons_nfs (st st' : SS) x a :
  Ext st st' -> st_nfs st = x :: a -> exists a', st_nfs st' = x :: a'.
Proof.
  intros [_ [[r R] _]] H. rewrite R, H. exists (a ++ r). reflexivity.
Qed.

Lemma saturate_first
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) g en gs :
  first_keys Gen_eq_dec (col_gens C) = (g, en) :: gs ->
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  (exists a, sat_rows T = (0, (en, t_gen g)) :: a) /\
  (exists c, sat_nfs T = (t_gen g, 0) :: c).
Proof.
  intros HG H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w]; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why]; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro H; discriminate H].
  intro H. inversion H; subst T. cbn [sat_rows sat_nfs].
  rewrite sat_loop_succ in EL. revert EL.
  destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel
              (mk_sat_state [] [] [] 0 fuel)) as [[st1 b]|w] eqn:Es;
    intro EL; try discriminate EL.
  assert (E1 : (exists a, st_rows st1 = (0, (en, t_gen g)) :: a) /\
               (exists c, st_nfs st1 = (t_gen g, 0) :: c)).
  { revert Es. rewrite saturate1_eq. rewrite HG. rewrite lg_cons.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel
                (mk_sat_state [] [] [] 0 fuel) en (t_gen g))
      as [[sta b0]|w] eqn:Ea; intro Es; [|discriminate Es].
    destruct (add_first q fuel fuel en (t_gen g) sta b0 Ea) as [[a Ra] [c Nc]].
    revert Es.
    destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc fuel gs sta (orb false b0))
      as [[stb chb]|w] eqn:Eg; intro Es; [|discriminate Es].
    pose proof (lg_ext q fuel (add_ext q fuel) _ _ _ _ _ Eg) as X1.
    pose proof (lf_ext q fuel (add_ext q fuel) _ _ _ _ _ Es) as X2.
    pose proof (Ext_trans _ _ _ X1 X2) as X.
    split.
    - exact (ext_cons_rows _ _ _ _ X Ra).
    - exact (ext_cons_nfs _ _ _ _ X Nc). }
  assert (X : Ext st1 st).
  { destruct b.
    - exact (loop_ext q C fuel (add_ext q fuel) _ _ _ EL).
    - inversion EL; subst. apply Ext_refl. }
  destruct E1 as [[a Ra] [c Nc]]. split.
  - exact (ext_cons_rows _ _ _ _ X Ra).
  - exact (ext_cons_nfs _ _ _ _ X Nc).
Qed.

End ExtSat.
