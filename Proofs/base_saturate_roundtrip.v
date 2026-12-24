(* The round trip of saturation: for J = saturate... (run_ok J), the row
   of a row's representative is that row (talg_nf J t = Some x for each
   row (x, (e, t)) of J, and sat_repr / talg_nf agree on sat_en rows).
   Moved out of Proofs/delta_inst_valid.v so that other rows can import it.
   Helper lemmas only; no statement of Spec is proved here. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.base_talg
  Proofs.base_term.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma fks_from_sch (En Fk : Type)
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    {V Ty Sym Att Obj : Type}
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj) en fk e2 :
  In (fk, e2) (fks_from En_eq_dec Fk_eq_dec sc en) ->
  key_lookup Fk_eq_dec fk (Spec.base_schema.sch_fks sc) = Some (en, e2).
Proof.
  unfold fks_from. intro H. rewrite in_map_iff in H.
  destruct H as [[k [en0 e0]] [E H]]. cbn in E. injection E as E1 E2. subst.
  apply filter_In in H. destruct H as [H Hf]. cbn in Hf.
  destruct (En_eq_dec en0 en) as [->|N]; [|discriminate].
  apply first_keys_key. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* The round trip: the row of a row's representative is that row.     *)
(* An invariant of saturation states, following base_saturate_correct  *)
(* (add_x / go_x / sat_x).                                             *)
(* ------------------------------------------------------------------ *)

Section RT.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable sc : schema V Ty En Sym Fk Att Obj.

Definition N1 (l : list (TM * nat)) : Prop :=
  forall t y, In (t, y) l -> gf t -> nfs_lookup Fk_eq_dec Gen_eq_dec t l = Some y.

Definition RPar (rows : list (nat * (En * TM))) (t : TM) : Prop :=
  forall k r, t = t_fk k r -> exists y e1 e2, In (y, (e1, r)) rows /\
    key_lookup Fk_eq_dec k (sch_fks sc) = Some (e1, e2).

Definition RTI (st : SS) : Prop :=
  N1 (st_nfs st) /\
  (forall x e t, In (x, (e, t)) (st_rows st) -> In (t, x) (st_nfs st)) /\
  (forall x e t, In (x, (e, t)) (st_rows st) -> RPar (st_rows st) t).

Definition Gro (st st' : SS) : Prop :=
  forall r, In r (st_rows st) -> In r (st_rows st').

Lemma RPar_mono (rows rows' : list (nat * (En * TM))) t :
  (forall r, In r rows -> In r rows') -> RPar rows t -> RPar rows' t.
Proof.
  intros G H k r E. destruct (H k r E) as (y & e1 & e2 & H1 & H2).
  exists y, e1, e2. split; [apply G, H1 | exact H2].
Qed.

Lemma N1_nil : N1 [].
Proof. intros t y []. Qed.

Lemma N1_app (l : list (TM * nat)) t x :
  N1 l -> nfs_lookup Fk_eq_dec Gen_eq_dec t l = None -> N1 (l ++ [(t, x)]).
Proof.
  intros H EL t0 y0 Hin Hg. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
  - apply nfs_lookup_app_some. exact (H t0 y0 Hin Hg).
  - injection Hin as <- <-. apply nfs_lookup_app_new; assumption.
Qed.

Lemma RTI_cong (st st' : SS) :
  st_rows st' = st_rows st -> st_nfs st' = st_nfs st -> RTI st -> RTI st'.
Proof. intros R N H. unfold RTI. rewrite R, N. exact H. Qed.

Lemma nf0_rt (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  RTI st -> RTI st' /\ st_rows st' = st_rows st.
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - intros H HR. inversion H; subst. split; [exact HR|reflexivity].
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w];
      intros H HR; try discriminate H; inversion H; subst;
      cbn [st_rows st_fks st_fresh st_nfs].
    + split; [|reflexivity].
      destruct HR as (A & B & Cc). unfold RTI; cbn [st_rows st_nfs].
      refine (conj (N1_app _ _ _ A EL) (conj _ Cc)).
      intros x0 e0 t0 h. apply in_or_app. left. exact (B _ _ _ h).
    + split; [exact HR|reflexivity].
Qed.

Definition AddRT (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    RPar (st_rows st) t -> RTI st -> RTI st' /\ Gro st st'.

Lemma go_rt (q : QF) (n' : nat) (IH : AddRT q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs -> RPar (st_rows st) (t_fk fk t)) ->
    RTI st -> RTI st3 /\ Gro st st3.
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs HX.
  - rewrite go_nil in H. inversion H; subst. split; [exact HX|intros r h; exact h].
  - rewrite go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b Ea (Hfs fk e (or_introl eq_refl)) HX)
      as [HX1 G1].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct (nf0_rt _ _ _ _ _ _ Enf HX1) as [HX2 R2].
    assert (G2 : Gro st st2).
    { intros r h. rewrite R2. apply G1, h. }
    destruct (IHfs st2 ((fk, y) :: acc) st3 m H
                (fun fk0 e0 h => RPar_mono _ _ _ G2 (Hfs fk0 e0 (or_intror h))) HX2)
      as [HX3 G3].
    split; [exact HX3|]. intros r h. apply G3, G2, h.
Qed.

Lemma add_rt (q : QF) : forall n, AddRT q n.
Proof.
  induction n as [|n' IH]; unfold AddRT; intros st en t st' b H Ht HX.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    assert (HX0 : RTI (dec1 st k)) by exact HX.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + destruct (nf0_rt _ _ _ _ _ _ E1 HX0) as [HX1 R1].
      inversion H; subst. split; [exact HX1|].
      intros r h. rewrite R1. exact h.
    + destruct (nf0_rt _ _ _ _ _ _ E1 HX0) as [HX1 R1].
      assert (EL : nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs (dec1 st k)) = None).
      { revert E1. rewrite nf0_unfold.
        destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs (dec1 st k))); [|auto].
        intro E. discriminate E. }
      assert (EN : st_nfs st1 = st_nfs (dec1 st k)).
      { revert E1. rewrite nf0_unfold, EL.
        destruct (scan_ref q t (rows_of En_eq_dec (st_rows (dec1 st k)) en)) as [[x|]|w];
          intro E; try discriminate E; inversion E; reflexivity. }
      rewrite <- EN in EL.
      assert (G1 : Gro st st1).
      { intros r h. rewrite R1. exact h. }
      revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst.
      assert (Gn : Gro st1 (newst st1 en t)).
      { intros p h; unfold newst; cbn [st_rows]. apply in_or_app; left; exact h. }
      assert (HXn : RTI (newst st1 en t)).
      { destruct HX1 as (A & B & Cc).
        unfold RTI, newst; cbn [st_rows st_fks st_nfs st_fresh].
        split; [|split].
        - apply N1_app; assumption.
        - intros x e0 t0 Hin. apply in_app_or in Hin.
          destruct Hin as [Hin|[Hin|[]]].
          + apply in_or_app. left. exact (B _ _ _ Hin).
          + injection Hin as <- <- <-. apply in_or_app. right. left. reflexivity.
        - intros x e0 t0 Hin. apply in_app_or in Hin.
          destruct Hin as [Hin|[Hin|[]]].
          + apply (RPar_mono (st_rows st1)); [|exact (Cc _ _ _ Hin)].
            intros p h. apply in_or_app. left. exact h.
          + injection Hin as <- <- <-.
            apply (RPar_mono (st_rows st)); [|exact Ht].
            intros p h. apply in_or_app. left. apply G1, h. }
      assert (Hfs : forall fk e, In (fk, e) (fks_from En_eq_dec Fk_eq_dec sc en) ->
                  RPar (st_rows (newst st1 en t)) (t_fk fk t)).
      { intros fk e h k1 r E. injection E as <- <-. exists (st_fresh st1), en, e. split.
        - unfold newst; cbn [st_rows]. apply in_or_app. right. left. reflexivity.
        - exact (fks_from_sch _ _ En_eq_dec Fk_eq_dec sc en fk e h). }
      destruct (go_rt q n' IH t _ _ _ _ _ E3 Hfs HXn) as [HX3 G3].
      split.
      * exact (RTI_cong st3 _ eq_refl eq_refl HX3).
      * intros p h. unfold finst; cbn [st_rows]. apply G3, Gn, G1, h.
Qed.

Lemma lg_rt (q : QF) (n : nat) (HA : AddRT q n) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n gs st ch = run_ok (st', ch') ->
    RTI st -> RTI st' /\ Gro st st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H HP.
  - rewrite lg_nil in H. inversion H; subst. split; [exact HP|intros r h; exact h].
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (HA st e0 (t_gen g0) st1 b Ea
                (fun k r E => ltac:(discriminate E)) HP) as [HP1 G1].
    destruct (IHgs st1 (orb ch b) st' ch' H HP1) as [HP2 G2].
    split; [exact HP2|]. intros r h. apply G2, G1, h.
Qed.

Lemma lr_rt (q : QF) (n : nat) (HA : AddRT q n) (fk : Fk) (e1 e2 : En)
    (Hk : key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 rs st ch = run_ok (st', ch') ->
    (forall x r, In (x, r) rs -> In (x, (e1, r)) (st_rows st)) ->
    RTI st -> RTI st' /\ Gro st st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H Hg HP.
  - rewrite lr_nil in H. inversion H; subst. split; [exact HP|intros r0 h; exact h].
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    assert (Hp : RPar (st_rows st) (t_fk fk r)).
    { intros k r0 E. injection E as <- <-. exists x, e1, e2.
      split; [exact (Hg x r (or_introl eq_refl))|exact Hk]. }
    destruct (HA st e2 (t_fk fk r) st1 b Ea Hp HP) as [HP1 G1].
    destruct (IHrs st1 (orb ch b) st' ch' H
                (fun x0 r0 h => G1 _ (Hg x0 r0 (or_intror h))) HP1) as [HP2 G2].
    split; [exact HP2|]. intros r0 h. apply G2, G1, h.
Qed.

Lemma lf_rt (q : QF) (n : nat) (HA : AddRT q n) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fs st ch = run_ok (st', ch') ->
    (forall fk e1 e2, In (fk, (e1, e2)) fs ->
       key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) ->
    RTI st -> RTI st' /\ Gro st st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H Hk HP.
  - rewrite lf_nil in H. inversion H; subst. split; [exact HP|intros r h; exact h].
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    destruct (lr_rt q n HA fk e1 e2 (Hk fk e1 e2 (or_introl eq_refl))
                  _ st ch st1 ch1 Er
                  (fun x r h => rows_of_in En_eq_dec _ _ _ _ h) HP) as [HP1 G1].
    destruct (IHfs st1 ch1 st' ch' H
             (fun fk0 a b h => Hk fk0 a b (or_intror h)) HP1) as [HP2 G2].
    split; [exact HP2|]. intros r h. apply G2, G1, h.
Qed.

Lemma loop_rt (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddRT q n) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    RTI st -> RTI st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HP.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    assert (HP1 : RTI st1).
    { rewrite saturate1_eq in Es. revert Es.
      destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n
                  (first_keys Gen_eq_dec (col_gens C)) st false)
        as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
      pose proof (proj1 (lg_rt q n HA _ st false sta cha Eg HP)) as HPa.
      exact (proj1 (lf_rt q n HA _ sta cha st1 b Es
               (fun fk e1 e2 h => first_keys_key _ _ Fk_eq_dec _ _ _ h) HPa)). }
    destruct b.
    + exact (IHr st1 st' H HP1).
    + inversion H; subst. exact HP1.
Qed.

Lemma sat_rt
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  N1 (sat_nfs T) /\
  (forall x e t, In (x, (e, t)) (sat_rows T) -> In (t, x) (sat_nfs T)) /\
  (forall x e t, In (x, (e, t)) (sat_rows T) -> RPar (sat_rows T) t).
Proof.
  intros H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w]; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why]; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro H; discriminate H].
  intro H. inversion H; subst T. cbn [sat_rows sat_fks sat_nfs].
  apply (loop_rt q C fuel (add_rt q fuel) _ _ _ EL).
  unfold RTI; cbn [st_rows st_nfs]. split; [exact N1_nil|].
  split; intros x e t [].
Qed.

End RT.

Section RT2.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Variable sc : schema V Ty En Sym Fk Att Obj.
Variable d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj).
Variable fuel : nat.
Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
Hypothesis HS : saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T.

Lemma fks_from_of_key e1 e2 k :
  key_lookup Fk_eq_dec k (sch_fks sc) = Some (e1, e2) ->
  In (k, e2) (fks_from En_eq_dec Fk_eq_dec sc e1).
Proof.
  intro H. apply key_first in H. unfold fks_from. apply in_map_iff.
  exists (k, (e1, e2)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  cbn. destruct (En_eq_dec e1 e1); [reflexivity|contradiction].
Qed.

Lemma sat_ids_fun x e t e' t' :
  In (x, (e, t)) (sat_rows T) -> In (x, (e', t')) (sat_rows T) -> e = e' /\ t = t'.
Proof.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T HS)
    as (Z & q & st & _ & _ & ET & ([[_ [_ [_ GD]]] _] & _ & _) & _).
  subst T. cbn [sat_rows]. apply GD.
Qed.

Lemma sat_roundtrip :
  forall t x e, In (x, (e, t)) (sat_rows T) ->
    talg_nf Fk_eq_dec Gen_eq_dec T t = Some x.
Proof.
  destruct (sat_rt En_eq_dec Fk_eq_dec Gen_eq_dec sc d fuel C T HS) as (HN & HR & HP).
  destruct (sat_x En_eq_dec Fk_eq_dec Gen_eq_dec sc (fun _ _ => True)
              (fun _ _ _ _ _ _ => I) d fuel C T (fun _ _ _ => I) HS) as (_ & _ & HL).
  pose proof sat_ids_fun as GD.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T HS)
    as (Z & q & st & _ & _ & ET & (_ & GF & FK) & _).
  rewrite ET in GD, HN, HR, HP, HL |- *. cbn [sat_rows sat_fks sat_nfs] in *.
  intro t. induction t as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros x e Hin;
    pose proof (GF _ _ _ Hin) as Hg; try (cbn in Hg; contradiction).
  - destruct (HP _ _ _ Hin k arg eq_refl) as (y & e1 & e2 & Hy & Hk).
    cbn [talg_nf]. rewrite (IH y e1 Hy).
    unfold sat_fk. cbn [sat_fks].
    destruct FK as (_ & _ & FK3).
    destruct (FK3 y e1 arg Hy (in_nil (a:=y))) as (m & Hm & Hmf).
    rewrite Hm.
    destruct (Hmf k e2 (fks_from_of_key _ _ _ Hk)) as (z & tz & Hz & _).
    rewrite Hz.
    destruct (HL y m (key_lookup_in _ _ _ _ _ _ Hm)) as (e' & t' & Hy' & Hl).
    destruct (GD _ _ _ _ _ Hy Hy') as [_ <-].
    pose proof (Hl k z (key_lookup_in _ _ _ _ _ _ Hz)) as Hn1.
    pose proof (HR _ _ _ Hin) as Hn2.
    rewrite <- (HN _ _ Hn1 Hg). exact (HN _ _ Hn2 Hg).
  - cbn. unfold sat_gen, sat_row_of. cbn [sat_nfs]. exact (HN _ _ (HR _ _ _ Hin) I).
Qed.

Lemma sat_en_repr y en :
  In y (sat_en En_eq_dec T en) ->
  exists r, sat_repr T y = Some r /\ talg_nf Fk_eq_dec Gen_eq_dec T r = Some y.
Proof.
  unfold sat_en. intro H. apply in_map_iff in H. destruct H as [[y0 r0] [E Hin]].
  cbn in E. subst y0. apply rows_of_in in Hin.
  destruct (key_lookup_has _ _ Nat.eq_dec y _ _ Hin) as [[e' t'] Hk].
  destruct (sat_ids_fun _ _ _ _ _ Hin (key_lookup_in _ _ _ _ _ _ Hk)) as [_ <-].
  exists r0. unfold sat_repr. rewrite Hk. split; [reflexivity|].
  exact (sat_roundtrip _ _ _ Hin).
Qed.
End RT2.
