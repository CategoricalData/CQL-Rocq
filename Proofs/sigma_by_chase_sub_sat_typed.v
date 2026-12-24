(* Proof of sbc2_sat_typed (leaf of sigma_by_chase_iface2).
   A new invariant FK2 on the saturation state: every entry of an fk map
   points from a row of its source entity to a row of the target entity,
   along a foreign key of the schema.  Proved by repeating the skeleton of
   go_ok / add_ok / lg_ok /... of base_saturate.v with FK2 as the claim. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_diverge_guard Spec.sigma_tables
  Proofs.base_saturate Proofs.base_saturate_roundtrip Proofs.sigma_by_chase_iface2.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section FK.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).

Local Notation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Notation SC := (schema V Ty En Sym Fk Att Obj).
Local Notation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Local Notation TM := (term V Ty Sym Fk Att Gen Sk Obj).

Definition FK2 (sc : SC) (st : SS) : Prop :=
  forall x m, In (x, m) (st_fks st) -> forall fk y, In (fk, y) m ->
    exists e1 e2 r r', In (x, (e1, r)) (st_rows st) /\ In (y, (e2, r')) (st_rows st) /\
      In (fk, (e1, e2)) (sch_fks sc).

Lemma FK2_grow (sc : SC) (st st' : SS) (r : list (nat * (En * TM))) :
  st_rows st' = st_rows st ++ r -> st_fks st' = st_fks st -> FK2 sc st -> FK2 sc st'.
Proof.
  intros R F H x m Hin fk y Hy. rewrite F in Hin.
  destruct (H x m Hin fk y Hy) as [e1 [e2 [r1 [r2 [A [B C]]]]]].
  exists e1, e2, r1, r2. rewrite R. repeat split; try assumption; apply in_or_app; left; assumption.
Qed.

Lemma FK2_cong (sc : SC) (st st' : SS) :
  st_rows st' = st_rows st -> st_fks st' = st_fks st -> FK2 sc st -> FK2 sc st'.
Proof.
  intros R F H. apply (FK2_grow sc st st' []); [rewrite R, app_nil_r; reflexivity | exact F | exact H].
Qed.

Lemma FK2_finish (sc : SC) (st3 : SS) (x : nat) (en : En) (t : TM) (m : list (Fk * nat)) :
  FK2 sc st3 -> In (x, (en, t)) (st_rows st3) ->
  (forall fk y, In (fk, y) m -> exists e ty, In (fk, (en, e)) (sch_fks sc) /\ In (y, (e, ty)) (st_rows st3)) ->
  FK2 sc (finst st3 x m).
Proof.
  intros H Hrow Hm x0 m0 Hin fk y Hy. unfold finst in *. cbn [st_fks st_rows] in *.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - exact (H x0 m0 Hin fk y Hy).
  - simpl in Hin. destruct Hin as [E|[]]. inversion E; subst.
    destruct (Hm fk y Hy) as [e [ty [Hf Hr]]].
    exists en, e, t, ty. repeat split; assumption.
Qed.

Definition AddFK (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool) (P : list nat),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    ent_of Fk_eq_dec Gen_eq_dec gens (sch_fks sc) t = Some en -> gf t ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc P st -> FK2 sc st -> FK2 sc st'.

Lemma go_fk (q : QF) (sc : SC) (gens : list (Gen * En)) (n' : nat)
    (IH : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n')
    (IHF : AddFK q sc gens n') (t : TM) (P : list nat) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs -> ent_of Fk_eq_dec Gen_eq_dec gens (sch_fks sc) (t_fk fk t) = Some e) ->
    gf t ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc P st -> FK2 sc st -> FK2 sc st3.
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs Hgf HF FK.
  - rewrite go_nil in H. inversion H; subst. exact FK.
  - rewrite go_cons in H.
    pose proof (Hfs fk e (or_introl eq_refl)) as Hent.
    revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b P Ea Hent Hgf HF) as [HF1 [Ext1 _]].
    pose proof (IHF st e (t_fk fk t) st1 b P Ea Hent Hgf HF FK) as FK1.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct HF1 as [HI1 [HG1 HK1]].
    destruct (nf0_ok En_eq_dec Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) st1 e (t_fk fk t) st2 (Some y) Enf HI1 Hent Hgf)
      as [HI2 [R2 [F2 [L2 [[n2 N2] [_ Hsome]]]]]].
    assert (HF2 : Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc P st2).
    { split; [exact HI2 | split].
      - exact (GFR_cong st1 st2 (eq_sym R2) HG1).
      - exact (Fks_cong En_eq_dec Fk_eq_dec sc P st1 st2 (eq_sym R2) (eq_sym F2) (eq_sym L2) HK1). }
    pose proof (FK2_cong sc st1 st2 R2 F2 FK1) as FK2'.
    exact (IHfs st2 ((fk, y) :: acc) st3 m H
             (fun fk0 e0 h => Hfs fk0 e0 (or_intror h)) Hgf HF2 FK2').
Qed.

Lemma add_fk (q : QF) (sc : SC) (gens : list (Gen * En)) :
  forall n, AddFK q sc gens n.
Proof.
  induction n as [|n' IH]; unfold AddFK; intros st en t st' b P H Hent Hgf HF FK.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    destruct HF as [HI [HG HK]].
    assert (HI0 : Inv Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) (dec1 st k)).
    { exact (Inv_eq Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) st (dec1 st k) eq_refl eq_refl eq_refl HI). }
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + inversion H; subst st' b.
      destruct (nf0_ok En_eq_dec Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) _ en t st1 (Some y) E1 HI0 Hent Hgf)
        as [HI1 [R1 [F1 [L1 [[n1 N1] [_ Hs]]]]]].
      exact (FK2_cong sc st st1 R1 F1 FK).
    + destruct (nf0_ok En_eq_dec Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) _ en t st1 None E1 HI0 Hent Hgf)
        as [HI1 [R1 [F1 [L1 [[n1 N1] [Hn _]]]]]].
      destruct (Hn eq_refl) as [Hst1 [Hlk Hscan]].
      assert (Hr : st_rows st1 = st_rows st) by (rewrite Hst1; reflexivity).
      assert (Hf : st_fks st1 = st_fks st) by (rewrite Hst1; reflexivity).
      assert (Hl : st_fresh st1 = st_fresh st) by (rewrite Hst1; reflexivity).
      assert (Hnf : st_nfs st1 = st_nfs st) by (rewrite Hst1; reflexivity).
      assert (HF1 : Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc P st1).
      { split; [exact HI1 | split].
        - exact (GFR_cong st st1 (eq_sym Hr) HG).
        - exact (Fks_cong En_eq_dec Fk_eq_dec sc P st st1 (eq_sym Hr) (eq_sym Hf) (eq_sym Hl) HK). }
      destruct HF1 as [_ [_ HK1]].
      assert (Hscan' : forall x r, In (x, r) (rows_of En_eq_dec (st_rows st1) en) ->
                         q [] t r = d_not_equal).
      { rewrite Hr. exact Hscan. }
      assert (HI2 := Inv_newrow En_eq_dec Fk_eq_dec Gen_eq_dec q gens (sch_fks sc) st1 en t HI1 Hent Hscan').
      assert (HG2 : GFR (newst st1 en t)).
      { apply GFR_newrow; [|exact Hgf].
        exact (GFR_cong st st1 (eq_sym Hr) HG). }
      assert (HK2 := Fks_newrow En_eq_dec Fk_eq_dec sc P st1 en t HK1).
      assert (FK0 : FK2 sc (newst st1 en t)).
      { apply (FK2_grow sc st (newst st1 en t) [(st_fresh st1, (en, t))]).
        - unfold newst. cbn [st_rows]. rewrite Hr. reflexivity.
        - unfold newst. cbn [st_fks]. exact Hf.
        - exact FK. }
      revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst st' b.
      pose proof (go_fk q sc gens n' (add_ok En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n') IH t
                    (st_fresh st1 :: P) (fks_from En_eq_dec Fk_eq_dec sc en)
                    (newst st1 en t) [] st3 m E3
                    (fun fk e h => fks_from_ent En_eq_dec Fk_eq_dec Gen_eq_dec gens sc en e fk t h)
                    Hgf (conj HI2 (conj HG2 HK2)) FK0) as FK3.
      destruct (go_ok En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n' (add_ok En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n') t (fks_from En_eq_dec Fk_eq_dec sc en)
                  (st_fresh st1 :: P) (fks_from En_eq_dec Fk_eq_dec sc en)
                  (newst st1 en t) [] st3 m E3
                  (fun fk e h => conj (fks_from_ent En_eq_dec Fk_eq_dec Gen_eq_dec gens sc en e fk t h) h)
                  Hgf (conj HI2 (conj HG2 HK2))
                  (fun fk y h => match h with end))
        as [HF3 [Ext3 [_ [Hm3 _]]]].
      assert (Hrow : In (st_fresh st1, (en, t)) (st_rows st3)).
      { apply (Ext_rows (newst st1 en t) st3 _ Ext3).
        unfold newst. cbn [st_rows]. apply in_or_app. right. left. reflexivity. }
      apply (FK2_finish sc st3 (st_fresh st1) en t m FK3 Hrow).
      intros fk y Hy. destruct (Hm3 fk y Hy) as [e [ty [Hf0 Hr0]]].
      exists e, ty. split; [|exact Hr0].
      exact (key_lookup_in _ _ Fk_eq_dec _ _ _ (fks_from_sch _ _ En_eq_dec Fk_eq_dec sc en fk e Hf0)).
Qed.

Lemma lg_fk (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat)
    (HA : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n) (HAF : AddFK q sc gens n) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n gs st ch = run_ok (st', ch') ->
    (forall g en, In (g, en) gs -> key_lookup Gen_eq_dec g gens = Some en) ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st -> FK2 sc st ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st' /\ FK2 sc st'.
Proof.
  intro gs. induction gs as [|[g en] gs' IHgs]; intros st ch st' ch' H Hg HF FK.
  - rewrite lg_nil in H. inversion H; subst. exact (conj HF FK).
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en (t_gen g))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (Hg g en (or_introl eq_refl)) as Hent.
    destruct (HA st en (t_gen g) st1 b [] Ea Hent I HF) as [HF1 [Ext1 _]].
    pose proof (HAF st en (t_gen g) st1 b [] Ea Hent I HF FK) as FK1.
    exact (IHgs st1 (orb ch b) st' ch' H (fun g0 e0 h => Hg g0 e0 (or_intror h)) HF1 FK1).
Qed.

Lemma lr_fk (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat)
    (HA : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n) (HAF : AddFK q sc gens n)
    (fk : Fk) (e2 : En)
    (Hent : forall r : TM, ent_of Fk_eq_dec Gen_eq_dec gens (sch_fks sc) (t_fk fk r) = Some e2) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 rs st ch = run_ok (st', ch') ->
    (forall x r, In (x, r) rs -> gf r) ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st -> FK2 sc st ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st' /\ FK2 sc st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H Hg HF FK.
  - rewrite lr_nil in H. inversion H; subst. exact (conj HF FK).
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (HA st e2 (t_fk fk r) st1 b [] Ea (Hent r) (Hg x r (or_introl eq_refl)) HF)
      as [HF1 [Ext1 _]].
    pose proof (HAF st e2 (t_fk fk r) st1 b [] Ea (Hent r) (Hg x r (or_introl eq_refl)) HF FK) as FK1.
    exact (IHrs st1 (orb ch b) st' ch' H (fun x0 r0 h => Hg x0 r0 (or_intror h)) HF1 FK1).
Qed.

Lemma lf_fk (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat)
    (HA : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc gens n) (HAF : AddFK q sc gens n) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fs st ch = run_ok (st', ch') ->
    (forall fk e1 e2, In (fk, (e1, e2)) fs -> key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st -> FK2 sc st ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q gens sc [] st' /\ FK2 sc st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H Hk HF FK.
  - rewrite lf_nil in H. inversion H; subst. exact (conj HF FK).
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    pose proof (Hk fk e1 e2 (or_introl eq_refl)) as Hfk.
    pose proof HF as HF0. destruct HF0 as [HI [HG HK]].
    destruct (lr_fk q sc gens n HA HAF fk e2
                (fun r => ltac:(unfold ent_of; rewrite Hfk; reflexivity))
                _ st ch st1 ch1 Er
                (fun x r h => HG x e1 r (rows_of_in En_eq_dec _ _ _ _ h))
                HF FK)
      as [HF1 FK1].
    exact (IHfs st1 ch1 st' ch' H (fun fk0 a b h => Hk fk0 a b (or_intror h)) HF1 FK1).
Qed.

Lemma saturate1_fk (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc (col_gens C) n)
    (HAF : AddFK q sc (col_gens C) n) (st st' : SS) (b : bool) :
  saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st = run_ok (st', b) ->
  Full En_eq_dec Fk_eq_dec Gen_eq_dec q (col_gens C) sc [] st -> FK2 sc st ->
  Full En_eq_dec Fk_eq_dec Gen_eq_dec q (col_gens C) sc [] st' /\ FK2 sc st'.
Proof.
  intros H HF FK. rewrite saturate1_eq in H. revert H.
  destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n (first_keys Gen_eq_dec (col_gens C)) st false)
    as [[st1 ch1]|w] eqn:Eg; intro H; [|discriminate H].
  destruct (lg_fk q sc (col_gens C) n HA HAF _ st false st1 ch1 Eg
              (fun g en h => first_keys_key _ _ Gen_eq_dec _ _ _ h) HF FK)
    as [HF1 FK1].
  exact (lf_fk q sc (col_gens C) n HA HAF _ st1 ch1 st' b H
              (fun fk e1 e2 h => first_keys_key _ _ Fk_eq_dec _ _ _ h) HF1 FK1).
Qed.

Lemma sat_loop_fk (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddOK En_eq_dec Fk_eq_dec Gen_eq_dec q sc (col_gens C) n)
    (HAF : AddFK q sc (col_gens C) n) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    Full En_eq_dec Fk_eq_dec Gen_eq_dec q (col_gens C) sc [] st -> FK2 sc st ->
    FK2 sc st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HF FK.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 [|]]|w] eqn:Es; intro H; try discriminate H.
    + destruct (saturate1_fk q sc C n HA HAF st st1 true Es HF FK) as [HF1 FK1].
      exact (IHr st1 st' H HF1 FK1).
    + inversion H; subst st1.
      destruct (saturate1_fk q sc C n HA HAF st st' false Es HF FK) as [HF1 FK1].
      exact FK1.
Qed.

Lemma saturate_fk2
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  forall x m, In (x, m) (sat_fks T) -> forall fk y, In (fk, y) m ->
    exists e1 e2 r r', In (x, (e1, r)) (sat_rows T) /\ In (y, (e2, r')) (sat_rows T) /\
      In (fk, (e1, e2)) (sch_fks sc).
Proof.
  intro H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w] eqn:EZ; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why] eqn:Ed; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL; [|intro H; discriminate H].
  intro H. inversion H; subst T.
  assert (FK0 : FK2 sc (mk_sat_state [] [] [] 0 fuel)).
  { intros x m Hin. cbn in Hin. contradiction. }
  exact (sat_loop_fk q sc C fuel (add_ok En_eq_dec Fk_eq_dec Gen_eq_dec q sc (col_gens C) fuel)
           (add_fk q sc (col_gens C) fuel) _ _ st EL
           (Full_init En_eq_dec Fk_eq_dec Gen_eq_dec q (col_gens C) sc fuel) FK0).
Qed.

End FK.

Theorem sbc2_sat_typed_proof : Proofs.sigma_by_chase_iface2.sbc2_sat_typed.
Proof.
  unfold sbc2_sat_typed, sbc2_typed.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec o d fuel Q T Cq
         Hsc Hic HC H.
  unfold saturate_guarded in H.
  destruct (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch Q) Cq) as [v|w] eqn:Eg; [destruct v | discriminate H]; try discriminate H.
  injection H as H.
  assert (HG : forall g en, In (g, en) (first_keys Gen_eq_dec (col_gens Cq)) -> In (g, en) (inst_gens Q)).
  { intros g en Hin. pose proof (first_keys_key _ _ Gen_eq_dec _ _ _ Hin) as Hk.
    pose proof (key_lookup_in _ _ Gen_eq_dec _ _ _ Hk) as Hi.
    destruct HC as [ -> | -> ]; exact Hi. }
  split.
  - intros g y Hgy.
    destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch Q) Cq T H)
      as [Z0 [q0 [st [HZ0 [Hd0 [HT [HF Hs]]]]]]].
    subst T. unfold sat_gen, sat_row_of in Hgy. cbn in Hgy.
    pose proof (nfs_lookup_some Fk_eq_dec Gen_eq_dec _ _ _ Hgy) as Hin.
    destruct HF as [[[A [B [C0 D]]] E] _].
    destruct (C0 _ _ Hin) as [e [tx [Hr _]]].
    pose proof (E _ _ _ _ Hin Hr) as Hent.
    unfold ent_of in Hent.
    pose proof (key_lookup_in _ _ Gen_eq_dec _ _ _ Hent) as Hi.
    exists e, tx. split; [exact Hr|].
    destruct HC as [ -> | -> ]; exact Hi.
  - intros k y z Hk.
    unfold sat_fk in Hk.
    destruct (key_lookup Nat.eq_dec y (sat_fks T)) as [m|] eqn:Em; [|discriminate Hk].
    pose proof (key_lookup_in _ _ Nat.eq_dec _ _ _ Em) as Hm.
    pose proof (key_lookup_in _ _ Fk_eq_dec _ _ _ Hk) as Hkz.
    exact (saturate_fk2 En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch Q) Cq T H y m Hm k z Hkz).
Qed.

Print Assumptions sbc2_sat_typed_proof.
