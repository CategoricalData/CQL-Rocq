(* Step fks_related of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v).
   Idea: eval_fk and eis_fk differ only in trans2 versus eis_trans2.
   An inl cell is produced by ev_trans2 only from a generator, a labelled
   null or a foreign-key chain, and those give the same cell in
   eis_trans2 (trans2_inl). So a foreign-key value whose cells are all
   row numbers is the same value under eis_fk. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_term Spec.rel_query Spec.base_saturate Spec.base_talg
  Spec.base_talg_simplify Spec.eval_inst Spec.eval_inst_simp.
Set Warnings "-register-all".

Section FksHelpers.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}.
  Context {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}.

  Local Notation RUN A :=
    (Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).

  (* A bind that gave a value: both steps gave values. *)
  Lemma bind_ok_inv' {A B : Type} (r : RUN A) (f : A -> RUN B) (b : B) :
    Spec.eval_inst.ev_bind r f = Spec.eval_inst.ev_ok b ->
    exists a, r = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
  Proof.
    destruct r as [a | w]; cbn.
    - intro H. exists a. split; [reflexivity | exact H].
    - discriminate.
  Qed.

  (* Transfer through a bind whose first step is the same on both sides. *)
  Lemma bind_transfer {A B : Type} {r : RUN A} {f1 f2 : A -> RUN B} {b : B} :
    Spec.eval_inst.ev_bind r f1 = Spec.eval_inst.ev_ok b ->
    (forall a, f1 a = Spec.eval_inst.ev_ok b -> f2 a = Spec.eval_inst.ev_ok b) ->
    Spec.eval_inst.ev_bind r f2 = Spec.eval_inst.ev_ok b.
  Proof.
    intros H Hf. apply bind_ok_inv' in H as (a & Hr & Hf1).
    rewrite Hr. cbn [Spec.eval_inst.ev_bind]. exact (Hf a Hf1).
  Qed.

  (* Inversion of a map on a cons. *)
  Lemma map_cons_inv {X Y : Type} {f : X -> RUN Y} {x : X} {l : list X} {ys : list Y} :
    Spec.eval_inst.ev_map f (x :: l) = Spec.eval_inst.ev_ok ys ->
    exists y ys', ys = y :: ys' /\ f x = Spec.eval_inst.ev_ok y
                  /\ Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok ys'.
  Proof.
    cbn [Spec.eval_inst.ev_map].
    destruct (f x) as [y|w] eqn:Ex; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [ys'|w] eqn:El; [|discriminate].
    intro H. injection H as <-. exists y, ys'.
    repeat split; first [reflexivity | assumption].
  Qed.

  (* Transfer through a list map, element by element. *)
  Lemma map_transfer {X Y : Type} {f1 f2 : X -> RUN Y} {P : Y -> Prop} {l : list X}
      {ys : list Y} :
    Spec.eval_inst.ev_map f1 l = Spec.eval_inst.ev_ok ys ->
    (forall x y, f1 x = Spec.eval_inst.ev_ok y -> P y -> f2 x = Spec.eval_inst.ev_ok y) ->
    (forall y, In y ys -> P y) ->
    Spec.eval_inst.ev_map f2 l = Spec.eval_inst.ev_ok ys.
  Proof.
    revert ys. induction l as [|x l IH]; intros ys H Hf HP.
    - cbn [Spec.eval_inst.ev_map] in H |- *. injection H as <-. reflexivity.
    - destruct (map_cons_inv H) as (y & ys' & -> & Ex & El).
      cbn [Spec.eval_inst.ev_map].
      rewrite (Hf x y Ex (HP y (or_introl eq_refl))).
      rewrite (IH ys' El Hf (fun y0 Hy => HP y0 (or_intror Hy))).
      reflexivity.
  Qed.

  (* A map followed by a bind on the list. *)
  Lemma map_bind_transfer {X Y B : Type} {f1 f2 : X -> RUN Y} {P : Y -> Prop}
      {l : list X} {G : list Y -> RUN B} {b : B} :
    Spec.eval_inst.ev_bind (Spec.eval_inst.ev_map f1 l) G = Spec.eval_inst.ev_ok b ->
    (forall x y, f1 x = Spec.eval_inst.ev_ok y -> P y -> f2 x = Spec.eval_inst.ev_ok y) ->
    (forall ys, G ys = Spec.eval_inst.ev_ok b -> forall y, In y ys -> P y) ->
    Spec.eval_inst.ev_bind (Spec.eval_inst.ev_map f2 l) G = Spec.eval_inst.ev_ok b.
  Proof.
    intros H Hf HP. apply bind_ok_inv' in H as (ys & Hys & HG).
    rewrite (map_transfer Hys Hf (HP ys HG)). exact HG.
  Qed.

  (* A trans2 value that is a row number is the same under eis_trans2. *)
  Lemma trans2_inl
      {T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
      {A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj}
      {R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj}
      {r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj}
      {t : Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj} :
    forall n,
    Spec.eval_inst.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t
      = Spec.eval_inst.ev_ok (inl n) ->
    Spec.eval_inst_simp.eis_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T R r t
      = Spec.eval_inst.ev_ok (inl n).
  Proof.
    induction t as [x | f args | a arg IH | k arg IH | g | s | o ty];
      intros n H; cbn [Spec.eval_inst.ev_trans2 Spec.eval_inst_simp.eis_trans2] in *.
    - discriminate H.
    - apply bind_ok_inv' in H as (c & _ & H3). cbn in H3.
      injection H3 as H3. discriminate H3.
    - apply bind_ok_inv' in H as (c & Hc & H2). destruct c as [m|u].
      + cbn in H2. apply bind_ok_inv' in H2 as (y & _ & H3).
        apply bind_ok_inv' in H3 as (u & _ & H4). cbn in H4.
        injection H4 as H4. discriminate H4.
      + cbn in H2. discriminate H2.
    - apply bind_ok_inv' in H as (c & Hc & H2). destruct c as [m|u].
      + rewrite (IH m Hc). exact H2.
      + cbn in H2. discriminate H2.
    - exact H.
    - exact H.
    - injection H as H. discriminate H.
  Qed.

  (* One foreign key of the raw run, when its cells are all row numbers,
     is the same value under eis_fk. *)
  Lemma fk_transfer
      {Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}
      {T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
      {A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj}
      {R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj}
      {k : Fk2} {r y : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj} :
    Spec.eval_inst.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r
      = Spec.eval_inst.ev_ok y ->
    esr_row_inl y ->
    Spec.eval_inst_simp.eis_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T R k r
      = Spec.eval_inst.ev_ok y.
  Proof.
    unfold Spec.eval_inst.eval_fk, Spec.eval_inst_simp.eis_fk.
    intros H Hy. revert H.
    destruct (Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [t|m]; cbn.
    - intro H.
      eapply bind_transfer; [exact H |].
      intros ends H1.
      eapply bind_transfer; [exact H1 |].
      intros b2 H2.
      eapply (map_bind_transfer
                (P := fun p : V * Spec.eval_inst.eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj =>
                        exists n : nat, snd p = inl n)); [exact H2 | | ].
      + intros v p Hv HPp.
        cbn zeta beta in Hv |- *.
        eapply bind_transfer; [exact Hv |].
        intros u Hu.
        cbn beta in Hu.
        apply bind_ok_inv' in Hu as (c & Hc & Hu').
        cbn beta in Hu'.
        injection Hu' as Hp.
        subst p.
        destruct HPp as [n Hn]. cbn in Hn.
        subst c.
        rewrite (trans2_inl n Hc). reflexivity.
      + intros ys HG z Hz.
        cbn beta in HG. injection HG as HG'.
        unfold esr_row_inl in Hy.
        rewrite <- HG' in Hy.
        destruct z as [v c]. cbn.
        assert (Hin : In (v, c) (rev ys)) by (rewrite <- in_rev; exact Hz).
        destruct (Hy v c Hin) as [n Hn].
        exists n. exact Hn.
    - intro H. discriminate H.
  Qed.

  (* The foreign-key values of one row, under the raw run and under eis. *)
  Lemma kmap_rel
      {Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}
      {T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
      {A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj}
      {R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj}
      {r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj} {ks : list Fk2} :
    forall l1 l2,
    Spec.eval_inst.ev_map
      (fun k => Spec.eval_inst.ev_bind
                  (Spec.eval_inst.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
                     Q T A k r)
                  (fun y => Spec.eval_inst.ev_ok (k, y))) ks = Spec.eval_inst.ev_ok l1 ->
    Spec.eval_inst.ev_map
      (fun k => Spec.eval_inst.ev_bind
                  (Spec.eval_inst_simp.eis_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
                     Q T R k r)
                  (fun y => Spec.eval_inst.ev_ok (k, y))) ks = Spec.eval_inst.ev_ok l2 ->
    Forall2 (fun kr1 kr2 => fst kr1 = fst kr2 /\
               (esr_row_inl (snd kr1) -> snd kr1 = snd kr2)) l1 l2.
  Proof.
    induction ks as [|k ks IH]; intros l1 l2 H1 H2.
    - cbn [Spec.eval_inst.ev_map] in H1, H2.
      injection H1 as <-. injection H2 as <-. constructor.
    - destruct (map_cons_inv H1) as (p1 & l1' & -> & E1 & R1).
      destruct (map_cons_inv H2) as (p2 & l2' & -> & E2 & R2).
      apply bind_ok_inv' in E1 as (y1 & Hy1 & E1).
      apply bind_ok_inv' in E2 as (y2 & Hy2 & E2).
      cbn beta in E1, E2.
      injection E1 as <-. injection E2 as <-.
      constructor.
      + split; [reflexivity |].
        intro Hi.
        pose proof (fk_transfer (R := R) Hy1 Hi) as Hy2'.
        rewrite Hy2' in Hy2. injection Hy2 as Heq. cbn. exact Heq.
      + exact (IH _ _ R1 R2).
  Qed.
  (* The foreign keys of each row, as in eval_inst / eval_inst_simp. *)
  Lemma fks_rows_rel
      {Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}
      {T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
      {A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj}
      {R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj}
      (rs : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)) :
    forall fk1 fk2,
    Spec.eval_inst.ev_map
      (fun r => Spec.eval_inst.ev_map
                  (fun k => Spec.eval_inst.ev_bind
                              (Spec.eval_inst.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                                 V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
                                 Q T A k r)
                              (fun y => Spec.eval_inst.ev_ok (k, y)))
                  (Spec.eval_inst.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec
                     Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok fk1 ->
    Spec.eval_inst.ev_map
      (fun r => Spec.eval_inst.ev_map
                  (fun k => Spec.eval_inst.ev_bind
                              (Spec.eval_inst_simp.eis_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                                 V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
                                 Q T R k r)
                              (fun y => Spec.eval_inst.ev_ok (k, y)))
                  (Spec.eval_inst.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec
                     Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok fk2 ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
               Forall2 (fun kr1 kr2 => fst kr1 = fst kr2 /\
                 (esr_row_inl (snd kr1) -> snd kr1 = snd kr2)) (snd p1) (snd p2))
            (combine rs fk1) (combine rs fk2).
  Proof.
    induction rs as [|r rs IH]; intros fk1 fk2 H1 H2.
    - cbn [Spec.eval_inst.ev_map] in H1, H2.
      injection H1 as <-. injection H2 as <-. cbn [combine]. constructor.
    - destruct (map_cons_inv H1) as (l1 & fk1' & -> & E1 & R1).
      destruct (map_cons_inv H2) as (l2 & fk2' & -> & E2 & R2).
      cbn [combine]. constructor.
      + split; [reflexivity |].
        exact (kmap_rel (Q := Q) (T := T) (A := A) (R := R) (r := r) (ks := _) _ _ E1 E2).
      + exact (IH _ _ R1 R2).
  Qed.
End FksHelpers.

(* The closed statement. *)
Lemma step_fks_related_proof : step_fks_related.
Proof.
  unfold step_fks_related.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2.
  cbn zeta.
  intros H1 H2.
  unfold Spec.eval_inst.eval_inst in H1.
  unfold Spec.eval_inst_simp.eval_inst_simp in H2.
  apply bind_ok_inv' in H1 as (ens1 & E1 & H1).
  apply bind_ok_inv' in H2 as (ens2 & E2 & H2).
  rewrite E2 in E1. injection E1 as <-.
  cbn beta zeta in H1, H2.
  apply bind_ok_inv' in H1 as (fks1 & Hf1 & H1).
  apply bind_ok_inv' in H2 as (fks2 & Hf2 & H2).
  cbn beta in H1, H2.
  apply bind_ok_inv' in H1 as (atts1 & _ & H1).
  apply bind_ok_inv' in H2 as (atts2 & _ & H2).
  cbn beta in H1, H2.
  injection H1 as <-. injection H2 as <-.
  cbn [Spec.eval_inst.evo_fks].
  exact (fks_rows_rel _ _ _ Hf1 Hf2).
Qed.
