(* Step bwd_provable of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v).
   Every equation of P2 is provable in P1:
   - a foreign-key equation of P2 is one of P1 (the foreign keys of the
     two runs are equal: step_fks_related + step_fk_targets_inl);
   - an attribute equation a(r) = reprT v2 of P2 has a partner
     a(r) = reprT v1 in P1 with v1, v2 provably equal from A's
     equations (eis_intoY reads R's values, R's value of a null is
     provable equal to the null, eval_simp_raw_iso_talg.tn_value_prov);
   - an equation of ts_talg R is provable from A's equations, and its
     left side is sorted in P1 unless it is identical (Inv6 of
     eval_simp_raw_iso_bwd_lift.v).
   Provability from A's equations is moved into P1 with the relation
   `rel` and its lift prvT of eval_simp_raw_iso_step_fwd_img_provable.v. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Import Spec.base_term Spec.base_talg.
From CqlCoq Require Spec.base_instance Spec.base_transform Spec.base_talg_simplify
  Spec.base_saturate Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_collage Spec.eval_inst Spec.eval_inst_simp Spec.eval_trans
  Proofs.base_term Proofs.eval_simp_raw_iso_nv Proofs.eval_simp_raw_iso_talg
  Proofs.eval_simp_raw_iso_bwd_lift
  Proofs.eval_simp_raw_iso_step_fwd_img_provable
  Proofs.eval_simp_raw_iso_step_fwd_img_names
  Proofs.eval_simp_raw_iso_step_fks_related
  Proofs.eval_simp_raw_iso_step_fk_targets_inl Proofs.eval_functor.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Abbreviation bind_ok := Proofs.eval_simp_raw_iso_step_fks_related.bind_ok_inv'.
Local Abbreviation map_cons := Proofs.eval_simp_raw_iso_step_fks_related.map_cons_inv.

Lemma if_some {X : Type} (b : bool) (x y : X) :
  (if b then Some x else None) = Some y -> x = y.
Proof. destruct b; congruence. Qed.

Section Bwd.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation tables := (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation simp := (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation qry := (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation NV := (Proofs.eval_simp_raw_iso_nv.Nv V Ty Sym Sk Att1 Obj).
  Local Abbreviation TP := (Proofs.eval_simp_raw_iso_talg.tprov V Ty Sym Sk Att1 Obj).
  Local Abbreviation IY T A t :=
    (Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A t).
  Local Abbreviation SY T R t :=
    (Spec.eval_inst_simp.eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T R t).
  Local Abbreviation SIMPL A reduction :=
    (Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
       Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction).

  (* ---------------------------------------------------------------- *)
  (* intoY through A and through R give provably equal values.         *)
  (* ---------------------------------------------------------------- *)

  Lemma intoY_rel (T : tables) (A : ta) (reduction : Z) (R : simp) :
    Proofs.eval_simp_raw_iso_nv.NvEqs V Ty Sym Sk Att1 Obj (talg_eqs A) ->
    SIMPL A reduction = Spec.base_talg_simplify.ts_ok R ->
    forall (l : tm) v1 v2, IY T A l = Spec.eval_inst.ev_ok v1 ->
      SY T R l = Spec.eval_inst.ev_ok v2 -> NV v1 -> TP (talg_eqs A) v1 v2.
  Proof.
    intros HN HS l.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun l => forall v1 v2, IY T A l = Spec.eval_inst.ev_ok v1 ->
         SY T R l = Spec.eval_inst.ev_ok v2 -> NV v1 -> TP (talg_eqs A) v1 v2)
      _ _ _ _ _ _ _ l).
    - intros x v1 v2 H1 H2 N. cbn in H1. injection H1 as <-. inversion N.
    - intros f args IH v1 v2 H1 H2 N.
      cbn [Spec.eval_inst.ev_intoY] in H1. cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      apply bind_ok in H1 as (as1 & G1 & H1). apply bind_ok in H2 as (as2 & G2 & H2).
      cbn beta in H1, H2. injection H1 as <-. injection H2 as <-.
      inversion N as [? ? HF| |]; subst.
      intros prv HC. apply (Proofs.eval_simp_raw_iso_talg.c_cong _ _ _ _ _ _ _ _ HC).
      clear N. revert as1 as2 G1 G2 HF.
      induction IH as [|u us Hu Hus IHus]; intros as1 as2 G1 G2 HF.
      + cbn in G1, G2. injection G1 as <-. injection G2 as <-. constructor.
      + cbn beta iota in G1, G2.
        apply bind_ok in G1 as (u1 & Gu1 & G1). apply bind_ok in G1 as (us1 & Gus1 & G1).
        apply bind_ok in G2 as (u2 & Gu2 & G2). apply bind_ok in G2 as (us2 & Gus2 & G2).
        cbn beta in G1, G2. injection G1 as <-. injection G2 as <-.
        inversion HF as [|? ? Hn1 Hn2]; subst.
        constructor; [exact (Hu u1 u2 Gu1 Gu2 Hn1 prv HC) | exact (IHus us1 us2 Gus1 Gus2 Hn2)].
    - intros a arg _ v1 v2 H1 H2 N.
      cbn [Spec.eval_inst.ev_intoY] in H1. cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      apply bind_ok in H1 as (x & X1 & H1). apply bind_ok in H2 as (x' & X2 & H2).
      rewrite X1 in X2. injection X2 as <-.
      destruct (Spec.base_talg.talg_att_value Att1_eq_dec Sk_eq_dec A x a) as [w|] eqn:Ew;
        cbn in H1; [|discriminate]. injection H1 as <-.
      unfold Spec.base_talg.talg_att_value in Ew. apply if_some in Ew. subst w.
      unfold Spec.eval_inst_simp.eis_att_value in H2.
      destruct (Spec.base_talg_simplify.ts_att_value Att1_eq_dec Sk_eq_dec R x a) as [w|] eqn:Ev;
        cbn in H2; [|discriminate]. injection H2 as <-.
      exact (Proofs.eval_simp_raw_iso_talg.tn_value_prov V Ty Sym Sk Att1 Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R _ _ HN HS Ev).
    - intros k arg _ v1 v2 H1. cbn in H1. discriminate.
    - intros g v1 v2 H1. cbn in H1. discriminate.
    - intros s v1 v2 H1 H2 N.
      cbn [Spec.eval_inst.ev_intoY] in H1. cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      destruct (Spec.base_talg.talg_sk_value Att1_eq_dec Sk_eq_dec A s) as [w|] eqn:Ew;
        cbn in H1; [|discriminate]. injection H1 as <-.
      unfold Spec.base_talg.talg_sk_value in Ew. apply if_some in Ew. subst w.
      unfold Spec.eval_inst_simp.eis_sk_value in H2.
      destruct (Spec.base_talg_simplify.ts_sk_value Att1_eq_dec Sk_eq_dec R s) as [w|] eqn:Ev;
        cbn in H2; [|discriminate]. injection H2 as <-.
      exact (Proofs.eval_simp_raw_iso_talg.tn_value_prov V Ty Sym Sk Att1 Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R _ _ HN HS Ev).
    - intros o ty v1 v2 H1 H2 N. cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      apply Proofs.eval_simp_raw_iso_talg.tp_refl. exact N.
  Qed.

  Local Abbreviation EATT Q T A a r :=
    (Spec.eval_inst.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r).
  Local Abbreviation SATT Q T R a r :=
    (Spec.eval_inst_simp.eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r).
  Local Abbreviation ATTS_FROM Q e :=
    (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q e).

  Lemma att_rel (Q : qry) (T : tables) (A : ta) (reduction : Z) (R : simp) a (r : row) v1 v2 :
    Proofs.eval_simp_raw_iso_nv.NvEqs V Ty Sym Sk Att1 Obj (talg_eqs A) ->
    SIMPL A reduction = Spec.base_talg_simplify.ts_ok R ->
    EATT Q T A a r = Spec.eval_inst.ev_ok v1 -> SATT Q T R a r = Spec.eval_inst.ev_ok v2 ->
    NV v1 -> TP (talg_eqs A) v1 v2.
  Proof.
    intros HN HS H1 H2. unfold Spec.eval_inst.eval_att in H1. unfold Spec.eval_inst_simp.eis_att in H2.
    apply bind_ok in H1 as (x1 & E1 & H1). apply bind_ok in H2 as (x2 & E2 & H2).
    rewrite E1 in E2. injection E2 as <-. cbn beta in H1, H2.
    apply bind_ok in H1 as (y1 & F1 & H1). apply bind_ok in H2 as (y2 & F2 & H2).
    rewrite F1 in F2. injection F2 as <-. cbn beta in H1, H2.
    apply bind_ok in H1 as (l1 & L1 & H1). apply bind_ok in H2 as (l2 & L2 & H2).
    rewrite L1 in L2. injection L2 as <-. cbn beta in H1, H2.
    exact (intoY_rel T A reduction R HN HS l1 v1 v2 H1 H2).
  Qed.

  Local Abbreviation AREL A := (fun (av1 av2 : Att2 * ttm) => fst av1 = fst av2 /\
      (NV (snd av1) -> TP (talg_eqs A) (snd av1) (snd av2))).
  Local Abbreviation PREL A := (fun (p1 p2 : row * list (Att2 * ttm)) => fst p1 = fst p2 /\
      Forall2 (AREL A) (snd p1) (snd p2)).

  Lemma atts_rows_rel (Q : qry) (T : tables) (A : ta) (reduction : Z) (R : simp) :
    Proofs.eval_simp_raw_iso_nv.NvEqs V Ty Sym Sk Att1 Obj (talg_eqs A) ->
    SIMPL A reduction = Spec.base_talg_simplify.ts_ok R ->
    forall (rs : list row) at1 at2,
    Spec.eval_inst.ev_map (fun r => Spec.eval_inst.ev_map
        (fun a => Spec.eval_inst.ev_bind (EATT Q T A a r) (fun v => Spec.eval_inst.ev_ok (a, v)))
        (ATTS_FROM Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok at1 ->
    Spec.eval_inst.ev_map (fun r => Spec.eval_inst.ev_map
        (fun a => Spec.eval_inst.ev_bind (SATT Q T R a r) (fun v => Spec.eval_inst.ev_ok (a, v)))
        (ATTS_FROM Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok at2 ->
    Forall2 (PREL A) (combine rs at1) (combine rs at2).
  Proof.
    intros HN HS rs. induction rs as [|r rs IH]; intros at1 at2 H1 H2.
    - cbn in H1, H2. injection H1 as <-. injection H2 as <-. constructor.
    - destruct (map_cons H1) as (l1 & at1' & -> & E1 & R1).
      destruct (map_cons H2) as (l2 & at2' & -> & E2 & R2).
      cbn [combine]. constructor; [|exact (IH _ _ R1 R2)].
      split; [reflexivity|]. cbn [snd]. clear IH R1 R2 H1 H2.
      revert l1 l2 E1 E2. induction (ATTS_FROM Q (Spec.eval_inst.er_en r)) as [|a as_ IHa];
        intros l1 l2 E1 E2.
      + cbn in E1, E2. injection E1 as <-. injection E2 as <-. constructor.
      + destruct (map_cons E1) as (p1 & l1' & -> & P1 & Q1).
        destruct (map_cons E2) as (p2 & l2' & -> & P2 & Q2).
        apply bind_ok in P1 as (v1 & V1 & P1). apply bind_ok in P2 as (v2 & V2 & P2).
        cbn beta in P1, P2. injection P1 as <-. injection P2 as <-.
        constructor; [|exact (IHa _ _ Q1 Q2)].
        split; [reflexivity|]. cbn [snd].
        exact (att_rel Q T A reduction R a r v1 v2 HN HS V1 V2).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Where an equation of eval_inst_eqs comes from.                    *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation REP t := (Spec.eval_trans.eval_reprT t : rtm + ttm).
  Local Abbreviation KEEP l r :=
    (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec l r).
  Local Abbreviation ROWEQS pf pa :=
    (Spec.eval_trans.eval_row_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec pf pa).
  Local Abbreviation INSTEQS o :=
    (Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o).
  Local Abbreviation FKEQS pf :=
    (concat (map (fun kr : Fk2 * row => KEEP (t_fk (fst kr) (t_gen (fst pf))) (t_gen (snd kr)))
       (snd pf))).

  Lemma esm_out {X Y : Type} (f : X -> Y + ttm) (l : list X) ys y :
    Spec.eval_trans.eval_sum_map f l = inl ys -> In y ys -> exists x, In x l /\ f x = inl y.
  Proof.
    revert ys. induction l as [|a l IH]; intros ys H Hy; cbn [Spec.eval_trans.eval_sum_map] in H.
    - injection H as <-. destruct Hy.
    - destruct (f a) as [x|b] eqn:E1; [|discriminate].
      destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
      injection H as <-. destruct Hy as [<-|Hy].
      + exists a. split; [left; reflexivity | exact E1].
      + destruct (IH xs' eq_refl Hy) as [x0 [Hx Hf]]. exists x0. split; [right; exact Hx | exact Hf].
  Qed.

  Lemma esm_in' {X Y : Type} (f : X -> Y + ttm) (l : list X) ys x :
    Spec.eval_trans.eval_sum_map f l = inl ys -> In x l -> exists y, f x = inl y /\ In y ys.
  Proof.
    revert ys. induction l as [|a l IH]; intros ys H Hx; [destruct Hx|].
    cbn [Spec.eval_trans.eval_sum_map] in H.
    destruct (f a) as [y0|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
    injection H as <-. destruct Hx as [<-|Hx].
    - exists y0. split; [exact E1 | left; reflexivity].
    - destruct (IH xs' eq_refl Hx) as [y [Hf Hy]]. exists y. split; [exact Hf | right; exact Hy].
  Qed.

  Lemma row_eqs_out pf pa xs x :
    ROWEQS pf pa = inl xs -> In x xs ->
    In x (FKEQS pf) \/
    exists a v v', In (a, v) (snd pa) /\ REP v = inl v' /\ In x (KEEP (t_att a (t_gen (fst pa))) v').
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. intros H Hx.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [ae|b] eqn:E; [|discriminate].
    injection H as <-. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [left; exact Hx|right].
    apply in_concat in Hx as [l [Hl Hx]].
    destruct (esm_out _ _ _ _ E Hl) as [[a v] [Hav Hf]]. cbn [fst snd] in Hf.
    destruct (Spec.eval_trans.eval_reprT v : rtm + ttm) as [v'|b] eqn:Ev; [|discriminate].
    injection Hf as <-. exists a, v, v'. split; [exact Hav|]. split; [exact Ev | exact Hx].
  Qed.

  Lemma row_eqs_fk pf pa xs x :
    ROWEQS pf pa = inl xs -> In x (FKEQS pf) -> In x xs.
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. intros H Hx.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [ae|b] eqn:E; [|discriminate].
    injection H as <-. apply in_or_app. left. exact Hx.
  Qed.

  Lemma row_eqs_att pf pa xs a v :
    ROWEQS pf pa = inl xs -> In (a, v) (snd pa) ->
    exists v', REP v = inl v' /\ forall x, In x (KEEP (t_att a (t_gen (fst pa))) v') -> In x xs.
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. intros H Hav.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [ae|b] eqn:E; [|discriminate].
    injection H as <-.
    destruct (esm_in' _ _ _ _ E Hav) as [l [Hf Hl]]. cbn [fst snd] in Hf.
    destruct (Spec.eval_trans.eval_reprT v : rtm + ttm) as [v'|b] eqn:Ev; [|discriminate].
    injection Hf as <-. exists v'. split; [reflexivity|].
    intros x Hx. apply in_or_app. right. apply in_concat. exists (KEEP (t_att a (t_gen (fst pa))) v').
    split; [exact Hl | exact Hx].
  Qed.

  Local Abbreviation EO := (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma inst_eqs_out (o : EO) e x :
    INSTEQS o = inl e -> In x e ->
    (exists pf pa xs, In (pf, pa) (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) /\
        ROWEQS pf pa = inl xs /\ In x xs) \/
    (exists a b a' b', In (a, b) (talg_eqs (Spec.eval_inst.evo_talg o)) /\ REP a = inl a' /\
        REP b = inl b' /\ In x (KEEP a' b')).
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs. intros H Hx.
    destruct (Spec.eval_trans.eval_sum_map _ (combine _ _)) as [g2|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (talg_eqs _)) as [g3|b] eqn:E2; [|discriminate].
    injection H as <-. apply in_app_or in Hx. destruct Hx as [Hx|Hx].
    - left. apply in_concat in Hx as [l [Hl Hx]].
      destruct (esm_out _ _ _ _ E1 Hl) as [[pf pa] [Hp Hf]]. cbn [fst snd] in Hf.
      exists pf, pa, l. split; [exact Hp|]. split; [exact Hf | exact Hx].
    - right. apply in_concat in Hx as [l [Hl Hx]].
      destruct (esm_out _ _ _ _ E2 Hl) as [[a b] [Hp Hf]]. cbn [fst snd] in Hf.
      destruct (Spec.eval_trans.eval_reprT a : rtm + ttm) as [a'|w] eqn:Ea; [|discriminate].
      destruct (Spec.eval_trans.eval_reprT b : rtm + ttm) as [b'|w] eqn:Eb; [|discriminate].
      injection Hf as <-. exists a, b, a', b'. repeat split; assumption.
  Qed.

  Lemma inst_eqs_row (o : EO) e pf pa :
    INSTEQS o = inl e ->
    In (pf, pa) (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) ->
    exists xs, ROWEQS pf pa = inl xs /\ forall x, In x xs -> In x e.
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs. intros H Hp.
    destruct (Spec.eval_trans.eval_sum_map _ (combine _ _)) as [g2|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (talg_eqs _)) as [g3|b] eqn:E2; [|discriminate].
    injection H as <-.
    destruct (esm_in' _ _ _ _ E1 Hp) as [xs [Hf Hl]]. cbn [fst snd] in Hf.
    exists xs. split; [exact Hf|]. intros x Hx. apply in_or_app. left.
    apply in_concat. exists xs. split; [exact Hl | exact Hx].
  Qed.
End Bwd.

Lemma f2_in_r {X Y : Type} (P : X -> Y -> Prop) l1 l2 y :
  Forall2 P l1 l2 -> In y l2 -> exists x, In x l1 /\ P x y.
Proof.
  intro H. induction H as [|a b l l' Hab Hl IH]; intros Hy; [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists a. split; [left; reflexivity | exact Hab].
  - destruct (IH Hy) as [x [Hx Px]]. exists x. split; [right; exact Hx | exact Px].
Qed.

Lemma comb_f2 {X Y Z : Type} (Rl : Y -> Z -> Prop) (l1 : list Y) (l2 : list Z) :
  Forall2 Rl l1 l2 -> forall (F : list X) x y2, In (x, y2) (combine F l2) ->
  exists y1, In (x, y1) (combine F l1) /\ Rl y1 y2.
Proof.
  intro H. induction H as [|a b l l' Hab Hl IH]; intros F x y2 Hin;
    destruct F as [|f F]; cbn [combine] in Hin |- *; [destruct Hin..|].
  destruct Hin as [E|Hin].
  - injection E as <- <-. exists a. split; [left; reflexivity | exact Hab].
  - destruct (IH F x y2 Hin) as [y1 [Hy Py]]. exists y1. split; [right; exact Hy | exact Py].
Qed.

Lemma asm_fks_eq {X K Y : Type} (P : Y -> Prop) :
  forall (l1 l2 : list (X * list (K * Y))),
  Forall2 (fun p1 p2 => fst p1 = fst p2 /\
      Forall2 (fun kr1 kr2 => fst kr1 = fst kr2 /\ (P (snd kr1) -> snd kr1 = snd kr2)) (snd p1) (snd p2)) l1 l2 ->
  (forall r kys k y, In (r, kys) l1 -> In (k, y) kys -> P y) -> l1 = l2.
Proof.
  intros l1 l2 H. induction H as [|[r1 ks1] [r2 ks2] l1 l2 [Hr Hk] _ IH]; intro HP; [reflexivity|].
  cbn [fst snd] in Hr, Hk. subst r2. f_equal.
  - f_equal. assert (HP' : forall k y, In (k, y) ks1 -> P y)
      by (intros k y Hy; exact (HP r1 ks1 k y (or_introl eq_refl) Hy)).
    clear IH HP. induction Hk as [|[k1 y1] [k2 y2] ks1 ks2 [Ek Ey] _ IHk]; [reflexivity|].
    cbn [fst snd] in Ek, Ey. subst k2.
    rewrite (Ey (HP' k1 y1 (or_introl eq_refl))).
    f_equal. apply IHk. intros k y Hy. exact (HP' k y (or_intror Hy)).
  - apply IH. intros r kys k y Hr Hy. exact (HP r kys k y (or_intror Hr) Hy).
Qed.

Lemma rep_not_att {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (t : talg_term V Ty Sym Sk Att1 Obj) u a x :
  (Spec.eval_trans.eval_reprT t : term V Ty Sym Fk2 Att2
     (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
   + talg_term V Ty Sym Sk Att1 Obj) = inl u -> u <> t_att a x.
Proof.
  intros H Hu. subst u.
  destruct t as [z|f args|b y|k y|g|s|o ty]; cbn [Spec.eval_trans.eval_reprT] in H.
  - discriminate.
  - match type of H with (match ?m with _ => _ end) = _ => destruct m end; discriminate.
  - destruct b.
  - destruct k.
  - destruct g.
  - discriminate.
  - discriminate.
Qed.

Lemma step_bwd_provable_proof : step_bwd_provable.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Q T A q reduction R o1 o2 e1 e2 row_dec ygen_dec P1 P2
    H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_sorted e Hin.
  pose proof (Proofs.eval_functor.eval_inst_talg V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o1 H_raw) as HA.
  pose proof (Proofs.eval_simp_raw_iso_nv.eqs_nv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 e1 H_eqs1) as HN.
  rewrite HA in HN.
  pose (pv := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P1).
  pose (RL := Proofs.eval_simp_raw_iso_step_fwd_img_provable.rel V Ty Sym Fk2 Att2 En2 _ _ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
      En2_eq_dec P1).
  assert (Hs1 : forall x, In x e1 -> pv (Spec.base_instance.ieq_lhs x)
      (Spec.base_instance.ieq_rhs x)) by exact H_sorted.
  (* A's equations, read in P1, are related *)
  assert (Hax : forall a b ra rb, In (a, b) (talg_eqs A) ->
      (Spec.eval_trans.eval_reprT a : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl ra ->
      (Spec.eval_trans.eval_reprT b : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
         + talg_term V Ty Sym Sk Att1 Obj) = inl rb ->
      RL ra rb).
  { intros a b ra rb Hab Ha Hb.
    destruct (Proofs.eval_simp_raw_iso_step_fwd_img_provable.eqs_keep V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 e1 H_eqs1 a b ra rb
      (eq_ind_r (fun X => In (a, b) (talg_eqs X)) Hab HA) Ha Hb) as [E|E].
    - left. exact E.
    - right. left. exact (Hs1 _ E). }
  pose proof (Proofs.eval_simp_raw_iso_step_fwd_img_provable.lift_cong V Ty Sym Fk1 Att1 En2
    Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    En2_eq_dec row_dec ygen_dec P1 (talg_eqs A) HN Hax) as HC.
  assert (Lift : forall (a b : talg_term V Ty Sym Sk Att1 Obj)
      (a' b' : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj),
      Proofs.eval_simp_raw_iso_talg.tprov V Ty Sym Sk Att1 Obj (talg_eqs A) a b ->
      Spec.eval_trans.eval_reprT a = inl a' -> Spec.eval_trans.eval_reprT b = inl b' ->
      RL a' b').
  { intros a b a' b' Hab Ea Eb.
    destruct (Proofs.eval_simp_raw_iso_talg.tp_lift V Ty Sym Sk Att1 Obj (talg_eqs A)
      (Proofs.eval_simp_raw_iso_step_fwd_img_provable.prvT V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen
        Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
        row_dec ygen_dec P1) a b Hab HC) as [_ [_ Hq]].
    exact (Hq a' b' Ea Eb). }
  (* a related pair, distinct, with a sorted left side, is provable *)
  assert (Fin : forall u v w : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj,
      RL u v -> u <> v -> pv u w -> pv u v).
  { intros u v w Hr Hne Hw. unfold RL in Hr.
    destruct Hr as [E|[H|[H1 H2]]].
    - contradiction.
    - exact H.
    - exfalso.
      destruct (Proofs.eval_simp_raw_iso_step_fwd_img_provable.pv_ws V Ty Sym Fk2 Att2 En2 _ _
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
        En2_eq_dec P1 u w Hw) as [_ Hs].
      exact (Hs H1). }
  pose (W := fun t : talg_term V Ty Sym Sk Att1 Obj =>
    exists t' w : term V Ty Sym Fk2 Att2
         (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj,
      Spec.eval_trans.eval_reprT t = inl t' /\ pv t' w).
  assert (HW : forall a b, Proofs.eval_simp_raw_iso_talg.tprov V Ty Sym Sk Att1 Obj (talg_eqs A) a b ->
      Proofs.eval_simp_raw_iso_nv.Nv V Ty Sym Sk Att1 Obj a ->
      Proofs.eval_simp_raw_iso_nv.Nv V Ty Sym Sk Att1 Obj b -> W a -> W b).
  { intros a b Hab Na Nb Hw. unfold W in Hw |- *. destruct Hw as [a' [w [Ea Hw]]].
    destruct (Proofs.eval_simp_raw_iso_nv.nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      b Nb) as [b' Eb].
    pose proof (Lift a b a' b' Hab Ea Eb) as Hr. unfold RL in Hr.
    exists b'. destruct Hr as [<-|[H|[H1 H2]]].
    - exists w. split; [exact Eb | exact Hw].
    - exists a'. split; [exact Eb|]. eapply Spec.base_decide_sound.pv_symm. exact H.
    - exfalso.
      destruct (Proofs.eval_simp_raw_iso_step_fwd_img_provable.pv_ws V Ty Sym Fk2 Att2 En2 _ _
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
        En2_eq_dec P1 a' w Hw) as [_ Hs].
      exact (Hs H1). }
  assert (W0 : forall l r, In (l, r) (talg_eqs A) -> l = r \/ W l).
  { intros l r Hlr. destruct (HN l r Hlr) as [Nl Nr].
    destruct (Proofs.eval_simp_raw_iso_nv.nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      l Nl) as [l' El].
    destruct (Proofs.eval_simp_raw_iso_nv.nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      r Nr) as [r' Er].
    destruct (Proofs.eval_simp_raw_iso_step_fwd_img_provable.eqs_keep V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 e1 H_eqs1 l r l' r'
      (eq_ind_r (fun X => In (l, r) (talg_eqs X)) Hlr HA) El Er) as [E|E].
    - left. subst r'.
      exact (Proofs.eval_simp_raw_iso_step_fwd_img_names.rep_inj V Ty Sym Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj l r l' El Er).
    - right. unfold W. exists l', r'. split; [exact El | exact (Hs1 _ E)]. }
  (* the two runs have the same foreign keys *)
  pose proof (asm_fks_eq esr_row_inl _ _
    (Proofs.eval_simp_raw_iso_step_fks_related.step_fks_related_proof V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q reduction R
      o1 o2 e1 e2 H_raw H_srun)
    (Proofs.eval_simp_raw_iso_step_fk_targets_inl.step_fk_targets_inl_proof V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q
      reduction R o1 o2 e1 e2 H_raw H_eqs1 H_closed)) as Hfeq.
  (* shape of the two runs *)
  assert (Hrun : Spec.eval_inst.evo_talg o2 = Spec.base_talg_simplify.ts_talg R /\
     forall pf pa2, In (pf, pa2) (combine (Spec.eval_inst.evo_fks o1) (Spec.eval_inst.evo_atts o2)) ->
     exists pa1, In (pf, pa1) (combine (Spec.eval_inst.evo_fks o1) (Spec.eval_inst.evo_atts o1)) /\
       fst pa1 = fst pa2 /\
       Forall2 (fun av1 av2 : Att2 * talg_term V Ty Sym Sk Att1 Obj => fst av1 = fst av2 /\
         (Proofs.eval_simp_raw_iso_nv.Nv V Ty Sym Sk Att1 Obj (snd av1) ->
          Proofs.eval_simp_raw_iso_talg.tprov V Ty Sym Sk Att1 Obj (talg_eqs A) (snd av1) (snd av2)))
         (snd pa1) (snd pa2)).
  { pose proof H_raw as H1. pose proof H_srun as H2.
    unfold Spec.eval_inst.eval_inst in H1. unfold Spec.eval_inst_simp.eval_inst_simp in H2.
    apply bind_ok in H1 as (ens1 & E1 & H1). apply bind_ok in H2 as (ens2 & E2 & H2).
    rewrite E2 in E1. injection E1 as <-. cbn beta zeta in H1, H2.
    apply bind_ok in H1 as (fks1 & Hf1 & H1). apply bind_ok in H2 as (fks2 & Hf2 & H2).
    cbn beta in H1, H2.
    apply bind_ok in H1 as (at1 & Ha1 & H1). apply bind_ok in H2 as (at2 & Ha2 & H2).
    cbn beta in H1, H2. injection H1 as Eo1. injection H2 as Eo2.
    rewrite <- Eo1, <- Eo2.
    cbn [Spec.eval_inst.evo_talg Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
    split; [reflexivity|].
    pose proof (atts_rows_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A reduction R HN H_simp _ at1 at2 Ha1 Ha2) as HF.
    intros pf pa2 Hp. destruct (comb_f2 _ _ _ HF _ pf pa2 Hp) as [pa1 [Hp1 [Hfst Hl]]].
    exists pa1. split; [exact Hp1|]. split; [exact Hfst | exact Hl]. }
  destruct Hrun as [Htal Hrow].
  change (In e e2) in Hin.
  destruct (inst_eqs_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o2 e2 e H_eqs2 Hin)
    as [(pf & pa2 & xs2 & Hp2 & Hxs2 & Hx2) | (a & b & a' & b' & Hab & Ea & Eb & Hx)].
  - (* a row's equation *)
    rewrite <- Hfeq in Hp2.
    destruct (Hrow pf pa2 Hp2) as (pa1 & Hp1 & Hfst & Hl).
    destruct (inst_eqs_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 e1 pf pa1 H_eqs1 Hp1) as (xs1 & Hxs1 & Hsub).
    destruct (row_eqs_out V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec pf pa2 xs2 e Hxs2 Hx2) as [Hfk | (a & v2 & v2' & Hav2 & Ev2 & Hk)].
    + (* foreign key: the same equation is one of P1 *)
      exact (Hs1 e (Hsub e (row_eqs_fk V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec pf pa1 xs1 e Hxs1 Hfk))).
    + (* attribute: P1 has a(r) = v1', and v1' is related to v2' *)
      destruct (f2_in_r _ _ _ _ Hl Hav2) as ([a1 v1] & Hav1 & Ha & Hv).
      cbn [fst snd] in Ha, Hv. subst a1.
      destruct (row_eqs_att V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec pf pa1 xs1 a v1 Hxs1 Hav1) as (v1' & Ev1 & Hk1).
      destruct (Proofs.eval_simp_raw_iso_step_fwd_img_names.keep_cons V Ty Sym Fk1 Att1 En2 Fk2
        Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec Fk2_eq_dec Att2_eq_dec _ _ e Hk) as [Hne ->].
      rewrite Hfst in Hk1.
      assert (Hne1 : t_att a (t_gen (fst pa2)) <> v1')
        by (intro E; exact (rep_not_att v1 v1' a _ Ev1 (eq_sym E))).
      pose proof (Hs1 _ (Hsub _ (Hk1 _ (Proofs.eval_simp_raw_iso_step_fwd_img_names.keep_in V Ty
        Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Fk2_eq_dec Att2_eq_dec _ _ Hne1))))
        as Hp.
      cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hp |- *.
      pose proof (Proofs.eval_simp_raw_iso_nv.reprT_inl_nv V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen
        Sk Obj v1 v1' Ev1) as N1.
      pose proof (Lift v1 v2 v1' v2' (Hv N1) Ev1 Ev2) as Hr.
      exact (Fin _ _ v1' (Proofs.eval_simp_raw_iso_step_fwd_img_provable.rel_trans V Ty Sym Fk2
        Att2 En2 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec
        Obj_eq_dec En2_eq_dec P1 _ v1' _ (or_intror (or_introl Hp)) Hr) Hne Hp).
  - (* an equation of R's type algebra *)
    rewrite Htal in Hab.
    destruct (Proofs.eval_simp_raw_iso_bwd_lift.l6_end V Ty Sym Sk Att1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec (talg_eqs A) W HW A reduction R eq_refl HN W0
      H_simp a b Hab) as (Na & Nb & Tab & Hw).
    destruct (Proofs.eval_simp_raw_iso_step_fwd_img_names.keep_cons V Ty Sym Fk1 Att1 En2 Fk2
      Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec Fk2_eq_dec Att2_eq_dec _ _ e Hx) as [Hne ->].
    cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
    destruct Hw as [<-|Hw].
    + exfalso. apply Hne. congruence.
    + unfold W in Hw. destruct Hw as (a'' & w & Ea' & Hw).
      assert (a'' = a') by congruence. subst a''.
      exact (Fin a' b' w (Lift a b a' b' Tab Ea Eb) Hne Hw).
Qed.
