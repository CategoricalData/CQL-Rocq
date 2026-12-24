(* Piece sigma-types-iff, gap G9 of Proofs/sigma_types_if.v
   (gap_conserv): when M is cartesian, two closed I-terms of one type
   whose translations are provably equal in J = Sigma_M I's presentation
   are provably equal in I.
   Route: a model of J's theory (ty_model2 of
   Proofs/sigma_pointwise_types_refl2.v) whose type part is the closed
   I-terms up to provable equality in I, and whose entity part is the
   pairs (g, q) of a generator g of I (entity e) and a path q of M's
   target out of M e, two of them equal when every target observable
   reads the same I-value on them. reflectT_model2 then reflects
   J-provable equality at types. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.base_decide_sound Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_types_if_g7 Proofs.sigma_pw_reflect_sem.
From CqlCoq Require Proofs.sigma_pointwise_types_onto Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pw_onto Proofs.sigma_pw_reflect_pl Proofs.sigma_types_if
  Proofs.sigma_types_if_g8 Proofs.sigma_pointwise_types_refl
  Proofs.sigma_pointwise_types_refl2.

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
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Module R := Proofs.sigma_pointwise_types_refl.
Module R2 := Proofs.sigma_pointwise_types_refl2.

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

(* ------------------------------------------------------------------ *)
(* Part 0: substitution facts, for any signature.                      *)
(* ------------------------------------------------------------------ *)
Section Subst.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma tsub_comp : forall (s1 s2 : V -> tm) (t : tm),
    tm_subst s1 (tm_subst s2 t) = tm_subst (fun x => tm_subst s1 (s2 x)) t.
  Proof.
    intros s1 s2.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end;
      try (intros; reflexivity).
    - intros f args HF. rewrite !R.tsub_sym', map_map. f_equal.
      apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
  Qed.

  Lemma tsub_ext : forall (s1 s2 : V -> tm), (forall x, s1 x = s2 x) ->
    forall t, tm_subst s1 t = tm_subst s2 t.
  Proof.
    intros s1 s2 E.
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end;
      try (intros; reflexivity).
    - intros x. exact (E x).
    - intros f args HF. rewrite !R.tsub_sym'. f_equal.
      apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
  Qed.

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Lemma mor_constG : forall (gamma c0 : dp_ctx V Ty En) (b : tm),
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof gamma b = Some s') ->
    ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End th gamma c0 (fun _ => b).
  Proof. intros gamma c0 b H x s Hx. exact (H x s Hx). Qed.

  Lemma sort_constG : forall (gamma c0 : dp_ctx V Ty En) (b : tm),
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof gamma b = Some s') ->
    forall t s, srtof c0 t = Some s -> srtof gamma (tm_subst (fun _ => b) t) = Some s.
  Proof.
    intros gamma c0 b H t s Ht.
    rewrite (sort_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th gamma c0 (fun _ => b)
               (mor_constG gamma c0 b H) t ltac:(congruence)).
    exact Ht.
  Qed.

  (* Congruence of a one-value substitution, in any context. *)
  Lemma cong_substG : forall (gamma c0 : dp_ctx V Ty En) (b b' : tm),
    PV gamma b b' ->
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof gamma b = Some s') ->
    forall t s, srtof c0 t = Some s ->
      PV gamma (tm_subst (fun _ => b) t) (tm_subst (fun _ => b') t).
  Proof.
    intros gamma c0 b b' Hb Hs.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb)
      as [Hd [sb [Eb Eb']]].
    assert (Hs' : forall y s', srtof c0 (t_var y) = Some s' -> srtof gamma b' = Some s').
    { intros y s' Hy. pose proof (Hs y s' Hy) as E. congruence. }
    match goal with |- forall t, @?Q t =>
      apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x s _. exact Hb.
    - intros f args HF s Ht.
      pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      pose proof (sort_constG gamma c0 b' Hs' _ _ Ht) as S2.
      rewrite R.tsub_sym' in S1, S2 |- *. rewrite R.tsub_sym'.
      eapply pv_sym; [exact Hd | | exact S1 | exact S2].
      unfold sort_of in Ht. apply ksort_sym_inv in Ht.
      destruct Ht as [ss [_ H2]]. clear S1 S2.
      revert ss H2. induction HF as [|a args Ha _ IH]; intros ss H2; cbn [map].
      + constructor.
      + inversion H2 as [|? s0 ? ss' Ha' H2']; subst.
        constructor; [exact (Ha s0 Ha') | exact (IH ss' H2')].
    - intros a u IH s Ht.
      pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      pose proof (sort_constG gamma c0 b' Hs' _ _ Ht) as S2.
      unfold sort_of in Ht. apply ksort_att_inv in Ht. destruct Ht as [s0 [_ Hu]].
      cbn [tm_subst] in S1, S2 |- *.
      eapply pv_att; [exact (IH s0 Hu) | exact S1 | exact S2].
    - intros k u IH s Ht.
      pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      pose proof (sort_constG gamma c0 b' Hs' _ _ Ht) as S2.
      unfold sort_of in Ht. apply ksort_fk_inv in Ht. destruct Ht as [s0 [_ Hu]].
      cbn [tm_subst] in S1, S2 |- *.
      eapply pv_fk; [exact (IH s0 Hu) | exact S1 | exact S2].
    - intros g s Ht. pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
    - intros g s Ht. pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
    - intros o ty s Ht. pose proof (sort_constG gamma c0 b Hs _ _ Ht) as S1.
      cbn [tm_subst] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
  Qed.

  (* A provable equation in a one-variable context, put under a
     one-value substitution. *)
  Lemma pv_subst1 : forall (gamma c0 : dp_ctx V Ty En) (b : tm) (t t' : tm),
    PV c0 t t' -> ctx_declared th gamma ->
    (forall y s', srtof c0 (t_var y) = Some s' -> srtof gamma b = Some s') ->
    PV gamma (tm_subst (fun _ => b) t) (tm_subst (fun _ => b) t').
  Proof.
    intros gamma c0 b t t' H Hd Hs.
    eapply pv_subst with (theta := c0); [exact H | exact Hd | exact (mor_constG gamma c0 b Hs)].
  Qed.
End Subst.

(* ------------------------------------------------------------------ *)
(* Part 1: G9 from one named Prop, g9_model.                            *)
(* g9_model asks, for each setting of gap_conserv and each list l2 of   *)
(* declared values, for a ty_model2 of J's theory with values l2 and a  *)
(* reading emb of the closed I-terms in its carrier such that            *)
(*   (den)   the translation u of a closed I-term t of type tau denotes  *)
(*           emb t, and u has sort inl tau wherever it has a sort;       *)
(*   (faith) emb t, emb t' equal at types only when t, t' are provably    *)
(*           equal in I.                                                 *)
(* Intended model (not built here): carrier tm1 + (Gen * stm2), type     *)
(* part the closed I-terms up to I-provable equality, entity part the    *)
(* pairs (g, q), g an I-generator, q a target path out of M (sort of g), *)
(* equal when every target observable reads I-provably equal values      *)
(* (onto/injective halves of map_cartesian give the reading).            *)
(* ------------------------------------------------------------------ *)

Definition g9_model : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    forall l2 : list (Obj * Ty),
    let th2 := col_to_kb (with_vals (inst_collage (sgt_out_pres o)) l2) in
    let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
    let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
    let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    exists (A : Type) (el : En2 -> A -> Prop) (eqv : A -> A -> Prop)
           (Gi : Gen -> A -> Prop) (Fi : Fk2 -> A -> A -> Prop) (eqT : A -> A -> Prop)
           (Si : Sym -> list A -> A -> Prop) (Ai : Att2 -> A -> A -> Prop)
           (Ki : Sk -> A -> Prop) (Oi : Obj -> Ty -> A -> Prop) (elT : Ty -> A -> Prop)
           (emb : term V Ty Sym Fk1 Att1 Gen Sk Obj -> A),
      @R2.ty_model2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec th2 A el eqv Gi Fi eqT Si Ai Ki Oi elT /\
      (forall t u tau, csort1 t = Some (inl tau) -> tr t = tr_ok u ->
         R.denA A Gi Fi Si Ai Ki Oi (fun _ _ => False) u (emb t) /\
         (forall s, sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec th2 [] u = Some s ->
                    s = inl tau)) /\
      (forall t t' tau, csort1 t = Some (inl tau) -> csort1 t' = Some (inl tau) ->
         eqT (emb t) (emb t') -> ceq1 t t').

Lemma gap_conserv_of_model : g9_model -> Proofs.sigma_types_if.gap_conserv.
Proof.
  intros Hmod V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Syd E1d F1d A1d
    E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ TI AI o
    Hset Hiwf Hsch Hrun HC.
  unfold Proofs.sigma_types_if.gap_conserv_at. cbv zeta.
  intros t t' u u' tau Hs Hs' Htr Htr' [l2 Hpv].
  specialize (Hmod V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Syd E1d F1d A1d
    E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ TI AI o
    Hset Hiwf Hsch Hrun HC l2).
  cbv zeta in Hmod.
  destruct Hmod as (A & el & eqv & Gi & Fi & eqT & Si & Ai & Ki & Oi & elT & emb &
                    Hm & Hden & Hfaith).
  destruct (Hden t u tau Hs Htr) as [Hd Hsrt].
  destruct (Hden t' u' tau Hs' Htr') as [Hd' _].
  destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpv)
    as [_ [s [Es _]]].
  pose proof (Hsrt s Es) as ->.
  apply (Hfaith t t' tau Hs Hs').
  eapply (R2.reflectT_model2 _ _ _ _ _ _ _ _ _ _ _ _ Hm); eassumption.
Qed.

Print Assumptions gap_conserv_of_model.
