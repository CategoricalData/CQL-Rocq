(* Piece sigma-types-iff, gap G9 (gap_conserv), toward the model of
   Proofs/sigma_types_if_g9.v: part 1, the reading of target observables.
   For a generator g of I (entity e, M e = c2) and an observable w of
   M's target on c2 of type tau, RD g tau w x says: x is I-provably
   equal (with any external values) to s[g] for a source observable s on
   e whose translation is target-equal to w. Proved here:
     RD_inj   two readings of one observable are equal  (injective half
              of map_cartesian_at e);
     RD_ex    every observable has a reading            (onto half);
     RD_sat, RD_resp, RD_el: closure under equal values and equal
              observables, and the type of a reading.
   No Admitted, no axioms. *)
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
  Proofs.sigma_pointwise_types_refl2 Proofs.sigma_pointwise_types_refl3
  Proofs.sigma_types_if_g9.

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

Module R3 := Proofs.sigma_pointwise_types_refl3.
Module PA := Proofs.sigma_pointwise_types_pa.
Module G9 := Proofs.sigma_types_if_g9.

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

(* vals_eq is symmetric and transitive, in any collage. *)
Section VE.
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
  Local Abbreviation VEQ := (vals_eq Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma VE_sym : forall C c t u, VEQ C c t u -> VEQ C c u t.
  Proof. intros C c t u [l H]. exists l. apply pv_symm. exact H. Qed.

  Lemma VE_trans : forall C c t u w, VEQ C c t u -> VEQ C c u w -> VEQ C c t w.
  Proof.
    intros C c t u w [l1 H1] [l2 H2]. exists (l1 ++ l2).
    eapply pv_trans.
    - exact (pv_mono C l1 (l1 ++ l2) ltac:(incl_tac) _ _ _ H1).
    - exact (pv_mono C l2 (l1 ++ l2) ltac:(incl_tac) _ _ _ H2).
  Qed.
End VE.

Section Core.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {E1d  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {F1d  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {A1d  : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {E2d  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {F2d  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {A2d  : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gd   : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).

  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.
  Variable HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M)).
  Variable HC : map_cartesian Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od M.

  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elL := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation oS := (obs_sort Vd Tyd Syd F1d A1d Od E1d (map_src M) v).
  Local Abbreviation oT := (obs_sort Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation oES := (obs_equal Vd Tyd Syd F1d A1d Od E1d (map_src M) v).
  Local Abbreviation oET := (obs_equal Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation tr0 :=
    (map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M).
  Local Notation lift s := (col_sch_lift (Gen := Gen) (Sk := Sk) s).
  Local Notation subG g t := (tm_subst (fun _ : V => t_gen g) t).

  (* The reading of the target observable w at the generator g. *)
  Definition RD (g : Gen) (tau : Ty) (w : stm2) (x : tm1) : Prop :=
    exists e c2 (s : stm1) (u : stm2),
      assoc_lookup Gd g (inst_gens I) = Some e /\
      map_en_img E1d M e = Some c2 /\
      oS e s = Some (inl tau) /\ tr0 s = tr_ok u /\ oET c2 u w /\
      eqL x (subG g (lift s)).

  Lemma eqL_refl : forall ty a, elL ty a -> eqL a a.
  Proof.
    intros ty a [L [HL Hs]]. exists L. split; [exact HL|].
    eapply pv_refl; [intros x s Hx; destruct Hx | exact Hs].
  Qed.

  Lemma all_true : forall (L : list (Obj * Ty)), Forall (fun _ => True) L.
  Proof. intros L. apply Forall_forall. intros; trivial. Qed.

  Lemma gen_sortL : forall g e L,
    assoc_lookup Gd g (inst_gens I) = Some e ->
    ks1 (kb_syms (with_lits F L)) [] (t_gen g) = Some (inr e).
  Proof.
    intros g e L HgI. apply PA.ks_lits. cbn [kb_sort]. rewrite ks_gen.
    change (col_gens (inst_collage I)) with ([] ++ inst_gens I). cbn [app].
    rewrite HgI. reflexivity.
  Qed.

  Lemma gen_ens : forall g e, assoc_lookup Gd g (inst_gens I) = Some e ->
    In e (sch_ens (map_src M)).
  Proof.
    intros g e H. exact (HGE g e (Proofs.sigma_pw_onto.lk_in_gen Gd _ _ _ H)).
  Qed.

  Lemma gen_mor : forall g e L y s3,
    assoc_lookup Gd g (inst_gens I) = Some e ->
    sort_of Vd Tyd Syd F1d A1d Gd Skd Od E1d (with_lits F L) [(v, inr e)] (t_var y)
      = Some s3 ->
    sort_of Vd Tyd Syd F1d A1d Gd Skd Od E1d (with_lits F L) [] (t_gen g) = Some s3.
  Proof.
    intros g e L y s3 HgI Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
    destruct (Vd y v); [|discriminate].
    injection Hy as <-. exact (gen_sortL g e L HgI).
  Qed.

  (* A source term on (v: e), lifted to I and put at g. *)
  Lemma SORTg : forall g e (s : stm1) L s0,
    assoc_lookup Gd g (inst_gens I) = Some e ->
    kb_sort Vd Tyd Syd F1d A1d E0 E0 Od E1d
      (kb_syms (with_lits (sch_theory (map_src M)) L)) [(v, inr e)] s = Some s0 ->
    ks1 (kb_syms (with_lits F L)) [] (subG g (lift s)) = Some s0.
  Proof.
    intros g e s L s0 HgI Hs.
    pose proof (PA.SORTall (Gend := Gd) (Skd := Skd) (map_src M) I Hsch L s _ _ Hs) as K1.
    exact (G9.sort_constG (with_lits F L) [] [(v, inr e)] (t_gen g)
             (fun y s' Hy => gen_mor g e L y s' HgI Hy) _ _ K1).
  Qed.

  Lemma SORTo : forall g e (s : stm1) tau,
    assoc_lookup Gd g (inst_gens I) = Some e ->
    oS e s = Some (inl tau) -> elL tau (subG g (lift s)).
  Proof.
    intros g e s tau HgI Hs. exists (term_objs s). split; [apply all_true|].
    unfold sort_of. apply (SORTg g e s _ _ HgI).
    unfold obs_sort, vals_sort, sort_of in Hs.
    eapply ksort_mono; [|exact Hs].
    exact (vl_syms (sch_col (map_src M)) (term_objs s) (term_objs s) (incl_refl _)).
  Qed.

  Lemma LIFTg : forall g e (s s' : stm1),
    assoc_lookup Gd g (inst_gens I) = Some e ->
    oES e s s' -> eqL (subG g (lift s)) (subG g (lift s')).
  Proof.
    intros g e s s' HgI [l Hl]. exists l. split; [apply all_true|].
    pose proof (PA.LIFTall (Gend := Gd) (Skd := Skd) (map_src M) I Hsch l _ s s'
                  (pv_vl (sch_col (map_src M)) l l (incl_refl l) _ _ _ Hl)) as P1.
    apply (G9.pv_subst1 (with_lits F l) [] [(v, inr e)] (t_gen g) _ _ P1).
    - intros ? ? Hx; destruct Hx.
    - intros y s3 Hy. exact (gen_mor g e l y s3 HgI Hy).
  Qed.

  Lemma RD_el : forall g tau w x, RD g tau w x -> elL tau x.
  Proof.
    intros g tau w x (e & c2 & s & u & HgI & _ & Hs & _ & _ & Hx).
    eapply R3.eqL_sort; [apply R3.eqL_sym; exact Hx|].
    exact (SORTo g e s tau HgI Hs).
  Qed.

  Lemma RD_sat : forall g tau w x y, RD g tau w x -> eqL x y -> RD g tau w y.
  Proof.
    intros g tau w x y (e & c2 & s & u & A1 & A2 & A3 & A4 & A5 & A6) Hxy.
    exists e, c2, s, u. repeat (split; [assumption|]).
    eapply R3.eqL_trans; [apply R3.eqL_sym; exact Hxy | exact A6].
  Qed.

  Lemma RD_resp : forall g tau w w' x e c2,
    assoc_lookup Gd g (inst_gens I) = Some e -> map_en_img E1d M e = Some c2 ->
    oET c2 w w' -> RD g tau w x -> RD g tau w' x.
  Proof.
    intros g tau w w' x e c2 HgI Hc2 Hw (e' & c2' & s & u & A1 & A2 & A3 & A4 & A5 & A6).
    rewrite HgI in A1. injection A1 as <-. rewrite Hc2 in A2. injection A2 as <-.
    exists e, c2, s, u. repeat (split; [assumption|]). split; [|exact A6].
    exact (VE_trans _ _ _ _ _ A5 Hw).
  Qed.

  Lemma RD_inj : forall g tau w x x', RD g tau w x -> RD g tau w x' -> eqL x x'.
  Proof.
    intros g tau w x x' (e & c2 & s & u & A1 & A2 & A3 & A4 & A5 & A6)
      (e' & c2' & s' & u' & B1 & B2 & B3 & B4 & B5 & B6).
    rewrite A1 in B1. injection B1 as <-. rewrite A2 in B2. injection B2 as <-.
    destruct (HC e (gen_ens g e A1) c2 v tau A2) as [_ [Hinj _]].
    pose proof (Hinj s s' u u' A3 B3 A4 B4 (VE_trans _ _ _ _ _ A5 (VE_sym _ _ _ _ B5)))
      as Hss.
    eapply R3.eqL_trans; [exact A6|].
    eapply R3.eqL_trans; [exact (LIFTg g e s s' A1 Hss)|].
    apply R3.eqL_sym. exact B6.
  Qed.

  Lemma RD_ex : forall g e c2 tau w,
    assoc_lookup Gd g (inst_gens I) = Some e -> map_en_img E1d M e = Some c2 ->
    oT c2 w = Some (inl tau) -> exists x, RD g tau w x.
  Proof.
    intros g e c2 tau w HgI Hc2 Hw.
    destruct (HC e (gen_ens g e HgI) c2 v tau Hc2) as [_ [_ Hon]].
    destruct (Hon w Hw) as [s [u [Hs [Hu Heq]]]].
    exists (subG g (lift s)), e, c2, s, u. repeat (split; [assumption|]).
    exact (eqL_refl _ _ (SORTo g e s tau HgI Hs)).
  Qed.
End Core.
