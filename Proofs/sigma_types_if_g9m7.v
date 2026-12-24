(* Piece sigma-types-iff, gap G9 (gap_conserv), part 7: instance equations. *)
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
  Proofs.sigma_types_if_g9 Proofs.sigma_types_if_g9m1 Proofs.sigma_types_if_g9m2
  Proofs.sigma_types_if_g9m3 Proofs.sigma_pw_reflect_hs
  Proofs.sigma_types_if_g9m4 Proofs.sigma_pointwise_types_refl8
  Proofs.sigma_types_if_g9m5 Proofs.sigma_types_if_g9m6 Proofs.sigma_pw_trans_prov.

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
Module M1 := Proofs.sigma_types_if_g9m1.
Module M2 := Proofs.sigma_types_if_g9m2.
Module R2 := Proofs.sigma_pointwise_types_refl2.
Module LPA := Proofs.sigma_pointwise_types_lpa.

Module M3 := Proofs.sigma_types_if_g9m3.
Module HS := Proofs.sigma_pw_reflect_hs.
Module M4 := Proofs.sigma_types_if_g9m4.
Module R := Proofs.sigma_pointwise_types_refl.


Module R8 := Proofs.sigma_pointwise_types_refl8.
Module M5 := Proofs.sigma_types_if_g9m5.

Module M6 := Proofs.sigma_types_if_g9m6.


Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section Gen7.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma TS1 : forall (x : V) (r t : tm),
    term_subst1 Vd x r t = tm_subst (fun y => if Vd x y then r else t_var y) t.
  Proof.
    intros x r.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y. reflexivity.
    - intros f args IH. cbn [term_subst1 tm_subst]. f_equal.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [term_subst1 tm_subst]. rewrite IH. reflexivity.
    - intros a u IH. cbn [term_subst1 tm_subst]. rewrite IH. reflexivity.
    - intros e. reflexivity.
    - intros e. reflexivity.
    - intros o0 ty. reflexivity.
  Qed.

  Lemma SBV : forall (x v0 : V) (q p : tm),
    tm_subst (fun _ => q) (term_subst1 Vd x (t_var v0) p) = tm_subst (fun _ => q) p.
  Proof.
    intros x v0 q.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros y. cbn [term_subst1]. destruct (Vd x y); reflexivity.
    - intros f args IH. cbn [term_subst1 tm_subst]. f_equal.
      induction IH as [|a l Ha _ IHl]; [reflexivity|].
      cbn [map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. cbn [term_subst1 tm_subst]. rewrite IH. reflexivity.
    - intros a u IH. cbn [term_subst1 tm_subst]. rewrite IH. reflexivity.
    - intros e. reflexivity.
    - intros e. reflexivity.
    - intros o0 ty. reflexivity.
  Qed.
End Gen7.

Section Sc7.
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
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ttm := (term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj).
  Local Abbreviation AA := (tm1 + (Gen * stm2))%type.

  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.
  Variable HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M)).
  Variable HC : map_cartesian Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od M.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img E1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable L2 : list (Obj * Ty).
  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable Hsk : inst_sks J = inst_sks I.
  Variable HME : forall e c2, map_en_img E1d M e = Some c2 -> In c2 (sch_ens (map_dst M)).

  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation srt2 := (sort_of Vd Tyd Syd F2d A2d Gd Skd Od E2d th2).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elL := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elE := (@M2.elE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d Tyd Syd E2d F2d A2d Gd Od v M I).
  Local Abbreviation eqv := (@M2.eqv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Gi := (@M2.Gi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Fi := (@M2.Fi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation eqT := (@M3.eqT V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation elT := (@M3.elT V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Si := (@M3.Si V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Ki := (@M3.Ki V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Oi := (@M3.Oi V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Syd Gd Skd Od I).
  Local Abbreviation Ai := (@M3.Ai V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation dA := (R.denA AA Gi Fi Si Ai Ki Oi).
  Local Abbreviation validE := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 AA elE eqv).
  Local Abbreviation VT := (@R2.validT2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 AA eqT elT).


  Local Abbreviation oS := (obs_sort Vd Tyd Syd F1d A1d Od E1d (map_src M) v).
  Local Abbreviation oT := (obs_sort Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation oET := (obs_equal Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M).
  Local Abbreviation tr0 :=
    (map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M).
  Local Abbreviation RD := (@M1.RD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation ksS := (kb_sort Vd Tyd Syd F2d A2d E0 E0 Od E2d).
  Local Notation kbV l := (col_to_kb (with_vals (sch_col (map_dst M)) l)).
  Local Notation PVS l c t u := (provable Vd Tyd Syd F2d A2d E0 E0 Od E2d (kbV l) c t u).
  Local Notation lift2 p := (col_sch_lift (Gen := Gen) (Sk := Sk) p).
  Local Notation lift s := (col_sch_lift (Gen := Gen) (Sk := Sk) (s : stm1)).
  Local Notation subG g t := (tm_subst (fun _ : V => t_gen g) t).
  Local Notation sb q t := (tm_subst (fun _ : V => q) t).
  Local Notation PI L a b :=
    (provable Vd Tyd Syd F1d A1d Gd Skd Od E1d (with_lits F L) [] a b).

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable HA0 : forall a img, map_att_img A1d M a = Some img ->
    forall (R : stm2) (sg : V -> stm2),
    tm_subst sg (term_subst1 Vd (ai_var img) R
      (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img)))
    = term_subst1 Vd (ai_var img) (tm_subst sg R)
        (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img)).
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd F1d A1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd F1d A1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).

  (* Two readings of one target observable at one generator have one type. *)
  Lemma RD_ty : forall g tau tau' w x x', RD g tau w x -> RD g tau' w x' -> tau = tau'.
  Proof.
    intros g tau tau' w x x' (e & c2 & s & u & A1 & A2 & A3 & A4 & A5 & A6)
      (e' & c2' & s' & u' & B1 & B2 & B3 & B4 & B5 & B6).
    rewrite A1 in B1. injection B1 as <-. rewrite A2 in B2. injection B2 as <-.
    pose proof (HGE g e (Proofs.sigma_pw_onto.lk_in_gen Gd _ _ _ A1)) as He.
    destruct (HC e He c2 v tau A2) as [H1 _].
    destruct (H1 s A3) as [u0 [T0 S0]]. rewrite A4 in T0. injection T0 as <-.
    destruct (HC e He c2 v tau' A2) as [H1' _].
    destruct (H1' s' B3) as [u1 [T1 S1]]. rewrite B4 in T1. injection T1 as <-.
    unfold obs_equal, vals_eq in A5, B5.
    destruct A5 as [l A5]. destruct B5 as [l' B5].
    destruct (pv_sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A5) as [s1 [K1 K2]].
    destruct (pv_sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B5) as [s2 [K3 K4]].
    unfold obs_sort, vals_sort, sort_of in S0, S1.
    pose proof (ks_wv_mono _ (term_objs u) (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) S0) as Z1.
    pose proof (ks_wv_mono _ l (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) K1) as Z2.
    pose proof (ks_wv_mono _ l (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) K2) as Z3.
    pose proof (ks_wv_mono _ (term_objs u') (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) S1) as Z4.
    pose proof (ks_wv_mono _ l' (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) K3) as Z5.
    pose proof (ks_wv_mono _ l' (l ++ l' ++ term_objs u ++ term_objs u') _ _ _
                  ltac:(incl_tac) K4) as Z6.
    congruence.
  Qed.

  Lemma TRL : forall (args : list tm1) us, PA.trlG Vd F1d A1d M args = inl us ->
    Forall2 (fun a u => tr a = tr_ok u) args us.
  Proof.
    induction args as [|a l IH]; intros us H; cbn [PA.trlG] in H.
    - injection H as <-. constructor.
    - destruct (tr a) as [r|er] eqn:Ea; [|discriminate].
      case_eq (PA.trlG Vd F1d A1d M l); [intros rs El|intros er El];
        rewrite El in H; [|discriminate].
      injection H as <-. constructor; [exact Ea|exact (IH _ El)].
  Qed.

  (* Sorting a substituted closed term back in the substituted variable. *)
  Lemma INV : forall S x (r : tm2) e, ks2 S [] r = Some (inr e) ->
    forall (T : tm2) s, ks2 S [] (term_subst1 Vd x r T) = Some s ->
    ks2 S [(x, inr e)] T = Some s.
  Proof.
    intros S x r e Hr.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj Q) end.
    - intros y s H. cbn [term_subst1] in H. destruct (Vd x y) as [<-|n].
      + rewrite Hr in H. injection H as <-. cbn [kb_sort ctx_lookup].
        destruct (Vd x x) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
      + cbn [kb_sort ctx_lookup] in H. discriminate.
    - intros f args HF s H. cbn [term_subst1] in H.
      apply ksort_sym_inv in H. destruct H as [ss [Hl HA]].
      apply (ksort_sym_intro _ _ _ _ ss); [exact Hl|]. clear Hl.
      revert ss HA. induction HF as [|t0 l0 Ht _ IH]; intros ss HA;
        cbn [map] in HA; inversion HA; subst; constructor.
      + apply Ht. assumption.
      + apply IH. assumption.
    - intros a0 u IH s H. cbn [term_subst1] in H.
      apply ksort_att_inv in H. destruct H as [s1 [Hl Hu]].
      exact (ksort_att_intro _ _ _ _ _ _ Hl (IH _ Hu)).
    - intros k u IH s H. cbn [term_subst1] in H.
      apply ksort_fk_inv in H. destruct H as [s1 [Hl Hu]].
      exact (ksort_fk_intro _ _ _ _ _ _ Hl (IH _ Hu)).
    - intros g s H. exact H.
    - intros g s H. exact H.
    - intros o ty s H. exact H.
  Qed.

  (* No closed I-term of entity sort translates to a type-sorted term. *)
  Lemma NOTENT : forall (u : tm1) L e w tau,
    ks1 (kb_syms (with_lits F L)) [] u = Some (inr e) -> tr u = tr_ok w ->
    ks2 (kb_syms th2) [] w = Some (inl tau) -> False.
  Proof.
    intros u L e w tau H Htr Hw.
    pose proof (R3.ent_back I L [] u e H) as Ks.
    destruct (Proofs.sigma_pw_trans_prov.img_ex java_tys obj_test v M I J
                Hwf Hsch Hg [] _ e (fun x s1 Hx => match Hx with end) Ks) as [e2 He2].
    destruct (Proofs.sigma_pw_trans_sort.trans_sort_main (En2d := E2d) (Fk2d := F2d)
                (Att2d := A2d) java_tys obj_test v M Hwf I J Hsch HJ Hg _ _ _ Ks He2)
      as [u' [Tu' Ku']].
    rewrite Htr in Tu'. injection Tu' as <-.
    assert (Ku2 : ks2 (kb_syms th2) [] w = Some (inr e2)).
    { refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ [] _ _ Ku').
      intros h e0 H0. cbn [with_lits kb_syms].
      rewrite Proofs.map_trans_respects_tables.lk_app, H0. reflexivity. }
    congruence.
  Qed.

  (* A closed I-term u of a type sort, translated to w: every value w
     denotes is u itself, up to eqL. *)
  Lemma DEN_S : forall (u : tm1) L s, ks1 (kb_syms (with_lits F L)) [] u = Some s ->
    forall w, tr u = tr_ok w -> forall tau, ks2 (kb_syms th2) [] w = Some (inl tau) ->
    forall rho a, dA rho w a -> eqT a (inl u).
  Proof.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj Q) end.
    - intros y L s H. cbn [kb_sort ctx_lookup] in H. discriminate.
    - intros f args HF L s H w Htr tau Hw rho a Ha.
      rewrite PA.tr_symX in Htr.
      destruct (PA.trlG Vd F1d A1d M args) as [us|er] eqn:El; [|discriminate].
      injection Htr as <-.
      pose proof (TRL args us El) as Htrl.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss1 [_ H1]].
      destruct (ksort_sym_inv _ _ _ _ _ Hw) as [ss2 [Hl2 H2]].
      pose proof (R3.e_sym_args J L2 f ss2 (inl tau) Hl2) as Hex.
      apply R.denA_sym in Ha. destruct Ha as [xs [Hxs Hsi]].
      assert (K : forall (l0 : list tm1) ss1 us ss2 xs,
        Forall (fun t : tm1 => forall L s, ks1 (kb_syms (with_lits F L)) [] t = Some s ->
          forall w, tr t = tr_ok w -> forall tau, ks2 (kb_syms th2) [] w = Some (inl tau) ->
          forall rho a, dA rho w a -> eqT a (inl t)) l0 ->
        Forall2 (fun a0 x0 => ks1 (kb_syms (with_lits F L)) [] a0 = Some x0) l0 ss1 ->
        Forall2 (fun a0 u0 => tr a0 = tr_ok u0) l0 us ->
        Forall2 (fun a0 x0 => ks2 (kb_syms th2) [] a0 = Some x0) us ss2 ->
        Forall (fun s0 => exists ty, s0 = inl ty) ss2 ->
        Forall2 (dA rho) us xs ->
        Forall2 eqT xs (map inl l0)).
      { intros l0. induction l0 as [|t0 l0 IH]; intros ss1' us' ss2' xs' HQ K1 K2 K3 K4 K5.
        - inversion K2; subst. inversion K5; subst. constructor.
        - inversion HQ as [|? ? Q1 Q2]; subst.
          inversion K1 as [|? s1 ? ? A1 A2]; subst.
          inversion K2 as [|? u1 ? ? B1 B2]; subst.
          inversion K3 as [|? s2 ? ? C1 C2]; subst.
          inversion K4 as [|? ? D1 D2]; subst.
          inversion K5 as [|? x1 ? ? E1 E2]; subst.
          destruct D1 as [ty1 ->]. cbn [map].
          constructor; [exact (Q1 L s1 A1 u1 B1 ty1 C1 rho x1 E1)|].
          exact (IH _ _ _ _ Q2 A2 B2 C2 D2 E2). }
      pose proof (K args ss1 us ss2 xs HF H1 Htrl H2 Hex Hxs) as Kx.
      assert (W : Si f (map inl args) (inl (t_sym f args))).
      { exists args, (t_sym f args). split; [reflexivity|]. split; [reflexivity|].
        exact (M5.eqLr I L _ s H). }
      exact (M3.Si_fun I f xs (map inl args) a (inl (t_sym f args)) Kx Hsi W).
    - intros a0 u0 IH L s H w Htr tau Hw rho a Ha.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [Hl Hu0]].
      rewrite LPA.lkX in Hl by discriminate. rewrite LPA.lk_attI in Hl.
      change (col_atts (inst_collage I)) with (sch_atts (inst_sch I)) in Hl.
      rewrite Hsch in Hl.
      destruct (assoc_lookup A1d a0 (sch_atts (map_src M))) as [[e1 ty1]|] eqn:Ea;
        [|discriminate].
      injection Hl as E1 E2. subst s1 s.
      cbn [map_trans_term] in Htr.
      destruct (tr u0) as [w0|er] eqn:E0; [|discriminate].
      destruct (map_att_img A1d M a0) as [img|] eqn:Ei; [|discriminate].
      injection Htr as <-.
      pose proof (R3.ent_back I L [] u0 e1 Hu0) as Ks0.
      destruct (M4.CORE v M I Hsch HGE HC J HJ Hg L2 HME java_tys obj_test Hwf HA0
                  u0 e1 Ks0 w0 E0) as (c1 & g & q & Hc1 & Hel & Hden & Hrep).
      destruct (Proofs.sigma_pw_trans_sort.trans_sort_main (En2d := E2d) (Fk2d := F2d)
                  (Att2d := A2d) java_tys obj_test v M Hwf I J Hsch HJ Hg _ _ _ Ks0 Hc1)
        as [u' [Tu' Ku']].
      rewrite E0 in Tu'. injection Tu' as <-.
      assert (Kw0 : ks2 (kb_syms th2) [] w0 = Some (inr c1)).
      { refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ [] _ _ Ku').
        intros h e0 H0. cbn [with_lits kb_syms].
        rewrite Proofs.map_trans_respects_tables.lk_app, H0. reflexivity. }
      set (x := ai_var img) in *.
      pose proof (INV _ x w0 c1 Kw0 _ _ Hw) as Hks.
      change (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))
        with (lift2 (ai_term img)) in Hks, Ha.
      rewrite TS1 in Ha. apply R.denA_subst in Ha.
      assert (Hr : forall b, (fun y => dA rho (if Vd x y then w0 else t_var y)) x b ->
                     eqv b (inr (g, q))).
      { intros b Hb. cbv beta in Hb.
        destruct (Vd x x) as [_|n]; [|exfalso; exact (n eq_refl)].
        apply (Hden rho b).
        exact (proj1 (R.denA_ent th2 AA Gi Fi (R3.e_no_sym J L2) (R3.e_no_att J L2)
          (R3.e_no_sk J L2) (R3.e_no_obj J L2) (M2.m_fk_shape M J HJ L2) Si Ai Ki Oi
          [] w0 c1 rho b Kw0) Hb). }
      destruct (M6.DSOUND v M I Hsch HGE HC J HJ L2 Hts HME x c1
                  (fun y => dA rho (if Vd x y then w0 else t_var y)) g q Hel Hr
                  (ai_term img) tau Hks a Ha) as [y [-> Hy]].
      assert (Hs : oS e1 (t_att a0 (t_var v)) = Some (inl ty1)).
      { unfold obs_sort, vals_sort, sort_of. cbn [term_objs].
        apply (ksort_att_intro _ _ _ _ (inr e1)).
        - rewrite LPA.lk_attI. cbn [with_vals sch_col sch_collage col_atts]. rewrite Ea.
          reflexivity.
        - cbn [kb_sort ctx_lookup].
          destruct (Vd v v) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)]. }
      assert (Ht0 : tr0 (t_att a0 (t_var v)) =
        tr_ok (term_subst1 Vd x (t_var v)
                 (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (ai_term img)))).
      { cbn [map_trans_term]. rewrite Ei. reflexivity. }
      pose proof (Hrep _ _ _ Hs Ht0) as R0.
      rewrite SBV, Proofs.map_trans_respects_core.sch_term_lift_id in R0.
      cbn [col_sch_lift tm_subst] in R0.
      pose proof (RD_ty _ _ _ _ _ _ Hy R0) as Et. subst ty1.
      exact (M1.RD_inj v M I Hsch HGE HC g tau _ y _ Hy R0).
    - intros k u0 IH L s H w Htr tau Hw rho a Ha.
      destruct s as [ty0|e0]; [|exfalso; exact (NOTENT _ L e0 w tau H Htr Hw)].
      exfalso. destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [Hl _]].
      exact (R3.e_fk_ty I L k _ ty0 Hl).
    - intros g0 L s H w Htr tau Hw rho a Ha.
      destruct s as [ty0|e0]; [|exfalso; exact (NOTENT _ L e0 w tau H Htr Hw)].
      exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_gen g0)
        (kb_syms (with_lits F L))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as ->.
      exact (R3.e_gen_ty I L g0 [] ty0 E).
    - intros sk L s H w Htr tau Hw rho a Ha.
      cbn [map_trans_term] in Htr. injection Htr as <-.
      cbn [R.denA] in Ha.
      assert (W : Ki sk (inl (t_sk sk))).
      { exists (t_sk sk). split; [reflexivity|]. exact (M5.eqLr I L _ s H). }
      exact (M3.Ki_fun I sk a _ Ha W).
    - intros o ty L s H w Htr tau Hw rho a Ha.
      cbn [map_trans_term] in Htr. injection Htr as <-.
      cbn [R.denA] in Ha.
      assert (W : Oi o ty (inl (t_obj o ty))).
      { exists (t_obj o ty). split; [reflexivity|]. exact (M5.eqLr I L _ s H). }
      exact (M3.Oi_fun I o ty a _ Ha W).
  Qed.

  Lemma HSTY : forall (t : tm1) ty1,
    has_sort obj_test (ic_decls java_tys I) [] [] t (s_ty ty1) ->
    ks1 (kb_syms (with_lits F (term_objs t))) [] t = Some (inl ty1).
  Proof.
    intros t ty1 H.
    pose proof (Proofs.sigma_types_if_eqs.hs_ks (Vd := Vd) (Tyd := Tyd) (Symd := Syd)
        (Fkd := F1d) (Attd := A1d) (Gend := Gd) (Skd := Skd) (Objd := Od)
        (End := E1d) java_tys obj_test I (term_objs t) t (s_ty ty1) H
        (fun p Hp => Hp)) as K.
    exact (Proofs.map_trans_respects_tables.ksort_mono _ _
             (R8.lk_vals (inst_collage I) (term_objs t)) [] t _ K).
  Qed.

  (* The instance equations of J at a type hold in the model. *)
  Lemma INST_T : forall c l r ty rho a,
    In (c, l, r) (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))) ->
    ctx_declared th2 c ->
    srt2 c l = Some (inl ty) -> srt2 c r = Some (inl ty) ->
    validE rho c -> VT rho c -> (dA rho l a <-> dA rho r a).
  Proof.
    intros c l r ty rho a Hin Hdc Hl Hr Hv HvT.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q' [E Hq']].
    cbn in E. injection E as <- <- <-.
    destruct (HS.F2_in_r _ _ _ Heqs q' Hq') as [q [Hq [Tl Tr]]].
    pose proof Hiwf as W. destruct W as (_ & _ & _ & _ & W).
    destruct (W q Hq) as [s0 [Hsl Hsr]]. unfold ic_has_sort in Hsl, Hsr.
    destruct s0 as [ty1|e1].
    - pose proof (HSTY _ _ Hsl) as Ka. pose proof (HSTY _ _ Hsr) as Kb.
      destruct (M5.TOT v M I Hsch HGE HC J HJ Hg L2 Hts Hsk [] rho Hv HvT _ ty Hl)
        as [[al Hal] _].
      destruct (M5.TOT v M I Hsch HGE HC J HJ Hg L2 Hts Hsk [] rho Hv HvT _ ty Hr)
        as [[ar Har] _].
      assert (Dl : dA rho (ieq_lhs q') (inl (ieq_lhs q))).
      { apply (M5.SAT v M I J L2 [] rho HvT _ ty Hl al _ Hal).
        exact (DEN_S _ _ _ Ka _ Tl ty Hl rho al Hal). }
      assert (Dr : dA rho (ieq_rhs q') (inl (ieq_rhs q))).
      { apply (M5.SAT v M I J L2 [] rho HvT _ ty Hr ar _ Har).
        exact (DEN_S _ _ _ Kb _ Tr ty Hr rho ar Har). }
      set (La := term_objs (ieq_lhs q)) in *. set (Lb := term_objs (ieq_rhs q)) in *.
      assert (EQ : eqL (ieq_lhs q) (ieq_rhs q)).
      { exists (La ++ Lb). split; [apply M1.all_true|].
        eapply pv_ax.
        - change (kb_eqs (with_lits F (La ++ Lb))) with
            (map col_eq_to_kb (col_eqs (inst_collage I))).
          apply in_map_iff. exists (inst_eq_to_col q). split; [reflexivity|].
          unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
          apply in_map. exact Hq.
        - intros x s1 Hx. destruct Hx.
        - unfold sort_of.
          exact (R3.ks_up F La (La ++ Lb) [] _ _ (incl_appl _ (incl_refl _)) Ka).
        - unfold sort_of.
          exact (R3.ks_up F Lb (La ++ Lb) [] _ _ (incl_appr _ (incl_refl _)) Kb). }
      split; intro Ha.
      + pose proof (M5.FUN v M I Hsch HGE HC J HJ Hg L2 [] rho Hv HvT _ ty Hl a _ Ha Dl)
          as E1.
        apply (M5.SAT v M I J L2 [] rho HvT _ ty Hr (inl (ieq_rhs q)) a Dr).
        apply (M3.eqT_trans I _ (inl (ieq_lhs q))).
        * exact (R3.eqL_sym _ _ _ _ EQ).
        * exact (M3.eqT_sym I _ _ E1).
      + pose proof (M5.FUN v M I Hsch HGE HC J HJ Hg L2 [] rho Hv HvT _ ty Hr a _ Ha Dr)
          as E1.
        apply (M5.SAT v M I J L2 [] rho HvT _ ty Hl (inl (ieq_lhs q)) a Dl).
        apply (M3.eqT_trans I _ (inl (ieq_rhs q))).
        * exact EQ.
        * exact (M3.eqT_sym I _ _ E1).
    - exfalso.
      pose proof (HS.hs_en (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (Fk1d := F1d)
        (Att1d := A1d) (Gend := Gd) (Skd := Skd) (Objd := Od) (En1d := E1d)
        java_tys obj_test I _ _ Hsl) as Ks.
      destruct (Proofs.sigma_pw_trans_prov.img_ex java_tys obj_test v M I J
                  Hwf Hsch Hg [] _ e1 (fun x s1 Hx => match Hx with end) Ks)
        as [e2 He2].
      destruct (Proofs.sigma_pw_trans_sort.trans_sort_main (En2d := E2d) (Fk2d := F2d)
                  (Att2d := A2d) java_tys obj_test v M Hwf I J Hsch HJ Hg _ _ _ Ks He2)
        as [u' [Tu' Ku']].
      rewrite Tl in Tu'. injection Tu' as <-.
      assert (Ku2 : ks2 (kb_syms th2) [] (ieq_lhs q') = Some (inr e2)).
      { refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ [] _ _ Ku').
        intros h e0 H0. cbn [with_lits kb_syms].
        rewrite Proofs.map_trans_respects_tables.lk_app, H0. reflexivity. }
      unfold sort_of in Hl. congruence.
  Qed.

  (* n_eqsT of ty_model2 for th2: schema, typeside and instance parts. *)
  Lemma EQST : forall c l r ty rho a,
    In (c, l, r) (kb_eqs th2) -> ctx_declared th2 c ->
    srt2 c l = Some (inl ty) -> srt2 c r = Some (inl ty) ->
    validE rho c -> VT rho c -> (dA rho l a <-> dA rho r a).
  Proof.
    intros c l r ty rho a Hin Hd Hl Hr Hv HvT.
    change (kb_eqs th2) with (map col_eq_to_kb (col_eqs (inst_collage J))) in Hin.
    unfold inst_collage, sch_collage in Hin. cbn [col_eqs] in Hin.
    rewrite !map_app, !in_app_iff in Hin.
    destruct Hin as [[Hin|Hin]|Hin].
    - eapply M6.SCHT; eassumption.
    - rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [E Hq]].
      cbn in E. injection E as <- <- <-.
      eapply M5.TSP; eassumption.
    - exact (INST_T c l r ty rho a Hin Hd Hl Hr Hv HvT).
  Qed.

  Ltac mfield7 := first
    [ solve [intros; eapply R3.e_no_sym; eassumption]
    | solve [intros; eapply R3.e_no_att; eassumption]
    | solve [intros; eapply R3.e_no_sk; eassumption]
    | solve [intros; eapply R3.e_no_obj; eassumption]
    | solve [intros; eapply M2.m_gen_ok; eassumption]
    | solve [intros; eapply M2.m_fk_shape; eassumption]
    | solve [intros; eapply M2.m_fk_tot; eassumption]
    | solve [intros; eapply M2.m_fk_el; eassumption]
    | solve [intros k0 e1 e2 b0 b1 a0 a1 ? ? ? ? ? ?;
             eapply M2.m_fk_fun with (b := b0) (b' := b1) (a := a0) (a' := a1); eassumption]
    | solve [intros; eapply R3.e_fk_ty; eassumption]
    | solve [intros; eapply R3.e_gen_ty; eassumption]
    | solve [intros; eapply R3.e_sym_args; eassumption]
    | solve [intros; eapply R3.e_att_shape; eassumption]
    | solve [intros; eapply M3.Si_fun; eassumption]
    | solve [intros; eapply M3.Ki_fun; eassumption]
    | solve [intros; eapply M3.Oi_fun; eassumption]
    | solve [intros at1 e0 ty1 b0 b1 x0 y0 ? ? ? ? ? ?;
             eapply M3.Ai_fun with (b := b0) (b' := b1) (x := x0) (y := y0); eassumption]
    | solve [intros at1 e0 ty1 b0 b1 x0 ? ? ? ? ?;
             eapply M3.Ai_resp with (b := b0) (b' := b1); eassumption]
    | solve [intros; eapply M3.Si_sat; eassumption]
    | solve [intros; eapply M3.Ki_sat; eassumption]
    | solve [intros; eapply M3.Oi_sat; eassumption]
    | solve [intros; eapply M3.Ai_sat; eassumption]
    | solve [intros; eapply M3.Si_tot; eassumption]
    | solve [intros; eapply M3.Ki_tot; eassumption]
    | solve [intros; eapply M3.Oi_tot; eassumption]
    | solve [intros; eapply M3.Ai_tot; eassumption]
    | solve [intros; eapply M2.eqv_sym; eassumption]
    | solve [intros; eapply M2.eqv_trans; eassumption]
    | solve [intros; eapply M3.eqT_sym; eassumption]
    | solve [intros; eapply M3.eqT_trans; eassumption]
    | solve [intros; eapply M4.EQS_OK; eassumption]
    | solve [intros; eapply EQST; eassumption] ].

  Lemma MODEL :
    @R2.ty_model2 V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Syd F2d A2d Gd Skd Od E2d
      th2 AA elE eqv Gi Fi eqT Si Ai Ki Oi elT.
  Proof. constructor; mfield7. Qed.

  (* The reflection step: closed type-sorted I-terms whose translations
     are provably equal in th2 are eqL. *)
  Lemma FINAL : forall (t t' : tm1) (u u' : tm2) tau,
    ks1 (kb_syms (with_lits F (term_objs t))) [] t = Some (inl tau) ->
    ks1 (kb_syms (with_lits F (term_objs t'))) [] t' = Some (inl tau) ->
    tr t = tr_ok u -> tr t' = tr_ok u' ->
    ks2 (kb_syms th2) [] u = Some (inl tau) ->
    ks2 (kb_syms th2) [] u' = Some (inl tau) ->
    provable Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 [] u u' ->
    eqL t t'.
  Proof.
    intros t t' u u' tau Kt Kt' Ht Ht' Ku Ku' Hpv.
    assert (Hv : validE (fun _ _ => False) []).
    { intros x e H. cbn in H. discriminate. }
    assert (HvT : VT (fun _ _ => False) []).
    { intros x ty H. cbn in H. discriminate. }
    destruct (M5.TOT v M I Hsch HGE HC J HJ Hg L2 Hts Hsk [] _ Hv HvT u tau Ku)
      as [[a Ha] _].
    destruct (M5.TOT v M I Hsch HGE HC J HJ Hg L2 Hts Hsk [] _ Hv HvT u' tau Ku')
      as [[a' Ha'] _].
    pose proof (M5.SAT v M I J L2 [] _ HvT u tau Ku a (inl t) Ha
                  (DEN_S t _ _ Kt u Ht tau Ku _ a Ha)) as Dt.
    pose proof (M5.SAT v M I J L2 [] _ HvT u' tau Ku' a' (inl t') Ha'
                  (DEN_S t' _ _ Kt' u' Ht' tau Ku' _ a' Ha')) as Dt'.
    exact (R2.reflectT_model2 th2 AA elE eqv Gi Fi eqT Si Ai Ki Oi elT MODEL
             u u' tau (inl t) (inl t') Hpv Ku Dt Dt').
  Qed.
End Sc7.
