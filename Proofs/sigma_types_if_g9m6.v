(* Piece sigma-types-iff, gap G9 (gap_conserv), part 6: schema equations. *)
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
  Proofs.sigma_types_if_g9m5.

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

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section Sc6.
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

  Fixpoint RDL (g : Gen) (ws : list stm2) (ys : list tm1) (d : list Ty) : Prop :=
    match ws, ys, d with
    | [], [], [] => True
    | w :: ws', y :: ys', t :: d' => RD g t w y /\ RDL g ws' ys' d'
    | _, _, _ => False
    end.

  Lemma RDL_ex : forall g e c2, assoc_lookup Gd g (inst_gens I) = Some e ->
    map_en_img E1d M e = Some c2 ->
    forall d ws ys, RDL g ws ys d ->
    exists (ss : list stm1) us, Forall2 (fun s t => oS e s = Some (inl t)) ss d /\
      PA.trlG Vd F1d A1d M ss = inl us /\ Forall2 (oET c2) us ws /\
      Forall2 (fun y s => eqL y (subG g (lift s))) ys ss.
  Proof.
    intros g e c2 HgI Hc2 d. induction d as [|t d IH]; intros ws ys H;
      destruct ws as [|w ws]; destruct ys as [|y ys]; cbn [RDL] in H; try contradiction.
    - exists [], []. split; [constructor|]. split; [reflexivity|]. split; constructor.
    - destruct H as [(e' & c2' & s & u & A1 & A2 & A3 & A4 & A5 & A6) H].
      rewrite HgI in A1. injection A1 as A1. subst e'.
      rewrite Hc2 in A2. injection A2 as A2. subst c2'.
      destruct (IH ws ys H) as (ss & us & B1 & B2 & B3 & B4).
      exists (s :: ss), (u :: us). split; [constructor; assumption|].
      split; [cbn [PA.trlG]; rewrite A4, B2; reflexivity|].
      split; constructor; assumption.
  Qed.

  Lemma RD_sym : forall g e c2 f d ty ws ys,
    assoc_lookup Gd g (inst_gens I) = Some e -> map_en_img E1d M e = Some c2 ->
    assoc_lookup Syd f (sig_syms (ts_sig (sch_ts (map_src M)))) = Some (d, ty) ->
    RDL g ws ys d -> RD g ty (t_sym f ws) (t_sym f ys).
  Proof.
    intros g e c2 f d ty ws ys HgI Hc2 Hf HR.
    destruct (RDL_ex g e c2 HgI Hc2 d ws ys HR) as (ss & us & B1 & B2 & B3 & B4).
    assert (Hs : oS e (t_sym f ss) = Some (inl ty)).
    { unfold obs_sort, vals_sort, sort_of.
      apply (M5.SYMS (map_src M) (term_objs (t_sym f ss)) [(v, inr e)] f d ty ss Hf);
        [exact B1|apply incl_refl]. }
    assert (Htr : tr0 (t_sym f ss) = tr_ok (t_sym f us)) by (rewrite PA.tr_symX, B2; reflexivity).
    destruct (HC e (HGE g e (Proofs.sigma_pw_onto.lk_in_gen Gd _ _ _ HgI)) c2 v ty Hc2)
      as [P1 _].
    destruct (P1 _ Hs) as [u [Hu Hu2]]. rewrite Htr in Hu. injection Hu as Hu. subst u.
    pose proof (M1.SORTo (Skd := Skd) v M I Hsch g e (t_sym f ss) ty HgI Hs) as [L' [_ HL']].
    exists e, c2, (t_sym f ss), (t_sym f us).
    split; [exact HgI|]. split; [exact Hc2|]. split; [exact Hs|]. split; [exact Htr|]. split.
    - pose proof (@M5.pvl_merge V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
                    Vd Tyd Syd F2d A2d E0 E0 Od E2d (sch_col (map_dst M)) [(v, inr c2)]
                    us ws B3) as [l Hl].
      exists (l ++ term_objs (t_sym f us)).
      apply (M5.pv_symc _ [(v, inr c2)] f us ws (inl ty)).
      + exact (M5.F2imp _ _ _ _
                 (fun a b H => pv_mono _ _ _ (incl_appl _ (incl_refl _)) _ _ _ H) Hl).
      + exact (M4.decl1 v M _ c2 (HME e c2 Hc2)).
      + unfold obs_sort, vals_sort, sort_of in Hu2. unfold sort_of.
        eapply ks_wv_mono; [|exact Hu2]. apply incl_appr, incl_refl.
    - cbn [col_sch_lift] in HL' |- *. rewrite R.tsub_sym' in HL' |- *.
      assert (B5 : Forall2 (fun a b => eqL a b) ys (map (fun t => subG g t) (map col_sch_lift ss))).
      { rewrite map_map. exact (M5.F2mapr _ _ _ _ B4). }
      destruct (R3.eqL_all F (fun _ => True) _ _ B5) as [L [_ HL]].
      exists (L' ++ L). split; [apply M1.all_true|].
      apply pv_symm.
      apply (M5.pv_symc _ [] f _ ys (inl ty)).
      + refine (M5.F2flip _ _ _ _ _ HL). intros a b H. apply pv_symm.
        eapply R3.pv_up; [apply incl_appr, incl_refl|exact H].
      + intros ? ? [].
      + unfold sort_of in HL' |- *. eapply R3.ks_up; [apply incl_appl, incl_refl|exact HL'].
  Qed.

  Local Abbreviation c1x x e1 := [(x, inr e1)].

  (* Typed lifted schema terms under an observable valuation read off RD. *)
  Lemma DSOUND : forall x e1 rho g q, elE e1 (inr (g, q)) ->
    (forall b, rho x b -> eqv b (inr (g, q))) ->
    forall (p : stm2) ty, ks2 (kb_syms th2) [(x, inr e1)] (lift2 p) = Some (inl ty) ->
    forall a, dA rho (lift2 p) a -> exists y, a = inl y /\ RD g ty (sb q p) y.
  Proof.
    intros x e1 rho g q Hq Hr.
    pose proof Hq as Hq2. destruct Hq2 as (eg & c2 & HgI & Hc2 & Hoq).
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj Q) end.
    - intros y ty H a Ha. cbn [col_sch_lift kb_sort ctx_lookup] in H.
      destruct (Vd y x); discriminate.
    - intros f args HF ty H a Ha. cbn [col_sch_lift] in H, Ha.
      apply ksort_sym_inv in H. destruct H as [ss [Hl Hargs]].
      rewrite LPA.lkX in Hl by discriminate. rewrite LPA.lk_symI in Hl.
      change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))) in Hl.
      rewrite Hts, Hsch in Hl.
      destruct (assoc_lookup Syd f (sig_syms (ts_sig (sch_ts (map_src M)))))
        as [[d c]|] eqn:Hf; [|discriminate].
      injection Hl as E1 E2. subst ss c.
      apply R.denA_sym in Ha. destruct Ha as [xs [Hxs Hsi]].
      assert (K : forall args d xs, Forall (fun p : stm2 => forall ty,
          ks2 (kb_syms th2) [(x, inr e1)] (lift2 p) = Some (inl ty) ->
          forall a, dA rho (lift2 p) a -> exists y, a = inl y /\ RD g ty (sb q p) y) args ->
        Forall2 (fun a0 x0 => ks2 (kb_syms th2) [(x, inr e1)] a0 = Some x0)
          (map (fun t => lift2 t) args) (map inl d) ->
        Forall2 (dA rho) (map (fun t => lift2 t) args) xs ->
        exists ys, xs = map inl ys /\ RDL g (map (tm_subst (fun _ : V => q)) args) ys d).
      { intros l0. induction l0 as [|p0 l0 IH]; intros d0 xs0 HQ H1 H2;
          cbn [map] in H1, H2 |- *.
        - destruct d0 as [|t d0]; [|inversion H1]. inversion H2; subst.
          exists []. split; [reflexivity|]. cbn [RDL map]. trivial.
        - destruct d0 as [|t d0]; [inversion H1|]. cbn [map] in H1.
          inversion H1 as [|? ? ? ? K1 K2]; subst.
          inversion H2 as [|? x0 ? xs' K3 K4]; subst.
          inversion HQ as [|? ? Q1 Q2]; subst.
          destruct (Q1 t K1 x0 K3) as [y [-> Hy]].
          destruct (IH d0 xs' Q2 K2 K4) as [ys [-> Hys]].
          exists (y :: ys). split; [reflexivity|]. cbn [RDL]. split; assumption. }
      destruct (K args d xs HF Hargs Hxs) as [ys [-> Hys]].
      destruct Hsi as (ys' & y & E & -> & Hy).
      exists y. split; [reflexivity|].
      rewrite R.tsub_sym'.
      assert (Eys : ys' = ys).
      { clear -E. revert ys E. induction ys' as [|a0 l IH]; intros [|b l'] E;
          cbn [map] in E; try discriminate; [reflexivity|].
        injection E as E1 E2. subst b. rewrite (IH l' E2). reflexivity. }
      subst ys'.
      apply (M1.RD_sat v M I g ty _ (t_sym f ys) y).
      + exact (RD_sym g eg c2 f d ty _ ys HgI Hc2 Hf Hys).
      + apply R3.eqL_sym. exact Hy.
    - intros a0 u IH ty H a Ha. cbn [col_sch_lift] in H, Ha.
      apply ksort_att_inv in H. destruct H as [s0 [Hl Hu]].
      destruct (R3.e_att_shape J L2 a0 s0 (inl ty) Hl) as [e' ->].
      destruct (M4.DPATH v M I Hsch HGE HC J HJ L2 x e1 u e' Hu rho g q Hq Hr) as [Hel Hd].
      cbn [R.denA] in Ha. destruct Ha as [b [Hb Hai]].
      pose proof (proj1 (R.denA_ent th2 AA Gi Fi (R3.e_no_sym J L2) (R3.e_no_att J L2)
        (R3.e_no_sk J L2) (R3.e_no_obj J L2) (M2.m_fk_shape M J HJ L2) Si Ai Ki Oi
        [(x, inr e1)] (lift2 u) e' rho b Hu) Hb) as Hbd.
      pose proof (Hd b Hbd) as Hbe.
      destruct (M2.eqv_el v M I _ _ Hbe) as [e3 [B1 B2]].
      pose proof (M2.elE_fun v M I _ _ _ B2 Hel) as E3. subst e3.
      pose proof (M3.Ai_resp v M I Hsch HGE HC J HJ L2 a0 e' ty b _ a Hl B1 Hel Hbe Hai)
        as Hai2.
      destruct Hai2 as (g1 & q1 & y & e0 & ty0 & Eb & Ea & L1 & R1).
      injection Eb as Eg Eq. subst g1 q1.
      rewrite (M3.attJ M J HJ L2 a0 e' ty Hl) in L1. injection L1 as E4 E5. subst e0 ty0.
      exists y. split; [exact Ea|]. cbn [tm_subst]. exact R1.
    - intros k u IH ty H. cbn [col_sch_lift] in H.
      apply ksort_fk_inv in H. destruct H as [s0 [Hl _]].
      destruct (R3.e_fk_ty J L2 k _ ty Hl).
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros o ty0 ty H a Ha. cbn [col_sch_lift] in H, Ha.
      apply ksort_obj_inv in H.
      destruct (LPA.lkO_out (inst_collage J) L2 o ty0 _ H) as [E _].
      injection E as E. subst ty.
      cbn [R.denA] in Ha. destruct Ha as [y [-> Hy]].
      exists y. split; [reflexivity|]. cbn [tm_subst].
      exists eg, c2, (t_obj o ty0), (t_obj o ty0).
      split; [exact HgI|]. split; [exact Hc2|]. split.
      { unfold obs_sort, vals_sort, sort_of. apply ksort_obj_intro. cbn [term_objs].
        apply lv_syms. apply LPA.lkO_in. left. reflexivity. }
      split; [reflexivity|]. split.
      { exists [(o, ty0)]. eapply pv_refl.
        - exact (M4.decl1 v M _ c2 (HME eg c2 Hc2)).
        - unfold sort_of. apply ksort_obj_intro.
          apply lv_syms. apply LPA.lkO_in. left. reflexivity. }
      cbn [col_sch_lift tm_subst]. exact Hy.
  Qed.

  (* Sorts of lifted schema terms drop to the target schema with values. *)
  Lemma KSLT : forall c (p : stm2) s, ks2 (kb_syms th2) c (lift2 p) = Some s ->
    forall l, incl (term_objs p) l -> ksS (kb_syms (kbV l)) c p = Some s.
  Proof.
    intros c.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj Q) end.
    - intros y s H l _. exact H.
    - intros f args HF s H l Hi. cbn [col_sch_lift] in H.
      apply ksort_sym_inv in H. destruct H as [ss [Hl Hargs]].
      rewrite LPA.lkX in Hl by discriminate. rewrite LPA.lk_symI in Hl.
      change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))) in Hl.
      rewrite HJ in Hl.
      apply (ksort_sym_intro _ _ _ _ ss).
      + rewrite lk_sch_sym. exact Hl.
      + assert (Hs : forall s0, In s0 args -> incl (term_objs s0) l)
          by (intros s0 Hs0 p0 Hp0; apply Hi; exact (M5.objs_in f args s0 Hs0 p0 Hp0)).
        clear Hl Hi. revert ss Hargs.
        induction HF as [|a0 l0 Ha0 _ IH]; intros ss Hargs;
          cbn [map] in Hargs; inversion Hargs as [|? ? ? ? K1 K2]; subst; constructor.
        * apply Ha0; [exact K1|]. apply Hs. left; reflexivity.
        * apply IH; [intros s0 Hs0; apply Hs; right; exact Hs0|exact K2].
    - intros a0 u IH s H l Hi. cbn [col_sch_lift] in H.
      apply ksort_att_inv in H. destruct H as [s0 [Hl Hu]].
      destruct (R3.e_att_shape J L2 a0 s0 s Hl) as [e ->].
      destruct s as [ty|e2]; [|destruct (R3.e_no_att J L2 _ _ _ Hl)].
      pose proof (M3.attJ M J HJ L2 a0 e ty Hl) as Ha.
      apply (ksort_att_intro _ _ _ _ (inr e)).
      + rewrite lk_sch_att, Ha. reflexivity.
      + apply IH; [exact Hu|]. exact Hi.
    - intros k u IH s H l Hi. cbn [col_sch_lift] in H.
      apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct s as [ty|e]; [destruct (R3.e_fk_ty J L2 k _ ty H1)|].
      destruct (M2.fkJ M J HJ L2 k s0 e H1) as [e1 [-> Hk]].
      apply (ksort_fk_intro _ _ _ _ (inr e1)); [|exact (IH _ H2 l Hi)].
      rewrite ks_fk. cbn [with_vals sch_col sch_collage col_fks]. rewrite Hk.
      reflexivity.
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros o ty0 s H l Hi. cbn [col_sch_lift] in H.
      apply ksort_obj_inv in H.
      destruct (LPA.lkO_out (inst_collage J) L2 o ty0 _ H) as [E _].
      injection E as E. subst s.
      apply ksort_obj_intro. apply lv_syms. apply LPA.lkO_in.
      apply Hi. cbn [term_objs]. left. reflexivity.
  Qed.

  (* The schema equations of J at a type hold in the model. *)
  Lemma SCHT : forall c l r ty rho a,
    In (c, l, r) (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) ->
    ctx_declared th2 c ->
    srt2 c l = Some (inl ty) -> srt2 c r = Some (inl ty) ->
    validE rho c -> VT rho c -> (dA rho l a <-> dA rho r a).
  Proof.
    intros c l r ty rho a Hin Hdc Hl Hr Hv HvT.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [qs [Eq Hqs]].
    unfold col_eq_to_kb, sch_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    set (x := sch_eq_var qs) in *. set (en := sch_eq_en qs) in *.
    set (pl := sch_eq_lhs qs) in *. set (pr := sch_eq_rhs qs) in *.
    assert (Hx : srt2 [(x, inr en)] (t_var x) = Some (inr en)).
    { unfold sort_of. cbn [kb_sort ctx_lookup].
      destruct (Vd x x) as [_|n]; [reflexivity | exfalso; exact (n eq_refl)]. }
    destruct (Hv x en Hx) as [[b0 [Hb0 Hel]] [_ Hpair]].
    destruct b0 as [?|[g q0]]; [destruct Hel|].
    assert (Hrx : forall b, rho x b -> eqv b (inr (g, q0)))
      by (intros b Hb; exact (Hpair b _ Hb Hb0)).
    pose proof Hel as Hel'. destruct Hel' as (eg & c2 & B1 & B2 & B3).
    set (Lp := term_objs pl ++ term_objs pr).
    assert (Pax : PVS Lp [(x, inr en)] (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) pl)
                    (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) pr)).
    { eapply pv_ax with (s := inl ty).
      - change (kb_eqs (kbV Lp)) with
          (map col_eq_to_kb (col_eqs (with_vals (sch_col (map_dst M)) Lp))).
        apply in_map_iff. exists (sch_eq_to_col qs). split; [reflexivity|].
        cbn [col_eqs with_vals sch_col sch_collage]. apply in_or_app. left.
        apply in_or_app. left. apply in_map. rewrite <- HJ. exact Hqs.
      - exact (M4.declJ M J HJ L2 Lp x en Hdc).
      - rewrite col_sch_lift_id. unfold sort_of in Hl |- *.
        exact (KSLT _ _ _ Hl Lp ltac:(unfold Lp; incl_tac)).
      - rewrite col_sch_lift_id. unfold sort_of in Hr |- *.
        exact (KSLT _ _ _ Hr Lp ltac:(unfold Lp; incl_tac)). }
    rewrite !col_sch_lift_id in Pax.
    pose proof (M4.OSUBX v M Lp x en c2 q0 pl pr Pax B3 (HME eg c2 B2)) as P1.
    assert (Hlr : oET c2 (sb q0 pl) (sb q0 pr)) by (exists (Lp ++ term_objs q0); exact P1).
    assert (Hrl : oET c2 (sb q0 pr) (sb q0 pl))
      by (exists (Lp ++ term_objs q0); apply pv_symm; exact P1).
    unfold sort_of in Hl, Hr.
    assert (GEN : forall l' r', ks2 (kb_syms th2) [(x, inr en)] (lift2 l') = Some (inl ty) ->
      ks2 (kb_syms th2) [(x, inr en)] (lift2 r') = Some (inl ty) ->
      oET c2 (sb q0 l') (sb q0 r') ->
      forall a, dA rho (lift2 l') a -> dA rho (lift2 r') a).
    { intros l' r' Hl' Hr' Hlr' a0 Ha0.
      destruct (DSOUND x en rho g q0 Hel Hrx l' ty Hl' a0 Ha0) as [y [-> Ry]].
      pose proof (M1.RD_resp v M I g ty _ _ y eg c2 B1 B2 Hlr' Ry) as Ry'.
      destruct (M5.TOT v M I Hsch HGE HC J HJ Hg L2 Hts Hsk _ rho Hv HvT (lift2 r') ty Hr')
        as [[a1 Ha1] _].
      destruct (DSOUND x en rho g q0 Hel Hrx r' ty Hr' a1 Ha1) as [y1 [-> Ry1]].
      apply (M5.SAT v M I J L2 _ rho HvT (lift2 r') ty Hr' (inl y1) (inl y) Ha1).
      exact (M1.RD_inj v M I Hsch HGE HC g ty _ y1 y Ry1 Ry'). }
    split; [exact (GEN pl pr Hl Hr Hlr a)|exact (GEN pr pl Hr Hl Hrl a)].
  Qed.
End Sc6.
