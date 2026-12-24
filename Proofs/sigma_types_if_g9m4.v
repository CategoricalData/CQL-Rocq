(* Piece sigma-types-iff, gap G9 (gap_conserv), part 4: the entity
   equations of J's theory hold in the model of sigma_types_if_g9m2
   (field n_eqs_ok of ty_model2). Pieces: a lifted target path denotes
   the pair it reaches (DPATH), entity sorts drop to the target schema
   (KSL), substitution and congruence for observable equality (OSUBX,
   CONG). No Admitted, no axioms. *)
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
  Proofs.sigma_types_if_g9m3 Proofs.sigma_pw_reflect_hs.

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

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section GenT.
  Context {V Ty Sym Fk Att Gen Sk Obj En : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fd   : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Ad   : forall x y : Att, {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj, {x = y} + {x <> y}}.
  Context {Ed   : forall x y : En,  {x = y} + {x <> y}}.
  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation ksS := (kb_sort Vd Tyd Syd Fd Ad E0 E0 Od Ed).

  (* A term sorted in the context (v: s0) only holds the variable v. *)
  Lemma SUBV : forall v syms s0 (t : stm) s, ksS syms [(v, s0)] t = Some s ->
    tm_subst (fun _ => t_var v) t = t.
  Proof.
    intros v syms s0.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall s, ksS syms [(v, s0)] t = Some s -> tm_subst (fun _ => t_var v) t = t)
      _ _ _ _ _ _ _).
    - intros x s H. cbn [kb_sort ctx_lookup] in H.
      destruct (Vd x v) as [->|n]; [reflexivity|discriminate].
    - intros f args HF s H. apply ksort_sym_inv in H. destruct H as [ss [_ H2]].
      rewrite PA.tm_subst_symG. f_equal. revert ss H2.
      induction HF as [|a l Ha _ IH]; intros ss H2; [reflexivity|].
      inversion H2 as [|? s1 ? ss' Hs1 Hss]; subst. cbn [map].
      rewrite (Ha _ Hs1). f_equal. exact (IH _ Hss).
    - intros a u IH s H. apply ksort_att_inv in H. destruct H as [s1 [_ H]].
      cbn [tm_subst]. rewrite (IH _ H). reflexivity.
    - intros k u IH s H. apply ksort_fk_inv in H. destruct H as [s1 [_ H]].
      cbn [tm_subst]. rewrite (IH _ H). reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s H. reflexivity.
  Qed.

  (* Lifting commutes with substitution. *)
  Lemma LIFTSUB : forall (sg : V -> stm) (s : stm),
    col_sch_lift (Gen := Gen) (Sk := Sk) (tm_subst sg s)
    = tm_subst (fun x => col_sch_lift (Gen := Gen) (Sk := Sk) (sg x))
        (col_sch_lift (Gen := Gen) (Sk := Sk) s).
  Proof.
    intros sg.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun s => col_sch_lift (Gen := Gen) (Sk := Sk) (tm_subst sg s)
         = tm_subst (fun x => col_sch_lift (Gen := Gen) (Sk := Sk) (sg x))
             (col_sch_lift (Gen := Gen) (Sk := Sk) s))
      _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. rewrite PA.tm_subst_symG. cbn [col_sch_lift].
      rewrite PA.tm_subst_symG. f_equal.
      induction HF as [|a l Ha _ IH]; [reflexivity|].
      cbn [map]. rewrite Ha. f_equal. exact IH.
    - intros a u IH. cbn [tm_subst col_sch_lift]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst col_sch_lift]. rewrite IH. reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.
End GenT.

Section Eq.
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
  Variable HME : forall e c2, map_en_img E1d M e = Some c2 -> In c2 (sch_ens (map_dst M)).

  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Syd F2d A2d Gd Skd Od).
  Local Abbreviation RD := (@M1.RD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation oT := (obs_sort Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation oET := (obs_equal Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).
  Local Abbreviation elE := (@M2.elE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d Tyd Syd E2d F2d A2d Gd Od v M I).
  Local Abbreviation eqv := (@M2.eqv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Gi := (@M2.Gi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation Fi := (@M2.Fi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation dn := (den AA Gi Fi).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation ksS := (kb_sort Vd Tyd Syd F2d A2d E0 E0 Od E2d).
  Local Notation kbV l := (col_to_kb (with_vals (sch_col (map_dst M)) l)).
  Local Notation PVS l c t u := (provable Vd Tyd Syd F2d A2d E0 E0 Od E2d (kbV l) c t u).
  Local Notation lift2 p := (col_sch_lift (Gen := Gen) (Sk := Sk) p).
  Local Notation sb q t := (tm_subst (fun _ : V => q) t).

  (* Entity sorts of lifted schema terms drop to the target schema. *)
  Lemma KSL : forall c (p : stm2) e, ks2 (kb_syms th2) c (lift2 p) = Some (inr e) ->
    forall l, ksS (kb_syms (kbV l)) c p = Some (inr e).
  Proof.
    intros c p. induction p as [y|f args|a u IH|k u IH|g|g|o ty]; intros e H l;
      cbn [col_sch_lift] in H.
    - exact H.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      exact (R3.e_no_sym J L2 _ _ _ H).
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      exact (R3.e_no_att J L2 _ _ _ H).
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (M2.fkJ M J HJ L2 k s0 e H1) as [e1 [-> Hk]].
      apply (ksort_fk_intro _ _ _ _ (inr e1)); [|exact (IH _ H2 l)].
      rewrite ks_fk. cbn [with_vals sch_col sch_collage col_fks]. rewrite Hk.
      reflexivity.
    - destruct g.
    - destruct g.
    - exfalso. apply ksort_obj_inv in H. exact (R3.e_no_obj J L2 _ _ _ _ H).
  Qed.

  (* A lifted path out of x denotes the pair it reaches from x's pair. *)
  Lemma DPATH : forall x e1 (pt : stm2) e2,
    ks2 (kb_syms th2) [(x, inr e1)] (lift2 pt) = Some (inr e2) ->
    forall rho g q, elE e1 (inr (g, q)) -> (forall b, rho x b -> eqv b (inr (g, q))) ->
    elE e2 (inr (g, sb q pt)) /\
    forall a, dn rho (lift2 pt) a -> eqv a (inr (g, sb q pt)).
  Proof.
    intros x e1 pt. induction pt as [y|f args|a0 u IH|k u IH|g0|s0|o ty];
      intros e2 H rho g q Hq Hr; cbn [col_sch_lift] in H |- *.
    - cbn [kb_sort ctx_lookup] in H.
      destruct (Vd y x) as [->|n]; [|discriminate]. injection H as <-.
      cbn [tm_subst den]. split; [exact Hq|]. exact Hr.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      exact (R3.e_no_sym J L2 _ _ _ H).
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      exact (R3.e_no_att J L2 _ _ _ H).
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (M2.m_fk_shape M J HJ L2 k s0 e2 H1) as [e1' ->].
      destruct (IH e1' H2 rho g q Hq Hr) as [He Hd].
      pose proof (M2.fk_elE v M I J HJ L2 k e1' e2 g _ H1 He) as He2.
      cbn [tm_subst]. split; [exact He2|].
      intros a (b & Hb & Hf). cbn [den] in Hb.
      pose proof (Hd b Hb) as Hbe.
      destruct (M2.eqv_el v M I _ _ Hbe) as [e3 [B1 B2]].
      rewrite (M2.elE_fun v M I _ _ _ B2 He) in B1.
      assert (Hf' : Fi k (inr (g, sb q u)) (inr (g, t_fk k (sb q u)))).
      { exists g, (sb q u). split; [reflexivity|].
        exact (M2.eqv_refl v M I Hsch HGE HC _ _ He2). }
      exact (M2.m_fk_fun v M I Hsch HGE HC J HJ L2 k e1' e2 b _ a _ H1 B1 He Hbe Hf Hf').
    - destruct g0.
    - destruct s0.
    - exfalso. apply ksort_obj_inv in H. exact (R3.e_no_obj J L2 _ _ _ _ H).
  Qed.

  Lemma decl1 : forall l c2, In c2 (sch_ens (map_dst M)) ->
    ctx_declared (kbV l) [(v, inr c2)].
  Proof.
    intros l c2 Hc y s [E|[]]. injection E as <- <-.
    unfold col_to_kb, kb_tys_of. cbn [kb_tys col_ens with_vals sch_col sch_collage].
    apply in_or_app. right. apply in_map. exact Hc.
  Qed.

  (* Substituting an observable pair into a schema-provable equation. *)
  Lemma OSUBX : forall l x en c2 q pl pr,
    PVS l [(x, inr en)] pl pr -> oT c2 q = Some (inr en) -> In c2 (sch_ens (map_dst M)) ->
    PVS (l ++ term_objs q) [(v, inr c2)] (sb q pl) (sb q pr).
  Proof.
    intros l x en c2 q pl pr H Hq Hc.
    apply (G9.pv_subst1 _ [(v, inr c2)] [(x, inr en)] q pl pr).
    - exact (pv_mono _ l (l ++ term_objs q) ltac:(incl_tac) _ _ _ H).
    - apply decl1. exact Hc.
    - intros y s' Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
      destruct (Vd y x); [|discriminate]. injection Hy as <-.
      unfold obs_sort, vals_sort, sort_of in Hq.
      exact (ks_wv_mono _ (term_objs q) (l ++ term_objs q) _ _ _ ltac:(incl_tac) Hq).
  Qed.

  (* Congruence of observable equality under an observable w. *)
  Lemma CONG : forall l c2 b b' e w tau,
    PVS l [(v, inr c2)] b b' -> oT c2 b = Some (inr e) -> oT e w = Some (inl tau) ->
    oET c2 (sb b w) (sb b' w).
  Proof.
    intros l c2 b b' e w tau H Hb Hw.
    set (L := l ++ term_objs b ++ term_objs w). exists L.
    unfold obs_sort, vals_sort, sort_of in Hb, Hw.
    refine (G9.cong_substG _ [(v, inr c2)] [(v, inr e)] b b' _ _ w (inl tau) _).
    - exact (pv_mono _ l L ltac:(unfold L; incl_tac) _ _ _ H).
    - intros y s' Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
      destruct (Vd y v); [|discriminate]. injection Hy as <-.
      exact (ks_wv_mono _ (term_objs b) L _ _ _ ltac:(unfold L; incl_tac) Hb).
    - unfold sort_of. exact (ks_wv_mono _ (term_objs w) L _ _ _ ltac:(unfold L; incl_tac) Hw).
  Qed.
  Local Abbreviation srt2 := (sort_of Vd Tyd Syd F2d A2d Gd Skd Od E2d th2).
  Local Abbreviation validE := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Syd F2d A2d Gd Skd Od E2d th2 AA elE eqv).

  Lemma declJ : forall l x en, ctx_declared th2 [(x, inr en)] ->
    ctx_declared (kbV l) [(x, inr en)].
  Proof.
    intros l x en H y s [E|[]]. injection E as <- <-.
    specialize (H x (inr en) (or_introl eq_refl)).
    unfold with_lits, col_to_kb, kb_tys_of in *.
    cbn [kb_tys col_ens with_vals sch_col sch_collage inst_collage] in *.
    apply in_app_iff in H. destruct H as [H|H].
    - apply in_map_iff in H. destruct H as [? [E _]]. discriminate.
    - apply in_or_app. right. rewrite HJ in H. exact H.
  Qed.

  (* The schema equations of J hold on the pairs. *)
  Lemma SCH_E : forall c l r e rho a a',
    In (c, l, r) (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) ->
    ctx_declared th2 c ->
    srt2 c l = Some (inr e) -> srt2 c r = Some (inr e) ->
    validE rho c -> dn rho l a -> dn rho r a' -> eqv a a'.
  Proof.
    intros c l r e rho a a' Hin Hdc Hl Hr Hv Ha Ha'.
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
    unfold sort_of in Hl, Hr.
    destruct (DPATH x en pl e Hl rho g q0 Hel Hrx) as [Hle Hld].
    destruct (DPATH x en pr e Hr rho g q0 Hel Hrx) as [Hre Hrd].
    assert (KEY : eqv (inr (g, sb q0 pl)) (inr (g, sb q0 pr))).
    { cbv beta iota delta [M2.eqv]. exists e. split; [exact Hle|]. split; [exact Hre|].
      intros w tau y y' Hw R1 R2.
      pose proof Hel as Hel'. destruct Hel' as (eg & c2 & B1 & B2 & B3).
      pose proof Hle as Hle'. destruct Hle' as (eg' & c2' & C1 & C2 & C3).
      rewrite B1 in C1. injection C1 as <-. rewrite B2 in C2. injection C2 as <-.
      assert (Pax : PVS [] [(x, inr en)] (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) pl)
                      (col_sch_lift (Gen := Empty_set) (Sk := Empty_set) pr)).
      { eapply pv_ax with (s := inr e).
        - change (kb_eqs (kbV [])) with
            (map col_eq_to_kb (col_eqs (with_vals (sch_col (map_dst M)) []))).
          apply in_map_iff. exists (sch_eq_to_col qs). split; [reflexivity|].
          cbn [col_eqs with_vals sch_col sch_collage]. apply in_or_app. left.
          apply in_or_app. left. apply in_map. rewrite <- HJ. exact Hqs.
        - exact (declJ [] x en Hdc).
        - rewrite col_sch_lift_id. unfold sort_of. exact (KSL _ _ _ Hl []).
        - rewrite col_sch_lift_id. unfold sort_of. exact (KSL _ _ _ Hr []). }
      rewrite !col_sch_lift_id in Pax.
      pose proof (OSUBX [] x en c2 q0 pl pr Pax B3 (HME eg c2 B2)) as P1.
      pose proof (CONG _ c2 _ _ e w tau P1 C3 Hw) as P2.
      pose proof (M1.RD_resp v M I g tau _ _ y eg c2 B1 B2 P2 R1) as R1'.
      exact (M1.RD_inj v M I Hsch HGE HC g tau _ y y' R1' R2). }
    eapply M2.eqv_trans; [exact Hsch | exact HGE | exact HC | exact (Hld a Ha) |].
    eapply M2.eqv_trans; [exact Hsch | exact HGE | exact HC | exact KEY |].
    exact (M2.eqv_sym v M I _ _ (Hrd a' Ha')).
  Qed.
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

  Local Abbreviation oS := (obs_sort Vd Tyd Syd F1d A1d Od E1d (map_src M) v).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd F1d A1d M).
  Local Abbreviation tr0 :=
    (map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Notation lift1 s := (col_sch_lift (Gen := Gen) (Sk := Sk) (s : stm1)).
  Local Notation PI a b :=
    (provable Vd Tyd Syd F1d A1d Gd Skd Od E1d F [] a b).

  Lemma MEsrc : forall e c, map_en_img E1d M e = Some c -> In e (sch_ens (map_src M)).
  Proof.
    intros e c H. pose proof Hwf as W. destruct W as (_ & _ & _ & W4 & _).
    apply (W4 e c). apply maps_to_in. apply (lk_some E1d). exact H.
  Qed.

  Lemma oS_var : forall c, oS c (t_var v) = Some (inr c).
  Proof.
    intros c. unfold obs_sort, vals_sort, sort_of. cbn [kb_sort ctx_lookup].
    destruct (Vd v v) as [_|n]; [reflexivity | exfalso; exact (n eq_refl)].
  Qed.

  Lemma oS_sub : forall c2 q e2 w s, oS c2 q = Some (inr e2) -> oS e2 w = Some s ->
    oS c2 (sb q w) = Some s.
  Proof.
    intros c2 q e2 w s Hq Hw. unfold obs_sort, vals_sort, sort_of in *.
    apply (ks_wv_restrict _ (term_objs q ++ term_objs w)); [|intros p Hp; right; exact Hp].
    pose proof (ks_wv_mono _ (term_objs q) (term_objs q ++ term_objs w) _ _ _ ltac:(incl_tac) Hq) as Hq'.
    pose proof (ks_wv_mono _ (term_objs w) (term_objs q ++ term_objs w) _ _ _ ltac:(incl_tac) Hw) as Hw'.
    refine (G9.sort_constG _ [(v, inr c2)] [(v, inr e2)] q _ w s Hw').
    intros y s' Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
    destruct (Vd y v); [|discriminate]. injection Hy as <-. exact Hq'.
  Qed.

  Lemma oS_fk : forall k e1 e2 c q,
    assoc_lookup F1d k (sch_fks (map_src M)) = Some (e1, e2) ->
    oS c q = Some (inr e1) -> oS c (t_fk k q) = Some (inr e2).
  Proof.
    intros k e1 e2 c q Ek Hq. unfold obs_sort, vals_sort, sort_of in *.
    cbn [term_objs]. apply (ksort_fk_intro _ _ _ _ (inr e1)); [|exact Hq].
    rewrite ks_fk. cbn [with_vals sch_col sch_collage col_fks]. rewrite Ek. reflexivity.
  Qed.

  (* An entity-sorted closed I-term u, translated to w: w denotes a pair
     (g, q) of u's target entity, and q reads every observable as u does. *)
  Lemma CORE : forall (u : tm1) e1, ks1 S1 [] u = Some (inr e1) -> forall w, tr u = tr_ok w ->
    exists c1 g q, map_en_img E1d M e1 = Some c1 /\ elE c1 (inr (g, q)) /\
      (forall rho a, dn rho w a -> eqv a (inr (g, q))) /\
      (forall (s : stm1) tau s', oS e1 s = Some (inl tau) -> tr0 s = tr_ok s' ->
         RD g tau (sb q s') (sb u (lift1 s))).
  Proof.
    induction u as [x|f args|a0 u0 IH|k1 u0 IH|g0|sk|o ty]; intros e1 H w Htr.
    - cbn [kb_sort ctx_lookup] in H. discriminate.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup F1d k1 (col_fks (inst_collage I))) as [[e0 b]|] eqn:E;
        [|discriminate].
      assert (Ha : s0 = inr e0) by (inversion H1; reflexivity).
      assert (Hb : b = e1) by (inversion H1; reflexivity).
      subst s0 b.
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)) in E.
      rewrite Hsch in E.
      destruct (fk_step' (En1d := E1d) (Fk1d := F1d) java_tys obj_test v M Hwf k1 e0 e1 E)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      cbn [map_trans_term] in Htr.
      destruct (tr u0) as [w0|er] eqn:Ew0; [|discriminate].
      rewrite Hfk in Htr. injection Htr as <-.
      destruct (IH e0 H2 w0 eq_refl) as (c0 & g & q0 & Hc0 & Hel0 & Hden0 & Hrep0).
      rewrite Hsa in Hc0. injection Hc0 as Hc0. subst c0.
      destruct (pathA obj_test (dst_decls java_tys M) path (t_var v) _ _ Hhs)
        as [e0' [Hv Hp]].
      destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
      injection E2 as E2. subst e0'.
      assert (HLJ : forall k a b, maps_to (sch_fks (map_dst M)) k (a, b) ->
                symJ (h_fk k) (kb_syms th2) = Some ([inr a], inr b)).
      { intros k a b Hm. rewrite (R3.lkJ J L2) by discriminate. rewrite ks_fk.
        change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)). rewrite HJ.
        apply (maps_to_lookup F2d) in Hm. rewrite Hm. reflexivity. }
      set (pt := apply_path path (t_var v) : stm2).
      assert (Elift : lift2 pt = apply_path path (t_var v))
        by (unfold pt; rewrite PA.lift_path; reflexivity).
      assert (PB : ks2 (kb_syms th2) [(v, inr st)] (lift2 pt) = Some (inr t2)).
      { rewrite Elift.
        apply (pathB (kb_syms th2) (sch_fks (map_dst M)) HLJ path st t2 (t_var v)
                 [(v, inr st)] Hp).
        cbn [kb_sort ctx_lookup].
        destruct (Vd v v) as [_|n]; [reflexivity | exfalso; exact (n eq_refl)]. }
      exists t2, g, (sb q0 pt). split; [exact Hb2|].
      split; [exact (proj1 (DPATH v st pt t2 PB (fun _ _ => False) g q0 Hel0
                              (fun b Hb => False_ind _ Hb)))|].
      split.
      + intros rho a Ha.
        assert (Ew : apply_path path w0 = tm_subst (fun _ => w0) (lift2 pt))
          by (rewrite Elift, PA.subst_path; reflexivity).
        rewrite Ew in Ha. apply den_subst in Ha.
        exact (proj2 (DPATH v st pt t2 PB (fun _ => dn rho w0) g q0 Hel0
                        (fun b Hb => Hden0 rho b Hb)) a Ha).
      + intros s tau s' Hs Hts.
        set (r1 := t_fk k1 (t_var v) : stm1).
        assert (Hr1 : oS e0 r1 = Some (inr e1)) by exact (oS_fk k1 e0 e1 e0 _ E (oS_var e0)).
        assert (Hs1 : oS e0 (sb r1 s) = Some (inl tau)) by exact (oS_sub e0 r1 e1 s _ Hr1 Hs).
        assert (Htr1 : tr0 r1 = tr_ok pt)
          by (unfold r1, pt; cbn [map_trans_term]; rewrite Hfk; reflexivity).
        pose proof (PA.TRSc Vd F1d A1d M HA0 r1 pt Htr1 s s' Hts) as Ht2.
        rewrite sch_term_lift_id, col_sch_lift_id in Ht2.
        pose proof (Hrep0 _ tau _ Hs1 Ht2) as R.
        rewrite G9.tsub_comp in R.
        replace (sb (t_fk k1 u0) (lift1 s)) with (sb u0 (lift1 (sb r1 s))).
        * exact R.
        * rewrite LIFTSUB, G9.tsub_comp. reflexivity.
    - cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gd g0 (col_gens (inst_collage I))) as [e|] eqn:E;
        [|discriminate].
      assert (Hes : e = e1) by (cbn in H; inversion H; reflexivity). subst e.
      assert (E' : assoc_lookup Gd g0 (inst_gens I) = Some e1) by exact E.
      destruct (lk_gen_forall2 _ (map_en_img E1d M) _ _ Hg g0 e1 E') as [e' [_ E3]].
      cbn [map_trans_term] in Htr. injection Htr as <-.
      exists e', g0, (t_var v). split; [exact E3|].
      split; [exists e1, e'; split; [exact E'|]; split; [exact E3|];
              exact (M2.oT_var v M e')|].
      split; [intros rho a Ha; exact Ha|].
      intros s tau s' Hs Hts.
      destruct (HC e1 (HGE g0 e1 (Proofs.sigma_pw_onto.lk_in_gen Gd _ _ _ E')) e' v tau E3)
        as [Hpart _].
      destruct (Hpart s Hs) as [u1 [Hu1 Hsu]]. rewrite Hts in Hu1. injection Hu1 as <-.
      pose proof Hsu as Hsu'. unfold obs_sort, vals_sort, sort_of in Hsu'.
      rewrite (SUBV v _ _ _ _ Hsu').
      exists e1, e', s, s'. split; [exact E'|]. split; [exact E3|]. split; [exact Hs|].
      split; [exact Hts|]. split.
      + exists (term_objs s'). eapply pv_refl;
          [apply decl1; exact (HME e1 e' E3) | unfold sort_of; exact Hsu'].
      + exact (M1.eqL_refl I tau _ (M1.SORTo v M I Hsch g0 e1 s tau E' Hs)).
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk sk)
        (kb_syms (col_to_kb (inst_collage I)))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  (* The instance equations of J hold on the pairs. *)
  Lemma INST_E : forall c l r e rho a a',
    In (c, l, r) (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))) ->
    srt2 c l = Some (inr e) -> dn rho l a -> dn rho r a' -> eqv a a'.
  Proof.
    intros c l r e rho a a' Hin Hl Ha Ha'.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q' [Eq Hq']].
    unfold col_eq_to_kb, inst_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    destruct (HS.F2_in_r _ _ _ Heqs q' Hq') as [q [Hq [Tl Tr]]].
    pose proof Hiwf as W. unfold inst_wf in W. destruct W as (_ & _ & _ & _ & W).
    destruct (W q Hq) as [s0 [Hsl Hsr]]. unfold ic_has_sort in Hsl, Hsr.
    unfold sort_of in Hl.
    destruct s0 as [ty|e1].
    - exfalso. eapply (HS.ty_tr_not_inr java_tys obj_test v M J Hwf);
        [exact (Proofs.sigma_types_commute_shape.tyshape_of_has_sort obj_test _ _ _ _ Hsl)
        | exact Tl | exact (R3.ent_back J L2 _ _ _ Hl)].
    - assert (Kl : ks1 S1 [] (ieq_lhs q) = Some (inr e1)) by exact (HS.hs_en java_tys obj_test I _ _ Hsl).
      assert (Kr : ks1 S1 [] (ieq_rhs q) = Some (inr e1)) by exact (HS.hs_en java_tys obj_test I _ _ Hsr).
      destruct (CORE _ e1 Kl _ Tl) as (c1 & g & q0 & Hc1 & Hel & Hd & Hrep).
      destruct (CORE _ e1 Kr _ Tr) as (c1' & g' & q0' & Hc1' & Hel' & Hd' & Hrep').
      rewrite Hc1 in Hc1'. injection Hc1' as Hc1'. subst c1'.
      assert (Pax : PI (ieq_lhs q) (ieq_rhs q)).
      { eapply pv_ax with (s := inr e1).
        - change (kb_eqs F) with (map col_eq_to_kb (col_eqs (inst_collage I))).
          apply in_map_iff. exists (inst_eq_to_col q). split; [reflexivity|].
          unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
          apply in_map. exact Hq.
        - exact ltac:(apply ctx_decl_nil).
        - unfold sort_of. exact Kl.
        - unfold sort_of. exact Kr. }
      assert (KEY : eqv (inr (g, q0)) (inr (g', q0'))).
      { cbv beta iota delta [M2.eqv]. exists c1. split; [exact Hel|]. split; [exact Hel'|].
        intros w tau x x' Hw R1 R2.
        destruct (HC e1 (MEsrc e1 c1 Hc1) c1 v tau Hc1) as [_ [_ Pon]].
        destruct (Pon w Hw) as [s [u' [Hs [Hts Heq]]]].
        destruct Heq as [l0 Hl0].
        pose proof Hel as Hel0. destruct Hel0 as (eg & c2 & B1 & B2 & B3).
        pose proof Hel' as Hel0'. destruct Hel0' as (eg' & c2' & B1' & B2' & B3').
        pose proof (OSUBX l0 v c1 c2 q0 u' w Hl0 B3 (HME eg c2 B2)) as P1.
        pose proof (OSUBX l0 v c1 c2' q0' u' w Hl0 B3' (HME eg' c2' B2')) as P1'.
        assert (Q : oET c2 (sb q0 u') (sb q0 w)) by (eexists; exact P1).
        assert (Q' : oET c2' (sb q0' u') (sb q0' w)) by (eexists; exact P1').
        pose proof (M1.RD_resp v M I g tau _ _ _ eg c2 B1 B2 Q (Hrep s tau u' Hs Hts)) as RA.
        pose proof (M1.RD_resp v M I g' tau _ _ _ eg' c2' B1' B2' Q' (Hrep' s tau u' Hs Hts))
          as RA'.
        pose proof (M1.RD_inj v M I Hsch HGE HC g tau _ _ _ R1 RA) as E1.
        pose proof (M1.RD_inj v M I Hsch HGE HC g' tau _ _ _ R2 RA') as E2.
        assert (CG : eqL (sb (ieq_lhs q) (lift1 s)) (sb (ieq_rhs q) (lift1 s))).
        { exists (term_objs s). split; [apply Forall_forall; intros; trivial|].
          assert (Hs' : kb_sort Vd Tyd Syd F1d A1d E0 E0 Od E1d
                   (kb_syms (with_lits (sch_theory (map_src M)) (term_objs s)))
                   [(v, inr e1)] s = Some (inl tau)).
          { unfold obs_sort, vals_sort, sort_of in Hs.
            eapply ksort_mono; [|exact Hs].
            exact (vl_syms (sch_col (map_src M)) (term_objs s) (term_objs s) (incl_refl _)). }
          pose proof (PA.SORTall (Gend := Gd) (Skd := Skd) (map_src M) I Hsch
                        (term_objs s) s _ _ Hs') as K1.
          refine (G9.cong_substG (with_lits F (term_objs s)) [] [(v, inr e1)]
                    (ieq_lhs q) (ieq_rhs q) (PA.pv_lits F (term_objs s) [] _ _ Pax)
                    _ (lift1 s) (inl tau) K1).
          intros y s' Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
          destruct (Vd y v); [|discriminate]. injection Hy as <-.
          apply PA.ks_lits. exact Kl. }
        eapply R3.eqL_trans; [exact E1|].
        eapply R3.eqL_trans; [exact CG|].
        eapply R3.eqL_sym. exact E2. }
      eapply M2.eqv_trans; [exact Hsch | exact HGE | exact HC | exact (Hd rho a Ha) |].
      eapply M2.eqv_trans; [exact Hsch | exact HGE | exact HC | exact KEY |].
      exact (M2.eqv_sym v M I _ _ (Hd' rho a' Ha')).
  Qed.

  (* n_eqs_ok of ty_model2 for th2. *)
  Lemma EQS_OK : forall c l r e rho a a',
    In (c, l, r) (kb_eqs th2) -> ctx_declared th2 c ->
    srt2 c l = Some (inr e) -> srt2 c r = Some (inr e) ->
    validE rho c -> dn rho l a -> dn rho r a' -> eqv a a'.
  Proof.
    intros c l r e rho a a' Hin Hdc Hl Hr Hv Ha Ha'.
    change (kb_eqs th2) with (kb_eqs (col_to_kb (inst_collage J))) in Hin.
    destruct (HS.G_eqs_split J _ Hin) as [H1|[H2|H3]].
    - exact (SCH_E c l r e rho a a' H1 Hdc Hl Hr Hv Ha Ha').
    - exfalso. unfold sort_of in Hl.
      exact (HS.EQ_ts J c l r e H2 (R3.ent_back J L2 _ _ _ Hl)).
    - exact (INST_E c l r e rho a a' H3 Hl Ha Ha').
  Qed.
End Eq.
