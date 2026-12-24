(* Piece sigma-types-iff, gap G9 (gap_conserv), part 2: the entity part of
   the model of J's theory (J = Sigma_M I's presentation) with any list
   L2 of external values. Carrier tm1 + (Gen * stm2): an entity element is
   a pair (g, q), g a generator of I, q a target path out of M (sort of g);
   two pairs are equal (eqv) when they end at one target entity and every
   target observable on it reads I-provably equal values at both
   (RD of sigma_types_if_g9m1). Proved here: eqv is a partial equivalence,
   and the fields gen_ok, fk_shape, fk_tot, fk_el, fk_fun of ty_model2.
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
  Proofs.sigma_types_if_g9 Proofs.sigma_types_if_g9m1.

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

Module R3 := Proofs.sigma_pointwise_types_refl3.
Module PA := Proofs.sigma_pointwise_types_pa.
Module G9 := Proofs.sigma_types_if_g9.
Module M1 := Proofs.sigma_types_if_g9m1.

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section Ent.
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

  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Syd F2d A2d Gd Skd Od).
  Local Abbreviation RD := (@M1.RD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation oT := (obs_sort Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).

  Definition elE (e2 : En2) (a : AA) : Prop :=
    match a with
    | inl _ => False
    | inr (g, q) => exists e c2, assoc_lookup Gd g (inst_gens I) = Some e /\
        map_en_img E1d M e = Some c2 /\ oT c2 q = Some (inr e2)
    end.

  Definition eqv (a b : AA) : Prop :=
    match a, b with
    | inr (g, q), inr (g', q') =>
        exists e2, elE e2 (inr (g, q)) /\ elE e2 (inr (g', q')) /\
        forall w tau x x', oT e2 w = Some (inl tau) ->
          RD g tau (tm_subst (fun _ => q) w) x ->
          RD g' tau (tm_subst (fun _ => q') w) x' -> eqL x x'
    | _, _ => False
    end.

  Definition Gi (g : Gen) (a : AA) : Prop := eqv a (inr (g, t_var v)).
  Definition Fi (k : Fk2) (b a : AA) : Prop :=
    exists g q, b = inr (g, q) /\ eqv a (inr (g, t_fk k q)).

  Lemma oT_var : forall c, oT c (t_var v) = Some (inr c).
  Proof.
    intros c. unfold obs_sort, vals_sort, sort_of. cbn [kb_sort ctx_lookup].
    destruct (Vd v v) as [_|n]; [reflexivity | exfalso; exact (n eq_refl)].
  Qed.

  Lemma sub_sort : forall c2 q e2 w s, oT c2 q = Some (inr e2) -> oT e2 w = Some s ->
    oT c2 (tm_subst (fun _ => q) w) = Some s.
  Proof.
    intros c2 q e2 w s Hq Hw. unfold obs_sort, vals_sort, sort_of in *.
    apply (ks_wv_restrict _ (term_objs q ++ term_objs w)); [|intros p Hp; right; exact Hp].
    pose proof (ks_wv_mono _ (term_objs q) (term_objs q ++ term_objs w) _ _ _ ltac:(incl_tac) Hq) as Hq'.
    pose proof (ks_wv_mono _ (term_objs w) (term_objs q ++ term_objs w) _ _ _ ltac:(incl_tac) Hw) as Hw'.
    refine (G9.sort_constG _ [(v, inr c2)] [(v, inr e2)] q _ w s Hw').
    intros y s' Hy. unfold sort_of in Hy |- *. cbn [kb_sort ctx_lookup] in Hy.
    destruct (Vd y v); [|discriminate]. injection Hy as <-. exact Hq'.
  Qed.

  Lemma fk_sort : forall k e1 e2 c q,
    assoc_lookup F2d k (sch_fks (map_dst M)) = Some (e1, e2) ->
    oT c q = Some (inr e1) -> oT c (t_fk k q) = Some (inr e2).
  Proof.
    intros k e1 e2 c q Ek Hq. unfold obs_sort, vals_sort, sort_of in *.
    cbn [term_objs]. apply (ksort_fk_intro _ _ _ _ (inr e1)); [|exact Hq].
    rewrite ks_fk. cbn [with_vals sch_col sch_collage col_fks]. rewrite Ek. reflexivity.
  Qed.

  Lemma elE_fun : forall e2 e2' a, elE e2 a -> elE e2' a -> e2 = e2'.
  Proof.
    intros e2 e2' [x|[g q]] H1 H2; [destruct H1|].
    destruct H1 as (e & c2 & A1 & A2 & A3). destruct H2 as (e' & c2' & B1 & B2 & B3).
    rewrite A1 in B1. injection B1 as <-. rewrite A2 in B2. injection B2 as <-.
    rewrite A3 in B3. injection B3 as E. exact E.
  Qed.

  Lemma eqv_el : forall a b, eqv a b -> exists e2, elE e2 a /\ elE e2 b.
  Proof.
    intros [x|[g q]] [y|[g' q']] H; cbv beta iota delta [eqv] in H; try contradiction.
    destruct H as (e2 & H1 & H2 & _). exists e2. split; assumption.
  Qed.

  Lemma eqv_sym : forall a b, eqv a b -> eqv b a.
  Proof.
    intros [x|[g q]] [y|[g' q']] H; cbv beta iota delta [eqv] in H |- *; try contradiction.
    destruct H as (e2 & H1 & H2 & H3). exists e2. split; [exact H2|]. split; [exact H1|].
    intros w tau x x' Hw R1 R2. apply R3.eqL_sym. exact (H3 w tau x' x Hw R2 R1).
  Qed.

  Lemma eqv_trans : forall a b c, eqv a b -> eqv b c -> eqv a c.
  Proof.
    intros [x|[g q]] [y|[g1 q1]] [z|[g2 q2]] H1 H2;
      cbv beta iota delta [eqv] in H1, H2 |- *; try contradiction.
    destruct H1 as (e2 & A1 & A2 & A3). destruct H2 as (e2' & B1 & B2 & B3).
    pose proof (elE_fun _ _ _ A2 B1) as E. subst e2'.
    exists e2. split; [exact A1|]. split; [exact B2|].
    intros w tau x x'' Hw R1 R2.
    destruct A2 as (e & c2 & C1 & C2 & C3).
    assert (Hex : exists x1, RD g1 tau (tm_subst (fun _ => q1) w) x1)
      by exact (M1.RD_ex v M I Hsch HGE HC g1 e c2 tau (tm_subst (fun _ => q1) w) C1 C2
                (sub_sort c2 q1 e2 w _ C3 Hw)).
    destruct Hex as [x1 Hx1].
    eapply R3.eqL_trans; [exact (A3 w tau x x1 Hw R1 Hx1)|].
    exact (B3 w tau x1 x'' Hw Hx1 R2).
  Qed.

  Lemma eqv_refl : forall e2 a, elE e2 a -> eqv a a.
  Proof.
    intros e2 [x|[g q]] H; [destruct H|]. cbv beta iota delta [eqv].
    exists e2. split; [exact H|]. split; [exact H|].
    intros w tau x x' Hw R1 R2. exact (M1.RD_inj v M I Hsch HGE HC g tau _ x x' R1 R2).
  Qed.

  Lemma elE_comp : forall g q e1 e2 p, elE e1 (inr (g, q)) -> oT e1 p = Some (inr e2) ->
    elE e2 (inr (g, tm_subst (fun _ => q) p)).
  Proof.
    intros g q e1 e2 p (e & c2 & A1 & A2 & A3) Hp. exists e, c2.
    split; [exact A1|]. split; [exact A2|]. exact (sub_sort c2 q e1 p _ A3 Hp).
  Qed.

  (* Equal pairs stay equal along a target path p. *)
  Lemma eqv_comp : forall g q g' q' e1 e2 p,
    eqv (inr (g, q)) (inr (g', q')) -> elE e1 (inr (g, q)) -> oT e1 p = Some (inr e2) ->
    eqv (inr (g, tm_subst (fun _ => q) p)) (inr (g', tm_subst (fun _ => q') p)).
  Proof.
    intros g q g' q' e1 e2 p H He Hp. cbv beta iota delta [eqv] in H |- *.
    destruct H as (e1' & A1 & A2 & A3).
    pose proof (elE_fun _ _ _ A1 He) as E. subst e1'.
    exists e2. split; [exact (elE_comp g q e1 e2 p A1 Hp)|].
    split; [exact (elE_comp g' q' e1 e2 p A2 Hp)|].
    intros w tau x x' Hw R1 R2.
    apply (A3 (tm_subst (fun _ => p) w) tau x x' (sub_sort e1 p e2 w _ Hp Hw)).
    - rewrite G9.tsub_comp. exact R1.
    - rewrite G9.tsub_comp. exact R2.
  Qed.

  Lemma genJ : forall g e2, symJ (h_gen g) (kb_syms th2) = Some ([], inr e2) ->
    exists e, assoc_lookup Gd g (inst_gens I) = Some e /\ map_en_img E1d M e = Some e2.
  Proof.
    intros g e2 H. rewrite (R3.lkJ J L2) in H by discriminate. rewrite ks_gen in H.
    change (col_gens (inst_collage J)) with ([] ++ inst_gens J) in H. cbn [app] in H.
    destruct (assoc_lookup Gd g (inst_gens J)) as [e2'|] eqn:E; [|discriminate].
    injection H as <-.
    exact (Proofs.sigma_pw_onto.lk_gen_back Gd (map_en_img E1d M) _ _ Hg g e2' E).
  Qed.

  Lemma fkJ : forall k s0 e2, symJ (h_fk k) (kb_syms th2) = Some ([s0], inr e2) ->
    exists e1, s0 = inr e1 /\ assoc_lookup F2d k (sch_fks (map_dst M)) = Some (e1, e2).
  Proof.
    intros k s0 e2 H. rewrite (R3.lkJ J L2) in H by discriminate. rewrite ks_fk in H.
    destruct (assoc_lookup F2d k (col_fks (inst_collage J))) as [[a b]|] eqn:E;
      [|discriminate].
    injection H as E1 E2. subst. exists a. split; [reflexivity|].
    rewrite <- HJ. exact E.
  Qed.

  Lemma m_gen_ok : forall g e, symJ (h_gen g) (kb_syms th2) = Some ([], inr e) ->
    good AA elE eqv e (Gi g).
  Proof.
    intros g e2 H. destruct (genJ g e2 H) as [e [H1 H2]].
    assert (Ha : elE e2 (inr (g, t_var v))).
    { exists e, e2. split; [exact H1|]. split; [exact H2|]. apply oT_var. }
    split; [|split].
    - exists (inr (g, t_var v)). split; [exact (eqv_refl _ _ Ha) | exact Ha].
    - intros a Hga. destruct (eqv_el _ _ Hga) as [e' [Ha1 Ha2]].
      rewrite (elE_fun _ _ _ Ha Ha2). exact Ha1.
    - intros a b Ha' Hb'. exact (eqv_trans _ _ _ Ha' (eqv_sym _ _ Hb')).
  Qed.

  Lemma m_fk_shape : forall k s0 e, symJ (h_fk k) (kb_syms th2) = Some ([s0], inr e) ->
    exists e1, s0 = inr e1.
  Proof.
    intros k s0 e H. destruct (fkJ k s0 e H) as [e1 [E _]]. exists e1. exact E.
  Qed.

  Lemma fk_elE : forall k e1 e2 g q,
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elE e1 (inr (g, q)) ->
    elE e2 (inr (g, t_fk k q)).
  Proof.
    intros k e1 e2 g q H (e & c2 & B1 & B2 & B3).
    destruct (fkJ k _ e2 H) as [e1' [E1 Hk]]. injection E1 as <-.
    exists e, c2. split; [exact B1|]. split; [exact B2|]. exact (fk_sort k e1 e2 c2 q Hk B3).
  Qed.

  Lemma m_fk_tot : forall k e1 e2 b,
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elE e1 b ->
    exists a, Fi k b a /\ elE e2 a.
  Proof.
    intros k e1 e2 [x|[g q]] H Hb; [destruct Hb|].
    pose proof (fk_elE k e1 e2 g q H Hb) as Ha.
    exists (inr (g, t_fk k q)). split; [|exact Ha].
    exists g, q. split; [reflexivity|]. exact (eqv_refl _ _ Ha).
  Qed.

  Lemma m_fk_el : forall k e1 e2 b a,
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elE e1 b ->
    Fi k b a -> elE e2 a.
  Proof.
    intros k e1 e2 b a H Hb (g & q & -> & Ha).
    pose proof (fk_elE k e1 e2 g q H Hb) as Hf.
    destruct (eqv_el _ _ Ha) as [e' [A1 A2]].
    rewrite (elE_fun _ _ _ Hf A2). exact A1.
  Qed.

  Lemma m_fk_fun : forall k e1 e2 b b' a a',
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elE e1 b -> elE e1 b' ->
    eqv b b' -> Fi k b a -> Fi k b' a' -> eqv a a'.
  Proof.
    intros k e1 e2 b b' a a' H Hb Hb' Hbb (g & q & -> & Ha) (g' & q' & -> & Ha').
    destruct (fkJ k _ e2 H) as [e1' [E1 Hk]]. injection E1 as <-.
    assert (Hp : oT e1 (t_fk k (t_var v)) = Some (inr e2))
      by exact (fk_sort k e1 e2 e1 _ Hk (oT_var e1)).
    pose proof (eqv_comp g q g' q' e1 e2 _ Hbb Hb Hp) as K. cbn [tm_subst] in K.
    exact (eqv_trans _ _ _ Ha (eqv_trans _ _ _ K (eqv_sym _ _ Ha'))).
  Qed.
End Ent.
