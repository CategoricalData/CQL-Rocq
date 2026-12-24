(* sbc3_compose_img (piece sigma-by-chase). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_transform_id_comp Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_sub_round_stage.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Apply.
  Context {V Ty En Sym Fk Att G S G' S' Obj : Type}
    (Gd : EqDec G) (Sd : EqDec S)
    (u : transform V Ty En Sym Fk Att G S G' S' Obj)
    (fg : G -> G') (fs : S -> S').

  Fixpoint tfa_go (xs : list (term V Ty Sym Fk Att G S Obj))
    : list (term V Ty Sym Fk Att G' S' Obj)
      + tf_missing G S :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match tf_apply Gd Sd u x with
        | inr e => inr e
        | inl y =>
            match tfa_go xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma tfa_sym f args :
    tf_apply Gd Sd u (t_sym f args) =
    match tfa_go args with inl ys => inl (t_sym f ys) | inr e => inr e end.
  Proof. reflexivity. Qed.

  Hypothesis Hg : forall g w, tf_gen_img Gd u g = Some w -> w = t_gen (fg g).
  Hypothesis Hs : forall s w, tf_sk_img Sd u s = Some w -> w = t_sk (fs s).

  Lemma tfa_ren : forall t w',
    tf_apply Gd Sd u t = inl w' -> w' = ch_rename fg fs t.
  Proof.
    fix IH 1. intros t w' H.
    destruct t as [x|f args|a arg|k arg|g|s|o ty].
    - cbn in H. injection H as <-. reflexivity.
    - rewrite tfa_sym in H.
      destruct (tfa_go args) as [ys|e] eqn:E; [|discriminate].
      injection H as <-.
      assert (Hl : forall xs ys, tfa_go xs = inl ys ->
                ys = map (ch_rename fg fs) xs).
      { clear E. induction xs as [|x xs IHx]; intros ys0 E0; cbn [tfa_go] in E0.
        - injection E0 as <-. reflexivity.
        - destruct (tf_apply Gd Sd u x) as [y|e] eqn:E1; [|discriminate].
          destruct (tfa_go xs) as [ys1|e] eqn:E2; [|discriminate].
          injection E0 as <-. cbn [map].
          f_equal; [exact (IH x y E1) | exact (IHx ys1 eq_refl)]. }
      specialize (Hl args ys E). subst ys. reflexivity.
    - cbn [tf_apply] in H.
      destruct (tf_apply Gd Sd u arg) as [b|e] eqn:E1; [|discriminate].
      injection H as <-. specialize (IH arg b E1). subst b. reflexivity.
    - cbn [tf_apply] in H.
      destruct (tf_apply Gd Sd u arg) as [b|e] eqn:E1; [|discriminate].
      injection H as <-. specialize (IH arg b E1). subst b. reflexivity.
    - cbn [tf_apply] in H.
      destruct (tf_gen_img Gd u g) as [v|] eqn:E1; [|discriminate].
      injection H as <-. exact (Hg g v E1).
    - cbn [tf_apply] in H.
      destruct (tf_sk_img Sd u s) as [v|] eqn:E1; [|discriminate].
      injection H as <-. exact (Hs s v E1).
    - cbn in H. injection H as <-. reflexivity.
  Qed.
End Apply.

Section Comp.
  Context {V Ty En Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}
    (G1d : EqDec G1) (S1d : EqDec S1) (G2d : EqDec G2) (S2d : EqDec S2)
    (t : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj)
    (u : transform V Ty En Sym Fk Att G2 S2 G3 S3 Obj).

  Lemma tcg_spec gs l :
    Spec.base_transform_id_comp.tc_gens G1d G2d S2d t u gs = inl l ->
    (forall g, In g (map fst gs) -> exists v w,
       tf_gen_img G1d t g = Some v /\ tf_apply G2d S2d u v = inl w /\
       assoc_lookup G1d g l = Some w) /\
    (forall g w, assoc_lookup G1d g l = Some w -> exists v,
       In g (map fst gs) /\ tf_gen_img G1d t g = Some v /\
       tf_apply G2d S2d u v = inl w).
  Proof.
    revert l. induction gs as [|[g0 e0] gs IH]; intros l H;
      cbn [Spec.base_transform_id_comp.tc_gens] in H.
    - injection H as <-. split; [intros g []|]. intros g w E; discriminate E.
    - destruct (tf_gen_img G1d t g0) as [v|] eqn:E1; [|discriminate].
      destruct (tf_apply G2d S2d u v) as [w0|e] eqn:E2; [|discriminate].
      destruct (Spec.base_transform_id_comp.tc_gens G1d G2d S2d t u gs)
        as [l0|e] eqn:E3; [|discriminate].
      injection H as <-.
      destruct (IH l0 eq_refl) as [IHa IHb].
      split.
      + intros g Hin. cbn [assoc_lookup]. destruct (G1d g g0) as [->|ne].
        * exists v, w0. auto.
        * destruct Hin as [Hin|Hin]; [cbn in Hin; congruence|].
          destruct (IHa g Hin) as (v' & w' & A & B & C).
          exists v', w'. auto.
      + intros g w E. cbn [assoc_lookup] in E. destruct (G1d g g0) as [->|ne].
        * injection E as <-. exists v. cbn. auto.
        * destruct (IHb g w E) as (v' & A & B & C). exists v'.
          split; [right; exact A|auto].
  Qed.

  Lemma tcs_spec (Sd1 : EqDec S1) ss l :
    Spec.base_transform_id_comp.tc_sks Sd1 G2d S2d t u ss = inl l ->
    (forall s, In s (map fst ss) -> exists v w,
       tf_sk_img Sd1 t s = Some v /\ tf_apply G2d S2d u v = inl w /\
       assoc_lookup Sd1 s l = Some w) /\
    (forall s w, assoc_lookup Sd1 s l = Some w -> exists v,
       In s (map fst ss) /\ tf_sk_img Sd1 t s = Some v /\
       tf_apply G2d S2d u v = inl w).
  Proof.
    revert l. induction ss as [|[g0 e0] ss IH]; intros l H;
      cbn [Spec.base_transform_id_comp.tc_sks] in H.
    - injection H as <-. split; [intros g []|]. intros g w E; discriminate E.
    - destruct (tf_sk_img Sd1 t g0) as [v|] eqn:E1; [|discriminate].
      destruct (tf_apply G2d S2d u v) as [w0|e] eqn:E2; [|discriminate].
      destruct (Spec.base_transform_id_comp.tc_sks Sd1 G2d S2d t u ss)
        as [l0|e] eqn:E3; [|discriminate].
      injection H as <-.
      destruct (IH l0 eq_refl) as [IHa IHb].
      split.
      + intros g Hin. cbn [assoc_lookup]. destruct (Sd1 g g0) as [->|ne].
        * exists v, w0. auto.
        * destruct Hin as [Hin|Hin]; [cbn in Hin; congruence|].
          destruct (IHa g Hin) as (v' & w' & A & B & C).
          exists v', w'. auto.
      + intros g w E. cbn [assoc_lookup] in E. destruct (Sd1 g g0) as [->|ne].
        * injection E as <-. exists v. cbn. auto.
        * destruct (IHb g w E) as (v' & A & B & C). exists v'.
          split; [right; exact A|auto].
  Qed.
End Comp.

Lemma assoc_map_fst {K X Y : Type} (d : EqDec K) (f : K -> Y) (l : list (K * X)) k w :
  assoc_lookup d k (map (fun p => (fst p, f (fst p))) l) = Some w -> w = f k.
Proof.
  induction l as [|[k0 x0] l IH]; cbn [map assoc_lookup]; intros H.
  - discriminate.
  - cbn [fst] in H. destruct (d k k0) as [->|ne]; [injection H as <-; reflexivity|exact (IH H)].
Qed.

Ltac srs_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma round_u {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V) o d_co d_po fuel
    (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  tf_gens u = map (fun p => (fst p, t_gen (chn_C, inj_g (fst p))))
                (inst_gens (chi_pres I)) /\
  tf_sks u = map (fun p => (fst p, t_sk (chn_C, inj_s (fst p))))
                (inst_sks (chi_pres I)).
Proof.
  intros H. unfold ch_round in H. cbv zeta in H. srs_dm H.
  injection H as _ <-. split; reflexivity.
Qed.

Theorem sbc3_compose_img_proof : Proofs.sigma_by_chase_iface3.sbc3_compose_img.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx.
  unfold Proofs.sigma_by_chase_iface3.sbc3_ctx in Hctx.
  destruct Hctx as (_ & _ & _ & _ & Hr & Hc).
  destruct (round_u _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as [Hug Hus].
  unfold ch_compose in Hc.
  destruct (Spec.base_transform_id_comp.tc_gens Gen_eq_dec G_eq_dec S_eq_dec t u
              (inst_gens (tf_src t))) as [gs|e] eqn:Eg; [|discriminate].
  destruct (Spec.base_transform_id_comp.tc_sks Sk_eq_dec G_eq_dec S_eq_dec t u
              (inst_sks (tf_src t))) as [ss|e] eqn:Es; [|discriminate].
  injection Hc as <-.
  destruct (tcg_spec _ _ _ _ _ _ _ Eg) as [Ga Gb].
  destruct (tcs_spec _ _ _ _ Sk_eq_dec _ _ Es) as [Sa Sb].
  assert (Hag : forall g w, tf_gen_img G_eq_dec u g = Some w ->
                  w = t_gen (chn_C, inj_g g)).
  { intros g w E. unfold tf_gen_img in E. rewrite Hug in E.
    exact (assoc_map_fst G_eq_dec (fun g => t_gen (chn_C, inj_g g)) _ g w E). }
  assert (Has : forall s w, tf_sk_img S_eq_dec u s = Some w ->
                  w = t_sk (chn_C, inj_s s)).
  { intros s w E. unfold tf_sk_img in E. rewrite Hus in E.
    exact (assoc_map_fst S_eq_dec (fun s => t_sk (chn_C, inj_s s)) _ s w E). }
  pose proof (tfa_ren G_eq_dec S_eq_dec u (fun g => (chn_C, inj_g g))
                (fun s => (chn_C, inj_s s)) Hag Has) as Hren.
  cbn [tf_src].
  refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
  - intros g Hg. destruct (Ga g Hg) as (v & w & A & B & C').
    unfold tf_gen_img at 1. cbn [tf_gens]. rewrite C'. rewrite A. cbn.
    f_equal. exact (Hren v w B).
  - intros s Hs. destruct (Sa s Hs) as (v & w & A & B & C').
    unfold tf_sk_img at 1. cbn [tf_sks]. rewrite C'. rewrite A. cbn.
    f_equal. exact (Hren v w B).
  - intros g w E. unfold tf_gen_img in E. cbn [tf_gens] in E.
    destruct (Gb g w E) as (v & A & _). exact A.
  - intros s w E. unfold tf_sk_img in E. cbn [tf_sks] in E.
    destruct (Sb s w E) as (v & A & _). exact A.
Qed.

Print Assumptions sbc3_compose_img_proof.
