(* Step sbc_step_in_nulls of Proofs/sigma_by_chase_iface.v: input satisfied, the placed instance's nulls are I's, with
   t the identity.
   Route: ch_chase = cho_input_satisfied J t forces J = I0 and t = tf_id
   (the loop never answers input_satisfied); I0 is built by sbc_input from
   the talg of the placed instance; talg_of's generators are talg_gens,
   whose null part is first_keys of the collage's nulls = first_keys
   (inst_sks I); sigma_tables keeps inst_sks. *)

From Stdlib Require Import List Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.base_transform_id_comp Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_by_chase
  Proofs.rel_chase Proofs.base_transform_id_comp Proofs.sigma_by_chase_iface.
Set Warnings "-register-all".

#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

Local Ltac dm :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      let E := fresh "E" in destruct x eqn:E
  end.

(* The chase answers input_satisfied only with the input and identity. *)
Lemma sbcn_chase_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) J t :
  ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I
  = cho_input_satisfied J t ->
  J = I /\ t = tf_id (chi_pres I).
Proof.
  unfold ch_chase. repeat dm; cbn beta iota; intro Hq;
    first [discriminate Hq
          | (inversion Hq; subst; split; reflexivity)
          | (exfalso; eapply chp_loop_not_sat; exact Hq)].
Qed.

(* talg_of's generators are talg_gens. *)
Lemma sbcn_talg_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    sc C T A :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T.
Proof.
  unfold talg_of. intro H.
  destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)); [|discriminate].
  destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs sc)); [|discriminate].
  inversion H; subst. reflexivity.
Qed.

Definition sbcn_g {Sk Att Ty : Type} (p : talg_gen Sk Att * Ty) : list (Sk * Ty) :=
  match fst p with
  | inl s => [(s, snd p)]
  | inr _ => []
  end.

Lemma sbcn_nulls_of_gens {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) T :
  flat_map (@sbcn_g Sk Att Ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T)
  = first_keys Sk_eq_dec (col_sks C).
Proof.
  unfold talg_gens. rewrite flat_map_app.
  assert (H1 : forall l : list (Sk * Ty),
    flat_map (@sbcn_g Sk Att Ty) (map (fun p => (@inl Sk (nat * Att) (fst p), snd p)) l) = l).
  { induction l as [|[s ty] l IH]; simpl; [reflexivity|]. f_equal. exact IH. }
  rewrite H1.
  assert (Hr : forall (rows : list nat) (L : list (Att * Ty)),
    flat_map (@sbcn_g Sk Att Ty) (flat_map (fun x => map (fun p => (@inr Sk (nat * Att) (x, fst p), snd p)) L) rows) = []).
  { intros rows L. induction rows as [|x rows IH]; [reflexivity|].
    cbn [flat_map]; rewrite flat_map_app.
    assert (A : flat_map (@sbcn_g Sk Att Ty) (map (fun p : Att * Ty => (@inr Sk (nat * Att) (x, fst p), snd p)) L) = []) by (clear; induction L; [reflexivity|exact IHL]).

    exact (eq_trans (f_equal2 (@app _) A IH) eq_refl). }
  assert (Ho : forall ens : list En,
    flat_map (@sbcn_g Sk Att Ty) (flat_map (fun en => flat_map
       (fun x => map (fun p => (@inr Sk (nat * Att) (x, fst p), snd p)) (atts_from En_eq_dec Att_eq_dec sc en))
       (sat_en En_eq_dec T en)) ens) = []).
  { induction ens as [|en ens IH]; [reflexivity|].
    cbn [flat_map]; rewrite flat_map_app.
    exact (eq_trans (f_equal2 (@app _) (Hr _ _) IH) eq_refl). }
  rewrite Ho, app_nil_r. reflexivity.
Qed.


Lemma sbcn_first_keys_in {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) p : In p (first_keys K_eq_dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; simpl; [intros []|].
  intros [H|H]; [left; exact H|right].
  apply filter_In in H as [H _]. apply IH, H.
Qed.

Lemma sbcn_sigma_pres_sks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) J :
  sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
  inst_sks J = inst_sks I.
Proof.
  unfold sigma_pres. repeat dm; intro H; try discriminate H.
  inversion H; subst. reflexivity.
Qed.

Lemma sbcn_sigma_sks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    o d fuel
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) out :
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel M I = sgt_ok out ->
  inst_sks (sgt_out_pres out) = inst_sks I.
Proof.
  unfold sigma_tables.
  destruct (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I) as [J|e] eqn:Ep;
    [|intro H; discriminate H].
  repeat dm; intro H; try discriminate H.
  inversion H; subst. cbn. eapply sbcn_sigma_pres_sks, Ep.
Qed.

Theorem sbc_step_in_nulls_proof : Proofs.sigma_by_chase_iface.sbc_step_in_nulls.
Proof.
  unfold sbc_step_in_nulls.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co
    d_po d_s fuel rfuel n fuel_s M I out Hh J t Hrun.
  unfold sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hsig]]]]]]]]]]].
  unfold sbc_in_run in Hrun. cbv zeta in Hrun.
  destruct Hrun as [C [eds0 [I0 [HC [Heds [Hin Hch]]]]]].
  apply sbcn_chase_in in Hch as [-> ->].
  pose proof (sbcn_sigma_sks V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o_s d_s fuel_s M I out Hsig) as Hsks.
  unfold sbc_input in Hin.
  destruct (saturate_inst_guarded _ _ _ o d_in fuel _) as [fk|r];
    try discriminate Hin.
  destruct r as [T0|w]; cbn iota in Hin; [|discriminate Hin].
  destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ T0) as [A|w] eqn:ET;
    cbn iota in Hin; try discriminate Hin.
  inversion Hin; subst I0; clear Hin.
  pose proof (sbcn_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ ET) as Hg.
  set (P := sbc_declare (sbc_place C I) _) in *.
  assert (Hn : sbc_talg_nulls A = first_keys Sk_eq_dec (inst_sks I)).
  { unfold sbc_talg_nulls. rewrite Hg.
    exact (sbcn_nulls_of_gens _ _ _ _ _ T0). }
  assert (Hid : forall s, In s (map fst (inst_sks P)) ->
            tf_sk_img Sk_eq_dec (tf_id P) s = Some (t_sk s)).
  { intros s Hs. apply in_map_iff in Hs as [[s0 ty] [E I1]]. simpl in E; subst s0.
    destruct (tf_id_images_proof V Ty _ Sym _ _ Gen Sk Obj Gen_eq_dec Sk_eq_dec P)
      as (_ & _ & _ & _ & H5 & _).
    apply H5. exists ty. exact I1. }
  assert (HP : inst_sks P = inst_sks I) by reflexivity.
  unfold sbc_chase_view; simpl sv_nulls; simpl chi_talg; simpl chi_pres.
  unfold sbc_vnulls. rewrite Hn, Hsks. split.
  - intros s s' Hs Hs' Heq. unfold sbc_ch_sn in Heq.
    rewrite Hid in Heq by (rewrite HP; exact Hs).
    rewrite Hid in Heq by (rewrite HP; exact Hs').
    inversion Heq; reflexivity.
  - assert (Hm : map (fun p => (sbc_ch_sn Sk_eq_dec (tf_id P) (fst p), snd p))
                   (first_keys Sk_eq_dec (inst_sks I))
                 = map (fun p => (Some (fst p), snd p))
                   (first_keys Sk_eq_dec (inst_sks I))).
    { apply map_ext_in. intros [s ty] Hin. simpl.
      apply sbcn_first_keys_in in Hin. unfold sbc_ch_sn. rewrite Hid; [reflexivity|].
      rewrite HP. apply in_map_iff. exists (s, ty). split; [reflexivity|exact Hin]. }
    rewrite Hm. apply Permutation_refl.
Qed.

Print Assumptions sbc_step_in_nulls_proof.
