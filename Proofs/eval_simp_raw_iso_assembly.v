(* Assembly for piece eval-simp-raw-iso: the four open claims of
   Spec/eval_simp_raw_iso.v follow from the steps stated in
   Proofs/eval_simp_raw_iso_steps.v, and the whole piece follows from
   the steps with the three claims proved in Proofs/eval_simp_raw_iso.v.
   Nothing here assumes a step: each is a premise of an implication. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_transform Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_decide_sound Spec.base_decide_free Spec.base_collage
  Spec.base_saturate_correct Spec.sigma_pointwise Spec.eval_trans.
From CqlCoq Require Proofs.eval_simp_raw_iso_core Proofs.base_transform_id_comp.
Set Warnings "-register-all".
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* esr_same_fks                                                        *)
(* ------------------------------------------------------------------ *)

Lemma asm_fks_eq {X K Y : Type} (P : Y -> Prop) :
  forall (l1 l2 : list (X * list (K * Y))),
  Forall2 (fun p1 p2 =>
      fst p1 = fst p2 /\
      Forall2 (fun kr1 kr2 => fst kr1 = fst kr2 /\ (P (snd kr1) -> snd kr1 = snd kr2))
        (snd p1) (snd p2)) l1 l2 ->
  (forall r kys k y, In (r, kys) l1 -> In (k, y) kys -> P y) ->
  l1 = l2.
Proof.
  intros l1 l2 H. induction H as [|[r1 ks1] [r2 ks2] l1 l2 [Hr Hk] _ IH]; intro HP;
    [reflexivity|].
  cbn [fst snd] in Hr, Hk. subst r2. f_equal.
  - f_equal. assert (HP' : forall k y, In (k, y) ks1 -> P y)
      by (intros k y Hy; exact (HP r1 ks1 k y (or_introl eq_refl) Hy)).
    clear IH HP. induction Hk as [|[k1 y1] [k2 y2] ks1 ks2 [Ek Ey] _ IHk];
      [reflexivity|].
    cbn [fst snd] in Ek, Ey. subst k2.
    rewrite (Ey (HP' k1 y1 (or_introl eq_refl))).
    f_equal. apply IHk. intros k y Hy. exact (HP' k y (or_intror Hy)).
  - apply IH. intros r kys k y Hr Hy. exact (HP r kys k y (or_intror Hr) Hy).
Qed.

Lemma esr_same_fks_from_steps :
  step_fks_related -> step_fk_targets_inl -> esr_same_fks.
Proof.
  intros Sfr Sft.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2.
  cbn zeta. intros Hr Hsr He1 Hc.
  apply (asm_fks_eq (fun y => esr_row_inl y)).
  - exact (Sfr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 Hr Hsr).
  - exact (Sft V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 Hr He1 Hc).
Qed.

(* ------------------------------------------------------------------ *)
(* esr_bwd_respects                                                    *)
(* ------------------------------------------------------------------ *)

Lemma esr_bwd_respects_from_steps :
  step_bwd_apply_id -> step_P2_closed -> step_bwd_provable -> esr_bwd_respects.
Proof.
  intros Sid Scl Sbp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2.
  cbn zeta. intros Hs Hr Hsr He1 He2 Hc Hso.
  pose proof (Scl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 Hs Hr Hsr He1 He2 Hc) as HC2.
  pose proof (Sbp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 Hs Hr Hsr He1 He2 Hc Hso) as HP.
  cbv zeta in HP.
  unfold Spec.base_transform_check.tf_respects_eqs.
  intros e He. unfold esr_bwd in He. cbn [Spec.base_transform.tf_src] in He.
  exists (Spec.base_instance.ieq_lhs e), (Spec.base_instance.ieq_rhs e).
  split; [|exact (HP e He)].
  unfold esr_closed in HC2.
  pose proof (proj1 (forallb_forall _ _) HC2 e He) as Hb. cbv beta in Hb.
  apply andb_prop in Hb as [Hl Hr'].
  unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
  split.
  - exact (Sid V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec _ _ _ Hl).
  - exact (Sid V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec _ _ _ Hr').
Qed.

(* ------------------------------------------------------------------ *)
(* esr_fwd_respects                                                    *)
(* ------------------------------------------------------------------ *)

(* What esr_fwd builds: source P1, target P2, the generator map, and the
   null map from esr_sk_images. *)
Lemma asm_fwd_shape {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
    (P1 P2 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
               (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
               (Spec.base_talg.talg_gen Sk Att1) Obj) F :
  esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
  exists ss,
    esr_sk_images Att1_eq_dec Sk_eq_dec R (Spec.base_instance.inst_sks P1) = inl ss /\
    F = Spec.base_transform.Build_transform P1 P2
          (map (fun p => (fst p, Spec.base_term.t_gen (fst p)))
               (Spec.base_instance.inst_gens P1)) ss.
Proof.
  unfold esr_fwd.
  destruct (esr_sk_images Att1_eq_dec Sk_eq_dec R (Spec.base_instance.inst_sks P1))
    as [ss|er]; [|discriminate].
  intro H. injection H as <-. exists ss. split; reflexivity.
Qed.

Lemma esr_fwd_respects_from_steps :
  step_fwd_images -> step_fwd_sorts -> esr_fwd_respects.
Proof.
  intros Sim Sso.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F.
  cbn zeta. intros Hs Hr Hsr He1 He2 Hc Hso Hf.
  pose proof (Sim V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 F Hs Hr Hsr He1 He2 Hc Hf) as HI.
  pose proof (Sso V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 F Hs Hr Hsr He1 He2 Hc Hso Hf) as HS.
  cbv zeta in HI, HS.
  destruct (asm_fwd_shape _ _ _ _ _ _ Hf) as (ss & _ & HF).
  unfold Spec.base_transform_check.tf_respects_eqs.
  intros e He.
  assert (He' : In e (Spec.base_instance.inst_eqs (Spec.eval_trans.eval_inst_pres Q o1 e1)))
    by (rewrite HF in He; exact He).
  destruct (HI e He') as (l & r & Hi & Hor).
  exists l, r. split; [exact Hi|].
  destruct (HS e l r He' Hi) as (s & Hl & Hr').
  unfold esr_lit_provable, Spec.sigma_pointwise.lit_provable.
  exists (Spec.base_collage.term_objs l ++ Spec.base_collage.term_objs r).
  split; [apply Forall_forall; intros x Hx; exact Hx|].
  destruct Hor as [Hin|[Hin|Elr]].
  - eapply Spec.base_decide_sound.pv_ax; [|intros ? ? []|exact Hl|exact Hr'].
    unfold Spec.sigma_pointwise.with_lits.
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
         Spec.base_collage.col_to_kb].
    apply in_map_iff.
    exists (Spec.base_collage.inst_eq_to_col (En:=En2) (Spec.base_instance.Build_inst_eq l r)).
    split; [reflexivity|]. unfold Spec.base_collage.inst_collage.
    cbn [Spec.base_collage.col_eqs].
    apply in_or_app. right. apply in_map. exact Hin.
  - apply Spec.base_decide_sound.pv_symm.
    eapply Spec.base_decide_sound.pv_ax; [|intros ? ? []|exact Hr'|exact Hl].
    unfold Spec.sigma_pointwise.with_lits.
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
         Spec.base_collage.col_to_kb].
    apply in_map_iff.
    exists (Spec.base_collage.inst_eq_to_col (En:=En2) (Spec.base_instance.Build_inst_eq r l)).
    split; [reflexivity|]. unfold Spec.base_collage.inst_collage.
    cbn [Spec.base_collage.col_eqs].
    apply in_or_app. right. apply in_map. exact Hin.
  - subst r. eapply Spec.base_decide_sound.pv_refl; [intros ? ? []|exact Hl].
Qed.

(* ------------------------------------------------------------------ *)
(* esr_fwd_bwd_provable                                                *)
(* ------------------------------------------------------------------ *)

Section TcOk.
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.

  Lemma asm_tc_gens (gs : list (Gen1 * En)) :
    (forall g, In g (map fst gs) -> exists v w,
       Spec.base_transform.tf_gen_img Gen1_eq_dec t g = Some v /\
       Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u v = inl w) ->
    exists l, Spec.base_transform_id_comp.tc_gens Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec
                t u gs = inl l.
  Proof.
    induction gs as [|[g e] gs IH]; intro H; cbn [Spec.base_transform_id_comp.tc_gens].
    - eexists; reflexivity.
    - destruct (H g (or_introl eq_refl)) as (v & w & Hv & Hw). rewrite Hv, Hw.
      destruct (IH (fun g0 Hg0 => H g0 (or_intror Hg0))) as [l Hl]. rewrite Hl.
      eexists; reflexivity.
  Qed.

  Lemma asm_tc_sks (ss : list (Sk1 * Ty)) :
    (forall y, In y (map fst ss) -> exists v w,
       Spec.base_transform.tf_sk_img Sk1_eq_dec t y = Some v /\
       Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u v = inl w) ->
    exists l, Spec.base_transform_id_comp.tc_sks Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                t u ss = inl l.
  Proof.
    induction ss as [|[y e] ss IH]; intro H; cbn [Spec.base_transform_id_comp.tc_sks].
    - eexists; reflexivity.
    - destruct (H y (or_introl eq_refl)) as (v & w & Hv & Hw). rewrite Hv, Hw.
      destruct (IH (fun g0 Hg0 => H g0 (or_intror Hg0))) as [l Hl]. rewrite Hl.
      eexists; reflexivity.
  Qed.
End TcOk.

Lemma asm_existsb_in {K Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * Y)) k :
  In k (map fst l) ->
  existsb (fun p : K * Y => if dec k (fst p) then true else false) l = true.
Proof.
  intro H. apply existsb_exists. apply in_map_iff in H as [[k' y] [Hk Hy]].
  cbn in Hk. subst k'. exists (k, y). split; [exact Hy|].
  cbn [fst]. destruct (dec k k) as [_|n]; [reflexivity|contradiction].
Qed.

Lemma esr_fwd_bwd_provable_from_steps :
  step_bwd_apply_id -> step_sorted_closed -> step_fwd_img_names ->
  step_fwd_img_provable -> esr_fwd_bwd_provable.
Proof.
  intros Sid Ssc Snm Spr.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F PE_eq_dec.
  cbn zeta. intros Hs Hr Hsr He1 He2 Hso Hf.
  set (P1 := Spec.eval_trans.eval_inst_pres Q o1 e1) in *.
  set (P2 := Spec.eval_trans.eval_inst_pres Q o2 e2) in *.
  pose proof (Ssc V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 Hso) as Hc.
  pose proof (Snm V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 F Hs Hr Hsr He1 He2 Hc Hf) as HN.
  pose proof (Spr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 F Hs Hr Hsr He1 He2 Hc Hso Hf) as HP.
  cbv zeta in HN, HP.
  pose proof (Sid V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec P2 P1) as Hid.
  destruct (Proofs.eval_simp_raw_iso_core.esr_fwd_builds_proof V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 Hs Hr Hsr He1 He2) as (F' & Hf' & HG).
  assert (Hf0 := Hf). unfold P1, P2 in Hf0. rewrite Hf0 in Hf'. injection Hf' as <-.
  destruct (Proofs.eval_simp_raw_iso_core.run_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q R o1 o2 Hr Hsr) as (_ & _ & Hens).
  assert (Hgens : Spec.base_instance.inst_gens P1 = Spec.base_instance.inst_gens P2).
  { subst P1 P2. cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_gens].
    unfold Spec.eval_trans.eval_inst_gens. rewrite Hens. reflexivity. }
  destruct (asm_fwd_shape _ _ _ _ _ _ Hf) as (ss & Hss & HF).
  (* each generator: F sends it to itself, esr_bwd keeps it *)
  assert (HGB : forall g, In g (map fst (Spec.base_instance.inst_gens P1)) ->
     Spec.base_transform.tf_gen_img
       (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) F g
       = Some (Spec.base_term.t_gen g) /\
     Spec.base_transform.tf_apply
       (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
       (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
       (esr_bwd P2 P1) (Spec.base_term.t_gen g) = inl (Spec.base_term.t_gen g)).
  { intros g Hg. split.
    - apply in_map_iff in Hg as [[g' en] [Hk Hgi]]. cbn in Hk. subst g'.
      exact (HG g en Hgi).
    - apply Hid. cbn [esr_names_ok]. unfold esr_has_gen. rewrite <- Hgens.
      apply asm_existsb_in. exact Hg. }
  (* each null: F's image exists, names only P2's names, esr_bwd keeps it *)
  assert (HKB : forall y, In y (map fst (Spec.base_instance.inst_sks P1)) ->
     exists v, Spec.base_transform.tf_sk_img
       (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) F y = Some v /\
     Spec.base_transform.tf_apply
       (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
       (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
       (esr_bwd P2 P1) v = inl v).
  { intros y Hy.
    destruct (@Proofs.eval_simp_raw_iso_core.has_key_lookup _ unit _
        (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) ss y
        (Proofs.eval_simp_raw_iso_core.images_has V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk
           Obj Att1_eq_dec Sk_eq_dec R _ ss y Hss Hy)) as [v Hv].
    assert (Hv' : Spec.base_transform.tf_sk_img
       (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) F y = Some v)
      by (rewrite HF; exact Hv).
    exists v. split; [exact Hv'|]. apply Hid. exact (HN y v Hv'). }
  assert (Hmid : Spec.base_transform.tf_dst F = Spec.base_transform.tf_src (esr_bwd P2 P1))
    by (rewrite HF; reflexivity).
  assert (Hsrc : Spec.base_transform.tf_src F = P1) by (rewrite HF; reflexivity).
  assert (Hcomp : exists C,
    Spec.base_transform_id_comp.tf_comp
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
      PE_eq_dec F (esr_bwd P2 P1) = inl C).
  { unfold Spec.base_transform_id_comp.tf_comp.
    destruct (PE_eq_dec _ _) as [_|n]; [|contradiction].
    rewrite Hsrc.
    destruct (asm_tc_gens _ _ _ _ _ _ _ _ _ _ _ _ _
                (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) F (esr_bwd P2 P1)
                (Spec.base_instance.inst_gens P1)) as [gs Hgs].
    { intros g Hg. destruct (HGB g Hg) as [H1 H2]. eexists _, _. split; [exact H1|exact H2]. }
    rewrite Hgs.
    destruct (asm_tc_sks _ _ _ _ _ _ _ _ _ _ _ _ _
                (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) F (esr_bwd P2 P1)
                (Spec.base_instance.inst_sks P1)) as [ks Hks].
    { intros y Hy. destruct (HKB y Hy) as (v & H1 & H2). eexists _, _. split; [exact H1|exact H2]. }
    rewrite Hks. eexists; reflexivity. }
  destruct Hcomp as [C HC]. exists C. split; [exact HC|].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ HC) as (HCs & HCd & HCg & HCk).
  rewrite Hsrc in HCs, HCg, HCk.
  split; [exact HCs|]. split; [rewrite HCd; reflexivity|]. split.
  - intros r en Hr'.
    destruct (HCg r (ex_intro _ en Hr')) as (v & w & Hv & Hw & HCw).
    assert (Hrm : In r (map fst (Spec.base_instance.inst_gens P1)))
      by (apply in_map_iff; exists (r, en); split; [reflexivity|exact Hr']).
    destruct (HGB r Hrm) as [H1 H2].
    rewrite H1 in Hv. injection Hv as <-. rewrite H2 in Hw. injection Hw as <-.
    exact HCw.
  - intros y ty Hy.
    destruct (HCk y (ex_intro _ ty Hy)) as (v & w & Hv & Hw & HCw).
    assert (Hym : In y (map fst (Spec.base_instance.inst_sks P1)))
      by (apply in_map_iff; exists (y, ty); split; [reflexivity|exact Hy]).
    destruct (HKB y Hym) as (v' & H1 & H2).
    rewrite H1 in Hv. injection Hv as <-. rewrite H2 in Hw. injection Hw as <-.
    exists v'. split; [exact HCw|]. exact (HP y ty v' Hy H1).
Qed.

(* ------------------------------------------------------------------ *)
(* The whole piece.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma eval_simp_raw_iso_from_steps :
  step_fks_related -> step_fk_targets_inl ->
  step_bwd_apply_id -> step_P2_closed -> step_bwd_provable ->
  step_sorted_closed -> step_fwd_img_names -> step_fwd_img_provable ->
  step_fwd_images -> step_fwd_sorts ->
  eval_simp_raw_iso.
Proof.
  intros S1 S2 S3 S4 S5 S6 S7 S8 S9 S10.
  split; [exact Proofs.eval_simp_raw_iso_core.esr_same_rows_proof|].
  split; [exact (esr_same_fks_from_steps S1 S2)|].
  split; [exact Proofs.eval_simp_raw_iso_core.esr_fwd_builds_proof|].
  split; [exact Proofs.eval_simp_raw_iso_core.esr_bwd_fwd_id_proof|].
  split; [exact (esr_fwd_bwd_provable_from_steps S3 S6 S7 S8)|].
  split; [exact (esr_fwd_respects_from_steps S9 S10)|].
  exact (esr_bwd_respects_from_steps S3 S4 S5).
Qed.
