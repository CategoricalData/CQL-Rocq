(* Proofs for piece pi-choices-complete. Statement: Spec/pi_choices_complete.v. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.pi_choices_complete Spec.pi_inst.
From CqlCoq Require Proofs.pi_inst.
Set Warnings "-register-all".

#[local] Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
#[local] Arguments Spec.pi_inst.pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

Lemma pi_choices_lists_all_proof : Spec.pi_choices_complete.pi_choices_lists_all.
Proof.
  intros V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs.
  induction gs as [|[r0 e0] gs IH]; intros a H.
  - inversion H; subst. cbn. left. reflexivity.
  - inversion H as [|[r' i] [r'' e''] a' gs' [Hr Hi] Hrest]; subst.
    cbn in Hr, Hi. subst r'.
    cbn [Spec.pi_inst.pi_choices].
    apply in_flat_map. exists i. split; [exact Hi|].
    apply in_map_iff. exists a'. split; [reflexivity|]. apply IH. exact Hrest.
Qed.

Lemma pi_choices_lists_all_fn_proof : Spec.pi_choices_complete.pi_choices_lists_all_fn.
Proof.
  intros V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs f H.
  apply pi_choices_lists_all_proof.
  induction gs as [|[r0 e0] gs IH].
  - constructor.
  - cbn [map]. constructor.
    + cbn. split; [reflexivity|]. apply (H r0 e0). left. reflexivity.
    + apply IH. intros r en Hin. apply (H r en). right. exact Hin.
Qed.

Lemma pi_number_in {A : Type} (l : list A) (n i : nat) (v : A) :
  nth_error l i = Some v ->
  In (n + i, v) (Spec.pi_inst.pi_number n l).
Proof.
  revert n i. induction l as [|a l IH]; intros n i H.
  - destruct i; discriminate H.
  - cbn [Spec.pi_inst.pi_number]. destruct i as [|i].
    + cbn in H. injection H as <-. left. rewrite Nat.add_0_r. reflexivity.
    + right. cbn in H. specialize (IH (S n) i H).
      replace (n + S i) with (S n + i) by lia. exact IH.
Qed.

Lemma null_choices_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}) t D vs fs ncs :
  Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Ty_eq_dec Att2_eq_dec t D vs fs = pi_ok ncs ->
  forall c : list (Spec.base_talg.talg_gen Empty_set Att2 *
                   (nat * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    map fst c = fs ->
    (forall g i v, In (g, (i, v)) c ->
       exists ty l, Spec.base_saturate.key_lookup
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                      (Spec.base_instance.inst_sks D) = Some ty /\
                    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l /\
                    nth_error l i = Some v) ->
    In c ncs.
Proof.
  revert ncs. induction fs as [|g fs IH]; intros ncs H c Hc Hv.
  - cbn in H. injection H as <-. destruct c; [left; reflexivity | discriminate Hc].
  - cbn [Spec.pi_inst.pi_null_choices] in H.
    destruct c as [|[g' [i v]] c']; [discriminate Hc|].
    cbn in Hc. injection Hc as <- Hc'.
    destruct (Hv _ i v (or_introl eq_refl)) as (ty & l & Hty & Hl & Hn).
    rewrite Hty in H.
    unfold Spec.pi_inst.pi_vals_get in H. rewrite Hl in H. cbn [pi_bind] in H.
    destruct (Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Ty_eq_dec Att2_eq_dec t D vs fs) as [rest|w] eqn:Hr; [|discriminate H].
    cbn [pi_bind] in H. injection H as <-.
    apply in_flat_map. exists (i, v). split.
    + pose proof (pi_number_in l 0 i v Hn) as P. cbn in P. exact P.
    + apply in_map_iff. exists c'. split; [reflexivity|].
      refine (IH rest eq_refl c' Hc' _).
      intros g0 i0 v0 H0. apply Hv. right. exact H0.
Qed.

Lemma pi_null_choices_lists_all_proof : Spec.pi_choices_complete.pi_null_choices_lists_all.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P HS HI HP.
  unfold Spec.pi_inst.pi_inst in HI. rewrite HS in HI.
  unfold Spec.pi_inst.pi_of_tables in HI.
  destruct (Proofs.pi_inst.pib_inv _ _ _ HI) as (pres & Hpres & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [po_parts po_declared po_values] in *.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
  destruct tp as [t0 [YT [DO pl]]].
  unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
  injection H8 as <-.
  cbn [pp_delta pp_en pp_elems pp_plan].
  cbv zeta.
  exists ncs. repeat split.
  - exact Hncs.
  - exact Hes.
  - exact (null_choices_all _ _ _ _ _ _ _ _ _ _ _ _ _ Ty_eq_dec Att2_eq_dec _ _ _ _ _ Hncs).
Qed.
