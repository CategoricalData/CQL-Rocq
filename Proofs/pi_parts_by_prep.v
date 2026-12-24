(* Proofs for piece pi-parts-by-prep. Statements: Spec/pi_parts_by_prep.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_inst Spec.pi_parts_by_prep Spec.base_schema Spec.base_mapping.
Set Warnings "-register-all".

Section Agree.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 Gen2 Sk2 Cls2 : Type}.

(* Run r1 finishes only if r2 finishes with the same answer. *)
Definition agree {A : Type}
  (r1 : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 A)
  (r2 : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 A) : Prop :=
  forall a, r1 = pi_ok a -> r2 = pi_ok a.

Lemma agree_bind {A B : Type}
  (r1 : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 A)
  (r2 : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 A)
  (f1 : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 B)
  (f2 : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 B) :
  agree r1 r2 -> (forall a, agree (f1 a) (f2 a)) ->
  agree (@Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 A B r1 f1)
         (@Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 A B r2 f2).
Proof.
  intros H Hf b. unfold Spec.pi_inst.pi_bind.
  destruct r1 as [a|w]; [|discriminate].
  intro Hb. rewrite (H a eq_refl). exact (Hf a b Hb).
Qed.

Lemma agree_map {A B : Type}
  (f1 : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 B)
  (f2 : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 B)
  (l : list A) :
  (forall a, agree (f1 a) (f2 a)) ->
  agree (@Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 A B f1 l)
         (@Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2 A B f2 l).
Proof.
  intro Hf. induction l as [|a l IH]; intros bs Hb.
  - cbn [Spec.pi_inst.pi_map] in *. injection Hb as <-. reflexivity.
  - cbn [Spec.pi_inst.pi_map] in *.
    destruct (f1 a) as [b|w] eqn:E1; [|discriminate].
    destruct (@Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 A B f1 l) as [bs'|w] eqn:E2; [|discriminate].
    rewrite (Hf a b E1), (IH bs' eq_refl). injection Hb as <-. reflexivity.
Qed.

Lemma agree_ask Ty_eq_dec En1_eq_dec t q g ty ts :
  agree (Spec.pi_inst.pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1
           Ty_eq_dec En1_eq_dec t q g ty ts)
        (Spec.pi_inst.pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2
           Ty_eq_dec En1_eq_dec t q g ty ts).
Proof.
  induction ts as [|[s so] ts IH]; intros r H; cbn [Spec.pi_inst.pi_fix_ask] in *.
  - injection H as <-. reflexivity.
  - destruct (Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty)); [|exact (IH r H)].
    destruct (q [] (Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s); [injection H as <-; reflexivity | exact (IH r H) | discriminate].
Qed.

Lemma agree_search Vd Td Sd E1d F1d A1d A2d Od t q D g ty n l :
  agree (Spec.pi_inst.pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1
           Vd Td Sd E1d F1d A1d A2d Od t q D g ty n l)
        (Spec.pi_inst.pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2
           Vd Td Sd E1d F1d A1d A2d Od t q D g ty n l).
Proof.
  revert l. induction n as [|n IH]; intros l r H; cbn [Spec.pi_inst.pi_fix_search] in *.
  - injection H as <-. reflexivity.
  - revert r H. apply agree_bind.
    + apply agree_ask.
    + intro a. destruct a as [s|].
      * intros r H. injection H as <-. reflexivity.
      * apply IH.
Qed.

Lemma agree_plan Vd Td Sd E1d F1d A1d A2d Od t q size D :
  agree (Spec.pi_inst.pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1
           Vd Td Sd E1d F1d A1d A2d Od t q size D)
        (Spec.pi_inst.pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2
           Vd Td Sd E1d F1d A1d A2d Od t q size D).
Proof.
  unfold Spec.pi_inst.pi_plan. apply agree_map. intro p.
  apply agree_bind.
  - apply agree_search.
  - intros a r H. injection H as <-. reflexivity.
Qed.
End Agree.

Lemma agree_prep {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1 Gen2 Sk2 Cls2 : Type}
    Vd Td Sd E1d F1d A1d E2d F2d A2d Od dY fuel size M t :
  agree (Gen1 := Gen1) (Sk1 := Sk1) (Cls1 := Cls1) (Gen2 := Gen2) (Sk2 := Sk2) (Cls2 := Cls2)
    (Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Cls1
       Vd Td Sd E1d F1d A1d E2d F2d A2d Od dY fuel size M t)
    (Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Cls2
       Vd Td Sd E1d F1d A1d E2d F2d A2d Od dY fuel size M t).
Proof.
  intros a. unfold Spec.pi_inst.pi_prep. cbv zeta.
  match goal with
  | |- context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|intro H; discriminate H].
  match goal with
  | |- context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|intro H; discriminate H].
  match goal with
  | |- context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO|w] eqn:E3
  end; [|intro H; discriminate H].
  revert a. apply agree_bind.
  - apply agree_plan.
  - intros pl r H. injection H as <-. reflexivity.
Qed.

Lemma pib_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
  @Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B r f = pi_ok b ->
  exists a, r = pi_ok a /\ f a = pi_ok b.
Proof.
  unfold Spec.pi_inst.pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

Lemma pi_map_forall2 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (l : list A) (bs : list B) :
  @Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B f l = pi_ok bs ->
  Forall2 (fun a b => f a = pi_ok b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H; cbn [Spec.pi_inst.pi_map] in H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|w] eqn:Fa; [|discriminate H].
    destruct (@Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B f l)
      as [bs'|w'] eqn:Fl; [|discriminate H].
    injection H as <-. constructor; [exact Fa | exact (IH bs' eq_refl)].
Qed.

Lemma forall2_comp {A B C : Type} (R : A -> B -> Prop) (S : B -> C -> Prop)
  (T : A -> C -> Prop) (l1 : list A) (l2 : list B) (l3 : list C) :
  (forall a b c, R a b -> S b c -> T a c) ->
  Forall2 R l1 l2 -> Forall2 S l2 l3 -> Forall2 T l1 l3.
Proof.
  intros H H1. revert l3. induction H1 as [|a b l1 l2 Hr _ IH]; intros l3 H2.
  - inversion H2; constructor.
  - inversion H2 as [|b' c l2' l3' Hs H3]; subst. constructor; [exact (H _ _ _ Hr Hs) | exact (IH _ H3)].
Qed.

Lemma forall2_in_r {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall b, In b m -> exists a, In a l /\ R a b.
Proof.
  intro H. induction H as [|a b l m Hr _ IH]; intros b0 Hb; [destruct Hb|].
  destruct Hb as [<-|Hb].
  - exists a. split; [left; reflexivity | exact Hr].
  - destruct (IH b0 Hb) as (a0 & Ha & Hr0). exists a0. split; [right; exact Ha | exact Hr0].
Qed.

Theorem pi_parts_by_prep_tables_proof : Spec.pi_parts_by_prep.pi_parts_by_prep_tables.
Proof.
  unfold Spec.pi_parts_by_prep.pi_parts_by_prep_tables.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o H.
  unfold Spec.pi_inst.pi_of_tables in H.
  destruct (pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
  destruct (pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts].
  apply pi_map_forall2 in Hpres. apply pi_map_forall2 in Hparts.
  (* what each step says *)
  assert (Hr : forall t tp,
    @Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls _ _ (Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t) (fun pr => pi_ok (t, pr)) = pi_ok tp ->
    exists pr, tp = (t, pr) /\ Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = pi_ok pr).
  { intros t tp Hb. destruct (pib_inv _ _ _ Hb) as (pr & Hp & Hq). cbv beta in Hq.
    injection Hq as <-. exists pr. split; [reflexivity | exact Hp]. }
  assert (Hs : forall tp P,
    Spec.pi_inst.pi_part_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec IP IT
      (dI fuel (Spec.pi_inst.pi_dec_collage IP js))
      (match ovs with Some vs => vs | None => [] end) tp = pi_ok P ->
    exists es, P = Spec.pi_inst.mk_pi_part (fst tp) (fst (snd tp)) (fst (snd (snd tp)))
                     (snd (snd (snd tp))) es).
  { intros tp P Hb. unfold Spec.pi_inst.pi_part_of in Hb. cbv zeta beta in Hb.
    destruct (pib_inv _ _ _ Hb) as (ncs & _ & Hn). cbv beta zeta in Hn.
    destruct (pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
    injection He as <-. exists es. reflexivity. }
  split.
  - unfold Spec.pi_parts_by_prep.pi_parts_fixed.
    refine (forall2_comp _ _ _ _ _ _ _ Hpres Hparts).
    intros t tp P Rt St.
    destruct (Hr _ _ Rt) as (pr & -> & Hp).
    destruct (Hs _ _ St) as (es & ->).
    destruct pr as [x [y z]]. cbn [fst snd Spec.pi_inst.pp_en Spec.pi_inst.pp_ytab
      Spec.pi_inst.pp_delta Spec.pi_inst.pp_plan] in *.
    split; [reflexivity | exact Hp].
  - intros P P' HP HP' Heq.
    destruct (forall2_in_r _ _ _ Hparts _ HP) as (tp & Htp & Sp).
    destruct (forall2_in_r _ _ _ Hparts _ HP') as (tp' & Htp' & Sp').
    destruct (forall2_in_r _ _ _ Hpres _ Htp) as (t & _ & Rt).
    destruct (forall2_in_r _ _ _ Hpres _ Htp') as (t' & _ & Rt').
    destruct (Hr _ _ Rt) as (pr & -> & Hp).
    destruct (Hr _ _ Rt') as (pr' & -> & Hp').
    destruct (Hs _ _ Sp) as (es & HeqP).
    destruct (Hs _ _ Sp') as (es' & HeqP').
    rewrite HeqP, HeqP' in Heq. cbn [Spec.pi_inst.pp_en fst] in Heq. subst t'.
    rewrite Hp in Hp'. injection Hp' as <-.
    rewrite Sp in Sp'. injection Sp' as <-. reflexivity.
Qed.

Theorem pi_parts_by_prep_proof : Spec.pi_parts_by_prep.pi_parts_by_prep.
Proof.
  unfold Spec.pi_parts_by_prep.pi_parts_by_prep.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o H.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta in H. exact (pi_parts_by_prep_tables_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dI dY fuel size M IP IT o H).
  - cbn in H. discriminate H.
Qed.

Theorem pi_parts_same_prep_proof : Spec.pi_parts_by_prep.pi_parts_same_prep.
Proof.
  unfold Spec.pi_parts_by_prep.pi_parts_same_prep, Spec.pi_parts_by_prep.pi_parts_fixed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Gen1 Sk1 Cls1 Gen2 Sk2 Cls2
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M parts1 parts2 P1 P2 F1 F2 I1 I2 Heq.
  destruct (forall2_in_r _ _ _ F1 _ I1) as (t1 & _ & E1 & Pr1).
  destruct (forall2_in_r _ _ _ F2 _ I2) as (t2 & _ & E2 & Pr2).
  assert (Ht : t1 = t2) by (rewrite <- E1, <- E2; exact Heq). rewrite <- Ht in Pr2.
  pose proof (agree_prep (Gen1 := Gen1) (Sk1 := Sk1) (Cls1 := Cls1) (Gen2 := Gen2)
    (Sk2 := Sk2) (Cls2 := Cls2) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t1 _ Pr1) as A.
  rewrite A in Pr2. injection Pr2 as H1 H2 H3.
  split; [exact H1 | split; [exact H2 | exact H3]].
Qed.
