From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type Spec.delta_inst
  Spec.pi_inst Spec.pi_trans.
From CqlCoq Require Proofs.pi_inst.
Set Warnings "-register-all".

Section PTP.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.

  Local Abbreviation RUN := (pi_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).
  Local Abbreviation ptm := (pt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

  Lemma ptm_forall2 {A B : Type} (f : A -> RUN B) (l : list A) (bs : list B) :
    ptm f l = ptr_ok bs -> Forall2 (fun a b => f a = ptr_ok b) l bs.
  Proof.
    revert bs. induction l as [|a l IH]; intros bs H; cbn [pt_map] in H.
    - inversion H; subst. constructor.
    - destruct (f a) as [b|w] eqn:Fa; [|discriminate].
      destruct (ptm f l) as [bs'|w] eqn:Fl; [|discriminate].
      inversion H; subst. constructor; [exact Fa | apply IH; reflexivity].
  Qed.

  Local Abbreviation ptfind := (pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls En1_eq_dec Att2_eq_dec).
  Local Abbreviation ptna := (pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls Att2_eq_dec).

  Lemma pt_find_ok dp t j a want es n k :
    ptfind dp t j a want es n = ptr_ok (Some k) ->
    exists i e, k = n + i /\ nth_error es i = Some e
      /\ pt_assign_agree En1 En1_eq_dec a (pe_assign e) = true
      /\ ptna dp t j e want = ptr_ok true.
  Proof.
    revert n. induction es as [|e es IH]; intros n H; cbn [pt_find] in H.
    - discriminate.
    - destruct (pt_assign_agree En1 En1_eq_dec a (pe_assign e)) eqn:Ha.
      + unfold pt_bind in H.
        destruct (ptna dp t j e want) as [ok|w] eqn:Hn; [|discriminate].
        destruct ok.
        * inversion H; subst. exists 0, e. repeat split; try lia; try reflexivity; assumption.
        * destruct (IH (S n) H) as (i & e' & Hk & Hnth & Ha' & Hn').
          exists (S i), e'. repeat split; [lia | exact Hnth | exact Ha' | exact Hn'].
      + destruct (IH (S n) H) as (i & e' & Hk & Hnth & Ha' & Hn').
        exists (S i), e'. repeat split; [lia | exact Hnth | exact Ha' | exact Hn'].
  Qed.

  Lemma pt_nulls_agree_ok dp t j beta want :
    ptna dp t j beta want = ptr_ok true ->
    forall g v, In (g, v) want ->
      exists w, tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf beta) g = Some w
        /\ ask dp [] v w = d_equal.
  Proof.
    induction want as [|[g0 v0] want IH]; intros H g v Hin; cbn [pt_nulls_agree] in H.
    - destruct Hin.
    - destruct (tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf beta) g0) as [w|] eqn:Hw;
        [|discriminate].
      destruct (ask dp [] v0 w) as [| |why] eqn:Hask; try discriminate.
      destruct Hin as [Hin|Hin].
      + inversion Hin; subst. exists w. split; assumption.
      + apply IH; assumption.
  Qed.

  Lemma pt_assign_agree_ok a b :
    pt_assign_agree En1 En1_eq_dec a b = true ->
    length a = length b /\
    forall p, In p a -> key_lookup (pi_row_eq_dec En1_eq_dec) (fst p) b = Some (snd p).
  Proof.
    unfold pt_assign_agree. intro H.
    apply Bool.andb_true_iff in H. destruct H as [H1 H2].
    split; [apply Nat.eqb_eq; exact H1|].
    rewrite forallb_forall in H2. intros p Hp. specialize (H2 p Hp).
    destruct (key_lookup (pi_row_eq_dec En1_eq_dec) (fst p) b) as [i|]; [|discriminate].
    apply Nat.eqb_eq in H2. rewrite H2. reflexivity.
  Qed.

  Lemma pt_gen_rows_ok IT2 h t j alpha a :
    pt_gen_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec IT2 h t j alpha = ptr_ok a ->
    Forall2 (fun p q => exists u v x,
        tf_gen_img (pi_row_eq_dec En1_eq_dec) (pe_tf alpha) (fst p) = Some u
        /\ tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
        /\ talg_nf Fk1_eq_dec Gen2_eq_dec IT2 v = Some x
        /\ q = (fst p, x)) (pe_assign alpha) a.
  Proof.
    unfold pt_gen_rows. intro H. apply ptm_forall2 in H.
    eapply Forall2_impl; [|exact H]. cbv beta. intros p q Hpq.
    destruct (tf_gen_img (pi_row_eq_dec En1_eq_dec) (pe_tf alpha) (fst p)) as [u|] eqn:Hu;
      [|discriminate].
    unfold pt_bind, pi_trans_value in Hpq.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h u) as [v|m] eqn:Hv; [|discriminate].
    destruct (talg_nf Fk1_eq_dec Gen2_eq_dec IT2 v) as [x|] eqn:Hx; [|discriminate].
    inversion Hpq; subst. exists u, v, x. repeat split; assumption.
  Qed.

  Lemma pt_null_imgs_ok P2 h t j alpha want :
    pt_null_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec P2 h t j alpha = ptr_ok want ->
    Forall2 (fun g gv => exists u v,
        tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf alpha) g = Some u
        /\ tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
        /\ gv = (g, v)) (pt_free P2) want.
  Proof.
    unfold pt_null_imgs. intro H. apply ptm_forall2 in H.
    eapply Forall2_impl; [|exact H]. cbv beta. intros g gv Hg.
    destruct (tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf alpha) g) as [u|] eqn:Hu;
      [|discriminate].
    unfold pt_bind, pi_trans_value in Hg.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h u) as [v|m] eqn:Hv; [|discriminate].
    inversion Hg; subst. exists u, v. repeat split; assumption.
  Qed.

End PTP.

(* ------------------------------------------------------------------ *)
(* Generic list facts.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma pi_number_in {A : Type} (l : list A) (n i : nat) (a : A) :
  In (i, a) (pi_number n l) -> n <= i /\ nth_error l (i - n) = Some a.
Proof.
  revert n. induction l as [|x l IH]; intros n H; cbn [pi_number] in H.
  - destruct H.
  - destruct H as [H|H].
    + inversion H; subst. split; [lia|]. replace (i - i) with 0 by lia. reflexivity.
    + destruct (IH (S n) H) as [H1 H2]. split; [lia|].
      replace (i - n) with (S (i - S n)) by lia. exact H2.
Qed.

Lemma forall2_in_r {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) :
  Forall2 R l l' -> forall y, In y l' -> exists x, In x l /\ R x y.
Proof.
  intro H. induction H as [|x y l l' Hxy _ IH]; intros z Hz.
  - destruct Hz.
  - destruct Hz as [<-|Hz].
    + exists x. split; [left; reflexivity | exact Hxy].
    + destruct (IH z Hz) as (x' & Hx' & Hr). exists x'. split; [right; exact Hx' | exact Hr].
Qed.

Lemma forall2_map_concat {A B C : Type} (R : A -> list B -> Prop) (k : B -> C) (g : A -> list C)
    (l : list A) (ls : list (list B)) :
  Forall2 R l ls -> (forall x y, R x y -> map k y = g x) ->
  map k (concat ls) = flat_map g l.
Proof.
  intros H Hg. induction H as [|x y l ls Hxy _ IH]; cbn [concat flat_map].
  - reflexivity.
  - rewrite map_app, IH, (Hg x y Hxy). reflexivity.
Qed.

Section Main.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation RUN := (pi_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).
  Local Abbreviation ptrow := (pt_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    En1_eq_dec Fk1_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation ptgr := (pt_gen_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    En1_eq_dec Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation ptni := (pt_null_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec).
  Local Abbreviation ptna := (pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls Att2_eq_dec).
  Local Abbreviation ptfind := (pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls En1_eq_dec Att2_eq_dec).

  Lemma ptb_inv {A B : Type} (r : RUN A) (f : A -> RUN B) (b : B) :
    pt_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls r f = ptr_ok b ->
    exists a, r = ptr_ok a /\ f a = ptr_ok b.
  Proof.
    unfold pt_bind. destruct r as [a|w]; [|discriminate].
    intro H. exists a. split; [reflexivity | exact H].
  Qed.

  Lemma pt_row_ok dp IT2 h P2 t j alpha j' :
    ptrow dp IT2 h P2 t j alpha = ptr_ok j' ->
    exists a want e,
      ptgr IT2 h t j alpha = ptr_ok a /\ ptni P2 h t j alpha = ptr_ok want
      /\ j' < length (pp_elems P2) /\ nth_error (pp_elems P2) j' = Some e
      /\ pt_assign_agree En1 En1_eq_dec a (pe_assign e) = true
      /\ pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
           Att2_eq_dec dp t j e want = ptr_ok true.
  Proof.
    unfold pt_row. intro H.
    destruct (ptb_inv _ _ _ H) as (a & Ha & H1). cbv beta in H1.
    destruct (ptb_inv _ _ _ H1) as (want & Hw & H2). cbv beta in H2.
    destruct (ptb_inv _ _ _ H2) as (o & Ho & H3). cbv beta in H3.
    destruct o as [k|]; [|discriminate].
    inversion H3; subst j'.
    edestruct pt_find_ok as (i & e & Hk & Hnth & Hag & Hna); [exact Ho|].
    simpl in Hk. subst k.
    exists a, want, e. repeat split; try assumption.
    apply nth_error_Some. rewrite Hnth. discriminate.
  Qed.

  Local Abbreviation pinst1 := (pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec).
  Local Abbreviation pinst2 := (pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).

  (* Two parts of one answer with the same entity are equal. *)
  Lemma parts_unique dI dY fuel size M IP PO :
    pinst1 dI dY fuel size M IP = pi_ok PO ->
    forall P P', In P (po_parts PO) -> In P' (po_parts PO) -> pp_en P = pp_en P' -> P = P'.
  Proof.
    intro H. unfold pi_inst in H.
    destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen1_eq_dec dI fuel IP) as [IT|w] eqn:HS;
      [|discriminate H].
    cbn zeta in H. unfold pi_of_tables in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst PO. cbn [po_parts].
    intros P P' HP HP' Hen.
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hf).
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P' HP') as (tp' & Htp' & Hf').
    assert (E1 : pp_en P = fst tp).
    { unfold pi_part_of in Hf; cbv zeta beta in Hf.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hf) as (ncs & _ & Hn). cbv beta zeta in Hn.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
      injection He as <-. reflexivity. }
    assert (E2 : pp_en P' = fst tp').
    { unfold pi_part_of in Hf'; cbv zeta beta in Hf'.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hf') as (ncs & _ & Hn). cbv beta zeta in Hn.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
      injection He as <-. reflexivity. }
    assert (Etp : tp = tp').
    { destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t & _ & Ht). cbv beta in Ht.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Ht) as (pr & Hpr & Htt). cbv beta in Htt.
      injection Htt as Htt.
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp' Htp') as (t' & _ & Ht'). cbv beta in Ht'.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Ht') as (pr' & Hpr' & Htt'). cbv beta in Htt'.
      injection Htt' as Htt'.
      subst tp tp'. cbn in E1, E2. 
      assert (Hq : t = t') by (rewrite <- E1, <- E2; exact Hen).
      rewrite <- Hq in Hpr'. rewrite Hpr in Hpr'. injection Hpr' as <-. rewrite Hq. reflexivity. }
    subst tp'. rewrite Hf in Hf'. injection Hf' as Hf'. exact Hf'.
  Qed.

  Local Abbreviation ofouts := (pi_trans_of_outs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    En1_eq_dec Fk1_eq_dec En2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).

  Lemma pi_trans_inv
      (dI1 : decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj (collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj (collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      fuel size M h o :
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    exists PO1 IT2 PO2,
      pinst1 dI1 dY fuel size M (tf_src h) = pi_ok PO1
      /\ saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec dI2 fuel (tf_dst h) = run_ok IT2
      /\ pinst2 dI2 dY fuel size M (tf_dst h) = pi_ok PO2
      /\ ofouts (dI2 fuel (pi_dec_collage (tf_dst h) (po_declared PO2))) IT2 h PO1 PO2 = ptr_ok o.
  Proof.
    unfold pi_trans. cbv zeta. intro H.
    destruct (pinst1 dI1 dY fuel size M (tf_src h)) as [PO1|w] eqn:E1; [|discriminate].
    destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec dI2 fuel (tf_dst h)) as [IT2|w] eqn:E2;
      [|discriminate].
    destruct (pinst2 dI2 dY fuel size M (tf_dst h)) as [PO2|w] eqn:E3.
    - pose proof E3 as E3'. unfold pi_inst in E3. rewrite E2 in E3. rewrite E3 in H.
      exists PO1, IT2, PO2. repeat split; assumption.
    - unfold pi_inst in E3. rewrite E2 in E3. rewrite E3 in H. discriminate.
  Qed.

  Lemma forall2_map_eq {A B C : Type} (S : A -> B -> Prop) (f : A -> C) (k : B -> C)
      (l : list A) (y : list B) :
    Forall2 S l y -> (forall a b, S a b -> k b = f a) -> map k y = map f l.
  Proof.
    intros H Hk. induction H as [|a b l y Hab _ IH]; cbn [map].
    - reflexivity.
    - rewrite IH, (Hk a b Hab). reflexivity.
  Qed.

  Lemma of_outs_facts dp IT2 h PO1 PO2 o :
    ofouts dp IT2 h PO1 PO2 = ptr_ok o ->
    pto_src o = PO1 /\ pto_dst o = PO2
    /\ map fst (pto_map o)
       = flat_map (fun P => map (fun ja => (pp_en P, fst ja))
                                (pi_number 0 (pp_elems P))) (po_parts PO1)
    /\ forall t j t' j', In ((t, j), (t', j')) (pto_map o) ->
         t' = t /\ exists P1 P2 alpha, In P1 (po_parts PO1) /\ pp_en P1 = t
           /\ key_lookup En2_eq_dec t
                (map (fun q => (pp_en q, q)) (po_parts PO2)) = Some P2
           /\ nth_error (pp_elems P1) j = Some alpha
           /\ ptrow dp IT2 h P2 t j alpha = ptr_ok j'.
  Proof.
    unfold pi_trans_of_outs. intro H.
    destruct (ptb_inv _ _ _ H) as (ls & Hls & H1). cbv beta in H1.
    destruct (ptb_inv _ _ _ H1) as (vs & _ & H2). cbv beta in H2.
    injection H2 as <-. cbn [pto_src pto_dst pto_map].
    apply ptm_forall2 in Hls.
    eapply Forall2_impl with
      (R2 := fun P1 lp => exists P2,
         key_lookup En2_eq_dec (pp_en P1)
           (map (fun q => (pp_en q, q)) (po_parts PO2)) = Some P2
         /\ Forall2 (fun ja y => exists j',
              ptrow dp IT2 h P2 (pp_en P1) (fst ja) (snd ja) = ptr_ok j'
              /\ y = ((pp_en P1, fst ja), (pp_en P1, j')))
            (pi_number 0 (pp_elems P1)) lp) in Hls.
    2:{ intros P1 lp Hf. cbv beta zeta in Hf.
        destruct (key_lookup En2_eq_dec (pp_en P1)
                    (map (fun q => (pp_en q, q)) (po_parts PO2))) as [P2|] eqn:Hk;
          [|discriminate].
        exists P2. split; [reflexivity|].
        apply ptm_forall2 in Hf. eapply Forall2_impl; [|exact Hf].
        intros ja y Hy. cbv beta in Hy.
        destruct (ptb_inv _ _ _ Hy) as (j' & Hr & Hy2). cbv beta in Hy2.
        injection Hy2 as <-. exists j'. split; [exact Hr | reflexivity]. }
    split; [reflexivity|]. split; [reflexivity|]. split.
    - eapply forall2_map_concat; [exact Hls|].
      intros P1 lp (P2 & _ & Hf).
      eapply forall2_map_eq; [exact Hf|].
      intros ja y (j' & _ & ->). reflexivity.
    - intros t j t' j' Hin.
      apply in_concat in Hin. destruct Hin as (lp & Hlp & Hin).
      destruct (forall2_in_r _ _ _ Hls lp Hlp) as (P1 & HP1 & P2 & Hk & Hf).
      destruct (forall2_in_r _ _ _ Hf _ Hin) as ([jj alpha] & Hja & j'' & Hr & Heq).
      cbn [fst snd] in Hr, Heq. injection Heq as E1 E2 E3 E4. subst.
      split; [reflexivity|].
      destruct (pi_number_in _ _ _ _ Hja) as [_ Hnth]. rewrite Nat.sub_0_r in Hnth.
      exists P1, P2, alpha. repeat split; try assumption; reflexivity.
  Qed.

  Lemma kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (k : K) (l : list (K * X)) (v : X) :
    key_lookup dec k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn [key_lookup]; [discriminate|].
    destruct (dec k k') as [<-|Hne]; intro H.
    - inversion H; subst. left. reflexivity.
    - right. apply IH. exact H.
  Qed.

  Lemma forall2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) :
    Forall2 R l l' -> forall x, In x l -> exists y, In y l' /\ R x y.
  Proof.
    intro H. induction H as [|x y l l' Hxy _ IH]; intros z Hz.
    - destruct Hz.
    - destruct Hz as [<-|Hz].
      + exists y. split; [left; reflexivity | exact Hxy].
      + destruct (IH z Hz) as (y' & Hy' & Hr). exists y'. split; [right; exact Hy' | exact Hr].
  Qed.

  Lemma rows_mapped_sec
      (dI1 : decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj (collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj (collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      fuel size M h o :
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    pinst1 dI1 dY fuel size M (tf_src h) = pi_ok (pto_src o)
    /\ pinst2 dI2 dY fuel size M (tf_dst h) = pi_ok (pto_dst o)
    /\ map fst (pto_map o)
       = flat_map (fun P => map (fun ja => (pp_en P, fst ja))
                                (pi_number 0 (pp_elems P))) (po_parts (pto_src o))
    /\ (forall (t t' : En2) (j j' : nat),
          In ((t, j), (t', j')) (pto_map o) ->
          t' = t
          /\ exists P, In P (po_parts (pto_dst o))
                       /\ pp_en P = t
                       /\ j' < length (pp_elems P)).
  Proof.
    intro H.
    destruct (pi_trans_inv dI1 dI2 dY fuel size M h o H) as (PO1 & IT2 & PO2 & E1 & E2 & E3 & Eo).
    destruct (of_outs_facts _ _ _ _ _ _ Eo) as (Hs & Hd & Hmap & Hin).
    rewrite Hs, Hd. split; [exact E1|]. split; [exact E3|]. split; [exact Hmap|].
    intros t t' j j' Hi.
    destruct (Hin t j t' j' Hi) as (-> & P1 & P2 & alpha & HP1 & Hen & Hk & Hnth & Hr).
    split; [reflexivity|]. exists P2.
    apply kl_in in Hk. apply in_map_iff in Hk. destruct Hk as (q & Hq & Hq2).
    injection Hq as E4 E5. subst q.
    destruct (pt_row_ok _ _ _ _ _ _ _ _ Hr) as (a & want & e & _ & _ & Hlt & _).
    repeat split; try assumption.
  Qed.

  Lemma postcomp_sec
      (dI1 : decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj (collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj (collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      fuel size M h o IT2 P1 P2 alpha beta j j' :
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec dI2 fuel (tf_dst h) = run_ok IT2 ->
    In P1 (po_parts (pto_src o)) ->
    nth_error (pp_elems P1) j = Some alpha ->
    key_lookup En2_eq_dec (pp_en P1)
      (map (fun q => (pp_en q, q)) (po_parts (pto_dst o))) = Some P2 ->
    nth_error (pp_elems P2) j' = Some beta ->
    In ((pp_en P1, j), (pp_en P1, j')) (pto_map o) ->
    (forall r, In r (map fst (pe_assign alpha)) ->
       exists u v i,
         tf_gen_img (pi_row_eq_dec En1_eq_dec) (pe_tf alpha) r = Some u
         /\ tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
         /\ talg_nf Fk1_eq_dec Gen2_eq_dec IT2 v = Some i
         /\ key_lookup (pi_row_eq_dec En1_eq_dec) r (pe_assign beta) = Some i)
    /\ length (pe_assign beta) = length (pe_assign alpha)
    /\ (forall g, In g (pt_free P2) ->
       exists u v w,
         tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf alpha) g = Some u
         /\ tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
         /\ tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf beta) g = Some w
         /\ ask (dI2 fuel (pi_dec_collage (tf_dst h) (po_declared (pto_dst o)))) [] v w
              = d_equal).
  Proof.
    intros H Hsat HP1 Hal Hlook Hbe Hmap.
    destruct (pi_trans_inv dI1 dI2 dY fuel size M h o H) as (PO1 & IT2' & PO2 & E1 & E2 & E3 & Eo).
    rewrite E2 in Hsat. injection Hsat as <-.
    destruct (of_outs_facts _ _ _ _ _ _ Eo) as (Hs & Hd & Hmp & Hin).
    rewrite Hs in HP1. rewrite Hd in Hlook. rewrite Hd.
    destruct (Hin _ _ _ _ Hmap) as (_ & P1' & P2' & alpha' & HP1' & Hen & Hk & Hnth & Hr).
    assert (EP : P1' = P1).
    { eapply parts_unique; [exact E1 | exact HP1' | exact HP1 | exact Hen]. }
    subst P1'. rewrite Hlook in Hk. injection Hk as <-.
    rewrite Hal in Hnth. injection Hnth as <-.
    destruct (pt_row_ok _ _ _ _ _ _ _ _ Hr) as (a & want & e & Hg & Hn & _ & Hbe' & Hag & Hna).
    rewrite Hbe in Hbe'. injection Hbe' as <-.
    edestruct pt_assign_agree_ok as [Hlen Hkl]; [exact Hag|].
    apply pt_gen_rows_ok in Hg. apply pt_null_imgs_ok in Hn.
    split; [|split].
    - intros r Hr0. apply in_map_iff in Hr0. destruct Hr0 as (p & <- & Hp).
      destruct (forall2_in_l _ _ _ Hg p Hp) as (q & Hq & u & v & x & Hu & Hv & Hx & ->).
      exists u, v, x. repeat split; try assumption.
      exact (Hkl _ Hq).
    - rewrite <- Hlen. symmetry. exact (Forall2_length Hg).
    - intros g Hg0. destruct (forall2_in_l _ _ _ Hn g Hg0) as (gv & Hgv & u & v & Hu & Hv & ->).
      edestruct pt_nulls_agree_ok as (w & Hw & Hask); [exact Hna | exact Hgv|].
      exists u, v, w. repeat split; assumption.
  Qed.
End Main.

Theorem pi_trans_rows_mapped_proof : pi_trans_rows_mapped.
Proof.
  unfold pi_trans_rows_mapped. intros. eapply rows_mapped_sec. eassumption.
Qed.

Theorem pi_trans_map_postcomp_proof : pi_trans_map_postcomp.
Proof.
  unfold pi_trans_map_postcomp. intros. eapply postcomp_sec; eassumption.
Qed.

Print Assumptions pi_trans_rows_mapped_proof.
Print Assumptions pi_trans_map_postcomp_proof.
