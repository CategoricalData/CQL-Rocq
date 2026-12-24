(* Piece eval-comp-law: the step ecl_cv_sks.
   Part 1: list-level helpers about type-sorted FROM variables. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_coeval_pres
  Spec.eval_query_comp Spec.eval_coeval.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.eval_query_comp_core Proofs.eval_query_comp_decl.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_s_sks2.

Set Warnings "-register-all".

Section CvSksList.
  Variables V En1 Ty : Type.

  (* P l: every entry of l is a non-type-sorted (inl) variable. *)
  Definition cv_sks_allinl (l : list (V * (En1 + Ty))) : Prop :=
    forall x s, In (x, s) l -> exists e, s = inl e.

  Lemma cv_sks_nil_allinl (l : list (V * (En1 + Ty))) :
    Spec.rel_query.qb_sks_of l = [] -> cv_sks_allinl l.
  Proof.
    induction l as [|[x0 s0] l IH]; simpl; intros H x s Hin.
    - destruct Hin.
    - destruct s0 as [e|t]; simpl in H.
      + destruct Hin as [Hh|Hin].
        * inversion Hh; subst. exists e. reflexivity.
        * exact (IH H x s Hin).
      + discriminate H.
  Qed.

  Lemma cv_sks_allinl_nil (l : list (V * (En1 + Ty))) :
    cv_sks_allinl l -> Spec.rel_query.qb_sks_of l = [].
  Proof.
    induction l as [|[x0 s0] l IH]; simpl; intros H.
    - reflexivity.
    - destruct s0 as [e|t].
      + apply IH. intros x s Hin. apply (H x s). right; exact Hin.
      + destruct (H x0 (inr t)) as [e He]; [left; reflexivity|].
        discriminate He.
  Qed.

  Lemma cv_sks_allinl_sub (l l' : list (V * (En1 + Ty))) :
    cv_sks_allinl l -> (forall p, In p l' -> In p l) -> cv_sks_allinl l'.
  Proof.
    intros H Hs x s Hin. apply (H x s). apply Hs. exact Hin.
  Qed.

  Lemma cv_sks_allinl_nil_inv (l : list (V * (En1 + Ty))) :
    Spec.rel_query.qb_sks_of l = [] -> cv_sks_allinl l.
  Proof. exact (cv_sks_nil_allinl l). Qed.

  (* Dedup keeps a sub-list. *)
  Lemma cv_sks_dedup_in (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (X : Type) (l : list (V * X)) :
    forall seen p, In p (Spec.eval_query_comp.qc_dedup V_eq_dec seen l) -> In p l.
  Proof.
    induction l as [|[x s] l IH]; intros seen p Hp; simpl in Hp.
    - destruct Hp.
    - destruct (Spec.base_term_type.mem_dec V_eq_dec x seen).
      + right; apply (IH _ _ Hp).
      + destruct Hp as [Hh|Hp].
        * left; exact Hh.
        * right; apply (IH _ _ Hp).
  Qed.

  (* Sorting keeps a sub-list (membership both ways is not needed). *)
  Lemma cv_sks_insert_in {X : Type}
    (cmp : V * X -> V * X -> comparison) (p : V * X) (l : list (V * X)) :
    forall q, In q (Spec.eval_query_comp.qc_insert cmp p l) -> q = p \/ In q l.
  Proof.
    induction l as [|r l IH]; simpl; intros q Hq.
    - destruct Hq as [Hq|[]]; left; symmetry; exact Hq.
    - revert Hq; simpl; destruct (cmp p r); intros Hq; simpl in Hq.
      all: try (destruct Hq as [Hq|Hq]; [left; symmetry; exact Hq | right; exact Hq]).
      all: try (destruct Hq as [Hq|Hq];
           [ right; left; exact Hq
           | destruct (IH q Hq) as [Hh|Hh]; [left; exact Hh | right; right; exact Hh] ]).
  Qed.

  Lemma cv_sks_sort_fold_in {X : Type}
    (cmp : V * X -> V * X -> comparison) (l : list (V * X)) :
    forall (acc : list (V * X)) q,
      In q (fold_left (fun acc p => Spec.eval_query_comp.qc_insert cmp p acc) l acc)
      -> In q acc \/ In q l.
  Proof.
    induction l as [|p l IH]; simpl; intros acc q Hq.
    - auto.
    - destruct (IH _ q Hq) as [Hh|Hh].
      + destruct (cv_sks_insert_in cmp p acc q Hh) as [Hh2|Hh2]; auto.
      + auto.
  Qed.

  Lemma cv_sks_sort_in {X : Type}
    (cmp : V * X -> V * X -> comparison) (l : list (V * X)) :
    forall q, In q (Spec.eval_query_comp.qc_sort cmp l) -> In q l.
  Proof.
    intros q Hq. unfold Spec.eval_query_comp.qc_sort in Hq.
    destruct (cv_sks_sort_fold_in cmp l [] q Hq) as [Hh|Hh].
    - destruct Hh.
    - exact Hh.
  Qed.

  (* Combining a name list with entries that are all inl. *)
  Lemma cv_sks_combine_allinl (names : list V) (ss : list (En1 + Ty)) :
    (forall s, In s ss -> exists e, s = inl e) ->
    cv_sks_allinl (combine names ss).
  Proof.
    revert ss; induction names as [|n names IH]; intros ss Hss x s Hin.
    - destruct ss; simpl in Hin; destruct Hin.
    - destruct ss as [|s0 ss']; simpl in Hin; [destruct Hin|].
      destruct Hin as [Hh|Hin].
      + inversion Hh; subst. apply Hss. left; reflexivity.
      + exact (IH ss' (fun s1 H1 => Hss s1 (or_intror H1)) x s Hin).
  Qed.

  (* Dedup of a list whose type-sorted entries are none keeps that. *)
  Lemma cv_sks_dedup_nil (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (l : list (V * (En1 + Ty))) :
    Spec.rel_query.qb_sks_of l = [] ->
    Spec.rel_query.qb_sks_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] l) = [].
  Proof.
    intros H. apply cv_sks_allinl_nil.
    intros x s Hin.
    apply (cv_sks_nil_allinl l H x s).
    apply (cv_sks_dedup_in V_eq_dec _ l [] (x, s) Hin).
  Qed.

End CvSksList.

(* ------------------------------------------------------------------ *)
(* Pairs and blocks of the composite.                                  *)
(* ------------------------------------------------------------------ *)

Section CvSksPairs.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.

  Lemma cv_sks_pairs (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
      (ps : list ((V * V) * (En1 + Ty))) :
    q_block_of En3_eq_dec Q2 e = Some b2 ->
    qb_sks_of (qb_from b2) = [] ->
    (forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
                   qb_sks_of (qb_from b1) = []) ->
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    forall p, In p ps -> exists e0, snd p = inl e0.
  Proof.
    intros Hb2 Hs2 Hs1 Hbp p Hp.
    unfold Spec.eval_query_comp.qc_block_pairs in Hbp.
    assert (Hq2 : Spec.eval_query_comp.qc_q2_block V Ty Sym En2 Fk2 Att2 En3 Fk3
                    Att3 Obj Cls En3_eq_dec Q2 e = inl b2).
    { unfold Spec.eval_query_comp.qc_q2_block. rewrite Hb2. reflexivity. }
    rewrite Hq2 in Hbp.
    destruct (Spec.eval_query_comp.qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2
                Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 b2)
      as [gbs|er] eqn:Hgb; [|discriminate].
    match type of Hbp with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [u|er] eqn:Hf; [|discriminate]
    end.
    injection Hbp as <-.
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    - apply in_concat in Hp. destruct Hp as (l & Hl & Hp).
      apply in_map_iff in Hl. destruct Hl as (pb & <- & Hpb).
      apply in_map_iff in Hp. destruct Hp as (q & <- & Hq).
      unfold Spec.eval_query_comp.qc_gen_blocks in Hgb.
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hgb pb Hpb)
        as (x & _ & Hx).
      cbv beta in Hx.
      unfold Spec.eval_query_comp.qc_q1_block in Hx.
      destruct (q_block_of En2_eq_dec Q1 (snd x)) as [b1|] eqn:Eb1;
        [|discriminate].
      injection Hx as <-. cbn [snd] in Hq.
      unfold Spec.eval_query_comp.qc_q1_vars in Hq.
      apply in_app_or in Hq. destruct Hq as [Hq|Hq].
      + apply in_map_iff in Hq. destruct Hq as (r & <- & _).
        exists (snd r). reflexivity.
      + exfalso. apply in_map_iff in Hq. destruct Hq as (r & <- & Hr).
        pose proof (cv_sks_sort_in V entT_cmp _ r Hr) as Hr1.
        rewrite (cv_sks_dedup_nil V En1 Ty V_eq_dec (qb_from b1) (Hs1 _ _ Eb1))
          in Hr1.
        destruct Hr1.
    - exfalso. apply in_map_iff in Hp. destruct Hp as (r & <- & Hr).
      unfold Spec.eval_query_comp.qc_type_vars in Hr.
      pose proof (cv_sks_sort_in V entT_cmp _ r Hr) as Hr1.
      rewrite (cv_sks_dedup_nil V En2 Ty V_eq_dec (qb_from b2) Hs2) in Hr1.
      destruct Hr1.
  Qed.

End CvSksPairs.


Section CvSksBlocks.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable hs_order : list V -> list V.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj.

  Lemma cv_sks_comp_blocks :
    (forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
                 qb_sks_of (qb_from b) = []) ->
    (forall e b, q_block_of En3_eq_dec Q2 e = Some b ->
                 qb_sks_of (qb_from b) = []) ->
    Spec.eval_query_comp.query_comp mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    forall e b, q_block_of En3_eq_dec Q e = Some b ->
                qb_sks_of (qb_from b) = [].
  Proof.
    intros Hs1 Hs2 Hqc e bq Eb.
    pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Q1 Q2 Q e bq Hqc Eb) as Hd.
    unfold Spec.eval_query_comp.qc_block_decl in Hd.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [b2|er2] eqn:G2; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [ps|er3] eqn:G3; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w1|er4] eqn:G4; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w2|er5] eqn:G5; [|discriminate]
    end.
    injection Hd as <-. cbn [qb_from].
    assert (Hq2 : q_block_of En3_eq_dec Q2 e = Some b2).
    { unfold Spec.eval_query_comp.qc_q2_block in G2.
      destruct (q_block_of En3_eq_dec Q2 e) as [b|]; [|discriminate].
      injection G2 as <-. reflexivity. }
    pose proof (cv_sks_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
      Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
      En3_eq_dec Q1 Q2 e b2 ps Hq2 (Hs2 _ _ Hq2) Hs1 G3) as Hp.
    apply (cv_sks_allinl_nil V En1 Ty).
    unfold Spec.eval_query_comp.qc_from_of.
    apply cv_sks_combine_allinl.
    intros s Hs. apply in_map_iff in Hs. destruct Hs as (p & <- & Hpp).
    exact (Hp p Hpp).
  Qed.

End CvSksBlocks.

Theorem ecl_cv_sks_proof : ecl_cv_sks.
Proof.
  unfold ecl_cv_sks. intros Hja Hsk2. intros until o1. intros Hctx. cbv zeta.
  unfold ecl_cv_ja in Hja.
  pose proof (Hja TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HJA.
  destruct HJA as (HJAsks & HJAeqs).
  pose proof (Hsk2 Hja TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HS2.
  cbv zeta in HS2.
  destruct HS2 as (_ & HT2sks & _).
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hq12 & Hnm & Hok1 & Hok2 & Hqc & Hes1 & Hed1 & Hed2 & HIJsks
    & HIJsch & HIJok & Hdc & Hd2 & Hd1 & Hcc & Hc2 & Hc1).
  unfold Spec.eval_comp_law.ecl_query_ok in Hok1, Hok2.
  destruct Hok1 as (_ & _ & _ & _ & _ & Hsks1 & _).
  destruct Hok2 as (_ & _ & _ & _ & _ & Hsks2 & _).
  split.
  - pose proof (cv_sks2_cv_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcc) as HP.
    exact (cv_sks2_sks_nil HP HJAsks
      (cv_sks_comp_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test nm y
         ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
         Q1 Q2 Q Hsks1 Hsks2 Hqc)).
  - pose proof (cv_sks2_cv_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1) as HP.
    exact (cv_sks2_sks_nil HP HT2sks Hsks1).
Qed.

Print Assumptions ecl_cv_sks_proof.
