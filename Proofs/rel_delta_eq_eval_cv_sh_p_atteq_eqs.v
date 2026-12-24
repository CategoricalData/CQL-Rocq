(* Helpers for rdec_sh_p_atteq (rel-delta-eq-eval).
   Generic facts about the presentation P with coeval_pres JS JT JA Q =
   ce_ok P: which WHERE, foreign-key-null and attribute equations of a
   row are equations of P (or are reflexive, hence dropped by ce_eq_if).
   These are the extraction steps (a), (b), (c) of the proof of
   rdec_sh_p_atteq.
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_coeval_pres.
From CqlCoq Require Proofs.base_term Proofs.base_saturate_correct
  Proofs.base_inst_model_sound_part1.
From CqlCoq Require Import Proofs.eval_coeval_chain_pres.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

Section PaeEqs.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation CP := (coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation G := (ce_gen V En2).
  Local Abbreviation K := (ce_sk V En2 Sk Att2).
  Local Abbreviation rtm := (term V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation copy := (ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).
  Local Abbreviation up := (ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).
  Local Abbreviation eqif := (ce_eq_if V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Att2_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ce_eq_if l r either drops a reflexive equation or keeps l = r. *)
  Lemma pae_eq_if (l r : rtm) :
    l = r \/ In (Build_inst_eq l r) (eqif l r).
  Proof.
    unfold ce_eq_if, ce_term_eqb.
    match goal with |- context [if ?b then _ else _] =>
      destruct b eqn:E end.
    - left. eapply Proofs.base_term.term_eqb_correct_proof. exact E.
    - right. left. reflexivity.
  Qed.

  Variable JS : schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 G K Obj.
  Variable HP : CP JS JT JA Q = ce_ok P.

  (* The row equations of (t, j) are known to be lists, and unfold. *)
  Lemma pae_row (t : En2) (j : nat) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    exists b fes aes,
      q_block_of En2_eq_dec Q t = Some b /\
      ce_all (fun p => ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j (fst p) (snd p))
        (fks_from En2_eq_dec Fk2_eq_dec JS t) = inl fes /\
      ce_all (fun p => ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Att2_eq_dec Sk_eq_dec Obj_eq_dec JA Q t j (fst p))
        (atts_from En2_eq_dec Att2_eq_dec JS t) = inl aes /\
      (forall e, In e (ce_where_eqs V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj
                         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                         En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec b t j
                       ++ fes ++ aes) -> In e (inst_eqs P)).
  Proof.
    intros Ht Hj.
    destruct (cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP
                t j Ht Hj) as [es [Hr Hin]].
    unfold ce_row_eqs, ce_block in Hr.
    destruct (q_block_of En2_eq_dec Q t) as [b|] eqn:Eb; [|discriminate Hr].
    match type of Hr with context [ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr] end.
    match type of Hr with context [ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr] end.
    injection Hr as <-.
    exists b, fes, aes. auto.
  Qed.

  (* (a) A WHERE equation of t's block, copied to row j, is in P (or is
     reflexive after copying). *)
  Lemma pae_where_in (t : En2) (j : nat) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
      (w : q_eq V Ty Sym Fk1 Att1 Obj) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    q_block_of En2_eq_dec Q t = Some b -> In w (qb_where b) ->
    copy j t (ieq_lhs w) = copy j t (ieq_rhs w) \/
    In (Build_inst_eq (copy j t (ieq_lhs w)) (copy j t (ieq_rhs w))) (inst_eqs P).
  Proof.
    intros Ht Hj Hb Hw.
    destruct (pae_row t j Ht Hj) as [b' [fes [aes [Hb' [_ [_ Hin]]]]]].
    rewrite Hb in Hb'. injection Hb' as <-.
    destruct (pae_eq_if (copy j t (ieq_lhs w)) (copy j t (ieq_rhs w))) as [E|E];
      [left; exact E|right].
    apply Hin. apply in_or_app. left. unfold ce_where_eqs.
    apply in_flat_map. exists w. split; [exact Hw|exact E].
  Qed.

  (* (c) The attribute equation of attribute a2 of t at row j. *)
  Lemma pae_att_in (t : En2) (j : nat) (a2 : Att2) (ty : Ty)
      (r : q_term V Ty Sym Fk1 Att1 Obj) (y : talg_term V Ty Sym Sk Att2 Obj) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    key_lookup Att2_eq_dec a2 (sch_atts JS) = Some (t, ty) ->
    q_att_of Att2_eq_dec Q a2 = Some r ->
    talg_att_value Att2_eq_dec Sk_eq_dec JA j a2 = Some y ->
    up y = copy j t r \/ In (Build_inst_eq (up y) (copy j t r)) (inst_eqs P).
  Proof.
    intros Ht Hj Hk Hr Hy.
    destruct (pae_row t j Ht Hj) as [b [fes [aes [Hb [_ [Ea Hin]]]]]].
    assert (Hp : In (a2, ty) (atts_from En2_eq_dec Att2_eq_dec JS t)).
    { unfold atts_from. apply in_map_iff. exists (a2, (t, ty)). split; [reflexivity|].
      apply filter_In. split.
      - apply Proofs.base_saturate_correct.key_first. exact Hk.
      - cbn. destruct (En2_eq_dec t t); [reflexivity|congruence]. }
    destruct (cep_all_ok _ _ _ Ea (a2, ty) Hp) as [bs [Hf Hbs]].
    cbn [fst snd] in Hf. unfold ce_att_eqs in Hf. rewrite Hr, Hy in Hf.
    injection Hf as <-.
    destruct (pae_eq_if (up y) (copy j t r)) as [E|E]; [left; exact E|right].
    apply Hin. apply in_or_app. right. apply in_or_app. right. apply Hbs. exact E.
  Qed.

  (* (b) The labelled-null equation of the foreign key k: t -> t2 at row
     j, for the type-sorted FROM variable v0 of t2's block. *)
  Lemma pae_fksk_in (t t2 : En2) (j j' : nat) (k : Fk2) (v0 : V) (ty : Ty)
      (Tf : transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
      (u : q_term V Ty Sym Fk1 Att1 Obj) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    key_lookup Fk2_eq_dec k (sch_fks JS) = Some (t, t2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl Tf ->
    In (v0, ty) (inst_sks (tf_src Tf)) ->
    tf_sk_img V_eq_dec Tf v0 = Some u ->
    sat_fk Fk2_eq_dec JT k j = Some j' ->
    (t_sk (inl ((v0, j', t2) : G) : K) : rtm) = copy j t u \/
    In (Build_inst_eq (t_sk (inl ((v0, j', t2) : G) : K)) (copy j t u))
       (inst_eqs P).
  Proof.
    intros Ht Hj Hk HT Hv Hu Hj'.
    destruct (pae_row t j Ht Hj) as [b [fes [aes [Hb [Ef [_ Hin]]]]]].
    assert (Hp : In (k, t2) (fks_from En2_eq_dec Fk2_eq_dec JS t)).
    { unfold fks_from. apply in_map_iff. exists (k, (t, t2)). split; [reflexivity|].
      apply filter_In. split.
      - apply Proofs.base_saturate_correct.key_first. exact Hk.
      - cbn. destruct (En2_eq_dec t t); [reflexivity|congruence]. }
    destruct (cep_all_ok _ _ _ Ef (k, t2) Hp) as [bs [Hf Hbs]].
    cbn [fst snd] in Hf. unfold ce_fk_eqs in Hf. rewrite HT in Hf.
    match type of Hf with context [ce_all ?f (inst_gens (tf_src Tf))] =>
      destruct (ce_all f (inst_gens (tf_src Tf))) as [gs|er]; [|discriminate Hf] end.
    match type of Hf with context [ce_all ?f (inst_sks (tf_src Tf))] =>
      destruct (ce_all f (inst_sks (tf_src Tf))) as [ss|er] eqn:Es; [|discriminate Hf] end.
    injection Hf as <-.
    destruct (cep_all_ok _ _ _ Es (v0, ty) Hv) as [cs [Hc Hcs]].
    cbn [fst snd] in Hc. rewrite Hu, Hj' in Hc. injection Hc as <-.
    match goal with |- ?l = ?r \/ _ =>
      destruct (pae_eq_if l r) as [E|E]; [left; exact E|right] end.
    apply Hin. apply in_or_app. right. apply in_or_app. left. apply Hbs.
    apply in_or_app. right. apply Hcs. exact E.
  Qed.

End PaeEqs.

Print Assumptions pae_where_in.
Print Assumptions pae_att_in.
Print Assumptions pae_fksk_in.
