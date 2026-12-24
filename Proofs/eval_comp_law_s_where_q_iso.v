(* Helper for ecl_s_where_q: the fresh names.
   If the fresh name of (v, u) is w, v: e' a FROM variable of the Q2
   block and u: en a FROM variable of the Q1 block of e', then w: en
   in the composite FROM. Nothing here is assumed. *)

From Stdlib Require Import List Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.rel_query Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_query_comp_core Proofs.eval_query_comp_decl.
From CqlCoq Require Import Proofs.eval_comp_law_s_where_q_terms.
Set Warnings "-register-all".

Lemma ecl_s_where_q_map_fst_combine {A B : Type} (l : list A) :
  forall (l' : list B), length l = length l' -> map fst (combine l l') = l.
Proof.
  induction l as [|a l IH]; intros [|b l'] H; cbn in H |- *; try discriminate;
    [reflexivity|]. injection H as H. rewrite (IH l' H). reflexivity.
Qed.

Lemma ecl_s_where_q_names_nodup {V : Type} (nm : nat -> V) :
  (forall i j, nm i = nm j -> i = j) ->
  forall n k, NoDup (map nm (seq k n)).
Proof.
  intros Hinj n. induction n as [|n IH]; intro k; cbn; [constructor|].
  constructor; [|apply IH].
  intro H. apply in_map_iff in H as (j & Ej & Hj).
  apply Hinj in Ej. subst j. apply in_seq in Hj. lia.
Qed.

Section Iso.
  Context {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}.
  Context (nm : nat -> V) (y : V)
          (ent1_cmp : V * En1 -> V * En1 -> comparison)
          (ent2_cmp : V * En2 -> V * En2 -> comparison)
          (entT_cmp : V * Ty -> V * Ty -> comparison)
          (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
          (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
          (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
          (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}).
  Context (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
          (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
          (e : En3) (b2 : Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj)
          (ps : list ((V * V) * (En1 + Ty))).

  Hypothesis Hb2 : Spec.rel_query.q_block_of En3_eq_dec Q2 e = Some b2.
  Hypothesis Hps : Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
                     En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
                     En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps.
  Hypothesis Hnd2 : NoDup (map fst (Spec.rel_query.qb_from b2)).
  Hypothesis Hsk2 : Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b2) = [].

  (* A sorted generator of the deduplicated FROM is a FROM entry. *)
  Lemma ecl_s_where_q_sorted_gen {E : Type} (cmp : V * E -> V * E -> comparison)
      (l : list (V * (E + Ty))) p :
    In p (Spec.eval_query_comp.qc_sort cmp
            (Spec.rel_query.qb_gens_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] l))) ->
    In (fst p, inl (snd p)) l.
  Proof.
    intro H.
    apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm _ cmp _)) in H.
    destruct p as [x a]. apply ecl_s_where_q_gens_in in H.
    exact (ecl_s_where_q_dedup_in V_eq_dec _ _ _ H).
  Qed.

  Lemma ecl_s_where_q_sorted_sk {E : Type} (cmp : V * Ty -> V * Ty -> comparison)
      (l : list (V * (E + Ty))) p :
    In p (Spec.eval_query_comp.qc_sort cmp
            (Spec.rel_query.qb_sks_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] l))) ->
    In (fst p, inr (snd p)) l.
  Proof.
    intro H.
    apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm _ cmp _)) in H.
    destruct p as [x a]. apply ecl_s_where_q_sks_in in H.
    exact (ecl_s_where_q_dedup_in V_eq_dec _ _ _ H).
  Qed.

  Lemma ecl_s_where_q_pair_sort v e' b1 u en s :
    In (v, e') (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b2)) ->
    Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b1 ->
    NoDup (map fst (Spec.rel_query.qb_from b1)) ->
    Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b1) = [] ->
    In (u, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b1)) ->
    In ((v, u), s) ps -> s = inl en.
  Proof.
    intros Hv Hb1 Hnd1 Hsk1 Hu Hin.
    apply ecl_s_where_q_gens_in in Hv, Hu.
    unfold Spec.eval_query_comp.qc_block_pairs, Spec.eval_query_comp.qc_q2_block in Hps.
    rewrite Hb2 in Hps.
    match type of Hps with
    | match ?m with _ => _ end = _ => destruct m as [gbs|er] eqn:Egb; [|discriminate Hps]
    end.
    match type of Hps with
    | match ?m with _ => _ end = _ => destruct m as [u0|er] eqn:Ef; [|discriminate Hps]
    end.
    injection Hps as <-.
    apply in_app_or in Hin as [Hin|Hin].
    - apply in_concat in Hin as (L & HL & Hin).
      apply in_map_iff in HL as ([[x e''] b1'] & <- & Hpb).
      apply in_map_iff in Hin as ([u' s'] & Eq & Hq). cbn in Eq.
      injection Eq as <- <- <-.
      unfold Spec.eval_query_comp.qc_gen_blocks in Egb.
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Egb _ Hpb)
        as ([x' e3] & Hp & Ef').
      cbv beta in Ef'. unfold Spec.eval_query_comp.qc_q1_block in Ef'.
      destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 (snd (x', e3))) as [b1''|]
        eqn:Eb; [|discriminate Ef'].
      injection Ef' as E1 E2 E3. subst x' e3 b1''. cbn [snd] in Eb.
      pose proof (ecl_s_where_q_sorted_gen _ _ _ Hp) as Hp'. cbn [fst snd] in Hp'.
      pose proof (ecl_s_where_q_nodup_fun _ Hnd2 _ _ _ Hp' Hv) as E.
      injection E as ->. rewrite Hb1 in Eb. injection Eb as <-.
      cbn [snd] in Hq. unfold Spec.eval_query_comp.qc_q1_vars in Hq.
      apply in_app_or in Hq as [Hq|Hq].
      + apply in_map_iff in Hq as ([u2 en2] & Eq & Hq). cbn in Eq.
        injection Eq as <- <-.
        pose proof (ecl_s_where_q_sorted_gen _ _ _ Hq) as Hq'. cbn [fst snd] in Hq'.
        pose proof (ecl_s_where_q_nodup_fun _ Hnd1 _ _ _ Hq' Hu) as E.
        exact E.
      + apply in_map_iff in Hq as ([u2 t2] & Eq & Hq). cbn in Eq.
        injection Eq as <- <-.
        pose proof (ecl_s_where_q_sorted_sk _ _ _ Hq) as Hq'. cbn [fst snd] in Hq'.
        apply ecl_s_where_q_sks_in in Hq'. rewrite Hsk1 in Hq'. destruct Hq'.
    - apply in_map_iff in Hin as ([x t] & Eq & Hq). cbn in Eq.
      injection Eq as <- <- <-.
      unfold Spec.eval_query_comp.qc_type_vars in Hq.
      pose proof (ecl_s_where_q_sorted_sk _ _ _ Hq) as Hq'. cbn [fst snd] in Hq'.
      apply ecl_s_where_q_sks_in in Hq'. rewrite Hsk2 in Hq'. destruct Hq'.
  Qed.

  Hypothesis Hinj : forall i j, nm i = nm j -> i = j.

  Lemma ecl_s_where_q_from_nodup :
    NoDup (map fst (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps)).
  Proof.
    unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
    rewrite ecl_s_where_q_map_fst_combine.
    - apply ecl_s_where_q_names_nodup. exact Hinj.
    - rewrite length_map, length_seq, length_map. reflexivity.
  Qed.

  Lemma ecl_s_where_q_iso_maps v e' b1 u en w :
    In (v, e') (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b2)) ->
    Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b1 ->
    NoDup (map fst (Spec.rel_query.qb_from b1)) ->
    Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b1) = [] ->
    In (u, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b1)) ->
    Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
      (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v u = Some w ->
    maps_to (Spec.rel_query.qb_gens_of (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps))
      w en.
  Proof.
    intros Hv Hb1 Hnd1 Hsk1 Hu Hw.
    apply ecl_s_where_q_iso_fwd_in in Hw.
    unfold Spec.eval_query_comp.qc_iso_of in Hw. apply in_rev in Hw.
    destruct (ecl_s_where_q_combine_swap ps _ _ _ ltac:(
                unfold Spec.eval_query_comp.qc_names;
                rewrite length_map, length_seq; reflexivity) Hw) as (s & Hs & Hws).
    rewrite (ecl_s_where_q_pair_sort v e' b1 u en s Hv Hb1 Hnd1 Hsk1 Hu Hs) in Hws.
    apply ecl_s_where_q_nodup_maps.
    - apply ecl_s_where_q_nodup_gens. exact ecl_s_where_q_from_nodup.
    - apply ecl_s_where_q_gens_in. exact Hws.
  Qed.

End Iso.
