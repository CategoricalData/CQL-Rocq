(* The FROM-name clause of Spec.eval_coeval_chain.ccc_query_ok
   (CQL's Util.putSafely rule, a FROM name may repeat only
   with the same sort) as a boolean, with its soundness lemma (eval-coeval-chain). Used instead of
   Examples.eval_inst_valid_kit.from_distinct_b / from_distinct_ok,
   which prove a NoDup clause.
     same_sort_b Q: for every listed block (q_ens Q), every pair of
       FROM entries with the same name has the same sort.
     same_sort_ok: same_sort_b Q = true -> the Spec clause.
     same_sort_bad: a block (the first one listed for e) with two
       entries (v, s), (v, s') and s <> s' refutes the Spec clause. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.rel_query Examples.base_saturate_kit Examples.base_talg_kit
  Examples.rel_query_kit.
From CqlCoq Require Examples.eval_inst_valid_kit.
Import ListNotations.
Open Scope string_scope.

Definition sort_eqb (s s' : string + string) : bool :=
  match s, s' with
  | inl a, inl b => String.eqb a b
  | inr a, inr b => String.eqb a b
  | _, _ => false
  end.

Lemma sort_eqb_ok s s' : sort_eqb s s' = true -> s = s'.
Proof.
  destruct s as [a|a], s' as [b|b]; cbn; try discriminate;
    intros H; apply String.eqb_eq in H; subst; reflexivity.
Qed.

Definition from_same_sort_b (l : list (string * (string + string))) : bool :=
  forallb (fun p => forallb (fun p' =>
    if String.eqb (fst p) (fst p') then sort_eqb (snd p) (snd p') else true) l) l.

Definition same_sort_b (Q : QRY) : bool :=
  forallb (fun p => from_same_sort_b (qb_from (snd p))) (q_ens Q).

Lemma from_same_sort_ok l : from_same_sort_b l = true ->
  forall v s s', In (v, s) l -> In (v, s') l -> s = s'.
Proof.
  unfold from_same_sort_b. intros H v s s' H1 H2.
  rewrite forallb_forall in H. specialize (H _ H1).
  rewrite forallb_forall in H. specialize (H _ H2). cbn in H.
  rewrite String.eqb_refl in H. exact (sort_eqb_ok _ _ H).
Qed.

Lemma same_sort_ok (Q : QRY) : same_sort_b Q = true ->
  forall e b, q_block_of sd Q e = Some b ->
    forall (v : string) (s s' : string + string),
      In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s'.
Proof.
  unfold same_sort_b, q_block_of. intros H e b Hb.
  apply Examples.eval_inst_valid_kit.lookup_in in Hb.
  rewrite forallb_forall in H. specialize (H _ Hb).
  exact (from_same_sort_ok _ H).
Qed.

Lemma same_sort_bad (Q : QRY) e b v s s' :
  q_block_of sd Q e = Some b -> In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s <> s' ->
  ~ (forall e b, q_block_of sd Q e = Some b ->
       forall (v : string) (s s' : string + string),
         In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s').
Proof. intros Hb H1 H2 Hne H. exact (Hne (H e b Hb v s s' H1 H2)). Qed.

(* The same clause read the way the Spec reads it: only the first block
   listed for each entity (q_block_of). Used for queries that list an
   entity twice. *)
Definition same_sort_first_b (Q : QRY) : bool :=
  forallb (fun p => match q_block_of sd Q (fst p) with
                    | Some b => from_same_sort_b (qb_from b)
                    | None => true
                    end) (q_ens Q).

Lemma same_sort_first_ok (Q : QRY) : same_sort_first_b Q = true ->
  forall e b, q_block_of sd Q e = Some b ->
    forall (v : string) (s s' : string + string),
      In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s'.
Proof.
  unfold same_sort_first_b. intros H e b Hb.
  pose proof (Examples.eval_inst_valid_kit.lookup_in _ _ _ Hb) as Hin.
  rewrite forallb_forall in H. specialize (H _ Hin). cbn in H.
  rewrite Hb in H. exact (from_same_sort_ok _ H).
Qed.

(* qb_sks_of = [] read on the first block of each entity only. *)
Definition no_sks_first_b (Q : QRY) : bool :=
  forallb (fun p => match q_block_of sd Q (fst p) with
                    | Some b => match qb_sks_of (qb_from b) with [] => true | _ => false end
                    | None => true
                    end) (q_ens Q).

Lemma no_sks_first_ok (Q : QRY) : no_sks_first_b Q = true ->
  forall e b, q_block_of sd Q e = Some b -> qb_sks_of (qb_from b) = [].
Proof.
  unfold no_sks_first_b. intros H e b Hb.
  pose proof (Examples.eval_inst_valid_kit.lookup_in _ _ _ Hb) as Hin.
  rewrite forallb_forall in H. specialize (H _ Hin). cbn in H.
  rewrite Hb in H. destruct (qb_sks_of (qb_from b)); [reflexivity|discriminate].
Qed.
