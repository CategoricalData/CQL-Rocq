(* Proofs for piece base-options-allowed. Statements: Spec/base_options_allowed.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms. *)

From Stdlib Require Import List String Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_mapping_eqs Spec.base_option_values
  Spec.base_options_allowed.

Open Scope string_scope.
Open Scope list_scope.

(* ------------------------------------------------------------------ *)
(* Helpers on oa_first_bad.                                            *)
(* ------------------------------------------------------------------ *)

Lemma oap_first_bad_none (e : oa_expr) (b : Spec.base_mapping_eqs.opt_block) :
  oa_first_bad e b = None ->
  forall k v, In (k, v) b -> oa_allows e k = true.
Proof.
  induction b as [|[k0 v0] b IH]; intros H k v Hin.
  - contradiction.
  - cbn [oa_first_bad] in H.
    destruct (oa_allows e k0) eqn:Ek.
    + try rewrite Ek in H; try cbn in H.
      destruct Hin as [Heq | Hin].
      * injection Heq as <- _. exact Ek.
      * exact (IH H k v Hin).
    + try rewrite Ek in H; try cbn in H; discriminate H.
Qed.

Lemma oap_first_bad_all (e : oa_expr) (b : Spec.base_mapping_eqs.opt_block) :
  (forall k v, In (k, v) b -> oa_allows e k = true) ->
  oa_first_bad e b = None.
Proof.
  induction b as [|[k0 v0] b IH]; intros H.
  - reflexivity.
  - cbn [oa_first_bad].
    assert (Ek : oa_allows e k0 = true) by (apply (H k0 v0); left; reflexivity).
    rewrite Ek.
    apply IH. intros k v Hin. apply (H k v). right. exact Hin.
Qed.

Lemma oap_first_bad_some (e : oa_expr) (b : Spec.base_mapping_eqs.opt_block) (k : string) :
  oa_first_bad e b = Some k ->
  exists bpre v bpost, b = bpre ++ (k, v) :: bpost /\
    (forall k' v', In (k', v') bpre -> oa_allows e k' = true) /\
    oa_allows e k = false.
Proof.
  induction b as [|[k0 v0] b IH]; intros H.
  - discriminate H.
  - cbn [oa_first_bad] in H.
    destruct (oa_allows e k0) eqn:Ek.
    + try rewrite Ek in H; try cbn in H.
      destruct (IH H) as (bpre & v & bpost & Hb & Hpre & Hk).
      exists ((k0, v0) :: bpre), v, bpost. split.
      * rewrite Hb. reflexivity.
      * split; [| exact Hk].
        intros k' v' [Heq | Hin].
        -- injection Heq as <- _. exact Ek.
        -- exact (Hpre k' v' Hin).
    + try rewrite Ek in H; try cbn in H. injection H as <-.
      exists [], v0, b. split; [reflexivity|]. split.
      * intros k' v' [].
      * exact Ek.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers on oa_check_decl.                                           *)
(* ------------------------------------------------------------------ *)

Lemma oap_check_decl_none (name : string) (e : oa_expr) :
  oa_check_decl name e = None <->
  forall k v, In (k, v) (oa_options e) -> oa_allows e k = true.
Proof.
  split.
  - intros H. unfold oa_check_decl in H.
    destruct (oa_first_bad e (oa_options e)) as [k0|] eqn:Hb.
    + try rewrite Hb in H; try cbn in H. cbn in H. discriminate H.
    + intros k v Hin. exact (oap_first_bad_none _ _ Hb k v Hin).
  - intros H. unfold oa_check_decl.
    rewrite (oap_first_bad_all _ _ H). reflexivity.
Qed.

Lemma oap_check_decl_some (n : string) (e : oa_expr) (n' : string) (k : string) (l : list string) :
  oa_check_decl n e = Some (oae_not_allowed n' k l) ->
  n' = n /\ oa_first_bad e (oa_options e) = Some k /\ l = oa_allowed_list e.
Proof.
  intros H. unfold oa_check_decl in H.
  destruct (oa_first_bad e (oa_options e)) as [k0|] eqn:Hb.
  - try rewrite Hb in H; try cbn in H. cbn in H. injection H as <- <- <-.
    split; [reflexivity|]. split; [reflexivity | reflexivity].
  - try rewrite Hb in H; try cbn in H. cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers on the allowed sets: a NoDup test and a known-name test.    *)
(* ------------------------------------------------------------------ *)

Fixpoint oap_nodup (l : list string) : bool :=
  match l with
  | [] => true
  | x :: r => negb (existsb (String.eqb x) r) && oap_nodup r
  end.

Lemma oap_nodup_sound (l : list string) : oap_nodup l = true -> NoDup l.
Proof.
  induction l as [|x r IH]; intros H.
  - constructor.
  - cbn [oap_nodup] in H.
    apply andb_true_iff in H as [H1 H2].
    apply negb_true_iff in H1.
    constructor.
    + intro Hin.
      assert (Hex : existsb (String.eqb x) r = true).
      { apply existsb_exists. exists x. split; [exact Hin | apply String.eqb_refl]. }
      congruence.
    + apply IH. exact H2.
Qed.

Fixpoint oap_known (l : list string) : bool :=
  match l with
  | [] => true
  | x :: r => match ov_type_of x with Some _ => oap_known r | None => false end
  end.

Lemma oap_known_sound (l : list string) : oap_known l = true ->
  forall k, In k l -> ov_type_of k <> None.
Proof.
  induction l as [|x r IH]; intros H k Hin.
  - contradiction.
  - cbn [oap_known] in H.
    destruct (ov_type_of x) eqn:Ex.
    + try rewrite Ex in H; try cbn in H.
      destruct Hin as [Heq | Hin].
      * subst k. rewrite Ex. discriminate.
      * exact (IH H k Hin).
    + try rewrite Ex in H; try cbn in H; discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Proofs.                                                             *)
(* ------------------------------------------------------------------ *)

Lemma oa_check_program_ok_iff_proof : oa_check_program_ok_iff.
Proof.
  unfold oa_check_program_ok_iff.
  intros p. induction p as [|[n e] p IH].
  - split.
    + intros _ name e' [].
    + intros _. reflexivity.
  - split.
    + intros H name' e' Hin k v Hv.
      cbn [oa_check_program] in H.
      destruct (oa_check_decl n e) as [err|] eqn:Hd.
      * try rewrite Hd in H; try cbn in H. discriminate H.
      * try rewrite Hd in H; try cbn in H.
        destruct Hin as [Heq | Hin].
        -- injection Heq as <- <-.
           exact (proj1 (oap_check_decl_none _ _) Hd k v Hv).
        -- exact (proj1 IH H name' e' Hin k v Hv).
    + intros H.
      cbn [oa_check_program].
      destruct (oa_check_decl n e) as [err|] eqn:Hd.
      * exfalso.
        assert (Hpass : forall k v, In (k, v) (oa_options e) -> oa_allows e k = true).
        { intros k v Hv. exact (H n e (or_introl eq_refl) k v Hv). }
        rewrite (proj2 (oap_check_decl_none _ _) Hpass) in Hd.
        discriminate Hd.
      * apply (proj2 IH). intros name' e' Hin k v Hv.
        exact (H name' e' (or_intror Hin) k v Hv).
Qed.

Lemma oa_check_program_first_proof : oa_check_program_first.
Proof.
  unfold oa_check_program_first.
  intros p. induction p as [|[n e] p IH]; intros name k l H.
  - cbn [oa_check_program] in H. discriminate H.
  - cbn [oa_check_program] in H.
    destruct (oa_check_decl n e) as [err|] eqn:Hd.
    + try rewrite Hd in H; try cbn in H. injection H as Herr.
      rewrite Herr in Hd.
      destruct (oap_check_decl_some _ _ _ _ _ Hd) as (Hn & Hb & Hl).
      subst name.
      destruct (oap_first_bad_some _ _ _ Hb) as (bpre & v & bpost & Hopt & Hpre & Hk).
      exists [], e, p, bpre, v, bpost.
      split; [reflexivity|].
      split; [intros n' e' [] |].
      split; [exact Hopt |].
      split; [exact Hpre |].
      split; [exact Hk | exact Hl].
    + try rewrite Hd in H; try cbn in H.
      destruct (IH name k l H) as (pre & e0 & post & bpre & v & bpost & Hp & Hpre & Hopt & Hallow & Hk & Hl).
      exists ((n, e) :: pre), e0, post, bpre, v, bpost.
      split; [rewrite Hp; reflexivity |].
      split.
      * intros n' e' [Heq | Hin].
        -- injection Heq as <- <-. exact Hd.
        -- exact (Hpre n' e' Hin).
      * split; [exact Hopt |].
        split; [exact Hallow |].
        split; [exact Hk | exact Hl].
Qed.

Lemma oap_both (l : list string) : oap_nodup l = true -> oap_known l = true ->
  NoDup l /\ forall k, In k l -> ov_type_of k <> None.
Proof.
  intros H1 H2. split; [apply oap_nodup_sound, H1 | apply oap_known_sound, H2].
Qed.

Lemma oa_allowed_known_proof : oa_allowed_known.
Proof.
  unfold oa_allowed_known. intros e l H.
  unfold oa_allowed in H.
  destruct e; unfold oa_own_allowed in H; vm_compute in H;
    try discriminate H; injection H as <-;
    apply oap_both; vm_compute; try reflexivity.
Qed.

Lemma oap_first_bad_congr (e e' : oa_expr) (b : Spec.base_mapping_eqs.opt_block) :
  (forall k, oa_allows e k = oa_allows e' k) ->
  oa_first_bad e b = oa_first_bad e' b.
Proof.
  intros H. induction b as [|[k0 v0] b IH]; cbn [oa_first_bad].
  - reflexivity.
  - rewrite H. destruct (oa_allows e' k0); [exact IH | reflexivity].
Qed.

Lemma oa_unchecked_blocks_proof : oa_unchecked_blocks.
Proof.
  unfold oa_unchecked_blocks. intros name b1 b2 b2'.
  split; [cbn [oa_check_decl oa_options oa_first_bad]; reflexivity |].
  split; [cbn [oa_check_decl oa_options oa_first_bad]; reflexivity |].
  split.
  - unfold oa_check_decl. cbn [oa_options].
    rewrite (oap_first_bad_congr (oe_trans_unit b1 b2) (oe_trans_unit b1 b2') b1
               (fun k => eq_refl)).
    reflexivity.
  - unfold oa_check_decl. cbn [oa_options].
    rewrite (oap_first_bad_congr (oe_trans_counit b1 b2) (oe_trans_counit b1 b2') b1
               (fun k => eq_refl)).
    reflexivity.
Qed.
