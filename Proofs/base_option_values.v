(* Proofs for piece base-option-values. Statements: Spec/base_option_values.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Every proposition of the spec has its _proof here, ending in Qed. *)

From Stdlib Require Import List String Ascii ZArith Bool PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_option_values.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* CQL's prover names.                                                  *)
(* ------------------------------------------------------------------ *)

Lemma ov_read_prover_text : forall p, ov_read_prover (ov_prover_text p) = Some p.
Proof. destruct p; reflexivity. Qed.

Lemma ov_read_prover_some : forall s q, ov_read_prover s = Some q -> s = ov_prover_text q.
Proof.
  intros s q H. unfold ov_read_prover in H.
  apply find_some in H as [_ Hq].
  apply String.eqb_eq in Hq. symmetry. exact Hq.
Qed.

Lemma ov_read_prover_none : forall s, ov_read_prover s = None -> forall p, s <> ov_prover_text p.
Proof.
  intros s H p Hs. subst s. rewrite ov_read_prover_text in H. discriminate H.
Qed.

Lemma ov_prover_text_inj : forall p q, ov_prover_text p = ov_prover_text q -> p = q.
Proof.
  intros p q H.
  assert (Hb : String.eqb (ov_prover_text p) (ov_prover_text q) = true)
    by (rewrite H; apply String.eqb_refl).
  destruct p, q; vm_compute in Hb; first [reflexivity | discriminate Hb].
Qed.

(* ------------------------------------------------------------------ *)
(* Simple propositions.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma ov_bool_spec_proof : ov_bool_spec.
Proof.
  intros w key v H. split.
  - intros b Hb.
    destruct (ov_utf8_decode v) as [us|] eqn:E; [| exfalso; apply H; first [reflexivity | assumption]].
    unfold ov_read_value. rewrite E. rewrite Hb. reflexivity.
  - intros Hb.
    destruct (ov_utf8_decode v) as [us|] eqn:E; [| exfalso; apply H; first [reflexivity | assumption]].
    unfold ov_read_value. rewrite E. rewrite Hb. reflexivity.
Qed.

Lemma ov_bool_any_case_proof : ov_bool_any_case.
Proof.
  intros v b. unfold Spec.base_mapping_eqs.opt_bool.
  destruct (String.eqb (Spec.base_mapping_eqs.string_lower v) "true"%string) eqn:E1.
  - apply String.eqb_eq in E1. rewrite E1. destruct b; cbn; split; congruence.
  - destruct (String.eqb (Spec.base_mapping_eqs.string_lower v) "false"%string) eqn:E2.
    + apply String.eqb_eq in E2. rewrite E2. destruct b; cbn; split; congruence.
    + destruct b; cbn; split; intro H.
      * discriminate H.
      * rewrite H in E1. cbn in E1. discriminate E1.
      * discriminate H.
      * rewrite H in E2. cbn in E2. discriminate E2.
Qed.

Lemma ov_unknown_refused_proof : ov_unknown_refused.
Proof.
  intros w key v H. unfold ov_read_option. rewrite H. reflexivity.
Qed.

Lemma ov_bad_utf8_unmodelled_proof : ov_bad_utf8_unmodelled.
Proof.
  intros w key t v H. unfold ov_read_value. rewrite H. reflexivity.
Qed.

Lemma ov_string_spec_proof : ov_string_spec.
Proof.
  intros w key s H. unfold ov_read_value.
  destruct (ov_utf8_decode s) as [us|] eqn:E.
  - split; reflexivity.
  - exfalso; apply H; first [reflexivity | assumption].
Qed.

Lemma ov_char_spec_proof : ov_char_spec.
Proof.
  intros w key s us H. unfold ov_read_value. rewrite H.
  split.
  - intros u Hu. subst us. reflexivity.
  - intro Hlen. destruct us as [|a [|b r]].
    + reflexivity.
    + exfalso. apply Hlen. reflexivity.
    + reflexivity.
Qed.

Lemma ov_prover_spec_proof : ov_prover_spec.
Proof.
  intros w key s H. unfold ov_read_value.
  destruct (ov_utf8_decode s) as [us|] eqn:E; [| exfalso; apply H; first [reflexivity | assumption]].
  split.
  - intro p. destruct (ov_read_prover s) as [q|] eqn:R; cbn.
    + split.
      * intro X. injection X as <-.
        exact (ov_read_prover_some _ _ R).
      * intro Hsp. rewrite Hsp in R. rewrite ov_read_prover_text in R.
        injection R as Z. subst p. reflexivity.
    + split.
      * intro X. discriminate X.
      * intro Hsp. exfalso. exact (ov_read_prover_none _ R p Hsp).
  - intro Hn. destruct (ov_read_prover s) as [q|] eqn:R; cbn.
    + exfalso. exact (Hn q (ov_read_prover_some _ _ R)).
    + reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Block reading: two bindings first.                                  *)
(* ------------------------------------------------------------------ *)

Lemma ov_block_two_bindings_first_proof : ov_block_two_bindings_first.
Proof.
  intros w b k v old H. unfold ov_read_block. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Expression options: the order of the checks.                         *)
(* ------------------------------------------------------------------ *)

Lemma ov_expr_options_own_two_first_proof : ov_expr_options_own_two_first.
Proof.
  intros prog own k v old H.
  unfold ov_expr_options, ov_expr_options_at, ov_own_parse.
  rewrite H. reflexivity.
Qed.

Lemma ov_expr_options_prog_bad_proof : ov_expr_options_prog_bad.
Proof.
  intros prog own e H0 H1.
  unfold ov_expr_options, ov_expr_options_at.
  rewrite H0, H1. reflexivity.
Qed.

Lemma ov_expr_options_nested_own_two_first_proof : ov_expr_options_nested_own_two_first.
Proof.
  intros prog own k v old H.
  unfold ov_expr_options_nested, ov_expr_options_at, ov_own_parse.
  rewrite H. reflexivity.
Qed.

Lemma ov_expr_options_nested_prog_bad_proof : ov_expr_options_nested_prog_bad.
Proof.
  intros prog own e H0 H1.
  unfold ov_expr_options_nested, ov_expr_options_at.
  rewrite H0, H1. reflexivity.
Qed.

Lemma ov_expr_options_timeout_first_proof : ov_expr_options_timeout_first.
Proof.
  intros prog own pv v e H0 H1 H2 H3.
  unfold ov_expr_options, ov_expr_options_at, ov_own_parse.
  rewrite H0, H1.
  unfold ov_read_early. cbn [ov_early_keys fold_left].
  unfold ov_read_own_key. rewrite H2. rewrite H3. reflexivity.
Qed.

Lemma ov_expr_options_always_reload_next_proof : ov_expr_options_always_reload_next.
Proof.
  intros prog own pv v e H0 H1 H2 H3 H4.
  unfold ov_expr_options, ov_expr_options_at, ov_own_parse.
  rewrite H0, H1.
  unfold ov_read_early. cbn [ov_early_keys fold_left].
  rewrite H2.
  unfold ov_read_own_key. rewrite H3. rewrite H4. reflexivity.
Qed.

Lemma ov_expr_options_own_rest_proof : ov_expr_options_own_rest.
Proof.
  intros prog own pv H0 H1 H2 H3.
  unfold ov_expr_options, ov_expr_options_at, ov_own_parse.
  rewrite H0, H1.
  unfold ov_read_early. cbn [ov_early_keys fold_left].
  rewrite H2, H3. reflexivity.
Qed.

Lemma ov_expr_options_nested_always_reload_first_proof :
  ov_expr_options_nested_always_reload_first.
Proof.
  intros prog own pv v e H0 H1 H2 H3.
  unfold ov_expr_options_nested, ov_expr_options_at, ov_own_parse.
  rewrite H0, H1.
  unfold ov_read_early. cbn [ov_early_keys fold_left].
  unfold ov_read_own_key. rewrite H2. rewrite H3. reflexivity.
Qed.

Lemma ov_expr_options_nested_own_rest_proof : ov_expr_options_nested_own_rest.
Proof.
  intros prog own pv H0 H1 H2.
  unfold ov_expr_options_nested, ov_expr_options_at, ov_own_parse.
  rewrite H0, H1.
  unfold ov_read_early. cbn [ov_early_keys fold_left].
  rewrite H2. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers on blocks.  Copies of the lemmas of                 *)
(* Proofs/base_mapping_eqs.v, to keep this file's imports small.    *)
(* ------------------------------------------------------------------ *)

Definition ov_kag (l : list (string * string)) : Prop :=
  forall k v1 v2, In (k, v1) l -> In (k, v2) l -> v1 = v2.

Lemma ov_opt_lookup_In : forall (k : string) (b : list (string * string)) (v : string),
  Spec.base_mapping_eqs.opt_lookup k b = Some v -> In (k, v) b.
Proof.
  intros k b. induction b as [|[k' v'] b IH]; intros v H; simpl in H.
  - discriminate H.
  - destruct (String.eqb k k') eqn:E.
    + apply String.eqb_eq in E. subst k'. injection H as <-. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma ov_opt_lookup_none : forall (k : string) (b : list (string * string)),
  Spec.base_mapping_eqs.opt_lookup k b = None -> forall v, ~ In (k, v) b.
Proof.
  intros k b. induction b as [|[k' v'] b IH]; intros H v HIn; simpl in H.
  - destruct HIn.
  - destruct (String.eqb k k') eqn:E.
    + discriminate H.
    + destruct HIn as [Heq | HIn].
      * injection Heq as Hk Hv. subst k'. rewrite String.eqb_refl in E. discriminate E.
      * exact (IH H v HIn).
Qed.

Lemma ov_kag_ext : forall (l1 l2 : list (string * string)),
  (forall y, In y l1 <-> In y l2) -> (ov_kag l1 <-> ov_kag l2).
Proof.
  intros l1 l2 Hi. unfold ov_kag. split; intros H k v1 v2 H1 H2.
  - apply (H k v1 v2); apply (proj2 (Hi _)); assumption.
  - apply (H k v1 v2); apply (proj1 (Hi _)); assumption.
Qed.

Lemma ov_kag_snoc : forall (seen : list (string * string)) (k v : string),
  ov_kag seen -> (forall v', ~ In (k, v') seen) -> ov_kag (seen ++ [(k, v)]).
Proof.
  intros seen k v Hs Hn. unfold ov_kag in *. intros k0 v1 v2 H1 H2.
  apply in_app_or in H1. apply in_app_or in H2.
  destruct H1 as [H1 | [H1 | []]]; destruct H2 as [H2 | [H2 | []]].
  - exact (Hs k0 v1 v2 H1 H2).
  - injection H2 as Hk Hv. subst k0 v2. exfalso. exact (Hn v1 H1).
  - injection H1 as Hk Hv. subst k0 v1. exfalso. exact (Hn v2 H2).
  - injection H1 as Hk Hv. injection H2 as Hk' Hv'. congruence.
Qed.

Lemma ov_kag_dup : forall (seen b : list (string * string)) (k v : string),
  ov_kag seen -> In (k, v) seen ->
  (ov_kag (seen ++ (k, v) :: b) <-> ov_kag (seen ++ b)).
Proof.
  intros seen b k v Hs Hin.
  apply ov_kag_ext. intro y. rewrite !in_app_iff. simpl. split.
  - intros [H | [H | H]].
    + left. exact H.
    + left. subst y. exact Hin.
    + right. exact H.
  - intros [H | H].
    + left. exact H.
    + right. right. exact H.
Qed.

Lemma ov_two_bindings_from_none : forall (b seen : list (string * string)),
  ov_kag seen ->
  Spec.base_mapping_eqs.two_bindings_from seen b = None -> ov_kag (seen ++ b).
Proof.
  induction b as [|[k v] b IH]; intros seen Hs; simpl.
  - rewrite app_nil_r. intros _. exact Hs.
  - destruct (Spec.base_mapping_eqs.opt_lookup k seen) as [old|] eqn:Hl.
    + destruct (String.eqb v old) eqn:Ev.
      * apply String.eqb_eq in Ev. subst old.
        intro H. apply (proj2 (ov_kag_dup seen b k v Hs (ov_opt_lookup_In k seen v Hl))).
        apply IH; assumption.
      * discriminate.
    + intro H.
      assert (Hn : forall v', ~ In (k, v') seen) by (intro v'; apply (ov_opt_lookup_none k seen Hl)).
      assert (Hs' : ov_kag (seen ++ [(k, v)])) by (apply ov_kag_snoc; assumption).
      assert (Hext : ov_kag ((seen ++ [(k, v)]) ++ b)
                     <-> ov_kag (seen ++ (k, v) :: b)).
      { apply ov_kag_ext. intro y. rewrite !in_app_iff. simpl. tauto. }
      apply (proj1 Hext). apply IH; assumption.
Qed.

Lemma ov_two_bindings_none_kag : forall b,
  Spec.base_mapping_eqs.two_bindings b = None -> ov_kag b.
Proof.
  intros b H. pose proof (ov_two_bindings_from_none b [] (fun k v1 v2 H => match H with end) H) as X.
  exact X.
Qed.

(* Converse, for ov_block_ok_iff backward. *)
Lemma ov_two_bindings_from_kag : forall (b seen : list (string * string)),
  ov_kag seen -> ov_kag (seen ++ b) ->
  Spec.base_mapping_eqs.two_bindings_from seen b = None.
Proof.
  induction b as [|[k v] b IH]; intros seen Hs Hag; simpl.
  - reflexivity.
  - destruct (Spec.base_mapping_eqs.opt_lookup k seen) as [old|] eqn:Hl.
    + destruct (String.eqb v old) eqn:Ev.
      * apply String.eqb_eq in Ev. subst old.
        apply IH; [exact Hs|].
        apply (proj1 (ov_kag_dup seen b k v Hs (ov_opt_lookup_In k seen v Hl))). exact Hag.
      * exfalso.
        assert (Hold : In (k, old) (seen ++ (k, v) :: b)).
        { apply in_or_app. left. apply ov_opt_lookup_In. exact Hl. }
        assert (Hv : In (k, v) (seen ++ (k, v) :: b)).
        { apply in_or_app. right. left. reflexivity. }
        pose proof (Hag k old v Hold Hv) as Heq.
        rewrite <- Heq in Ev. rewrite String.eqb_refl in Ev. discriminate Ev.
    + assert (Hn : forall v', ~ In (k, v') seen) by (intro v'; apply (ov_opt_lookup_none k seen Hl)).
      assert (Hs' : ov_kag (seen ++ [(k, v)])) by (apply ov_kag_snoc; assumption).
      assert (Hext : ov_kag ((seen ++ [(k, v)]) ++ b)
                     <-> ov_kag (seen ++ (k, v) :: b)).
      { apply ov_kag_ext. intro y. rewrite !in_app_iff. simpl. tauto. }
      apply IH; [exact Hs'|]. apply (proj2 Hext). exact Hag.
Qed.

Lemma ov_kag_two_bindings_none : forall b,
  ov_kag b -> Spec.base_mapping_eqs.two_bindings b = None.
Proof.
  intros b H. apply ov_two_bindings_from_kag; [intros k v1 v2 X; destruct X|exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* ov_read_entries.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma ov_kag_cons : forall k v b, ov_kag ((k, v) :: b) -> ov_kag b.
Proof. intros k v b H k0 v1 v2 H1 H2. apply (H k0 v1 v2); right; assumption. Qed.

Lemma ov_entries_readable : forall w b seen r,
  ov_kag b ->
  ov_read_entries w seen b = ovr_ok r ->
  forall k v, In (k, v) b ->
    existsb (String.eqb k) seen = true \/ exists x, ov_read_option w k v = ovr_ok x.
Proof.
  intros w b. induction b as [|[k0 v0] b IH]; intros seen r Hag H k v Hin.
  - destruct Hin.
  - cbn [ov_read_entries] in H.
    destruct (existsb (String.eqb k0) seen) eqn:Hs.
    + destruct Hin as [Hin | Hin].
      * injection Hin as <- <-. left. exact Hs.
      * exact (IH seen r (ov_kag_cons _ _ _ Hag) H k v Hin).
    + destruct (ov_read_option w k0 v0) as [x|e] eqn:Ho; [|discriminate H].
      destruct (ov_read_entries w (k0 :: seen) b) as [r'|e] eqn:Hr; [|discriminate H].
      destruct Hin as [Hin | Hin].
      * injection Hin as <- <-. right. exists x. exact Ho.
      * destruct (IH (k0 :: seen) r' (ov_kag_cons _ _ _ Hag) Hr k v Hin) as [Hx | Hx].
        -- cbn [existsb] in Hx. apply orb_true_iff in Hx as [Hx | Hx].
           ++ apply String.eqb_eq in Hx. subst k0.
              right. exists x. rewrite <- Ho.
              rewrite (Hag k v v0 (or_intror Hin) (or_introl eq_refl)). reflexivity.
           ++ left. exact Hx.
        -- right. exact Hx.
Qed.

Lemma ov_entries_total : forall w b seen,
  (forall k v, In (k, v) b -> exists x, ov_read_option w k v = ovr_ok x) ->
  exists r, ov_read_entries w seen b = ovr_ok r.
Proof.
  intros w b. induction b as [|[k0 v0] b IH]; intros seen H.
  - exists []. reflexivity.
  - cbn [ov_read_entries].
    destruct (existsb (String.eqb k0) seen).
    + apply IH. intros k v Hin. apply H. right. exact Hin.
    + destruct (H k0 v0 (or_introl eq_refl)) as [x Hx]. rewrite Hx.
      destruct (IH (k0 :: seen)) as [r Hr].
      { intros k v Hin. apply H. right. exact Hin. }
      rewrite Hr. exists ((k0, x) :: r). reflexivity.
Qed.

Lemma ov_entries_val : forall w b seen r,
  ov_read_entries w seen b = ovr_ok r ->
  forall k v, Spec.base_mapping_eqs.opt_lookup k b = Some v ->
    existsb (String.eqb k) seen = false ->
    exists x, ov_read_option w k v = ovr_ok x /\ ov_lookup k r = Some x.
Proof.
  intros w b. induction b as [|[k0 v0] b IH]; intros seen r H k v Hl Hk.
  - discriminate Hl.
  - cbn [ov_read_entries] in H. cbn [Spec.base_mapping_eqs.opt_lookup] in Hl.
    destruct (existsb (String.eqb k0) seen) eqn:Hs.
    + destruct (String.eqb k k0) eqn:Ek.
      * apply String.eqb_eq in Ek. subst k0. rewrite Hs in Hk. discriminate Hk.
      * exact (IH seen r H k v Hl Hk).
    + destruct (ov_read_option w k0 v0) as [x|e] eqn:Ho; [|discriminate H].
      destruct (ov_read_entries w (k0 :: seen) b) as [r'|e] eqn:Hr; [|discriminate H].
      injection H as <-.
      cbn [ov_lookup]. destruct (String.eqb k k0) eqn:Ek.
      * apply String.eqb_eq in Ek. subst k0. injection Hl as <-. exists x. split; [exact Ho|]. reflexivity.
      * apply (IH (k0 :: seen) r' Hr k v Hl).
        cbn [existsb]. rewrite Hk. rewrite Ek. reflexivity.
Qed.

Lemma ov_entries_none : forall w b seen r,
  ov_read_entries w seen b = ovr_ok r ->
  forall k, Spec.base_mapping_eqs.opt_lookup k b = None ->
    existsb (String.eqb k) seen = false ->
    ov_lookup k r = None.
Proof.
  intros w b. induction b as [|[k0 v0] b IH]; intros seen r H k Hl Hk.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [ov_read_entries] in H. cbn [Spec.base_mapping_eqs.opt_lookup] in Hl.
    destruct (String.eqb k k0) eqn:Ek; [discriminate Hl|].
    destruct (existsb (String.eqb k0) seen) eqn:Hs.
    + exact (IH seen r H k Hl Hk).
    + destruct (ov_read_option w k0 v0) as [x|e] eqn:Ho; [|discriminate H].
      destruct (ov_read_entries w (k0 :: seen) b) as [r'|e] eqn:Hr; [|discriminate H].
      injection H as <-.
      cbn [ov_lookup]. rewrite Ek.
      apply (IH (k0 :: seen) r' Hr k Hl).
      cbn [existsb]. rewrite Hk. rewrite Ek. reflexivity.
Qed.

Lemma ov_read_block_two_none : forall w b vs,
  ov_read_block w b = ovr_ok vs ->
  Spec.base_mapping_eqs.two_bindings b = None /\ ov_read_entries w [] b = ovr_ok vs.
Proof.
  intros w b vs H. unfold ov_read_block in H.
  destruct (Spec.base_mapping_eqs.two_bindings b) as [[[k v] old]|]; [discriminate H|].
  split; [reflexivity | exact H].
Qed.

Lemma ov_read_block_of_entries : forall w b vs,
  Spec.base_mapping_eqs.two_bindings b = None ->
  ov_read_entries w [] b = ovr_ok vs -> ov_read_block w b = ovr_ok vs.
Proof.
  intros w b vs H1 H2. unfold ov_read_block. rewrite H1. exact H2.
Qed.

(* ------------------------------------------------------------------ *)
(* The block propositions.                                              *)
(* ------------------------------------------------------------------ *)

Lemma ov_block_ok_iff_proof : ov_block_ok_iff.
Proof.
  intros w b. split.
  - intros [vs H]. destruct (ov_read_block_two_none _ _ _ H) as [H1 H2].
    split; [exact H1|].
    intros k v Hin.
    destruct (ov_entries_readable w b [] vs (ov_two_bindings_none_kag _ H1) H2 k v Hin) as [Hx|Hx].
    + discriminate Hx.
    + exact Hx.
  - intros [H1 H2]. destruct (ov_entries_total w b [] H2) as [r Hr].
    exists r. apply ov_read_block_of_entries; assumption.
Qed.

Lemma ov_block_values_proof : ov_block_values.
Proof.
  intros w b vs H k. destruct (ov_read_block_two_none _ _ _ H) as [H1 H2]. split.
  - intros v Hl. exact (ov_entries_val w b [] vs H2 k v Hl eq_refl).
  - intros Hl. exact (ov_entries_none w b [] vs H2 k Hl eq_refl).
Qed.

Lemma ov_get_spec_proof : ov_get_spec.
Proof.
  intros prog own pv ov k Hp Ho.
  pose proof (ov_block_values_proof _ _ _ Ho k) as [Ho1 Ho2].
  pose proof (ov_block_values_proof _ _ _ Hp k) as [Hp1 Hp2].
  refine (conj _ (conj _ _)).
  - intros v Hl. destruct (Ho1 v Hl) as [x [Hx Hy]]. exists x. split; [exact Hx|].
    unfold ov_get. rewrite Hy. reflexivity.
  - intros Hl v Hl'. destruct (Hp1 v Hl') as [x [Hx Hy]]. exists x. split; [exact Hx|].
    unfold ov_get. rewrite (Ho2 Hl). exact Hy.
  - intros Hl Hl'. unfold ov_get. rewrite (Ho2 Hl). apply Hp2. exact Hl'.
Qed.

Lemma ov_read_own_key_none : forall own ov,
  ov_read_own own = ovr_ok ov -> forall k, ov_read_own_key own k = None.
Proof.
  intros own ov H k. unfold ov_read_own_key.
  destruct (Spec.base_mapping_eqs.opt_lookup k own) as [v|] eqn:Hl; [|reflexivity].
  destruct (ov_block_values_proof _ _ _ H k) as [H1 _].
  destruct (H1 v Hl) as [x [Hx _]]. rewrite Hx. reflexivity.
Qed.

Lemma ov_own_parse_none : forall own ov,
  ov_read_own own = ovr_ok ov -> ov_own_parse own = None.
Proof.
  intros own ov H. unfold ov_own_parse.
  destruct (ov_read_block_two_none _ _ _ H) as [H1 _]. rewrite H1. reflexivity.
Qed.

Lemma ov_read_early_none : forall p own ov,
  ov_read_own own = ovr_ok ov -> ov_read_early p own = None.
Proof.
  intros p own ov H. unfold ov_read_early.
  destruct p; cbn [ov_early_keys fold_left];
    rewrite (ov_read_own_key_none _ _ H); try reflexivity.
  rewrite (ov_read_own_key_none _ _ H). reflexivity.
Qed.

Lemma ov_expr_options_at_ok_iff : forall p prog own pv ov,
  ov_expr_options_at p prog own = ovr_ok (pv, ov) <->
  (ov_read_program prog = ovr_ok pv /\ ov_read_own own = ovr_ok ov).
Proof.
  intros p prog own pv ov. unfold ov_expr_options_at. split.
  - intro H.
    destruct (ov_own_parse own) as [e|]; [discriminate H|].
    destruct (ov_read_program prog) as [pv'|e] eqn:Hp; [|discriminate H].
    destruct (ov_read_early p own) as [e|]; [discriminate H|].
    destruct (ov_read_own own) as [ov'|e] eqn:Ho; [|discriminate H].
    injection H as <- <-. split; reflexivity.
  - intros [Hp Ho]. rewrite (ov_own_parse_none _ _ Ho), Hp, (ov_read_early_none p _ _ Ho), Ho.
    reflexivity.
Qed.

Lemma ov_expr_options_ok_iff_proof : ov_expr_options_ok_iff.
Proof.
  intros prog own pv ov. apply ov_expr_options_at_ok_iff.
Qed.

Lemma ov_expr_options_nested_ok_iff_proof : ov_expr_options_nested_ok_iff.
Proof.
  intros prog own pv ov. apply ov_expr_options_at_ok_iff.
Qed.

(* ------------------------------------------------------------------ *)
(* CharacterData00's tables: computed once.                             *)
(* ------------------------------------------------------------------ *)

Lemma ov_in_zlist : forall n u, 0 <= u -> u < Z.of_nat n -> In u (map Z.of_nat (seq 0 n)).
Proof.
  intros n u H0 H1. apply in_map_iff. exists (Z.to_nat u). split.
  - apply Z2Nat.id. lia.
  - apply in_seq. split; [apply Nat.le_0_l|]. rewrite Nat.add_0_l.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact H1.
Qed.

Definition ov_units_list : list Z := map Z.of_nat (seq 0 65536).

Lemma ov_units_list_in : forall u, 0 <= u <= 65535 -> In u ov_units_list.
Proof.
  intros u Hu. unfold ov_units_list. apply ov_in_zlist; [lia|].
  replace (Z.of_nat 65536) with 65536 by reflexivity. lia.
Qed.

Definition ov_f_total (t : ov_cd00_tables) (u : Z) : bool :=
  match ov_java_digit (Some t) u 10 with
  | Some d => (d =? -1) || ((0 <=? d) && (d <? 10))
  | None => false
  end.

Definition ov_f_isdig (t : ov_cd00_tables) (u : Z) : bool :=
  match ov_java_digit (Some t) u 10 with
  | Some d => (d <? 0) ||
              (match ov_java_is_digit (Some t) u with Some true => true | _ => false end)
  | None => false
  end.

Definition ov_f_ranges (t : ov_cd00_tables) (u : Z) : bool :=
  negb ((48 <=? u) && (u <=? 57) || (1632 <=? u) && (u <=? 1641)
        || (1776 <=? u) && (u <=? 1785) || (2406 <=? u) && (u <=? 2415)
        || (65296 <=? u) && (u <=? 65305))
  || (match ov_java_is_digit (Some t) u with Some true => true | _ => false end).

Lemma ov_forallb_in : forall (f : Z -> bool) l, forallb f l = true -> forall x, In x l -> f x = true.
Proof. intros f l H x. exact (proj1 (forallb_forall f l) H x). Qed.

Lemma ov_cd00_chk_bool :
  match ov_cd00_load with
  | Some t => forallb (ov_f_total t) ov_units_list && forallb (ov_f_isdig t) ov_units_list
              && forallb (ov_f_ranges t) ov_units_list
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ov_cd00_chk : exists t, ov_cd00_load = Some t /\ forallb (ov_f_total t) ov_units_list = true
  /\ forallb (ov_f_isdig t) ov_units_list = true /\ forallb (ov_f_ranges t) ov_units_list = true.
Proof.
  pose proof ov_cd00_chk_bool as H.
  destruct ov_cd00_load as [t|]; [|discriminate H].
  exists t. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  repeat split; assumption.
Qed.

Lemma ov_cd00_sizes_bool :
  match ov_java_literals ov_cd00_X_text, ov_java_literals ov_cd00_Y_text,
        ov_java_literals ov_cd00_A_DATA_text with
  | Some x, Some y, Some d =>
      (Nat.eqb (List.length x) 2048) && (Nat.eqb (List.length y) 6048) && (Nat.eqb (List.length d) 2112)
  | _, _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ov_cd00_table_sizes_proof : ov_cd00_table_sizes.
Proof.
  pose proof ov_cd00_sizes_bool as H.
  destruct (ov_java_literals ov_cd00_X_text) as [x|] eqn:Ex; [|discriminate H].
  destruct (ov_java_literals ov_cd00_Y_text) as [y|] eqn:Ey; [|discriminate H].
  destruct (ov_java_literals ov_cd00_A_DATA_text) as [d|] eqn:Ed; [|discriminate H].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Nat.eqb_eq in H1, H2, H3.
  exists x, y, d.
  refine (conj Ex (conj _ (conj Ey (conj _ (conj Ed _))))); [rewrite H1|rewrite H2|rewrite H3]; reflexivity.
Qed.

Lemma ov_java_digit10_total_proof : ov_java_digit10_total.
Proof.
  intros u Hu. destruct ov_cd00_chk as [t [E [H1 [H2 H3]]]].
  unfold ov_java_digit10. rewrite E.
  specialize (ov_forallb_in _ _ H1 u (ov_units_list_in u Hu)) as H1'. clear H1. rename H1' into H1.
  unfold ov_f_total in H1.
  destruct (ov_java_digit (Some t) u 10) as [d|] eqn:Ed; [|discriminate H1].
  exists d. split; [reflexivity|].
  apply orb_true_iff in H1 as [H1 | H1].
  - left. apply Z.eqb_eq in H1. exact H1.
  - right. apply andb_true_iff in H1 as [Ha Hb].
    apply Z.leb_le in Ha. apply Z.ltb_lt in Hb. exact (conj Ha Hb).
Qed.

Lemma ov_digit10_is_digit_proof : ov_digit10_is_digit.
Proof.
  intros u d Hd Hpos. destruct ov_cd00_chk as [t [E [H1 [H2 H3]]]].
  unfold ov_java_digit10 in Hd. rewrite E in Hd.
  assert (Hu : 0 <= u <= 65535).
  { unfold ov_java_digit in Hd.
    destruct (u <? 0) eqn:A; [discriminate Hd|]. destruct (65535 <? u) eqn:B; [discriminate Hd|].
    apply Z.ltb_ge in A. apply Z.ltb_ge in B. lia. }
  specialize (ov_forallb_in _ _ H2 u (ov_units_list_in u Hu)) as H2'. clear H2. rename H2' into H2.
  unfold ov_f_isdig in H2. rewrite Hd in H2.
  apply orb_true_iff in H2 as [H2 | H2].
  - apply Z.ltb_lt in H2. lia.
  - rewrite E. destruct (ov_java_is_digit (Some t) u) as [[|]|]; [reflexivity|discriminate H2|discriminate H2].
Qed.

Lemma ov_is_digit_ranges_proof : ov_is_digit_ranges.
Proof.
  intros u Hr. destruct ov_cd00_chk as [t [E [H1 [H2 H3]]]].
  assert (Hu : 0 <= u <= 65535) by lia.
  specialize (ov_forallb_in _ _ H3 u (ov_units_list_in u Hu)) as H3'. clear H3. rename H3' into H3.
  unfold ov_f_ranges in H3.
  rewrite E.
  apply orb_true_iff in H3 as [H3 | H3].
  - exfalso. apply negb_true_iff in H3. revert H3.
    rewrite <- Bool.not_true_iff_false. intro N. apply N.
    rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le. lia.
  - destruct (ov_java_is_digit (Some t) u) as [[|]|]; [reflexivity|discriminate H3|discriminate H3].
Qed.

(* ------------------------------------------------------------------ *)
(* UTF-16 units are chars; low units are not digits.                    *)
(* ------------------------------------------------------------------ *)

Definition ov_in_range (u : Z) : Prop := 0 <= u <= 65535.

Lemma ov_sbyte_range : forall c, -128 <= ov_sbyte c <= 127.
Proof.
  intro c. unfold ov_sbyte.
  pose proof (nat_ascii_bounded c) as H.
  destruct (Z.of_nat (nat_of_ascii c) <? 128) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma ov_to_char_range : forall x, 0 <= ov_to_char x <= 65535.
Proof.
  intro x. unfold ov_to_char.
  assert (E : Z.land x 65535 = x mod 65536) by (exact (Z.land_ones x 16 ltac:(lia))).
  rewrite E. pose proof (Z.mod_pos_bound x 65536 ltac:(reflexivity)) as H. lia.
Qed.

Lemma ov_utf8_units_range : forall n bs us,
  (List.length bs <= n)%nat ->
  (forall b, In b bs -> -128 <= b <= 127) ->
  ov_utf8_units bs = Some us ->
  Forall ov_in_range us.
Proof.
  induction n as [|n IH]; intros bs us Hl Hb H.
  - destruct bs as [|b1 r]; [cbn in H; injection H as <-; constructor | cbn in Hl; lia].
  - destruct bs as [|b1 r]; [cbn in H; injection H as <-; constructor|].
    assert (Hr : forall b, In b r -> -128 <= b <= 127)
      by (intros b Hb'; apply Hb; right; assumption).
    cbn [ov_utf8_units] in H.
    destruct (0 <=? b1) eqn:E1.
    + destruct (ov_utf8_units r) as [us'|] eqn:E; [|discriminate]. injection H as <-.
      constructor.
      * apply Z.leb_le in E1. pose proof (Hb b1 (or_introl eq_refl)).
        unfold ov_in_range. lia.
      * exact (IH r us' (ltac:(cbn in Hl; lia)) Hr E).
    + destruct ((Z.shiftr b1 5 =? -2) && negb (Z.land b1 30 =? 0)) eqn:E2.
      * destruct r as [|b2 r']; [discriminate|].
        destruct (ov_not_cont b2); [discriminate|].
        destruct (ov_utf8_units r') as [us'|] eqn:E; [|discriminate]. injection H as <-.
        constructor.
        -- unfold ov_decode2. apply ov_to_char_range.
        -- exact (IH r' us' (ltac:(cbn in Hl; lia))
                    (fun b Hb' => Hr b (or_intror Hb')) E).
      * destruct (Z.shiftr b1 4 =? -2) eqn:E3.
        -- destruct r as [|b2 [|b3 r']]; try discriminate.
           destruct (ov_malformed3 b1 b2 b3); [discriminate|].
           destruct (ov_is_surrogate (ov_decode3 b1 b2 b3)); [discriminate|].
           destruct (ov_utf8_units r') as [us'|] eqn:E; [|discriminate]. injection H as <-.
           constructor.
           ++ unfold ov_decode3. apply ov_to_char_range.
           ++ exact (IH r' us' (ltac:(cbn in Hl; lia))
                       (fun b Hb' => Hr b (or_intror (or_intror Hb'))) E).
        -- destruct (Z.shiftr b1 3 =? -2) eqn:E4; [|discriminate].
           destruct r as [|b2 [|b3 [|b4 r']]]; try discriminate.
           destruct (ov_malformed4 b2 b3 b4 || negb (ov_is_supplementary (ov_decode4 b1 b2 b3 b4)));
             [discriminate|].
           destruct (ov_utf8_units r') as [us'|] eqn:E; [|discriminate]. injection H as <-.
           constructor; [|constructor].
           ++ unfold ov_high_surrogate. apply ov_to_char_range.
           ++ unfold ov_low_surrogate. apply ov_to_char_range.
           ++ exact (IH r' us' (ltac:(cbn in Hl; lia))
                       (fun b Hb' => Hr b (or_intror (or_intror (or_intror Hb')))) E).
Qed.

Lemma ov_utf8_decode_range : forall s us,
  ov_utf8_decode s = Some us -> Forall ov_in_range us.
Proof.
  intros s us H. unfold ov_utf8_decode in H.
  eapply ov_utf8_units_range; [apply Nat.le_refl | | exact H].
  intros b Hb. apply in_map_iff in Hb as [c [<- _]]. apply ov_sbyte_range.
Qed.

Lemma ov_java_digit_latin : forall cd u radix,
  0 <= u <= 255 -> ov_java_digit cd u radix = ov_latin1_digit u radix.
Proof.
  intros cd u radix H. unfold ov_java_digit.
  destruct (u <? 0) eqn:A; [apply Z.ltb_lt in A; lia|].
  destruct (65535 <? u) eqn:B; [apply Z.ltb_lt in B; lia|].
  simpl.
  assert (Hs : Z.shiftr u 8 = 0).
  { rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
  rewrite Hs. reflexivity.
Qed.

Lemma ov_latin1_low_bool :
  forallb (fun u => match ov_latin1_digit u 10 with Some d => d =? -1 | None => false end)
    (map Z.of_nat (seq 0 48)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ov_digit10_low : forall u, 0 <= u -> u < 48 -> ov_java_digit10 u = Some (-1).
Proof.
  intros u H0 H1.
  pose proof ov_latin1_low_bool as H. rewrite forallb_forall in H.
  specialize (H u (ov_in_zlist 48 u H0 ltac:(replace (Z.of_nat 48) with 48 by reflexivity; lia))).
  unfold ov_java_digit10. rewrite ov_java_digit_latin by lia.
  destruct (ov_latin1_digit u 10) as [d|]; [|discriminate H].
  apply Z.eqb_eq in H. rewrite H. reflexivity.
Qed.

Lemma ov_digit10_some : forall u, ov_in_range u -> exists d, ov_java_digit10 u = Some d.
Proof.
  intros u Hu. destruct (ov_java_digit10_total_proof u Hu) as [d [H _]]. exists d. exact H.
Qed.

Lemma ov_digit10_head : forall u d, ov_in_range u -> ov_java_digit10 u = Some d -> 0 <= d -> 48 <= u.
Proof.
  intros u d Hu H Hd. destruct (Z_lt_ge_dec u 48) as [Hlt|Hge]; [|lia].
  rewrite (ov_digit10_low u (proj1 Hu) Hlt) in H. injection H as <-. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The digit loop.                                                      *)
(* ------------------------------------------------------------------ *)

Definition ov_dok (u d : Z) : Prop := ov_java_digit10 u = Some d /\ 0 <= d.

Lemma ov_fold_neg_pos : forall vs r,
  fold_left (fun a d => a * 10 - d) vs r = - fold_left (fun a d => a * 10 + d) vs (- r).
Proof.
  induction vs as [|d vs IH]; intro r; cbn.
  - lia.
  - rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma ov_fold_neg_le : forall us vs r,
  r <= 0 -> Forall2 ov_dok us vs ->
  fold_left (fun a d => a * 10 - d) vs r <= r.
Proof.
  intros us vs r Hr H. revert r Hr. induction H as [|u d us vs [_ Hd] _ IH]; intros r Hr; cbn.
  - lia.
  - specialize (IH (r * 10 - d) ltac:(lia)). lia.
Qed.

Lemma ov_digits_nonneg : forall us vs r,
  0 <= r -> Forall2 ov_dok us vs ->
  0 <= fold_left (fun a d => a * 10 + d) vs r.
Proof.
  intros us vs r Hr H. revert r Hr. induction H as [|u d us vs [_ Hd] _ IH]; intros r Hr; cbn.
  - lia.
  - apply IH. lia.
Qed.

Lemma ov_loop_char : forall (L : Z) us r,
  L < 0 -> r <= 0 -> L <= r ->
  (forall u, In u us -> exists d, ov_java_digit10 u = Some d) ->
  (forall z, ov_int_loop ov_java_digit10 L (Z.quot L 10) us r = nr_ok z <->
     exists vs, Forall2 ov_dok us vs
       /\ z = fold_left (fun a d => a * 10 - d) vs r /\ L <= z)
  /\ ov_int_loop ov_java_digit10 L (Z.quot L 10) us r <> nr_unmodelled.
Proof.
  intros L us. induction us as [|u us IH]; intros r HL Hr HLr Hd.
  - cbn. split.
    + intro z. split.
      * intro H. injection H as <-. exists []. repeat split; [constructor|assumption].
      * intros [vs [H1 [H2 H3]]]. inversion H1. subst. cbn. reflexivity.
    + discriminate.
  - destruct (Hd u (or_introl eq_refl)) as [d Hu].
    pose proof (Z.quot_rem' L 10) as Hqr.
    pose proof (Z.rem_bound_abs L 10 ltac:(lia)) as Hrb.
    pose proof (Z.rem_nonpos L 10 ltac:(lia) ltac:(lia)) as Hrn.
    cbn [ov_int_loop]. rewrite Hu.
    destruct ((d <? 0) || (r <? Z.quot L 10)) eqn:E1.
    + split; [|discriminate]. intro z. split; [discriminate|].
      intros [vs [H1 [H2 H3]]]. inversion H1 as [|u' d' us' vs' [Hd1 Hd2] H4]. subst.
      rewrite Hu in Hd1. injection Hd1 as <-.
      pose proof (ov_fold_neg_le _ _ (r * 10 - d) ltac:(lia) H4) as Hf.
      cbn in H3.
      apply orb_true_iff in E1 as [E1|E1]; apply Z.ltb_lt in E1; [lia|].
      set (q := Z.quot L 10) in *. set (m := Z.rem L 10) in *. clearbody q m.
      lia.
    + destruct (r * 10 <? L + d) eqn:E2.
      * split; [|discriminate]. intro z. split; [discriminate|].
        intros [vs [H1 [H2 H3]]]. inversion H1 as [|u' d' us' vs' [Hd1 Hd2] H4]. subst.
        rewrite Hu in Hd1. injection Hd1 as <-.
        pose proof (ov_fold_neg_le _ _ (r * 10 - d) ltac:(lia) H4) as Hf.
        apply Z.ltb_lt in E2. cbn in H3. lia.
      * apply orb_false_iff in E1 as [E1 E1']. apply Z.ltb_ge in E1, E1', E2.
        destruct (IH (r * 10 - d) HL ltac:(lia) ltac:(lia)
                    (fun u0 H0 => Hd u0 (or_intror H0))) as [IH1 IH2].
        split; [|exact IH2]. intro z. rewrite (IH1 z). split.
        -- intros [vs [H1 [H2 H3]]]. exists (d :: vs). repeat split.
           ++ constructor; [split; assumption | exact H1].
           ++ exact H2.
           ++ exact H3.
        -- intros [vs [H1 [H2 H3]]]. inversion H1 as [|u' d' us' vs' [Hd1 Hd2] H4]. subst.
           rewrite Hu in Hd1. injection Hd1 as <-.
           exists vs'. repeat split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The integer readers.                                                 *)
(* ------------------------------------------------------------------ *)

Definition ov_runres (neg : bool) (limit : Z) (ds : list Z) : ov_num_read :=
  match ov_int_loop ov_java_digit10 limit (Z.quot limit 10) ds 0 with
  | nr_ok r => nr_ok (if neg then r else - r)
  | x => x
  end.

Lemma ov_rji_eq : forall lo hi us, ov_read_java_integer lo hi us =
  match us with
  | [] => nr_bad
  | first :: rest =>
      if first <? 48 then
        if first =? 45 then
          match rest with [] => nr_bad | _ => ov_runres true lo rest end
        else if first =? 43 then
          match rest with [] => nr_bad | _ => ov_runres false (- hi) rest end
        else nr_bad
      else ov_runres false (- hi) us
  end.
Proof. intros. reflexivity. Qed.

Lemma ov_run_gen : forall L ds, L < 0 -> Forall ov_in_range ds ->
  (forall z, ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0 = nr_ok z <->
     exists vs, Forall2 ov_dok ds vs
       /\ z = fold_left (fun a d => a * 10 - d) vs 0 /\ L <= z)
  /\ ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0 <> nr_unmodelled.
Proof.
  intros L ds HL Hds. apply ov_loop_char; [exact HL|lia|lia|].
  intros u Hu. apply ov_digit10_some. rewrite Forall_forall in Hds. apply Hds, Hu.
Qed.

Lemma ov_run_pos : forall L ds, L < 0 -> Forall ov_in_range ds -> forall z,
  ov_runres false L ds = nr_ok z <->
  (exists vs, Forall2 ov_dok ds vs /\ z = ov_digits_value vs) /\ z <= - L.
Proof.
  intros L ds HL Hds z. destruct (ov_run_gen L ds HL Hds) as [Hc Hn]. split.
  - intro H. unfold ov_runres in H.
    destruct (ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0) as [r| |] eqn:E;
      try discriminate H.
    injection H as Hz.
    destruct (proj1 (Hc r) eq_refl) as [vs [H1 [H2 H3]]].
    rewrite ov_fold_neg_pos in H2. rewrite Z.opp_0 in H2.
    split; [|lia]. exists vs. split; [exact H1|]. unfold ov_digits_value. lia.
  - intros [[vs [H1 H2]] H3]. unfold ov_runres.
    assert (Hl : ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0 = nr_ok (- z)).
    { apply Hc. exists vs. repeat split; [exact H1| |lia].
      rewrite ov_fold_neg_pos. rewrite Z.opp_0. unfold ov_digits_value in H2. lia. }
    rewrite Hl. f_equal. lia.
Qed.

Lemma ov_run_neg : forall L ds, L < 0 -> Forall ov_in_range ds -> forall z,
  ov_runres true L ds = nr_ok z <->
  (exists vs, Forall2 ov_dok ds vs /\ z = - ov_digits_value vs) /\ L <= z.
Proof.
  intros L ds HL Hds z. destruct (ov_run_gen L ds HL Hds) as [Hc Hn]. split.
  - intro H. unfold ov_runres in H.
    destruct (ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0) as [r| |] eqn:E;
      try discriminate H.
    injection H as Hz.
    destruct (proj1 (Hc r) eq_refl) as [vs [H1 [H2 H3]]].
    rewrite ov_fold_neg_pos in H2. rewrite Z.opp_0 in H2.
    split; [|lia]. exists vs. split; [exact H1|]. unfold ov_digits_value. lia.
  - intros [[vs [H1 H2]] H3]. unfold ov_runres.
    assert (Hl : ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0 = nr_ok z).
    { apply Hc. exists vs. repeat split; [exact H1| |lia].
      rewrite ov_fold_neg_pos. rewrite Z.opp_0. unfold ov_digits_value in H2. lia. }
    rewrite Hl. reflexivity.
Qed.

Lemma ov_run_not_unm : forall b L ds, L < 0 -> Forall ov_in_range ds ->
  ov_runres b L ds <> nr_unmodelled.
Proof.
  intros b L ds HL Hds. destruct (ov_run_gen L ds HL Hds) as [Hc Hn].
  unfold ov_runres.
  destruct (ov_int_loop ov_java_digit10 L (Z.quot L 10) ds 0) as [r| |] eqn:E;
    [discriminate|discriminate|exact Hn].
Qed.

Lemma ov_units_U1 : forall first rest z, 48 <= first ->
  ov_java_int_units (first :: rest) z <->
  exists vs, Forall2 ov_dok (first :: rest) vs /\ z = ov_digits_value vs.
Proof.
  intros first rest z Hf. split.
  - intros [sign [ds [vs [H1 [H2 [H3 H4]]]]]].
    destruct H4 as [[Hs Hz]|[[Hs Hz]|[Hs Hz]]]; subst sign; cbn in H1.
    + subst ds. exists vs. split; [exact H3|exact Hz].
    + injection H1 as H1a H1b. lia.
    + injection H1 as H1a H1b. lia.
  - intros [vs [H1 H2]]. exists [], (first :: rest), vs. cbn.
    repeat split; [discriminate|exact H1|]. left. split; [reflexivity|exact H2].
Qed.

Lemma ov_units_U2 : forall rest z, ov_java_int_units (45 :: rest) z <->
  rest <> [] /\ exists vs, Forall2 ov_dok rest vs /\ z = - ov_digits_value vs.
Proof.
  intros rest z. split.
  - intros [sign [ds [vs [H1 [H2 [H3 H4]]]]]].
    destruct H4 as [[Hs Hz]|[[Hs Hz]|[Hs Hz]]]; subst sign; cbn in H1.
    + subst ds. exfalso. inversion H3 as [|u d us' vs' [Hd Hd0] _]. subst.
      pose proof (ov_digit10_head 45 d ltac:(unfold ov_in_range; lia) Hd Hd0). lia.
    + injection H1 as H1a H1b. lia.
    + injection H1 as H1b. subst ds. split; [exact H2|]. exists vs.
      split; [exact H3|exact Hz].
  - intros [Hne [vs [H1 H2]]]. exists [45], rest, vs. cbn.
    repeat split; [exact Hne|exact H1|]. right. right. split; [reflexivity|exact H2].
Qed.

Lemma ov_units_U3 : forall rest z, ov_java_int_units (43 :: rest) z <->
  rest <> [] /\ exists vs, Forall2 ov_dok rest vs /\ z = ov_digits_value vs.
Proof.
  intros rest z. split.
  - intros [sign [ds [vs [H1 [H2 [H3 H4]]]]]].
    destruct H4 as [[Hs Hz]|[[Hs Hz]|[Hs Hz]]]; subst sign; cbn in H1.
    + subst ds. exfalso. inversion H3 as [|u d us' vs' [Hd Hd0] _]. subst.
      pose proof (ov_digit10_head 43 d ltac:(unfold ov_in_range; lia) Hd Hd0). lia.
    + injection H1 as H1b. subst ds. split; [exact H2|]. exists vs.
      split; [exact H3|exact Hz].
    + injection H1 as H1a H1b. lia.
  - intros [Hne [vs [H1 H2]]]. exists [43], rest, vs. cbn.
    repeat split; [exact Hne|exact H1|]. right. left. split; [reflexivity|exact H2].
Qed.

Lemma ov_units_U4 : forall first rest z, ov_in_range first -> first < 48 ->
  first <> 45 -> first <> 43 -> ~ ov_java_int_units (first :: rest) z.
Proof.
  intros first rest z Hin H48 H45 H43 [sign [ds [vs [H1 [H2 [H3 H4]]]]]].
  destruct H4 as [[Hs Hz]|[[Hs Hz]|[Hs Hz]]]; subst sign; cbn in H1.
  - subst ds. inversion H3 as [|u d us' vs' [Hd Hd0] _]. subst.
    pose proof (ov_digit10_head first d Hin Hd Hd0). lia.
  - injection H1 as H1a H1b. lia.
  - injection H1 as H1a H1b. lia.
Qed.

Lemma ov_rji_main : forall lo hi us, lo < 0 -> 0 < hi -> Forall ov_in_range us ->
  (forall z, ov_read_java_integer lo hi us = nr_ok z <->
     ov_java_int_units us z /\ lo <= z <= hi)
  /\ ov_read_java_integer lo hi us <> nr_unmodelled.
Proof.
  intros lo hi us Hlo Hhi Hus. rewrite ov_rji_eq.
  destruct us as [|first rest].
  - split; [|discriminate]. intro z. split; [discriminate|].
    intros [[sign [ds [vs [H1 [H2 _]]]]] _].
    destruct sign; cbn in H1; [exact (False_rect _ (H2 (eq_sym H1))) | discriminate].
  - inversion Hus as [|f r Hf Hr]. subst.
    destruct (first <? 48) eqn:E48.
    + apply Z.ltb_lt in E48.
      destruct (first =? 45) eqn:E45.
      * apply Z.eqb_eq in E45. subst first.
        destruct rest as [|r0 rest'].
        -- split; [|discriminate]. intro z. split; [discriminate|].
           rewrite ov_units_U2. intros [[Hne _] _]. exact (False_rect _ (Hne eq_refl)).
        -- set (rest := r0 :: rest') in *.
           split; [|apply ov_run_not_unm; assumption].
           intro z. rewrite ov_run_neg by assumption. rewrite ov_units_U2.
           split.
           ++ intros [[vs [H1 H2]] H3].
              pose proof (ov_digits_nonneg rest vs 0 ltac:(lia) H1) as Hn.
              unfold ov_digits_value in H2.
              split; [split; [discriminate | exists vs; split; assumption] | lia].
           ++ intros [[Hne [vs [H1 H2]]] [H3 H4]]. split; [|exact H3]. exists vs. split; assumption.
      * destruct (first =? 43) eqn:E43.
        -- apply Z.eqb_eq in E43. subst first.
           apply Z.eqb_neq in E45.
           destruct rest as [|r0 rest'].
           ++ split; [|discriminate]. intro z. split; [discriminate|].
              rewrite ov_units_U3. intros [[Hne _] _]. exact (False_rect _ (Hne eq_refl)).
           ++ set (rest := r0 :: rest') in *.
              split; [|apply ov_run_not_unm; [lia|assumption]].
              intro z. rewrite ov_run_pos by (try lia; assumption). rewrite ov_units_U3.
              split.
              ** intros [[vs [H1 H2]] H3].
                 pose proof (ov_digits_nonneg rest vs 0 ltac:(lia) H1) as Hn.
                 unfold ov_digits_value in H2.
                 split; [split; [discriminate | exists vs; split; assumption] | lia].
              ** intros [[Hne [vs [H1 H2]]] [H3 H4]]. split; [|lia]. exists vs. split; assumption.
        -- apply Z.eqb_neq in E45, E43.
           split; [|discriminate]. intro z. split; [discriminate|].
           intros [U _]. exact (False_rect _ (ov_units_U4 first rest z Hf E48 E45 E43 U)).
    + apply Z.ltb_ge in E48.
      split; [|apply ov_run_not_unm; [lia|assumption]].
      intro z. rewrite ov_run_pos by (try lia; assumption). rewrite ov_units_U1 by lia.
      split.
      * intros [[vs [H1 H2]] H3].
        pose proof (ov_digits_nonneg _ vs 0 ltac:(lia) H1) as Hn.
        unfold ov_digits_value in H2.
        split; [exists vs; split; assumption | lia].
      * intros [[vs [H1 H2]] [H3 H4]]. split; [|lia]. exists vs. split; assumption.
Qed.

Definition ov_num_val (w : ov_where) (key s : string) (lo hi : Z) (mk : Z -> ov_value)
  : ov_read ov_value :=
  match ov_utf8_decode s with
  | None => ovr_err (ove_unmodelled w key s)
  | Some us =>
    match ov_read_java_integer lo hi us with
    | nr_ok z => ovr_ok (mk z)
    | nr_bad => ovr_err (ove_bad_number w key s)
    | nr_unmodelled => ovr_err (ove_unmodelled w key s)
    end
  end.

Lemma ov_num_iff : forall lo hi (mk : Z -> ov_value),
  (forall a b, mk a = mk b -> a = b) -> lo < 0 -> 0 < hi ->
  forall w key s z,
    ov_num_val w key s lo hi mk = ovr_ok (mk z) <->
    (ov_java_int_text s z /\ lo <= z <= hi).
Proof.
  intros lo hi mk Hinj Hlo Hhi w key s z. unfold ov_num_val.
  destruct (ov_utf8_decode s) as [us|] eqn:Ed.
  - destruct (ov_rji_main lo hi us Hlo Hhi (ov_utf8_decode_range s us Ed)) as [Hm Hn].
    destruct (ov_read_java_integer lo hi us) as [r| |] eqn:E.
    + split.
      * intro H. injection H as H. apply Hinj in H. subst r.
        destruct (proj1 (Hm z) eq_refl) as [U R]. split; [|exact R].
        exists us. split; [exact Ed|exact U].
      * intros [[us' [Ed' U]] R]. rewrite Ed in Ed'; injection Ed' as <-.
        pose proof (proj2 (Hm z) (conj U R)) as H. injection H as <-. reflexivity.
    + split; [discriminate|].
      intros [[us' [Ed' U]] R]. rewrite Ed in Ed'; injection Ed' as <-.
      pose proof (proj2 (Hm z) (conj U R)) as H. discriminate H.
    + exfalso. exact (Hn eq_refl).
  - split; [discriminate|]. intros [[us' [Ed' _]] _]. rewrite Ed in Ed'. discriminate Ed'.
Qed.

Lemma ov_num_refused : forall lo hi (mk : Z -> ov_value),
  lo < 0 -> 0 < hi ->
  forall w key s,
    ov_utf8_decode s <> None ->
    (forall z, ~ (ov_java_int_text s z /\ lo <= z <= hi)) ->
    ov_num_val w key s lo hi mk = ovr_err (ove_bad_number w key s).
Proof.
  intros lo hi mk Hlo Hhi w key s Hd Hno. unfold ov_num_val.
  destruct (ov_utf8_decode s) as [us|] eqn:Ed; [|exact (False_rect _ (Hd eq_refl))].
  destruct (ov_rji_main lo hi us Hlo Hhi (ov_utf8_decode_range s us Ed)) as [Hm Hn].
  destruct (ov_read_java_integer lo hi us) as [r| |] eqn:E.
  - exfalso. destruct (proj1 (Hm r) eq_refl) as [U R].
    apply (Hno r). split; [|exact R]. exists us. split; [exact Ed|exact U].
  - reflexivity.
  - exfalso. exact (Hn eq_refl).
Qed.

Definition ov_int_inj (a b : Z) (H : ov_int a = ov_int b) : a = b :=
  f_equal (fun v => match v with ov_int z => z | _ => 0 end) H.
Definition ov_long_inj (a b : Z) (H : ov_long a = ov_long b) : a = b :=
  f_equal (fun v => match v with ov_long z => z | _ => 0 end) H.

Lemma ov_int_ok_iff_proof : ov_int_ok_iff.
Proof.
  intros w key s z.
  exact (ov_num_iff ov_int_min ov_int_max ov_int ov_int_inj
           ltac:(unfold ov_int_min; lia) ltac:(unfold ov_int_max; lia) w key s z).
Qed.

Lemma ov_long_ok_iff_proof : ov_long_ok_iff.
Proof.
  intros w key s z.
  exact (ov_num_iff ov_long_min ov_long_max ov_long ov_long_inj
           ltac:(unfold ov_long_min; lia) ltac:(unfold ov_long_max; lia) w key s z).
Qed.

Lemma ov_int_refused_proof : ov_int_refused.
Proof.
  intros w key s Hd Hno.
  exact (ov_num_refused ov_int_min ov_int_max ov_int
           ltac:(unfold ov_int_min; lia) ltac:(unfold ov_int_max; lia) w key s Hd Hno).
Qed.

Lemma ov_long_refused_proof : ov_long_refused.
Proof.
  intros w key s Hd Hno.
  exact (ov_num_refused ov_long_min ov_long_max ov_long
           ltac:(unfold ov_long_min; lia) ltac:(unfold ov_long_max; lia) w key s Hd Hno).
Qed.

Lemma ov_read_typed_proof : ov_read_typed.
Proof.
  intros w key t v x H. unfold ov_read_value in H.
  destruct (ov_utf8_decode v) as [us|] eqn:Ed; [|discriminate H].
  pose proof (ov_utf8_decode_range v us Ed) as Hr.
  destruct t; cbv beta iota zeta in H.
  - destruct (Spec.base_mapping_eqs.opt_bool v); [|discriminate H].
    injection H as <-. exact I.
  - destruct (ov_read_java_integer ov_int_min ov_int_max us) as [r| |] eqn:E;
      try discriminate H.
    injection H as <-.
    destruct (ov_rji_main ov_int_min ov_int_max us ltac:(unfold ov_int_min; lia)
                ltac:(unfold ov_int_max; lia) Hr) as [Hm _].
    exact (proj2 (proj1 (Hm r) E)).
  - destruct (ov_read_java_integer ov_long_min ov_long_max us) as [r| |] eqn:E;
      try discriminate H.
    injection H as <-.
    destruct (ov_rji_main ov_long_min ov_long_max us ltac:(unfold ov_long_min; lia)
                ltac:(unfold ov_long_max; lia) Hr) as [Hm _].
    exact (proj2 (proj1 (Hm r) E)).
  - destruct (ov_float_ok v); [|discriminate H]. injection H as <-. exact I.
  - destruct us as [|u [|u2 us2]]; try discriminate H.
    injection H as <-. inversion Hr as [|u' l Hu _]. subst. exact Hu.
  - injection H as <-. exact I.
  - destruct (ov_read_prover v); [|discriminate H]. injection H as <-. exact I.
  - injection H as <-. exact I.
Qed.

Lemma ov_unmodelled_only_proof : ov_unmodelled_only.
Proof.
  intros w key t v w' key' v' H. unfold ov_read_value in H.
  destruct (ov_utf8_decode v) as [us|] eqn:Ed; [|reflexivity].
  exfalso.
  pose proof (ov_utf8_decode_range v us Ed) as Hr. cbv beta iota zeta in H.
  destruct t; cbv beta iota zeta in H.
  - destruct (Spec.base_mapping_eqs.opt_bool v); discriminate H.
  - destruct (ov_rji_main ov_int_min ov_int_max us ltac:(unfold ov_int_min; lia)
                ltac:(unfold ov_int_max; lia) Hr) as [_ Hn].
    destruct (ov_read_java_integer ov_int_min ov_int_max us) as [r| |]; try discriminate H.
    exact (Hn eq_refl).
  - destruct (ov_rji_main ov_long_min ov_long_max us ltac:(unfold ov_long_min; lia)
                ltac:(unfold ov_long_max; lia) Hr) as [_ Hn].
    destruct (ov_read_java_integer ov_long_min ov_long_max us) as [r| |]; try discriminate H.
    exact (Hn eq_refl).
  - destruct (ov_float_ok v); discriminate H.
  - destruct us as [|u [|u2 us2]]; discriminate H.
  - discriminate H.
  - destruct (ov_read_prover v); discriminate H.
  - discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* ASCII texts decode to their own bytes.                               *)
(* ------------------------------------------------------------------ *)

Lemma ov_ascii_units : forall l,
  forallb (fun c => Nat.ltb (ov_byte c) 128) l = true ->
  ov_utf8_units (map ov_sbyte l) = Some (map ov_ubyte l).
Proof.
  induction l as [|c l IH]; intro H; [reflexivity|].
  cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  apply Nat.ltb_lt in H1. unfold ov_byte in H1.
  assert (Hs : ov_sbyte c = ov_ubyte c).
  { unfold ov_sbyte, ov_ubyte.
    destruct (Z.of_nat (nat_of_ascii c) <? 128) eqn:E; [reflexivity|].
    apply Z.ltb_ge in E. lia. }
  cbn [map ov_utf8_units]. rewrite Hs.
  assert (Hn : (0 <=? ov_ubyte c) = true) by (apply Z.leb_le; unfold ov_ubyte; lia).
  rewrite Hn. rewrite (IH H2). reflexivity.
Qed.

Lemma ov_ascii_decodes_proof : ov_ascii_decodes.
Proof.
  intros s H. unfold ov_ascii_only in H. unfold ov_utf8_decode, ov_bytes.
  rewrite (ov_ascii_units _ H). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* UTF-8: the decoder against a reference decoder on unsigned bytes.    *)
(* ------------------------------------------------------------------ *)

Definition ovu_sg (u : Z) : Z := if u <? 128 then u else u - 256.
Definition ovu_cb (b : Z) : bool := (128 <=? b) && (b <=? 191).
Definition ovu_cp2 (b1 b2 : Z) : Z := (b1 - 192) * 64 + (b2 - 128).
Definition ovu_cp3 (b1 b2 b3 : Z) : Z := (b1 - 224) * 4096 + (b2 - 128) * 64 + (b3 - 128).
Definition ovu_cp4 (b1 b2 b3 b4 : Z) : Z :=
  (b1 - 240) * 262144 + (b2 - 128) * 4096 + (b3 - 128) * 64 + (b4 - 128).
Definition ovu_c3 (b1 b2 b3 : Z) : bool :=
  ovu_cb b2 && ovu_cb b3 && ((b1 =? 224) && (160 <=? b2) || (225 <=? b1) && (b1 <=? 239))
  && negb ((55296 <=? ovu_cp3 b1 b2 b3) && (ovu_cp3 b1 b2 b3 <=? 57343)).
Definition ovu_c4 (b1 b2 b3 b4 : Z) : bool :=
  ovu_cb b2 && ovu_cb b3 && ovu_cb b4
  && ((b1 =? 240) && (144 <=? b2) || (241 <=? b1) && (b1 <=? 243) || (b1 =? 244) && (b2 <=? 143)).

Definition ovu_app (p : list Z) (o : option (list Z)) : option (list Z) :=
  match o with Some us => Some (p ++ us) | None => None end.

Fixpoint ovu_ref (bs : list Z) : option (list Z) :=
  match bs with
  | [] => Some []
  | b1 :: r =>
      if b1 <=? 127 then ovu_app (ov_utf16_of b1) (ovu_ref r)
      else if (194 <=? b1) && (b1 <=? 223) then
        match r with
        | b2 :: r' => if ovu_cb b2 then ovu_app (ov_utf16_of (ovu_cp2 b1 b2)) (ovu_ref r') else None
        | [] => None
        end
      else if (224 <=? b1) && (b1 <=? 239) then
        match r with
        | b2 :: b3 :: r' =>
            if ovu_c3 b1 b2 b3 then ovu_app (ov_utf16_of (ovu_cp3 b1 b2 b3)) (ovu_ref r') else None
        | _ => None
        end
      else if (240 <=? b1) && (b1 <=? 247) then
        match r with
        | b2 :: b3 :: b4 :: r' =>
            if ovu_c4 b1 b2 b3 b4 then ovu_app (ov_utf16_of (ovu_cp4 b1 b2 b3 b4)) (ovu_ref r')
            else None
        | _ => None
        end
      else None
  end.

Definition ovu_dec2 (b1 b2 : Z) : option (list Z) :=
  if ov_not_cont b2 then None else Some [ov_decode2 b1 b2].
Definition ovu_rf2 (b1 b2 : Z) : option (list Z) :=
  if ovu_cb b2 then Some (ov_utf16_of (ovu_cp2 b1 b2)) else None.
Definition ovu_dec3 (b1 b2 b3 : Z) : option (list Z) :=
  if ov_malformed3 b1 b2 b3 then None
  else if ov_is_surrogate (ov_decode3 b1 b2 b3) then None
  else Some [ov_decode3 b1 b2 b3].
Definition ovu_rf3 (b1 b2 b3 : Z) : option (list Z) :=
  if ovu_c3 b1 b2 b3 then Some (ov_utf16_of (ovu_cp3 b1 b2 b3)) else None.
Definition ovu_dec4 (b1 b2 b3 b4 : Z) : option (list Z) :=
  if ov_malformed4 b2 b3 b4 || negb (ov_is_supplementary (ov_decode4 b1 b2 b3 b4)) then None
  else Some [ov_high_surrogate (ov_decode4 b1 b2 b3 b4); ov_low_surrogate (ov_decode4 b1 b2 b3 b4)].
Definition ovu_rf4 (b1 b2 b3 b4 : Z) : option (list Z) :=
  if ovu_c4 b1 b2 b3 b4 then Some (ov_utf16_of (ovu_cp4 b1 b2 b3 b4)) else None.

Fixpoint ovu_lzeqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && ovu_lzeqb a' b'
  | _, _ => false
  end.

Definition ovu_oeqb (o1 o2 : option (list Z)) : bool :=
  match o1, o2 with
  | Some a, Some b => ovu_lzeqb a b
  | None, None => true
  | _, _ => false
  end.

Lemma ovu_lzeqb_eq : forall a b, ovu_lzeqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. subst. f_equal. apply IH. exact H2.
Qed.

Lemma ovu_oeqb_eq : forall a b, ovu_oeqb a b = true -> a = b.
Proof.
  intros [a|] [b|] H; cbn in H; try discriminate; [|reflexivity].
  f_equal. apply ovu_lzeqb_eq. exact H.
Qed.

Definition ovu_zr (a : Z) (n : nat) : list Z := map (fun k => a + Z.of_nat k) (seq 0 n).

Lemma ovu_zr_in : forall a n m u, Z.of_nat n = m -> a <= u < a + m -> In u (ovu_zr a n).
Proof.
  intros a n m u Hm Hu. subst m. unfold ovu_zr. apply in_map_iff.
  exists (Z.to_nat (u - a)). split; [lia|]. apply in_seq. lia.
Qed.

Definition ovu_fbyte (u : Z) : bool :=
  Bool.eqb (0 <=? ovu_sg u) (u <=? 127)
  && Bool.eqb ((Z.shiftr (ovu_sg u) 5 =? -2) && negb (Z.land (ovu_sg u) 30 =? 0))
              ((194 <=? u) && (u <=? 223))
  && Bool.eqb (Z.shiftr (ovu_sg u) 4 =? -2) ((224 <=? u) && (u <=? 239))
  && Bool.eqb (Z.shiftr (ovu_sg u) 3 =? -2) ((240 <=? u) && (u <=? 247))
  && Bool.eqb (Z.land (ovu_sg u) 192 =? 128) (ovu_cb u).

Lemma ovu_K1 : forallb ovu_fbyte (ovu_zr 0 256) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ovu_K2 : forallb (fun u1 => forallb (fun u2 => ovu_oeqb (ovu_dec2 (ovu_sg u1) (ovu_sg u2))
                                                   (ovu_rf2 u1 u2)) (ovu_zr 0 256))
                       (ovu_zr 194 30) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ovu_K3 : forallb (fun u1 => forallb (fun u2 => forallb (fun u3 =>
                 ovu_oeqb (ovu_dec3 (ovu_sg u1) (ovu_sg u2) (ovu_sg u3)) (ovu_rf3 u1 u2 u3))
                 (ovu_zr 0 256)) (ovu_zr 0 256)) (ovu_zr 224 16) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ovu_K4 : forallb (fun u1 => forallb (fun u2 => forallb (fun u3 => forallb (fun u4 =>
                 ovu_oeqb (ovu_dec4 (ovu_sg u1) (ovu_sg u2) (ovu_sg u3) (ovu_sg u4))
                          (ovu_rf4 u1 u2 u3 u4))
                 (ovu_zr 128 64)) (ovu_zr 128 64)) (ovu_zr 128 64)) (ovu_zr 240 8) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ovu_byte : forall u, 0 <= u <= 255 -> ovu_fbyte u = true.
Proof.
  intros u Hu. apply (ov_forallb_in _ _ ovu_K1). apply (ovu_zr_in _ 256 256 _ eq_refl). lia.
Qed.

Lemma ovu_L1 : forall u, 0 <= u <= 255 -> (0 <=? ovu_sg u) = (u <=? 127).
Proof.
  intros u Hu. pose proof (ovu_byte u Hu) as H. unfold ovu_fbyte in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[[H _] _] _] _].
  apply Bool.eqb_prop. exact H.
Qed.

Lemma ovu_L2 : forall u, 0 <= u <= 255 ->
  ((Z.shiftr (ovu_sg u) 5 =? -2) && negb (Z.land (ovu_sg u) 30 =? 0)) = ((194 <=? u) && (u <=? 223)).
Proof.
  intros u Hu. pose proof (ovu_byte u Hu) as H. unfold ovu_fbyte in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[[_ H] _] _] _].
  apply Bool.eqb_prop. exact H.
Qed.

Lemma ovu_L3 : forall u, 0 <= u <= 255 ->
  (Z.shiftr (ovu_sg u) 4 =? -2) = ((224 <=? u) && (u <=? 239)).
Proof.
  intros u Hu. pose proof (ovu_byte u Hu) as H. unfold ovu_fbyte in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[_ H] _] _].
  apply Bool.eqb_prop. exact H.
Qed.

Lemma ovu_L4 : forall u, 0 <= u <= 255 ->
  (Z.shiftr (ovu_sg u) 3 =? -2) = ((240 <=? u) && (u <=? 247)).
Proof.
  intros u Hu. pose proof (ovu_byte u Hu) as H. unfold ovu_fbyte in H.
  repeat rewrite andb_true_iff in H. destruct H as [[_ H] _].
  apply Bool.eqb_prop. exact H.
Qed.

Lemma ovu_Lc : forall u, 0 <= u <= 255 -> (Z.land (ovu_sg u) 192 =? 128) = ovu_cb u.
Proof.
  intros u Hu. pose proof (ovu_byte u Hu) as H. unfold ovu_fbyte in H.
  repeat rewrite andb_true_iff in H. destruct H as [_ H].
  apply Bool.eqb_prop. exact H.
Qed.

Lemma ovu_S2 : forall u1 u2, 194 <= u1 <= 223 -> 0 <= u2 <= 255 ->
  ovu_dec2 (ovu_sg u1) (ovu_sg u2) = ovu_rf2 u1 u2.
Proof.
  intros u1 u2 H1 H2. apply ovu_oeqb_eq.
  pose proof (ov_forallb_in _ _ ovu_K2 u1 ltac:(apply (ovu_zr_in _ 30 30 _ eq_refl); lia)) as H.
  cbv beta in H. exact (ov_forallb_in _ _ H u2 ltac:(apply (ovu_zr_in _ 256 256 _ eq_refl); lia)).
Qed.

Lemma ovu_S3 : forall u1 u2 u3, 224 <= u1 <= 239 -> 0 <= u2 <= 255 -> 0 <= u3 <= 255 ->
  ovu_dec3 (ovu_sg u1) (ovu_sg u2) (ovu_sg u3) = ovu_rf3 u1 u2 u3.
Proof.
  intros u1 u2 u3 H1 H2 H3. apply ovu_oeqb_eq.
  pose proof (ov_forallb_in _ _ ovu_K3 u1 ltac:(apply (ovu_zr_in _ 16 16 _ eq_refl); lia)) as H.
  cbv beta in H.
  pose proof (ov_forallb_in _ _ H u2 ltac:(apply (ovu_zr_in _ 256 256 _ eq_refl); lia)) as H'.
  cbv beta in H'.
  exact (ov_forallb_in _ _ H' u3 ltac:(apply (ovu_zr_in _ 256 256 _ eq_refl); lia)).
Qed.

Lemma ovu_S4 : forall u1 u2 u3 u4, 240 <= u1 <= 247 -> 0 <= u2 <= 255 -> 0 <= u3 <= 255 ->
  0 <= u4 <= 255 ->
  ovu_dec4 (ovu_sg u1) (ovu_sg u2) (ovu_sg u3) (ovu_sg u4) = ovu_rf4 u1 u2 u3 u4.
Proof.
  intros u1 u2 u3 u4 H1 H2 H3 H4.
  destruct (ovu_cb u2 && ovu_cb u3 && ovu_cb u4) eqn:C.
  - apply ovu_oeqb_eq.
    apply andb_true_iff in C as [C C4]. apply andb_true_iff in C as [C2 C3].
    unfold ovu_cb in C2, C3, C4. apply andb_true_iff in C2, C3, C4.
    destruct C2 as [C2 C2'], C3 as [C3 C3'], C4 as [C4 C4'].
    apply Z.leb_le in C2, C2', C3, C3', C4, C4'.
    pose proof (ov_forallb_in _ _ ovu_K4 u1 ltac:(apply (ovu_zr_in _ 8 8 _ eq_refl); lia)) as H.
    cbv beta in H.
    pose proof (ov_forallb_in _ _ H u2 ltac:(apply (ovu_zr_in _ 64 64 _ eq_refl); lia)) as H'.
    cbv beta in H'.
    pose proof (ov_forallb_in _ _ H' u3 ltac:(apply (ovu_zr_in _ 64 64 _ eq_refl); lia)) as H''.
    cbv beta in H''.
    exact (ov_forallb_in _ _ H'' u4 ltac:(apply (ovu_zr_in _ 64 64 _ eq_refl); lia)).
  - unfold ovu_dec4, ovu_rf4, ovu_c4, ov_malformed4.
    rewrite (ovu_Lc u2 H2), (ovu_Lc u3 H3), (ovu_Lc u4 H4).
    destruct (ovu_cb u2), (ovu_cb u3), (ovu_cb u4); cbn [andb] in C; try discriminate C;
      cbn [andb orb negb]; reflexivity.
Qed.

Definition ovu_rng (b : Z) : Prop := 0 <= b <= 255.

Lemma ovu_A : forall n bs, (List.length bs <= n)%nat -> Forall ovu_rng bs ->
  ov_utf8_units (map ovu_sg bs) = ovu_ref bs.
Proof.
  induction n as [|n IH]; intros bs Hl Hf.
  - destruct bs; [reflexivity | cbn in Hl; lia].
  - destruct bs as [|b1 r]; [reflexivity|].
    inversion Hf as [|x y Hb1 Hr]; subst.
    unfold ovu_rng in Hb1.
    cbn [map ov_utf8_units ovu_ref].
    rewrite (ovu_L1 b1 Hb1). destruct (b1 <=? 127) eqn:E1.
    + rewrite (IH r ltac:(cbn in Hl; lia) Hr).
      apply Z.leb_le in E1.
      assert (Hs : ovu_sg b1 = b1) by (unfold ovu_sg; rewrite (proj2 (Z.ltb_lt b1 128)) by lia; reflexivity).
      assert (Hu : ov_utf16_of b1 = [b1])
        by (unfold ov_utf16_of; rewrite (proj2 (Z.ltb_lt b1 65536)) by lia; reflexivity).
      rewrite Hs, Hu. destruct (ovu_ref r); reflexivity.
    + rewrite (ovu_L2 b1 Hb1). destruct ((194 <=? b1) && (b1 <=? 223)) eqn:E2.
      * apply andb_true_iff in E2 as [E2 E2']. apply Z.leb_le in E2, E2'.
        destruct r as [|b2 r']; [reflexivity|].
        inversion Hr as [|x y Hb2 Hr']; subst. unfold ovu_rng in Hb2.
        cbn [map].
        rewrite (IH r' ltac:(cbn in Hl; lia) Hr').
        pose proof (ovu_S2 b1 b2 ltac:(lia) Hb2) as H.
        unfold ovu_dec2, ovu_rf2 in H.
        destruct (ov_not_cont (ovu_sg b2)); destruct (ovu_cb b2); try discriminate H; try reflexivity.
        injection H as H. rewrite <- H. destruct (ovu_ref r'); reflexivity.
      * rewrite (ovu_L3 b1 Hb1). destruct ((224 <=? b1) && (b1 <=? 239)) eqn:E3.
        -- apply andb_true_iff in E3 as [E3 E3']. apply Z.leb_le in E3, E3'.
           destruct r as [|b2 [|b3 r']]; try reflexivity.
           inversion Hr as [|x y Hb2 Hr2]; subst. inversion Hr2 as [|x y Hb3 Hr']; subst.
           unfold ovu_rng in Hb2, Hb3.
           cbn [map].
           rewrite (IH r' ltac:(cbn in Hl; lia) Hr').
           pose proof (ovu_S3 b1 b2 b3 ltac:(lia) Hb2 Hb3) as H.
           unfold ovu_dec3, ovu_rf3 in H.
           destruct (ov_malformed3 (ovu_sg b1) (ovu_sg b2) (ovu_sg b3));
             [destruct (ovu_c3 b1 b2 b3); [discriminate H | reflexivity]|].
           destruct (ov_is_surrogate (ov_decode3 (ovu_sg b1) (ovu_sg b2) (ovu_sg b3)));
             [destruct (ovu_c3 b1 b2 b3); [discriminate H | reflexivity]|].
           destruct (ovu_c3 b1 b2 b3); [|discriminate H].
           injection H as H. rewrite <- H. destruct (ovu_ref r'); reflexivity.
        -- rewrite (ovu_L4 b1 Hb1). destruct ((240 <=? b1) && (b1 <=? 247)) eqn:E4; [|reflexivity].
           apply andb_true_iff in E4 as [E4 E4']. apply Z.leb_le in E4, E4'.
           destruct r as [|b2 [|b3 [|b4 r']]]; try reflexivity.
           inversion Hr as [|x y Hb2 Hr2]; subst. inversion Hr2 as [|x y Hb3 Hr3]; subst.
           inversion Hr3 as [|x y Hb4 Hr']; subst.
           unfold ovu_rng in Hb2, Hb3, Hb4.
           cbn [map].
           rewrite (IH r' ltac:(cbn in Hl; lia) Hr').
           pose proof (ovu_S4 b1 b2 b3 b4 ltac:(lia) Hb2 Hb3 Hb4) as H.
           unfold ovu_dec4, ovu_rf4 in H.
           destruct (ov_malformed4 (ovu_sg b2) (ovu_sg b3) (ovu_sg b4)
                     || negb (ov_is_supplementary
                                (ov_decode4 (ovu_sg b1) (ovu_sg b2) (ovu_sg b3) (ovu_sg b4))));
             [destruct (ovu_c4 b1 b2 b3 b4); [discriminate H | reflexivity]|].
           destruct (ovu_c4 b1 b2 b3 b4); [|discriminate H].
           injection H as H. rewrite <- H. destruct (ovu_ref r'); reflexivity.
Qed.

(* The grammar side. *)

Lemma ovu_text_nil : ov_utf8_text [] [].
Proof. exists []. repeat split; constructor. Qed.

Lemma ovu_text_cons : forall pre cp rest us,
  ov_utf8_seq pre cp -> ov_utf8_text rest us ->
  ov_utf8_text (pre ++ rest) (ov_utf16_of cp ++ us).
Proof.
  intros pre cp rest us Hs [parts [Hb [Hf Hu]]].
  exists ((pre, cp) :: parts). cbn. split; [rewrite Hb; reflexivity|]. split.
  - constructor; assumption.
  - rewrite Hu. reflexivity.
Qed.

Lemma ovu_text_inv : forall bs us, ov_utf8_text bs us ->
  (bs = [] /\ us = []) \/
  exists pre cp rest us', bs = pre ++ rest /\ ov_utf8_seq pre cp /\ ov_utf8_text rest us'
                          /\ us = ov_utf16_of cp ++ us'.
Proof.
  intros bs us [parts [Hb [Hf Hu]]].
  destruct parts as [|[pre cp] parts].
  - left. cbn in Hb, Hu. split; assumption.
  - right. inversion Hf as [|x y Hs Hf']; subst.
    exists pre, cp, (List.concat (map fst parts)),
      (List.concat (map (fun p => ov_utf16_of (snd p)) parts)).
    cbn. split; [reflexivity|]. split; [exact Hs|]. split; [|reflexivity].
    exists parts. split; [reflexivity | split; [exact Hf' | reflexivity]].
Qed.

Ltac ovu_zb :=
  repeat (match goal with
          | |- context [?a <=? ?b] =>
              first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
          | |- context [?a =? ?b] =>
              first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
          | |- context [?a <? ?b] =>
              first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
          end; cbn [andb orb negb]).

Ltac ovu_bp H :=
  do 4 (rewrite ?andb_true_iff, ?orb_true_iff, ?andb_false_iff, ?orb_false_iff,
            ?negb_true_iff, ?negb_false_iff, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq,
            ?Z.ltb_lt, ?Z.ltb_ge in H).

Lemma ovu_B1 : forall n bs us, (List.length bs <= n)%nat -> Forall ovu_rng bs ->
  ovu_ref bs = Some us -> ov_utf8_text bs us.
Proof.
  induction n as [|n IH]; intros bs us Hl Hf H.
  - destruct bs; [cbn in H; injection H as <-; exact ovu_text_nil | cbn in Hl; lia].
  - destruct bs as [|b1 r]; [cbn in H; injection H as <-; exact ovu_text_nil|].
    inversion Hf as [|x y Hb1 Hr]; subst. unfold ovu_rng in Hb1.
    cbn [ovu_ref] in H.
    destruct (b1 <=? 127) eqn:E1.
    + destruct (ovu_ref r) as [us'|] eqn:Er; [|discriminate H]. cbn in H. injection H as <-.
      apply Z.leb_le in E1.
      change (b1 :: r) with ([b1] ++ r). apply ovu_text_cons.
      * left. exists b1. split; [reflexivity|]. split; [lia|reflexivity].
      * exact (IH r us' ltac:(cbn in Hl; lia) Hr Er).
    + destruct ((194 <=? b1) && (b1 <=? 223)) eqn:E2.
      * destruct r as [|b2 r']; [discriminate H|].
        inversion Hr as [|x y Hb2 Hr']; subst.
        destruct (ovu_cb b2) eqn:C; [|discriminate H].
        destruct (ovu_ref r') as [us'|] eqn:Er; [|discriminate H]. cbn in H. injection H as <-.
        change (b1 :: b2 :: r') with ([b1; b2] ++ r'). apply ovu_text_cons.
        -- right. left. exists b1, b2. split; [reflexivity|].
           unfold ovu_cb in C. ovu_bp E1. ovu_bp E2. ovu_bp C.
           unfold ov_cont, ovu_cp2. lia.
        -- exact (IH r' us' ltac:(cbn in Hl; lia) Hr' Er).
      * destruct ((224 <=? b1) && (b1 <=? 239)) eqn:E3.
        -- destruct r as [|b2 [|b3 r']]; try discriminate H.
           inversion Hr as [|x y Hb2 Hr2]; subst. inversion Hr2 as [|x y Hb3 Hr']; subst.
           destruct (ovu_c3 b1 b2 b3) eqn:C; [|discriminate H].
           destruct (ovu_ref r') as [us'|] eqn:Er; [|discriminate H]. cbn in H. injection H as <-.
           change (b1 :: b2 :: b3 :: r') with ([b1; b2; b3] ++ r'). apply ovu_text_cons.
           ++ right. right. left. exists b1, b2, b3. split; [reflexivity|].
              unfold ovu_c3, ovu_cb, ovu_cp3 in C. ovu_bp E3. ovu_bp C.
              unfold ov_cont, ovu_cp3. lia.
           ++ exact (IH r' us' ltac:(cbn in Hl; lia) Hr' Er).
        -- destruct ((240 <=? b1) && (b1 <=? 247)) eqn:E4; [|discriminate H].
           destruct r as [|b2 [|b3 [|b4 r']]]; try discriminate H.
           inversion Hr as [|x y Hb2 Hr2]; subst. inversion Hr2 as [|x y Hb3 Hr3]; subst.
           inversion Hr3 as [|x y Hb4 Hr']; subst.
           destruct (ovu_c4 b1 b2 b3 b4) eqn:C; [|discriminate H].
           destruct (ovu_ref r') as [us'|] eqn:Er; [|discriminate H]. cbn in H. injection H as <-.
           change (b1 :: b2 :: b3 :: b4 :: r') with ([b1; b2; b3; b4] ++ r'). apply ovu_text_cons.
           ++ right. right. right. exists b1, b2, b3, b4. split; [reflexivity|].
              unfold ovu_c4, ovu_cb in C. ovu_bp E4. ovu_bp C.
              unfold ov_cont, ovu_cp4. lia.
           ++ exact (IH r' us' ltac:(cbn in Hl; lia) Hr' Er).
Qed.

Lemma ovu_B2 : forall n bs us, (List.length bs <= n)%nat -> ov_utf8_text bs us -> ovu_ref bs = Some us.
Proof.
  induction n as [|n IH]; intros bs us Hl H;
    (apply ovu_text_inv in H as [[-> ->]|[pre [cp [rest [us' [-> [Hs [Ht ->]]]]]]]];
     [reflexivity|]);
    (destruct Hs as [[b1 [-> [Hb ->]]]
                    |[[b1 [b2 [-> [Hb1 [Hb2 ->]]]]]
                    |[[b1 [b2 [b3 [-> [Hb12 [Hb3 [-> Hns]]]]]]]
                    |[b1 [b2 [b3 [b4 [-> [Hb12 [Hb3 [Hb4 ->]]]]]]]]]]]);
    try (cbn in Hl; lia).
  - cbn [app ovu_ref]. rewrite (IH rest us' ltac:(cbn in Hl; lia) Ht).
    ovu_zb. reflexivity.
  - cbn [app ovu_ref]. rewrite (IH rest us' ltac:(cbn in Hl; lia) Ht).
    unfold ov_cont in Hb2. unfold ovu_cb, ovu_cp2. ovu_zb. reflexivity.
  - cbn [app ovu_ref]. rewrite (IH rest us' ltac:(cbn in Hl; lia) Ht).
    unfold ov_cont in Hb12, Hb3. unfold ovu_c3, ovu_cb, ovu_cp3.
    destruct (Z_lt_le_dec ((b1 - 224) * 4096 + (b2 - 128) * 64 + (b3 - 128)) 55296);
    destruct Hb12 as [[? ?]|[? ?]]; first [exfalso; lia | ovu_zb; reflexivity].
  - cbn [app ovu_ref]. rewrite (IH rest us' ltac:(cbn in Hl; lia) Ht).
    unfold ov_cont in Hb12, Hb3, Hb4. unfold ovu_c4, ovu_cb, ovu_cp4.
    destruct Hb12 as [[? ?]|[[? ?]|[? ?]]]; first [exfalso; lia | ovu_zb; reflexivity].
Qed.

Lemma ovu_decode_ref : forall s, ov_utf8_decode s = ovu_ref (ov_bytes s).
Proof.
  intro s. unfold ov_utf8_decode, ov_bytes.
  rewrite <- (ovu_A _ _ (Nat.le_refl _)).
  - rewrite map_map. reflexivity.
  - apply Forall_forall. intros b Hb. apply in_map_iff in Hb as [c [<- _]].
    unfold ovu_rng, ov_ubyte. pose proof (nat_ascii_bounded c). lia.
Qed.

Lemma ov_utf8_decode_spec_proof : ov_utf8_decode_spec.
Proof.
  intros s us. rewrite ovu_decode_ref. split; intro H.
  - apply (ovu_B1 _ _ _ (Nat.le_refl _)); [|exact H].
    apply Forall_forall. intros b Hb. unfold ov_bytes in Hb. apply in_map_iff in Hb as [c [<- _]].
    unfold ovu_rng, ov_ubyte. pose proof (nat_ascii_bounded c). lia.
  - exact (ovu_B2 _ _ _ (Nat.le_refl _) H).
Qed.

(* ------------------------------------------------------------------ *)
(* Float reader against the grammar.                                    *)
(* ------------------------------------------------------------------ *)

Lemma ovf_in_iff : forall c cs, ov_in c cs = true <-> In c (list_ascii_of_string cs).
Proof.
  intros c cs. unfold ov_in. rewrite existsb_exists. split.
  - intros [x [Hx He]]. apply Ascii.eqb_eq in He. subst. exact Hx.
  - intros H. exists c. split; [exact H | apply Ascii.eqb_refl].
Qed.

Ltac ovf_inl H :=
  cbn [In list_ascii_of_string] in H;
  repeat match type of H with
         | _ \/ _ => destruct H as [H|H]
         end;
  try contradiction; subst.

Definition ovf_hdnot (p : ascii -> bool) (b : list ascii) : Prop :=
  match b with [] => True | c :: _ => p c = false end.

Lemma ovf_span_spec : forall p l a b, ov_span p l = (a, b) ->
  l = a ++ b /\ Forall (fun c => p c = true) a /\ ovf_hdnot p b.
Proof.
  intros p l. induction l as [|c l IH]; intros a b H.
  - cbn in H. injection H as <- <-. split; [reflexivity | split; [constructor | exact I]].
  - cbn in H. destruct (p c) eqn:Pc.
    + destruct (ov_span p l) as [a' b'] eqn:E. injection H as <- <-.
      destruct (IH a' b' eq_refl) as [Hl [Hf Hb]].
      split; [rewrite Hl; reflexivity | split; [constructor; assumption | exact Hb]].
    + injection H as <- <-. split; [reflexivity | split; [constructor | exact Pc]].
Qed.

Lemma ovf_span_eq : forall p a b, Forall (fun c => p c = true) a -> ovf_hdnot p b ->
  ov_span p (a ++ b) = (a, b).
Proof.
  intros p a b Ha Hb. induction Ha as [|c a Hc Ha IH].
  - destruct b as [|c b]; [reflexivity|]. cbn in Hb |- *. rewrite Hb. reflexivity.
  - cbn. rewrite Hc. rewrite IH. reflexivity.
Qed.

Lemma ovf_ne : forall {A : Type} (l : list A), ov_nonempty l = true <-> l <> [].
Proof.
  intros A [|x l]; cbn; split; intro H; try discriminate; try reflexivity.
  - exfalso. apply H. reflexivity.
Qed.

Lemma ovf_drop_sign_split : forall l, exists sg, l = sg ++ ov_drop_sign l /\ ov_sign_text sg.
Proof.
  intros [|c r].
  - exists []. split; [reflexivity | left; reflexivity].
  - unfold ov_drop_sign. destruct (ov_in c "+-") eqn:E.
    + exists [c]. split; [reflexivity|]. apply ovf_in_iff in E.
      cbn [In list_ascii_of_string] in E.
      destruct E as [<-|[<-|[]]]; [right; left | right; right]; reflexivity.
    + exists []. split; [reflexivity | left; reflexivity].
Qed.

Lemma ovf_drop_sign_app : forall sg l, ov_sign_text sg -> ovf_hdnot (fun c => ov_in c "+-") l ->
  ov_drop_sign (sg ++ l) = l.
Proof.
  intros sg l [->|[->| ->]] Hl; [|reflexivity|reflexivity].
  destruct l as [|c l]; [reflexivity|]. change (ov_in c "+-" = false) in Hl.
  unfold ov_drop_sign. cbn [app].
  rewrite Hl. reflexivity.
Qed.

Lemma ovf_suffix_iff : forall l, ov_float_suffix l = true <-> ov_suffix_text l.
Proof.
  intros [|c [|d l]]; unfold ov_float_suffix, ov_suffix_text.
  - split; intro H; [left; reflexivity | reflexivity].
  - split; intro H.
    + right. exists c. split; [reflexivity|]. apply ovf_in_iff in H. exact H.
    + destruct H as [H|[c' [H Hi]]]; [discriminate H|]. injection H as <-.
      apply ovf_in_iff. exact Hi.
  - split; intro H; [discriminate H|]. destruct H as [H|[c' [H _]]]; discriminate H.
Qed.

Lemma ovf_digit_nosign : forall c, ov_is_digit c = true -> ov_in c "+-" = false.
Proof.
  intros c H. destruct (ov_in c "+-") eqn:E; [|reflexivity].
  apply ovf_in_iff in E. ovf_inl E; vm_compute in H; discriminate H.
Qed.

Lemma ovf_exp_iff : forall l, ov_float_exponent l = true <->
  exists r sfx, l = r ++ sfx /\ ov_signed_integer_text r /\ ov_suffix_text sfx.
Proof.
  intro l. split.
  - intro H. unfold ov_float_exponent in H.
    destruct (ovf_drop_sign_split l) as [sg [Hl Hsg]].
    destruct (ov_span ov_is_digit (ov_drop_sign l)) as [ds rest] eqn:S.
    apply ovf_span_spec in S as [Hd [Hf _]].
    cbv beta iota in H. apply andb_true_iff in H as [Hn Hs].
    exists (sg ++ ds), rest. split; [|split].
    + rewrite Hd in Hl. rewrite Hl at 1. rewrite app_assoc. reflexivity.
    + exists sg, ds. split; [reflexivity|]. split; [exact Hsg|]. split; [|exact Hf].
      apply ovf_ne. exact Hn.
    + apply ovf_suffix_iff. exact Hs.
  - intros [r [sfx [-> [[sg [ds [-> [Hsg [Hne Hds]]]]] Hsfx]]]].
    unfold ov_float_exponent. rewrite <- app_assoc.
    rewrite (ovf_drop_sign_app sg (ds ++ sfx) Hsg).
    2:{ destruct ds as [|c ds]; [contradiction|]. cbn. inversion Hds; subst.
        apply ovf_digit_nosign. assumption. }
    rewrite (ovf_span_eq ov_is_digit ds sfx Hds).
    2:{ destruct Hsfx as [->|[c [-> Hc]]]; [exact I|]. ovf_inl Hc; reflexivity. }
    cbv beta iota. apply andb_true_iff. split; [apply ovf_ne; exact Hne|].
    apply ovf_suffix_iff. exact Hsfx.
Qed.

Definition ovf_ex_text (ex : list ascii) : Prop :=
  ex = [] \/ exists e r, ex = e :: r /\ In e ["e"; "E"]%char /\ ov_signed_integer_text r.

Definition ovf_tail (r2 : list ascii) : bool :=
  match r2 with
  | c :: r => if ov_in c "eE" then ov_float_exponent r else ov_float_suffix r2
  | [] => true
  end.

Lemma ovf_tail_iff : forall r2, ovf_tail r2 = true <->
  exists ex sfx, r2 = ex ++ sfx /\ ovf_ex_text ex /\ ov_suffix_text sfx.
Proof.
  intro r2. split.
  - intro H. destruct r2 as [|c r].
    + exists [], []. split; [reflexivity|]. split; [left; reflexivity | left; reflexivity].
    + unfold ovf_tail in H. destruct (ov_in c "eE") eqn:E.
      * apply ovf_exp_iff in H as [r0 [sfx [-> [Hr Hs]]]].
        exists (c :: r0), sfx. split; [reflexivity|]. split; [|exact Hs].
        right. exists c, r0. split; [reflexivity|]. split; [|exact Hr].
        apply ovf_in_iff in E. exact E.
      * exists [], (c :: r). split; [reflexivity|]. split; [left; reflexivity|].
        apply ovf_suffix_iff. exact H.
  - intros [ex [sfx [-> [[->|[e [r [-> [He Hr]]]]] Hs]]]].
    + cbn [app]. destruct Hs as [->|[c [-> Hc]]]; [reflexivity|]. ovf_inl Hc; reflexivity.
    + cbn [app]. unfold ovf_tail. rewrite (proj2 (ovf_in_iff e "eE") He).
      apply ovf_exp_iff. exists r, sfx. split; [reflexivity|]. split; assumption.
Qed.

Definition ovf_pt (p : ascii -> bool) (r1 : list ascii) : list ascii * list ascii :=
  match r1 with
  | c :: r => if Ascii.eqb c "."%char then ov_span p r else ([], r1)
  | [] => ([], [])
  end.

Lemma ovf_pt_spec : forall p r1 d2 r2, ovf_pt p r1 = (d2, r2) ->
  (r1 = "."%char :: d2 ++ r2 /\ Forall (fun c => p c = true) d2) \/ (d2 = [] /\ r2 = r1).
Proof.
  intros p r1 d2 r2 H. unfold ovf_pt in H. destruct r1 as [|c r].
  - injection H as <- <-. right. split; reflexivity.
  - destruct (Ascii.eqb c ".") eqn:E.
    + apply Ascii.eqb_eq in E. subst c. left.
      destruct (ovf_span_spec p r d2 r2 H) as [-> [Hf _]]. split; [reflexivity | exact Hf].
    + injection H as <- <-. right. split; reflexivity.
Qed.

Lemma ovf_dec_eq : forall l, ov_float_decimal l =
  let (d1, r1) := ov_span ov_is_digit l in
  let (d2, r2) := ovf_pt ov_is_digit r1 in
  (ov_nonempty d1 || ov_nonempty d2) && ovf_tail r2.
Proof. reflexivity. Qed.

Definition ovf_htail (r2 : list ascii) : bool :=
  match r2 with
  | c :: r => ov_in c "pP" && ov_float_exponent r
  | [] => false
  end.

Lemma ovf_hex_eq : forall l, ov_float_hex l =
  let (h1, r1) := ov_span ov_is_hex l in
  let (h2, r2) := ovf_pt ov_is_hex r1 in
  (ov_nonempty h1 || ov_nonempty h2) && ovf_htail r2.
Proof. reflexivity. Qed.

Lemma ovf_app_ne : forall (a b : list ascii), ov_nonempty a || ov_nonempty b = true -> a ++ b <> [].
Proof.
  intros a b H. apply orb_true_iff in H as [H|H]; apply ovf_ne in H.
  - destruct a; [contradiction | discriminate].
  - destruct a; [exact H | discriminate].
Qed.

Lemma ovf_ne_app : forall (a b : list ascii), a ++ b <> [] -> ov_nonempty a || ov_nonempty b = true.
Proof.
  intros [|x a] [|y b] H; try reflexivity. exfalso. apply H. reflexivity.
Qed.

Lemma ovf_dec_sound : forall l, ov_float_decimal l = true -> ov_float_decimal_text l.
Proof.
  intros l H. rewrite ovf_dec_eq in H.
  destruct (ov_span ov_is_digit l) as [d1 r1] eqn:S1.
  apply ovf_span_spec in S1 as [Hl [Hd1 _]].
  cbv beta iota in H.
  destruct (ovf_pt ov_is_digit r1) as [d2 r2] eqn:S2.
  cbv beta iota in H. apply andb_true_iff in H as [Hn Ht].
  apply ovf_tail_iff in Ht as [ex [sfx [Hr2 [Hex Hs]]]].
  apply ovf_pt_spec in S2 as [[Hr1 Hd2]|[-> ->]].
  - exists d1, ["."%char], d2, ex, sfx.
    split; [rewrite Hl, Hr1, Hr2; reflexivity|].
    split; [exact Hd1|]. split; [right; reflexivity|]. split; [exact Hd2|].
    split; [intro E; discriminate E|]. split; [apply ovf_app_ne; exact Hn|].
    split; assumption.
  - exists d1, [], [], ex, sfx.
    split; [rewrite Hl, Hr2; reflexivity|].
    split; [exact Hd1|]. split; [left; reflexivity|]. split; [constructor|].
    split; [intros _; reflexivity|]. split; [apply ovf_app_ne; exact Hn|].
    split; assumption.
Qed.

Lemma ovf_es : forall ex sfx, ovf_ex_text ex -> ov_suffix_text sfx ->
  ovf_hdnot ov_is_digit (ex ++ sfx) /\ ovf_pt ov_is_digit (ex ++ sfx) = ([], ex ++ sfx).
Proof.
  intros ex sfx [->|[e [r [-> [He _]]]]] Hs.
  - destruct Hs as [->|[c [-> Hc]]]; [split; [exact I | reflexivity]|].
    ovf_inl Hc; split; reflexivity.
  - ovf_inl He; split; reflexivity.
Qed.

Lemma ovf_dec_complete : forall l, ov_float_decimal_text l -> ov_float_decimal l = true.
Proof.
  intros l [d1 [pt [d2 [ex [sfx [-> [Hd1 [Hpt [Hd2 [Hpd [Hne [Hex Hs]]]]]]]]]]]].
  rewrite ovf_dec_eq.
  assert (Ht : ovf_tail (ex ++ sfx) = true)
    by (apply ovf_tail_iff; exists ex, sfx; split; [reflexivity | split; assumption]).
  destruct (ovf_es ex sfx Hex Hs) as [Hh Hp].
  destruct Hpt as [->| ->].
  - rewrite (Hpd eq_refl) in Hne |- *. cbn [app].
    rewrite (ovf_span_eq ov_is_digit d1 (ex ++ sfx) Hd1 Hh).
    cbv beta iota. rewrite Hp. cbv beta iota. rewrite Ht, andb_true_r.
    apply ovf_ne_app. exact Hne.
  - cbn [app].
    rewrite (ovf_span_eq ov_is_digit d1 ("."%char :: d2 ++ ex ++ sfx) Hd1 eq_refl).
    cbv beta iota. cbn [ovf_pt]. rewrite Ascii.eqb_refl.
    rewrite (ovf_span_eq ov_is_digit d2 (ex ++ sfx) Hd2 Hh).
    cbv beta iota. rewrite Ht, andb_true_r.
    apply ovf_ne_app. exact Hne.
Qed.

Definition ovf_hex_rest (l : list ascii) : Prop :=
  exists h1 pt h2 pe r sfx,
    l = h1 ++ pt ++ h2 ++ pe :: r ++ sfx
    /\ ov_hex_text h1 /\ ov_point_text pt /\ ov_hex_text h2
    /\ (pt = [] -> h2 = []) /\ h1 ++ h2 <> []
    /\ In pe ["p"; "P"]%char /\ ov_signed_integer_text r
    /\ ov_suffix_text sfx.

Lemma ovf_hex_sound : forall l, ov_float_hex l = true -> ovf_hex_rest l.
Proof.
  intros l H. rewrite ovf_hex_eq in H.
  destruct (ov_span ov_is_hex l) as [h1 r1] eqn:S1.
  apply ovf_span_spec in S1 as [Hl [Hh1 _]].
  cbv beta iota in H.
  destruct (ovf_pt ov_is_hex r1) as [h2 r2] eqn:S2.
  cbv beta iota in H. apply andb_true_iff in H as [Hn Ht].
  destruct r2 as [|pe m]; [discriminate Ht|].
  unfold ovf_htail in Ht. apply andb_true_iff in Ht as [Hpe Hm].
  apply ovf_exp_iff in Hm as [r [sfx [-> [Hr Hs]]]].
  apply ovf_in_iff in Hpe.
  apply ovf_pt_spec in S2 as [[Hr1 Hd2]|[-> Hr1]].
  - exists h1, ["."%char], h2, pe, r, sfx.
    split; [rewrite Hl, Hr1; reflexivity|].
    split; [exact Hh1|]. split; [right; reflexivity|]. split; [exact Hd2|].
    split; [intro E; discriminate E|]. split; [apply ovf_app_ne; exact Hn|].
    split; [exact Hpe|]. split; assumption.
  - exists h1, [], [], pe, r, sfx.
    split; [rewrite Hl, <- Hr1; reflexivity|].
    split; [exact Hh1|]. split; [left; reflexivity|]. split; [constructor|].
    split; [intros _; reflexivity|]. split; [apply ovf_app_ne; exact Hn|].
    split; [exact Hpe|]. split; assumption.
Qed.

Lemma ovf_hex_complete : forall l, ovf_hex_rest l -> ov_float_hex l = true.
Proof.
  intros l [h1 [pt [h2 [pe [r [sfx [-> [Hh1 [Hpt [Hh2 [Hpd [Hne [Hpe [Hr Hs]]]]]]]]]]]]]].
  rewrite ovf_hex_eq.
  assert (Ht : ovf_htail (pe :: r ++ sfx) = true).
  { cbn [ovf_htail]. apply andb_true_iff. split.
    - apply ovf_in_iff. exact Hpe.
    - apply ovf_exp_iff. exists r, sfx. split; [reflexivity | split; assumption]. }
  assert (Hh : ovf_hdnot ov_is_hex (pe :: r ++ sfx)) by (ovf_inl Hpe; exact eq_refl).
  assert (Hp : ovf_pt ov_is_hex (pe :: r ++ sfx) = ([], pe :: r ++ sfx))
    by (ovf_inl Hpe; reflexivity).
  destruct Hpt as [->| ->].
  - rewrite (Hpd eq_refl) in Hne |- *. cbn [app].
    rewrite (ovf_span_eq ov_is_hex h1 (pe :: r ++ sfx) Hh1 Hh).
    cbv beta iota. rewrite Hp. cbv beta iota. rewrite Ht, andb_true_r.
    apply ovf_ne_app. exact Hne.
  - cbn [app].
    rewrite (ovf_span_eq ov_is_hex h1 ("."%char :: h2 ++ pe :: r ++ sfx) Hh1 eq_refl).
    cbv beta iota. cbn [ovf_pt]. rewrite Ascii.eqb_refl.
    rewrite (ovf_span_eq ov_is_hex h2 (pe :: r ++ sfx) Hh2 Hh).
    cbv beta iota. rewrite Ht, andb_true_r.
    apply ovf_ne_app. exact Hne.
Qed.

(* The core after trim and sign. *)

Definition ovf_core (l : list ascii) : bool :=
  if list_eq_dec ascii_dec l (list_ascii_of_string "NaN") then true
  else if list_eq_dec ascii_dec l (list_ascii_of_string "Infinity") then true
  else
    match l with
    | z :: x :: r =>
        if andb (Ascii.eqb z "0"%char) (ov_in x "xX") then ov_float_hex r
        else ov_float_decimal l
    | _ => ov_float_decimal l
    end.

Lemma ovf_ok_eq : forall s,
  ov_float_ok s = ovf_core (ov_drop_sign (ov_trim (list_ascii_of_string s))).
Proof. reflexivity. Qed.

Definition ovf_core_text (core : list ascii) : Prop :=
  core = list_ascii_of_string "NaN"
  \/ core = list_ascii_of_string "Infinity"
  \/ ov_float_decimal_text core
  \/ ov_float_hex_text core.

Lemma ovf_core_sound : forall l, ovf_core l = true -> ovf_core_text l.
Proof.
  intros l H. unfold ovf_core in H.
  destruct (list_eq_dec ascii_dec l (list_ascii_of_string "NaN")) as [E|E]; [left; exact E|].
  destruct (list_eq_dec ascii_dec l (list_ascii_of_string "Infinity")) as [E'|E'];
    [right; left; exact E'|].
  right. right.
  destruct l as [|z [|x r]]; try (left; apply ovf_dec_sound; exact H).
  cbv beta iota in H.
  destruct (Ascii.eqb z "0" && ov_in x "xX") eqn:Ez; [|left; apply ovf_dec_sound; exact H].
  right. apply andb_true_iff in Ez as [Ez Ex]. apply Ascii.eqb_eq in Ez. subst z.
  apply ovf_in_iff in Ex.
  destruct (ovf_hex_sound r H) as [h1 [pt [h2 [pe [r0 [sfx [Hr Hrest]]]]]]].
  exists x, h1, pt, h2, pe, r0, sfx. split; [rewrite Hr; reflexivity|].
  split; [exact Ex | exact Hrest].
Qed.

(* Every byte of a decimal text is a digit or one of. e E + - f F d D. *)
Definition ovf_dchar (c : ascii) : Prop := ov_is_digit c = true \/ ov_in c ".eE+-fFdD" = true.

Lemma ovf_signed_dchar : forall r, ov_signed_integer_text r -> Forall ovf_dchar r.
Proof.
  intros r [sg [ds [-> [Hsg [_ Hds]]]]]. apply Forall_app. split.
  - destruct Hsg as [->|[->| ->]]; [constructor| |]; (constructor; [right; reflexivity | constructor]).
  - eapply Forall_impl; [|exact Hds]. intros c Hc. left. exact Hc.
Qed.

Lemma ovf_dec_dchar : forall l, ov_float_decimal_text l -> Forall ovf_dchar l.
Proof.
  intros l [d1 [pt [d2 [ex [sfx [-> [Hd1 [Hpt [Hd2 [_ [_ [Hex Hs]]]]]]]]]]]].
  rewrite !Forall_app. split; [|split; [|split; [|split]]].
  - eapply Forall_impl; [|exact Hd1]. intros c Hc. left. exact Hc.
  - destruct Hpt as [->| ->]; [constructor|]; (constructor; [right; reflexivity | constructor]).
  - eapply Forall_impl; [|exact Hd2]. intros c Hc. left. exact Hc.
  - destruct Hex as [->|[e [r [-> [He Hr]]]]]; [constructor|].
    constructor; [|apply ovf_signed_dchar; exact Hr].
    right. ovf_inl He; reflexivity.
  - destruct Hs as [->|[c [-> Hc]]]; [constructor|].
    constructor; [|constructor]. right. ovf_inl Hc; reflexivity.
Qed.

Lemma ovf_x_not_dchar : forall x, ov_in x "xX" = true -> ~ ovf_dchar x.
Proof.
  intros x Hx Hd. apply ovf_in_iff in Hx. ovf_inl Hx;
    destruct Hd as [Hd|Hd]; vm_compute in Hd; discriminate Hd.
Qed.

Lemma ovf_core_cons2 : forall z x r,
  (if andb (Ascii.eqb z "0"%char) (ov_in x "xX") then ov_float_hex r
   else ov_float_decimal (z :: x :: r)) = true -> ovf_core (z :: x :: r) = true.
Proof.
  intros z x r H. unfold ovf_core.
  destruct (list_eq_dec ascii_dec (z :: x :: r) (list_ascii_of_string "NaN")); [reflexivity|].
  destruct (list_eq_dec ascii_dec (z :: x :: r) (list_ascii_of_string "Infinity")); [reflexivity|].
  exact H.
Qed.

Lemma ovf_core_complete : forall l, ovf_core_text l -> ovf_core l = true.
Proof.
  intros l [->|[->|[Hd|Hh]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - destruct l as [|z [|x r]].
    + unfold ovf_core.
      destruct (list_eq_dec ascii_dec [] (list_ascii_of_string "NaN")); [reflexivity|].
      destruct (list_eq_dec ascii_dec [] (list_ascii_of_string "Infinity")); [reflexivity|].
      apply ovf_dec_complete. exact Hd.
    + unfold ovf_core.
      destruct (list_eq_dec ascii_dec [z] (list_ascii_of_string "NaN")); [reflexivity|].
      destruct (list_eq_dec ascii_dec [z] (list_ascii_of_string "Infinity")); [reflexivity|].
      apply ovf_dec_complete. exact Hd.
    + apply ovf_core_cons2.
      destruct (ov_in x "xX") eqn:Ex.
      * exfalso. apply (ovf_x_not_dchar x Ex).
        apply ovf_dec_dchar in Hd. inversion Hd as [|a b _ Hd']; subst.
        inversion Hd'; subst. assumption.
      * rewrite andb_false_r. apply ovf_dec_complete. exact Hd.
  - destruct Hh as [x [h1 [pt [h2 [pe [r [sfx [-> [Hx Hrest]]]]]]]]].
    apply ovf_core_cons2.
    rewrite Ascii.eqb_refl, (proj2 (ovf_in_iff x "xX") Hx). cbn [andb].
    apply ovf_hex_complete. exists h1, pt, h2, pe, r, sfx. split; [reflexivity | exact Hrest].
Qed.

(* Trim. *)

Definition ovf_nws (c : ascii) : Prop := Nat.leb (ov_byte c) 32 = false.

Lemma ovf_dws_split : forall l, exists ws, l = ws ++ ov_drop_ws l /\ Forall ov_ws ws.
Proof.
  induction l as [|c r IH].
  - exists []. split; [reflexivity | constructor].
  - cbn [ov_drop_ws]. destruct (Nat.leb (ov_byte c) 32) eqn:E.
    + destruct IH as [ws [Hr Hf]]. exists (c :: ws). split; [rewrite Hr at 1; reflexivity|].
      constructor; [apply Nat.leb_le; exact E | exact Hf].
    + exists []. split; [reflexivity | constructor].
Qed.

Lemma ovf_trim_split : forall l, exists ws1 ws2,
  l = ws1 ++ ov_trim l ++ ws2 /\ Forall ov_ws ws1 /\ Forall ov_ws ws2.
Proof.
  intro l. destruct (ovf_dws_split l) as [ws1 [H1 F1]].
  destruct (ovf_dws_split (rev (ov_drop_ws l))) as [ws2 [H2 F2]].
  exists ws1, (rev ws2). split; [|split; [exact F1 | apply Forall_rev; exact F2]].
  unfold ov_trim. rewrite H1 at 1. f_equal.
  rewrite <- (rev_involutive (ov_drop_ws l)) at 1. rewrite H2 at 1.
  rewrite rev_app_distr. reflexivity.
Qed.

Lemma ovf_dws_app : forall w m, Forall ov_ws w -> ov_drop_ws (w ++ m) = ov_drop_ws m.
Proof.
  intros w m Hw. induction Hw as [|c w Hc Hw IH]; [reflexivity|].
  cbn [app ov_drop_ws]. unfold ov_ws in Hc. rewrite (proj2 (Nat.leb_le _ _) Hc). exact IH.
Qed.

Lemma ovf_dws_id : forall X, Forall ovf_nws X -> ov_drop_ws X = X.
Proof.
  intros [|c X] H; [reflexivity|]. inversion H; subst. cbn [ov_drop_ws].
  unfold ovf_nws in *. match goal with Hc : Nat.leb _ _ = false |- _ => rewrite Hc end.
  reflexivity.
Qed.

Lemma ovf_trim_id : forall ws1 X ws2, Forall ov_ws ws1 -> Forall ov_ws ws2 ->
  Forall ovf_nws X -> X <> [] -> ov_trim (ws1 ++ X ++ ws2) = X.
Proof.
  intros ws1 X ws2 H1 H2 HX Hne. unfold ov_trim.
  rewrite (ovf_dws_app ws1 _ H1).
  assert (E : ov_drop_ws (X ++ ws2) = X ++ ws2).
  { destruct X as [|c X']; [contradiction|]. inversion HX as [|c' X'' Hc HX']; subst.
    cbn [app ov_drop_ws]. unfold ovf_nws in Hc. rewrite Hc. reflexivity. }
  assert (H2' : Forall ov_ws (rev ws2)) by (apply Forall_rev; exact H2).
  assert (HX' : Forall ovf_nws (rev X)) by (apply Forall_rev; exact HX).
  rewrite E, rev_app_distr, (ovf_dws_app (rev ws2) _ H2'), (ovf_dws_id (rev X) HX').
  apply rev_involutive.
Qed.

Lemma ovf_digit_nws : forall c, ov_is_digit c = true -> ovf_nws c.
Proof.
  intros c H. unfold ov_is_digit in H. apply andb_true_iff in H as [H _].
  apply Nat.leb_le in H. unfold ovf_nws. apply Nat.leb_gt. lia.
Qed.

Lemma ovf_hexc_nws : forall c, ov_is_hex c = true -> ovf_nws c.
Proof.
  intros c H. unfold ov_is_hex in H.
  apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|].
  - apply ovf_digit_nws. exact H.
  - apply andb_true_iff in H as [H _]. apply Nat.leb_le in H. unfold ovf_nws. apply Nat.leb_gt. lia.
  - apply andb_true_iff in H as [H _]. apply Nat.leb_le in H. unfold ovf_nws. apply Nat.leb_gt. lia.
Qed.

Lemma ovf_dchar_nws : forall c, ovf_dchar c -> ovf_nws c.
Proof.
  intros c [H|H]; [apply ovf_digit_nws; exact H|].
  apply ovf_in_iff in H. ovf_inl H; reflexivity.
Qed.

Lemma ovf_signed_nws : forall r, ov_signed_integer_text r -> Forall ovf_nws r.
Proof.
  intros r H. eapply Forall_impl; [exact ovf_dchar_nws | apply ovf_signed_dchar; exact H].
Qed.

Lemma ovf_hex_nws : forall l, ov_float_hex_text l -> Forall ovf_nws l.
Proof.
  intros l [x [h1 [pt [h2 [pe [r [sfx [-> [Hx [Hh1 [Hpt [Hh2 [_ [_ [Hpe [Hr Hs]]]]]]]]]]]]]]]].
  constructor; [reflexivity|]. constructor; [ovf_inl Hx; reflexivity|].
  rewrite !Forall_app. split; [|split; [|split]].
  - eapply Forall_impl; [exact ovf_hexc_nws | exact Hh1].
  - destruct Hpt as [->| ->]; repeat constructor.
  - eapply Forall_impl; [exact ovf_hexc_nws | exact Hh2].
  - constructor; [ovf_inl Hpe; reflexivity|]. apply Forall_app. split.
    + apply ovf_signed_nws. exact Hr.
    + destruct Hs as [->|[c [-> Hc]]]; [constructor|]. constructor; [|constructor].
      ovf_inl Hc; reflexivity.
Qed.

Lemma ovf_core_shape : forall core, ovf_core_text core ->
  Forall ovf_nws core /\ exists c m, core = c :: m /\ ov_in c "+-" = false.
Proof.
  intros core [->|[->|[Hd|Hh]]].
  - split; [repeat constructor|]. exists "N"%char, (list_ascii_of_string "aN").
    split; reflexivity.
  - split; [repeat constructor|]. exists "I"%char, (list_ascii_of_string "nfinity").
    split; reflexivity.
  - split; [eapply Forall_impl; [exact ovf_dchar_nws | apply ovf_dec_dchar; exact Hd]|].
    destruct Hd as [d1 [pt [d2 [ex [sfx [-> [Hd1 [Hpt [Hd2 [Hpd [Hne _]]]]]]]]]]].
    destruct d1 as [|c d1'].
    + destruct Hpt as [->| ->].
      * rewrite (Hpd eq_refl) in Hne. exfalso. apply Hne. reflexivity.
      * exists "."%char, (d2 ++ ex ++ sfx). split; reflexivity.
    + exists c, (d1' ++ pt ++ d2 ++ ex ++ sfx). split; [reflexivity|].
      inversion Hd1; subst. apply ovf_digit_nosign. assumption.
  - split; [apply ovf_hex_nws; exact Hh|].
    destruct Hh as [x [h1 [pt [h2 [pe [r [sfx [-> _]]]]]]]].
    exists "0"%char, (x :: h1 ++ pt ++ h2 ++ pe :: r ++ sfx). split; reflexivity.
Qed.

Lemma ovf_ok_iff : forall s, ov_float_ok s = true <-> ov_java_float_text s.
Proof.
  intro s. rewrite ovf_ok_eq. unfold ov_java_float_text. split.
  - intro H. destruct (ovf_trim_split (list_ascii_of_string s)) as [ws1 [ws2 [HL [H1 H2]]]].
    destruct (ovf_drop_sign_split (ov_trim (list_ascii_of_string s))) as [sg [Ht Hsg]].
    exists ws1, sg, (ov_drop_sign (ov_trim (list_ascii_of_string s))), ws2.
    split; [|split; [exact H1|split; [exact H2|split; [exact Hsg|]]]].
    + transitivity (ws1 ++ ov_trim (list_ascii_of_string s) ++ ws2); [exact HL|].
      rewrite Ht at 1. rewrite <- app_assoc. reflexivity.
    + exact (ovf_core_sound _ H).
  - intros [ws1 [sg [core [ws2 [HL [H1 [H2 [Hsg Hc]]]]]]]].
    destruct (ovf_core_shape core Hc) as [Hn [c [m [Ec Hcs]]]].
    rewrite HL.
    replace (ws1 ++ sg ++ core ++ ws2) with (ws1 ++ (sg ++ core) ++ ws2)
      by (rewrite <- app_assoc; reflexivity).
    assert (HX : Forall ovf_nws (sg ++ core)).
    { apply Forall_app. split; [|exact Hn].
      destruct Hsg as [->|[->| ->]]; repeat constructor. }
    assert (HXne : sg ++ core <> []) by (rewrite Ec; destruct sg; discriminate).
    rewrite (ovf_trim_id ws1 (sg ++ core) ws2 H1 H2 HX HXne).
    assert (Hh : ovf_hdnot (fun c => ov_in c "+-") core) by (rewrite Ec; exact Hcs).
    rewrite (ovf_drop_sign_app sg core Hsg Hh).
    apply ovf_core_complete. exact Hc.
Qed.

Lemma ov_float_spec_proof : ov_float_spec.
Proof.
  intros w key s Hd. unfold ov_read_value.
  destruct (ov_utf8_decode s) as [us|]; [|exfalso; apply Hd; reflexivity].
  cbv beta iota zeta.
  destruct (ov_float_ok s) eqn:E.
  - split; [split; intros _; [apply ovf_ok_iff; exact E | reflexivity]|].
    intro Hn. exfalso. apply Hn. apply ovf_ok_iff. exact E.
  - split; [split; [intro H; discriminate H | intro H; apply ovf_ok_iff in H; rewrite H in E; discriminate E]|].
    intros _. reflexivity.
Qed.
