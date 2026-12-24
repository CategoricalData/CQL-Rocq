(* Proofs for piece base-mapping-eqs. Statements: Spec/base_mapping_eqs.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Uses term_eqb_correct from piece base-term (Proofs/base_term.v). *)

From Stdlib Require Import List String Ascii.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_translate
  Spec.base_mapping Spec.base_term_type Spec.base_schema Spec.base_mapping_eqs.
From CqlCoq Require Import Proofs.base_term.

(* ------------------------------------------------------------------ *)
(* Helpers on option blocks.                                           *)
(* ------------------------------------------------------------------ *)

Lemma opt_lookup_In : forall (k : string) (b : list (string * string)) (v : string),
  opt_lookup k b = Some v -> In (k, v) b.
Proof.
  intros k b. induction b as [|[k' v'] b IH]; intros v H; simpl in H.
  - discriminate H.
  - destruct (String.eqb k k') eqn:E.
    + apply String.eqb_eq in E. subst k'. injection H as <-. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma opt_lookup_none : forall (k : string) (b : list (string * string)),
  opt_lookup k b = None -> forall v, ~ In (k, v) b.
Proof.
  intros k b. induction b as [|[k' v'] b IH]; intros H v HIn; simpl in H.
  - destruct HIn.
  - destruct (String.eqb k k') eqn:E.
    + discriminate H.
    + destruct HIn as [Heq | HIn].
      * injection Heq as Hk Hv. subst k'. rewrite String.eqb_refl in E. discriminate E.
      * exact (IH H v HIn).
Qed.

Lemma keys_agree_nil : keys_agree (@nil (string * string)).
Proof.
  unfold keys_agree. intros k v1 v2 H. destruct H.
Qed.

Lemma keys_agree_ext_iff : forall (l1 l2 : list (string * string)),
  (forall y, In y l1 <-> In y l2) -> (keys_agree l1 <-> keys_agree l2).
Proof.
  intros l1 l2 Hi. unfold keys_agree. split; intros H k v1 v2 H1 H2.
  - apply (H k v1 v2); apply (proj2 (Hi _)); assumption.
  - apply (H k v1 v2); apply (proj1 (Hi _)); assumption.
Qed.

Lemma keys_agree_snoc : forall (seen : list (string * string)) (k v : string),
  keys_agree seen -> (forall v', ~ In (k, v') seen) -> keys_agree (seen ++ [(k, v)]).
Proof.
  intros seen k v Hs Hn. unfold keys_agree in *. intros k0 v1 v2 H1 H2.
  apply in_app_or in H1. apply in_app_or in H2.
  destruct H1 as [H1 | [H1 | []]]; destruct H2 as [H2 | [H2 | []]].
  - exact (Hs k0 v1 v2 H1 H2).
  - injection H2 as Hk Hv. subst k0 v2. exfalso. exact (Hn v1 H1).
  - injection H1 as Hk Hv. subst k0 v1. exfalso. exact (Hn v2 H2).
  - injection H1 as Hk Hv. injection H2 as Hk' Hv'. congruence.
Qed.

Lemma keys_agree_dup : forall (seen b : list (string * string)) (k v : string),
  keys_agree seen -> In (k, v) seen ->
  (keys_agree (seen ++ (k, v) :: b) <-> keys_agree (seen ++ b)).
Proof.
  intros seen b k v Hs Hin.
  apply keys_agree_ext_iff. intro y. rewrite !in_app_iff. simpl. split.
  - intros [H | [H | H]].
    + left. exact H.
    + left. subst y. exact Hin.
    + right. exact H.
  - intros [H | H].
    + left. exact H.
    + right. right. exact H.
Qed.

(* The first-entry scan of two_bindings_from keeps the block's keys
   consistent exactly when the whole list is. *)
Lemma two_bindings_from_none_iff : forall (b seen : list (string * string)),
  keys_agree seen -> (two_bindings_from seen b = None <-> keys_agree (seen ++ b)).
Proof.
  induction b as [|[k v] b IH]; intros seen Hs; simpl.
  - rewrite app_nil_r. split; [intros _; exact Hs | intros _; reflexivity].
  - destruct (opt_lookup k seen) as [old|] eqn:Hl.
    + destruct (String.eqb v old) eqn:Ev.
      * apply String.eqb_eq in Ev. subst old.
        rewrite (keys_agree_dup seen b k v Hs (opt_lookup_In k seen v Hl)).
        apply IH. exact Hs.
      * simpl. split.
        -- discriminate.
        -- intro Hag. exfalso.
           assert (Hold : In (k, old) (seen ++ (k, v) :: b)).
           { apply in_or_app. left. apply opt_lookup_In. exact Hl. }
           assert (Hv : In (k, v) (seen ++ (k, v) :: b)).
           { apply in_or_app. right. left. reflexivity. }
           pose proof (Hag k old v Hold Hv) as Heq.
           rewrite <- Heq in Ev. rewrite String.eqb_refl in Ev. discriminate Ev.
    + assert (Hn : forall v', ~ In (k, v') seen) by (intro v'; apply (opt_lookup_none k seen Hl)).
      assert (Hs' : keys_agree (seen ++ [(k, v)])) by (apply keys_agree_snoc; assumption).
      assert (Hext : keys_agree ((seen ++ [(k, v)]) ++ b)
                     <-> keys_agree (seen ++ (k, v) :: b)).
      { apply keys_agree_ext_iff. intro y. rewrite !in_app_iff. simpl. tauto. }
      rewrite (IH (seen ++ [(k, v)]) Hs').
      exact Hext.
Qed.

Lemma two_bindings_none_iff_proof : two_bindings_none_iff.
Proof.
  intros b. exact (two_bindings_from_none_iff b [] keys_agree_nil).
Qed.

(* ------------------------------------------------------------------ *)
(* Terms: the same term is equal to itself under term_eqb.            *)
(* ------------------------------------------------------------------ *)

Lemma tt_refl : forall (V Ty Sym Fk Att Gen Sk Obj : Type)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (t : term V Ty Sym Fk Att Gen Sk Obj),
  term_eqb Vd Tyd Symd Fkd Attd Gend Skd Objd t t = true.
Proof.
  intros. apply (proj2 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd t t)). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The check, on lists and single equations (generic in the types).    *)
(* ------------------------------------------------------------------ *)

Section Eqs.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}.
Context {En1_eq_dec : forall x y : En1, {x = y} + {x <> y}}.
Context {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}.
Context {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}.
Context {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}.
Context {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}.
Context {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}.
Context {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}.
Context {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}.

Lemma first_eq_error_none_iff {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {l : list (sch_eq V Ty En1 Sym Fk1 Att1 Obj)} :
  first_eq_error V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M l = None
  <-> forall e, In e l -> check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e = None.
Proof.
  induction l as [|e l IH]; simpl.
  - split; [intros _ e' [] | intros _; reflexivity].
  - destruct (check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e) as [err|] eqn:Hc.
    + split.
      * discriminate.
      * intro H. exfalso. specialize (H e (or_introl eq_refl)). rewrite Hc in H. discriminate H.
    + split.
      * intros H e' [He | Hin].
        -- rewrite <- He. exact Hc.
        -- exact (proj1 IH H e' Hin).
      * intro H. apply IH. intros e' Hin. apply H. right. exact Hin.
Qed.

Lemma first_eq_error_some {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {l : list (sch_eq V Ty En1 Sym Fk1 Att1 Obj)} {err} :
  first_eq_error V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M l = Some err ->
  exists before e after, l = before ++ e :: after
    /\ (forall e0, In e0 before -> check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e0 = None)
    /\ check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e = Some err.
Proof.
  induction l as [|e l IH]; cbn [first_eq_error].
  - intro H. discriminate H.
  - destruct (check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e) as [err'|] eqn:Hc.
    + intro H. injection H as Heq. subst err. exists [], e, l. split; [reflexivity|]. split.
      * intros e0 [].
      * exact Hc.
    + intro H. destruct (IH H) as (before & e' & after & Hl & Hb & He).
      exists (e :: before), e', after. split; [rewrite Hl; reflexivity|]. split.
      * intros e0 [H0 | H0].
        -- subst e0. exact Hc.
        -- exact (Hb e0 H0).
      * exact He.
Qed.

Lemma check_one_eq_none_iff {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {e : sch_eq V Ty En1 Sym Fk1 Att1 Obj} :
  check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e = None
  <-> eq_respected V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        (dp_says_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp) M e.
Proof.
  unfold check_one_eq, eq_respected, dp_says_equal.
  destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e)) as [l2|te1] eqn:Hl.
  2: { split; [discriminate |].
       intros (en2 & l2' & r2' & _ & Hl' & _ & _). discriminate Hl'. }
  destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e)) as [r2|te2] eqn:Hr.
  2: { split; [discriminate |].
       intros (en2 & l2' & r2' & _ & _ & Hr' & _). discriminate Hr'. }
  destruct (map_en_img En1_eq_dec M (sch_eq_en e)) as [en2|] eqn:Hm.
  2: { split; [discriminate |].
       intros (en2' & l2' & r2' & Hm' & _ & _ & _). discriminate Hm'. }
  destruct (dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp
    (eq_ctx2 e en2) l2 r2) as [|  |why] eqn:Hd.
  - split.
    + intros _. exists en2, l2, r2. unfold dp_says_equal.
      repeat split; first [reflexivity | exact Hm | exact Hd].
    + intros _. reflexivity.
  - split; [discriminate |].
    intros (en2' & l2' & r2' & Hm' & Hl' & Hr' & Hd').
    injection Hm' as <-.
    injection Hl' as <-. injection Hr' as <-.
    rewrite Hd in Hd'. discriminate Hd'.
  - split; [discriminate |].
    intros (en2' & l2' & r2' & Hm' & Hl' & Hr' & Hd').
    injection Hm' as <-.
    injection Hl' as <-. injection Hr' as <-.
    rewrite Hd in Hd'. discriminate Hd'.
Qed.

(* The facts a Some answer of check_one_eq carries. *)
Lemma check_one_eq_facts {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {e : sch_eq V Ty En1 Sym Fk1 Att1 Obj} {err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} :
  check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e = Some err ->
  match err with
  | ee_trans e0 side te =>
      e0 = e /\ trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (match side with side_lhs => sch_eq_lhs e | side_rhs => sch_eq_rhs e end) = tr_err te
  | ee_no_en_image e0 =>
      e0 = e /\ map_en_img En1_eq_dec M (sch_eq_en e) = None
  | ee_not_provable e0 l2 r2 =>
      e0 = e /\ trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e) = tr_ok l2
      /\ trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e) = tr_ok r2
      /\ exists en2, map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
         /\ dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp
              (eq_ctx2 e en2) l2 r2 = d_not_equal
  | ee_undecided e0 l2 r2 why =>
      e0 = e /\ trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e) = tr_ok l2
      /\ trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e) = tr_ok r2
      /\ exists en2, map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
         /\ dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp
              (eq_ctx2 e en2) l2 r2 = d_undecided why
  end.
Proof.
  unfold check_one_eq.
  destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e)) as [l2|te1] eqn:Hl.
  2: { intro H. injection H as <-. simpl. repeat split; first [reflexivity | assumption]. }
  destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e)) as [r2|te2] eqn:Hr.
  2: { intro H. injection H as <-. simpl. repeat split; first [reflexivity | assumption]. }
  destruct (map_en_img En1_eq_dec M (sch_eq_en e)) as [en2|] eqn:Hm.
  2: { intro H. injection H as <-. simpl. repeat split; first [reflexivity | assumption]. }
  destruct (dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp
    (eq_ctx2 e en2) l2 r2) as [|  |why] eqn:Hd.
  - intro H. discriminate H.
  - intro H. injection H as <-. simpl. repeat split; first [reflexivity | assumption |
      (exists en2; repeat split; first [reflexivity | assumption])].
  - intro H. injection H as <-. simpl. repeat split; first [reflexivity | assumption |
      (exists en2; repeat split; first [reflexivity | assumption])].
Qed.

(* Every complaint is true of the mapping, for an equation of the source. *)
Lemma check_one_eq_holds {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {e : sch_eq V Ty En1 Sym Fk1 Att1 Obj} {err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} :
  In e (sch_eqs (map_src M)) ->
  check_one_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e = Some err ->
  eqs_error_holds V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M err.
Proof.
  intros Hin H. pose proof (check_one_eq_facts H) as F.
  unfold eqs_error_holds.
  destruct err as [e0 side te | e0 | e0 l2 r2 | e0 l2 r2 why]; simpl in F |- *.
  - destruct F as [He Ft]. subst e0. split; [exact Hin | exact Ft].
  - destruct F as [He Fm]. subst e0. split; [exact Hin | exact Fm].
  - destruct F as [He [Hl [Hr [en2 [Hm Hd]]]]]. subst e0.
    split; [exact Hin|]. split; [exact Hl|]. split; [exact Hr|].
    exists en2. split; [exact Hm | exact Hd].
  - destruct F as [He [Hl [Hr [en2 [Hm Hd]]]]]. subst e0.
    split; [exact Hin|]. split; [exact Hl|]. split; [exact Hr|].
    exists en2. split; [exact Hm | exact Hd].
Qed.

(* A question answered "not equal" by the target's decider (through
   dst_ask) has two different sides, and the decider itself said so. *)
Lemma dst_ask_neq {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {c : dp_ctx V Ty En2} {l r : sch_term V Ty Sym Fk2 Att2 Obj} :
  dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp c l r = d_not_equal ->
  l <> r /\ ask dp c l r = d_not_equal.
Proof.
  unfold dst_ask, same_term_first.
  destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    empty_set_eq_dec empty_set_eq_dec Obj_eq_dec l r) eqn:Ht.
  - intro H. discriminate H.
  - intro H. split; [| exact H].
    intro Heq. subst r. rewrite tt_refl in Ht. discriminate Ht.
Qed.

Lemma dst_ask_refl {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {c : dp_ctx V Ty En2} {t : sch_term V Ty Sym Fk2 Att2 Obj} :
  dst_ask V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp c t t = d_equal.
Proof.
  unfold dst_ask, same_term_first. rewrite tt_refl. try reflexivity.
Qed.

(* The check with the switch off is "bad err" exactly when the first
   error is err. *)
Lemma mec_bad_iff {dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} :
  map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M = eqs_bad err
  <-> first_eq_error V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M (sch_eqs (map_src M)) = Some err.
Proof.
  unfold map_eqs_check.
  destruct (first_eq_error V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M (sch_eqs (map_src M))) as [e0|] eqn:Hf.
  - cbn. split; intro H; injection H as Heq; subst; reflexivity.
  - cbn. split; discriminate.
Qed.

End Eqs.

(* ------------------------------------------------------------------ *)
(* The propositions of the spec.                                       *)
(* ------------------------------------------------------------------ *)

Lemma map_eqs_check_skip_proof : map_eqs_check_skip.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M.
  reflexivity.
Qed.

Lemma map_eqs_check_ok_iff_proof : map_eqs_check_ok_iff.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M.
  unfold map_eqs_check, map_respects_eqs. simpl.
  destruct (first_eq_error V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M (sch_eqs (map_src M))) as [err|] eqn:Hf.
  - split.
    + discriminate.
    + intro H. exfalso.
      destruct (first_eq_error_some Hf) as (before & e & after & Hsplit & _ & He).
      assert (Hin : In e (sch_eqs (map_src M))).
      { rewrite Hsplit. apply in_or_app. right. left. reflexivity. }
      pose proof (proj2 check_one_eq_none_iff (H e Hin)) as Hn.
      rewrite He in Hn. discriminate Hn.
  - split.
    + intros _ e Hin. exact (proj1 check_one_eq_none_iff
        (proj1 first_eq_error_none_iff Hf e Hin)).
    + intros _. reflexivity.
Qed.

Lemma map_eqs_check_error_true_proof : map_eqs_check_error_true.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M err H.
  apply mec_bad_iff in H.
  destruct (first_eq_error_some H) as (before & e0 & after & Hsplit & Hb & He).
  assert (Hin : In e0 (sch_eqs (map_src M))).
  { rewrite Hsplit. apply in_or_app. right. left. reflexivity. }
  split.
  - exact (check_one_eq_holds Hin He).
  - exists before, after, e0. split; [exact Hsplit|]. split.
    + intros e' He'. exact (proj1 check_one_eq_none_iff (Hb e' He')).
    + pose proof (check_one_eq_facts He) as F.
      destruct err; simpl in F |- *; destruct F as [Heq _]; exact Heq.
Qed.

Lemma map_eqs_not_provable_only_if_not_equal_proof : map_eqs_not_provable_only_if_not_equal.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e l2 r2 H.
  apply mec_bad_iff in H.
  destruct (first_eq_error_some H) as (before & e0 & after & Hsplit & Hb & He).
  pose proof (check_one_eq_facts He) as F. simpl in F.
  destruct F as [Heq [Hl [Hr [en2 [Hm Hd]]]]].
  subst e0.
  destruct (dst_ask_neq Hd) as [Hne Hask].
  split; [exact Hne|].
  exists en2. split; [exact Hm | exact Hask].
Qed.

Lemma map_eqs_same_term_respected_proof : map_eqs_same_term_respected.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M e en2 t2 Hm Hl Hr.
  unfold eq_respected, dp_says_equal.
  refine (ex_intro _ en2 (ex_intro _ t2 (ex_intro _ t2 (conj Hm (conj Hl (conj Hr _)))))).
  cbv beta. apply dst_ask_refl.
Qed.

Lemma map_literal_dont_validate_two_bindings_proof :
  map_literal_dont_validate_two_bindings.
Proof.
  intros prog map H. unfold map_literal_dont_validate.
  destruct (two_bindings map) as [[[k v] old]|] eqn:Hm.
  - eexists. reflexivity.
  - destruct (two_bindings prog) as [[[k v] old]|] eqn:Hp.
    + eexists. reflexivity.
    + exfalso. destruct H as [H|H]; apply H; reflexivity.
Qed.

Lemma map_literal_dont_validate_prog_bad_proof : map_literal_dont_validate_prog_bad.
Proof.
  intros prog map v Hl Hb. unfold map_literal_dont_validate.
  destruct (two_bindings map) as [[[k v'] old]|] eqn:Hm; [eexists; reflexivity|].
  destruct (two_bindings prog) as [[[k v'] old]|] eqn:Hp; [eexists; reflexivity|].
  exists (oe_not_bool ow_program dont_validate_unsafe_key v).
  rewrite Hl. unfold read_switch_value. rewrite Hb. try reflexivity.
Qed.

Lemma map_literal_dont_validate_default_proof : map_literal_dont_validate_default.
Proof.
  intros prog map Hm Hp Hlm Hlp. unfold map_literal_dont_validate.
  rewrite Hm, Hp, Hlp, Hlm. try reflexivity.
Qed.

Lemma map_literal_dont_validate_own_first_proof : map_literal_dont_validate_own_first.
Proof.
  intros prog map v Hm Hp Hpv Hl.
  unfold map_literal_dont_validate. rewrite Hm, Hp.
  destruct (opt_lookup dont_validate_unsafe_key prog) as [pv|] eqn:Hlp.
  - pose proof (Hpv pv eq_refl) as Hne.
    destruct (opt_bool pv) as [b|] eqn:Hb.
    + unfold read_switch_value. rewrite Hb, Hl. try reflexivity.
    + exfalso. apply Hne. reflexivity.
  - rewrite Hl. try reflexivity.
Qed.
