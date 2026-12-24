(* Proofs for piece base-transform-check. Statements: Spec/base_transform_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix tc_) go above the proofs. No axioms.
   All seven propositions are proved (tf_dont_validate_spec_proof and the
   six tf_eqs_* proofs); Print Assumptions: closed under the global context. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Proofs.base_term_type.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_decide Spec.base_transform_shape Spec.base_transform_check.


Section Helpers.
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj.

  Local Abbreviation TF := (transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation IEQ := (inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation P1 := (tfc_pass1_one java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec).
  Local Abbreviation P2 := (tfc_pass2_one java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec dp).
  Local Abbreviation PP1 := (tfc_pass1 java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec).
  Local Abbreviation PP2 := (tfc_pass2 java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec dp).
  Local Abbreviation AGREE := (tfc_eq_types_agree java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec).
  Local Abbreviation HOLDS := (tfc_eq_holds_cql java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp).
  Local Abbreviation EHOLDS := (tfc_error_holds java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp).
  Local Abbreviation CHK := (tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec).
  Local Abbreviation DST := (tfc_dst_type java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec).
  Local Abbreviation SRC := (tfc_src_type java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec).
  Local Abbreviation IMGS := (tfc_images Gen1_eq_dec Sk1_eq_dec).

  Lemma tc_sort_true (s1 s2 : sort Ty En) :
    tfc_sort_eqb Ty_eq_dec En_eq_dec s1 s2 = true -> s1 = s2.
  Proof. exact (sort_eqb_true Ty En Ty_eq_dec En_eq_dec s1 s2). Qed.

  Lemma tc_sort_refl (s : sort Ty En) :
    tfc_sort_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof. exact (sort_eqb_refl Ty En Ty_eq_dec En_eq_dec s). Qed.

  Lemma tc_sort_neq (s1 s2 : sort Ty En) :
    s1 <> s2 -> tfc_sort_eqb Ty_eq_dec En_eq_dec s1 s2 = false.
  Proof. exact (sort_eqb_neq Ty En Ty_eq_dec En_eq_dec s1 s2). Qed.

  Lemma p1_inl (T : TF) (e : IEQ) l r s :
    P1 T e = inl (l, r, s) <->
    (IMGS T e l r /\ DST T l = type_ok s /\ DST T r = type_ok s).
  Proof.
    unfold tfc_pass1_one, tfc_images. split.
    - intro H.
      destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_lhs e)) as [l0|m] eqn:E1;
        [|discriminate].
      destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_rhs e)) as [r0|m] eqn:E2;
        [|discriminate].
      destruct (DST T l0) as [s0|w why] eqn:E3; [|discriminate].
      destruct (DST T r0) as [s1|w why] eqn:E4; [|discriminate].
      destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec s0 s1) eqn:E5; [|discriminate].
      apply tc_sort_true in E5. subst s1.
      injection H as <- <- <-. auto.
    - intros (Hi & Hl & Hr). destruct Hi as [E1 E2].
      rewrite E1, E2, Hl, Hr, tc_sort_refl. reflexivity.
  Qed.

  Lemma p1_agree (T : TF) (e : IEQ) :
    AGREE T e <-> exists l r s, P1 T e = inl (l, r, s).
  Proof.
    split.
    - intros (l & r & s & Hi & Hl & Hr). exists l, r, s.
      apply p1_inl. auto.
    - intros (l & r & s & H). apply p1_inl in H.
      destruct H as (Hi & Hl & Hr). exists l, r, s. auto.
  Qed.

  Lemma p1_err (T : TF) (e : IEQ) err :
    P1 T e = inr err ->
    tfc_error_eq err = e /\ tfc_error_pass2 err = false /\
    (In e (inst_eqs (tf_src T)) -> EHOLDS T err).
  Proof.
    intros H. unfold tfc_pass1_one in H.
    destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_lhs e)) as [l0|m] eqn:E1.
    - destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_rhs e)) as [r0|m] eqn:E2.
      + destruct (DST T l0) as [s0|w why] eqn:E3.
        * destruct (DST T r0) as [s1|w why] eqn:E4.
          -- destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec s0 s1) eqn:E5;
               [discriminate|].
             injection H as <-. split; [reflexivity|split; [reflexivity|intro Hin]].
             unfold tfc_error_holds; simpl. split; [exact Hin|].
             exists l0, r0. split; [split; assumption|].
             split; [assumption|split; [assumption|]].
             intro Hc. subst s1. rewrite tc_sort_refl in E5. discriminate.
          -- injection H as <-. split; [reflexivity|split; [reflexivity|intro Hin]].
             unfold tfc_error_holds; simpl. split; [exact Hin|].
             exists l0, r0, s0. split; [split; assumption|]. auto.
        * injection H as <-. split; [reflexivity|split; [reflexivity|intro Hin]].
          unfold tfc_error_holds; simpl. split; [exact Hin|].
          exists l0, r0. split; [split; assumption|]. assumption.
      + injection H as <-. split; [reflexivity|split; [reflexivity|intro Hin]].
        unfold tfc_error_holds; simpl. split; [exact Hin|].
        split; [exists l0; assumption | assumption].
    - injection H as <-. split; [reflexivity|split; [reflexivity|intro Hin]].
      unfold tfc_error_holds; simpl. split; [exact Hin|]. assumption.
  Qed.

  Lemma p1_list_none (T : TF) (es : list IEQ) :
    PP1 T es = None <-> forall e, In e es -> AGREE T e.
  Proof.
    induction es as [|e es IH]; simpl.
    - split; [intros _ e []|reflexivity].
    - destruct (P1 T e) as [[[l r] s]|err] eqn:E.
      + assert (Ha : AGREE T e) by (apply p1_agree; eauto).
        rewrite IH. split.
        * intros H e' [<-|Hin]; [exact Ha|apply H; exact Hin].
        * intros H e' Hin. apply H. right. exact Hin.
      + split; [discriminate|].
        intro H. exfalso.
        specialize (H e (or_introl eq_refl)).
        apply p1_agree in H. destruct H as (l & r & s & H). rewrite E in H.
        discriminate.
  Qed.

  Lemma p1_list_some (T : TF) (es : list IEQ) err :
    PP1 T es = Some err ->
    exists before after,
      es = before ++ tfc_error_eq err :: after
      /\ (forall e, In e before -> AGREE T e)
      /\ P1 T (tfc_error_eq err) = inr err.
  Proof.
    induction es as [|e es IH]; simpl; [discriminate|].
    destruct (P1 T e) as [[[l r] s]|err0] eqn:E.
    - intro H. destruct (IH H) as (b & a & Hes & Hb & Hp).
      exists (e :: b), a. split; [simpl; f_equal; exact Hes|].
      split; [|exact Hp].
      intros e' [<-|Hin].
      + apply p1_agree. eauto.
      + apply Hb. exact Hin.
    - intro H. injection H as Herr. rewrite <- Herr.
      destruct (p1_err T e err0 E) as [Heq _].
      exists [], es. rewrite Heq. split; [reflexivity|].
      split; [intros ? []|]. exact E.
  Qed.
  Lemma holds_agree (T : TF) (e : IEQ) : HOLDS T e -> AGREE T e.
  Proof.
    intros (l & r & s & Hi & Hl & Hr & _). exists l, r, s. auto.
  Qed.

  Lemma p2_none_iff (T : TF) (e : IEQ) : P2 T e = None <-> HOLDS T e.
  Proof.
    split.
    - unfold tfc_pass2_one. intro H.
      destruct (P1 T e) as [[[l r] st]|err] eqn:E1; [|discriminate].
      apply p1_inl in E1. destruct E1 as (Hi & Hl & Hr).
      destruct (SRC T (ieq_lhs e)) as [sa|w why] eqn:E2; [|discriminate].
      destruct (SRC T (ieq_rhs e)) as [sb|w why] eqn:E3; [|discriminate].
      destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec sa sb) eqn:E4; [|discriminate].
      destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec st sa) eqn:E5; [|discriminate].
      destruct (tfc_ask dp l r) eqn:E6; try discriminate.
      apply tc_sort_true in E4. apply tc_sort_true in E5. subst sb st.
      exists l, r, sa. auto 10.
    - intros (l & r & s & Hi & Hl & Hr & H2 & H3 & Ha).
      unfold tfc_pass2_one.
      assert (E1 : P1 T e = inl (l, r, s)) by (apply p1_inl; auto).
      rewrite E1, H2, H3, tc_sort_refl, Ha. reflexivity.
  Qed.

  Lemma p2_err (T : TF) (e : IEQ) err :
    P2 T e = Some err ->
    tfc_error_eq err = e /\
    (In e (inst_eqs (tf_src T)) -> EHOLDS T err) /\
    (AGREE T e -> tfc_error_pass2 err = true).
  Proof.
    intro H. unfold tfc_pass2_one in H.
    destruct (P1 T e) as [[[l r] st]|err1] eqn:E1.
    - apply p1_inl in E1. destruct E1 as (Hi & Hl & Hr).
      assert (Hag : AGREE T e) by (exists l, r, st; auto).
      destruct (SRC T (ieq_lhs e)) as [sa|w why] eqn:E2.
      + destruct (SRC T (ieq_rhs e)) as [sb|w why] eqn:E3.
        * destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec sa sb) eqn:E4.
          -- apply tc_sort_true in E4. subst sb.
             destruct (tfc_sort_eqb Ty_eq_dec En_eq_dec st sa) eqn:E5.
             ++ apply tc_sort_true in E5. subst st.
                destruct (tfc_ask dp l r) eqn:E6; try discriminate.
                ** injection H as <-. split; [reflexivity|]. split; [|reflexivity].
                   intro Hin. unfold tfc_error_holds; simpl.
                   split; [exact Hin|]. split; [|exact E6].
                   exists sa. auto 10.
                ** injection H as <-. split; [reflexivity|]. split; [|reflexivity].
                   intro Hin. unfold tfc_error_holds; simpl.
                   split; [exact Hin|]. split; [|exact E6].
                   exists sa. auto 10.
             ++ injection H as <-. split; [reflexivity|]. split; [|reflexivity].
                intro Hin. unfold tfc_error_holds; simpl.
                split; [exact Hin|].
                split; [exists l, r; auto|].
                split; [exact E2|]. split; [exact E3|].
                intro Hc. subst st. rewrite tc_sort_refl in E5. discriminate.
          -- injection H as <-. split; [reflexivity|]. split; [|reflexivity].
             intro Hin. unfold tfc_error_holds; simpl.
             split; [exact Hin|].
             split; [exact Hag|]. split; [exact E2|]. split; [exact E3|].
             intro Hc. subst sb. rewrite tc_sort_refl in E4. discriminate.
        * injection H as <-. split; [reflexivity|]. split; [|reflexivity].
          intro Hin. unfold tfc_error_holds; simpl.
          split; [exact Hin|].
          split; [exact Hag|]. split; [exists sa; exact E2|exact E3].
      + injection H as <-. split; [reflexivity|]. split; [|reflexivity].
        intro Hin. unfold tfc_error_holds; simpl.
        split; [exact Hin|]. split; [exact Hag|exact E2].
    - injection H as <-.
      destruct (p1_err T e err1 E1) as (Heq & Hf & Hh).
      split; [exact Heq|]. split; [exact Hh|].
      intro Hag. apply p1_agree in Hag. destruct Hag as (l & r & s & Hl).
      rewrite E1 in Hl. discriminate.
  Qed.

  Lemma p2_list_none (T : TF) (es : list IEQ) :
    PP2 T es = None <-> forall e, In e es -> HOLDS T e.
  Proof.
    induction es as [|e es IH]; simpl.
    - split; [intros _ e []|reflexivity].
    - destruct (P2 T e) as [err|] eqn:E.
      + split; [discriminate|].
        intro H. exfalso.
        specialize (H e (or_introl eq_refl)).
        apply p2_none_iff in H. rewrite E in H. discriminate.
      + assert (Ha : HOLDS T e) by (apply p2_none_iff; exact E).
        rewrite IH. split.
        * intros H e' [<-|Hin]; [exact Ha|apply H; exact Hin].
        * intros H e' Hin. apply H. right. exact Hin.
  Qed.

  Lemma p2_list_some (T : TF) (es : list IEQ) err :
    PP2 T es = Some err ->
    exists before after,
      es = before ++ tfc_error_eq err :: after
      /\ (forall e, In e before -> HOLDS T e)
      /\ P2 T (tfc_error_eq err) = Some err.
  Proof.
    induction es as [|e es IH]; simpl; [discriminate|].
    destruct (P2 T e) as [err0|] eqn:E.
    - intro H. injection H as Herr. rewrite <- Herr.
      destruct (p2_err T e err0 E) as [Heq _].
      exists [], es. rewrite Heq. split; [reflexivity|].
      split; [intros ? []|]. exact E.
    - intro H. destruct (IH H) as (b & a & Hes & Hb & Hp).
      exists (e :: b), a. split; [simpl; f_equal; exact Hes|].
      split; [|exact Hp].
      intros e' [<-|Hin].
      + apply p2_none_iff. exact E.
      + apply Hb. exact Hin.
  Qed.

  Lemma chk_true_iff (T : TF) :
    CHK true dp T = tfc_types_only <->
    (forall e, In e (inst_eqs (tf_src T)) -> AGREE T e).
  Proof.
    unfold tf_eqs_check.
    destruct (PP1 T (inst_eqs (tf_src T))) as [err|] eqn:E1.
    - split; [discriminate|].
      intro H. apply (proj2 (p1_list_none _ _)) in H. rewrite E1 in H. discriminate.
    - pose proof (proj1 (p1_list_none T _) E1) as E1'. split; [intros _; exact E1'|intros _; reflexivity].
  Qed.

  Lemma chk_false_iff (T : TF) :
    CHK false dp T = tfc_ok <->
    (forall e, In e (inst_eqs (tf_src T)) -> HOLDS T e).
  Proof.
    unfold tf_eqs_check.
    destruct (PP1 T (inst_eqs (tf_src T))) as [err|] eqn:E1.
    - split; [discriminate|].
      intro H. exfalso.
      assert (Hn : PP1 T (inst_eqs (tf_src T)) = None).
      { apply p1_list_none. intros e Hin. apply holds_agree, H, Hin. }
      rewrite E1 in Hn. discriminate.
    - destruct (PP2 T (inst_eqs (tf_src T))) as [err|] eqn:E2.
      + split; [discriminate|].
        intro H. apply (proj2 (p2_list_none _ _)) in H. rewrite E2 in H. discriminate.
      + pose proof (proj1 (p2_list_none T _) E2) as E2'. split; [intros _; exact E2'|intros _; reflexivity].
  Qed.

  Lemma switch_on_body (T : TF) :
    CHK true dp T <> tfc_ok /\
    (CHK true dp T = tfc_types_only <->
     forall e, In e (inst_eqs (tf_src T)) -> AGREE T e).
  Proof.
    split; [|apply chk_true_iff].
    unfold tf_eqs_check. destruct (PP1 T (inst_eqs (tf_src T))); discriminate.
  Qed.

  Lemma ok_iff_body (T : TF) :
    CHK false dp T <> tfc_types_only /\
    (CHK false dp T = tfc_ok <->
     forall e, In e (inst_eqs (tf_src T)) -> HOLDS T e).
  Proof.
    split; [|apply chk_false_iff].
    unfold tf_eqs_check.
    destruct (PP1 T (inst_eqs (tf_src T))); [discriminate|].
    destruct (PP2 T (inst_eqs (tf_src T))); discriminate.
  Qed.

  Lemma error_true_body (dv : bool) (T : TF) err :
    CHK dv dp T = tfc_bad err ->
    EHOLDS T err /\
    exists before after,
      inst_eqs (tf_src T) = before ++ tfc_error_eq err :: after
      /\ (if tfc_error_pass2 err
          then dv = false
               /\ (forall e, In e (inst_eqs (tf_src T)) -> AGREE T e)
               /\ (forall e, In e before -> HOLDS T e)
          else forall e, In e before -> AGREE T e).
  Proof.
    unfold tf_eqs_check. intro H.
    destruct (PP1 T (inst_eqs (tf_src T))) as [err1|] eqn:E1.
    - injection H as Herr. rewrite <- Herr.
      destruct (p1_list_some T _ err1 E1) as (b & a & Hes & Hb & Hp).
      destruct (p1_err T _ err1 Hp) as (Heq & Hf & Hh).
      split.
      + apply Hh. rewrite Hes. apply in_or_app. right. left. reflexivity.
      + exists b, a. split; [exact Hes|]. rewrite Hf. exact Hb.
    - destruct dv; [discriminate|].
      destruct (PP2 T (inst_eqs (tf_src T))) as [err2|] eqn:E2; [|discriminate].
      injection H as Herr. rewrite <- Herr.
      pose proof (proj1 (p1_list_none T _) E1) as E1'. clear E1. rename E1' into E1.
      destruct (p2_list_some T _ err2 E2) as (b & a & Hes & Hb & Hp).
      destruct (p2_err T _ err2 Hp) as (Heq & Hh & Hf).
      assert (Hin : In (tfc_error_eq err2) (inst_eqs (tf_src T))).
      { rewrite Hes. apply in_or_app. right. left. reflexivity. }
      split.
      + apply Hh. exact Hin.
      + exists b, a. split; [exact Hes|].
        rewrite (Hf (E1 _ Hin)). auto.
  Qed.

  Lemma sound_body (T : TF)
      (R : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj ->
           inst_term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop) :
    (forall l r, tfc_ask dp l r = d_equal -> R l r) ->
    CHK false dp T = tfc_ok ->
    tf_respects_eqs Gen1_eq_dec Sk1_eq_dec R T.
  Proof.
    intros HR H e Hin. pose proof (proj1 (chk_false_iff T) H e Hin) as H'. clear H. rename H' into H.
    destruct H as (l & r & s & Hi & _ & _ & _ & _ & Ha).
    exists l, r. split; [exact Hi|]. apply HR. exact Ha.
  Qed.

  Lemma complete_body (T : TF)
      (R : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj ->
           inst_term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop) :
    (forall l r, R l r -> tfc_ask dp l r = d_equal) ->
    (forall e, In e (inst_eqs (tf_src T)) ->
       exists l r s,
         IMGS T e l r
         /\ DST T l = type_ok s /\ DST T r = type_ok s
         /\ SRC T (ieq_lhs e) = type_ok s
         /\ SRC T (ieq_rhs e) = type_ok s) ->
    tf_respects_eqs Gen1_eq_dec Sk1_eq_dec R T ->
    CHK false dp T = tfc_ok.
  Proof.
    intros HR Hs Hr. apply chk_false_iff. intros e Hin.
    destruct (Hs e Hin) as (l & r & s & Hi & H1 & H2 & H3 & H4).
    destruct (Hr e Hin) as (l' & r' & Hi' & Hlr).
    destruct Hi as [A B]. destruct Hi' as [A' B'].
    rewrite A in A'. rewrite B in B'.
    injection A' as <-. injection B' as <-.
    exists l, r, s. split; [split; assumption|].
    repeat split; try assumption. apply HR. exact Hlr.
  Qed.
End Helpers.

(* ------------------------------------------------------------------ *)
(* tf_dont_validate agrees with its spec.                              *)
(* ------------------------------------------------------------------ *)

Lemma tf_dont_validate_spec_proof : tf_dont_validate_spec.
Proof.
  unfold tf_dont_validate_spec, tf_dont_validate.
  intros prog_val own_val.
  destruct own_val as [b|]; destruct prog_val as [c|]; reflexivity.
Qed.

Print Assumptions tf_dont_validate_spec_proof.

Lemma tf_eqs_check_switch_on_proof : tf_eqs_check_switch_on.
Proof. unfold tf_eqs_check_switch_on; intros. apply switch_on_body. Qed.

Lemma tf_eqs_check_ok_iff_proof : tf_eqs_check_ok_iff.
Proof. unfold tf_eqs_check_ok_iff; intros. apply ok_iff_body. Qed.

Lemma tf_eqs_check_error_true_proof : tf_eqs_check_error_true.
Proof. unfold tf_eqs_check_error_true; intros. apply error_true_body. assumption. Qed.

Lemma tf_eqs_check_sound_proof : tf_eqs_check_sound.
Proof. unfold tf_eqs_check_sound; intros. eapply sound_body; eauto. Qed.

Lemma tf_eqs_check_complete_proof : tf_eqs_check_complete.
Proof. unfold tf_eqs_check_complete; intros. eapply complete_body; eauto. Qed.

Lemma tf_eqs_not_provable_only_if_not_equal_proof :
  tf_eqs_not_provable_only_if_not_equal.
Proof.
  unfold tf_eqs_not_provable_only_if_not_equal. intros.
  destruct (error_true_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              dp dont_validate T _ H) as [Hh [b [a [_ Hc]]]].
  simpl in Hc. destruct Hc as [Hd _].
  destruct Hh as [_ [_ Hask]].
  split; assumption.
Qed.

Print Assumptions tf_eqs_check_switch_on_proof.
Print Assumptions tf_eqs_check_ok_iff_proof.
Print Assumptions tf_eqs_check_error_true_proof.
Print Assumptions tf_eqs_check_sound_proof.
Print Assumptions tf_eqs_check_complete_proof.
Print Assumptions tf_eqs_not_provable_only_if_not_equal_proof.
