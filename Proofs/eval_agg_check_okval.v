(* Proof of agc_ok_validated (eval_agg_check.v). No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.rel_query Spec.eval_query_check Spec.eval_agg_query Spec.eval_agg_check
  Proofs.base_term Proofs.eval_query_check.

Set Warnings "-register-all".
Set Default Proof Using "All".

Section OkVal.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
  Variables (src_java_tys dst_java_tys : list (Ty * Cls))
            (obj_test : Cls -> Obj -> obj_verdict).
  Variables (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
            (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
            (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
            (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
            (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
            (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
            (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
            (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
            (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
  Variables (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
            (fuel : nat).

  Local Abbreviation QRY := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation STM := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation transT := (@q_transT V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                              V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation occurs := (@ac_att_occurs V Ty Sym Fk2 Att2 Obj Att2_eq_dec).

  Lemma path_no_att (a : Att2) (t : STM) (l : list Fk2) :
    q_path V Ty Sym Fk2 Att2 Obj t = Some l -> occurs a t = false.
  Proof.
    revert l. induction t as [x|f args|a' u IH|k u IH|g|s|o ty]; intros l H;
      simpl in H; try discriminate H; try reflexivity.
    - destruct (q_path V Ty Sym Fk2 Att2 Obj u) as [l'|] eqn:E; [|discriminate H].
      simpl. exact (IH l' eq_refl).
  Qed.

  Lemma occ_forall (Q : QRY) (a : Att2) :
    q_att_of Att2_eq_dec Q a = None ->
    forall t : STM, forall l, transT Q t = inl l -> occurs a t = false.
  Proof.
    intro Hn.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj _
      _ _ _ _ _ _ _).
    - intros x l H. simpl in H. discriminate.
    - intros f args HF l H.
      simpl in H. simpl.
      match type of H with
      | match ?g with _ => _ end = _ =>
          destruct g as [ys|err] eqn:Eg; [clear H|discriminate H]
      end.
      revert ys Eg.
      induction HF as [|x xs Hx HF IH]; intros ys Eg.
      + reflexivity.
      + simpl in Eg. simpl.
        destruct (transT Q x) as [y|err] eqn:Ey; [|discriminate Eg].
        destruct ((fix go (l0 : list STM) :
                    list (q_term V Ty Sym Fk1 Att1 Obj) + q_carry_fail V En2 Fk2 Att2 :=
                    match l0 with
                    | [] => inl []
                    | x0 :: l' =>
                        match transT Q x0 with
                        | inr err => inr err
                        | inl y0 => match go l' with
                                    | inr err => inr err
                                    | inl ys => inl (y0 :: ys)
                                    end
                        end
                    end) xs) as [ys'|err] eqn:Eg2; [|discriminate Eg].
        rewrite (Hx y eq_refl). simpl.
        exact (IH ys' eq_refl).
    - intros a' arg _ l H. simpl in H. simpl.
      destruct (Att2_eq_dec a a') as [->|Hne].
      + rewrite Hn in H. discriminate H.
      + destruct (q_att_of Att2_eq_dec Q a') as [ret|]; [|discriminate H].
        destruct (assoc_lookup Att2_eq_dec a' (sch_atts (q_dst Q))) as [[en ?]|];
          [|discriminate H].
        unfold q_carry in H.
        destruct (q_path V Ty Sym Fk2 Att2 Obj arg) eqn:Ep; [|discriminate H].
        exact (path_no_att a arg l0 Ep).
    - intros k arg _ l H. simpl in H. discriminate.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty l H. reflexivity.
  Qed.

  Lemma lift_none (r : option (eqc_error V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls)) :
    (match r with Some err => Some (age_base V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls err)
             | None => None end) = None -> r = None.
  Proof. destruct r; [discriminate|reflexivity]. Qed.

  Lemma okval_sec : agc_ok_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.
  Proof.
    unfold agc_ok_prop.
    intros allow remove fk_dv q_dv A.
    unfold eval_agg_check.
    repeat (cbv iota; match goal with
      | |- (match ?x with _ => _ end = _ -> _) =>
          destruct x eqn:?E; [try (intro Hd; discriminate Hd)|try (intro Hd; discriminate Hd)]
      end).
    intros _.
    pose proof (lift_none _ E3) as T3.
    pose proof (lift_none _ E4) as T4.
    pose proof (lift_none _ E7) as T7.
    pose proof (lift_none _ E10) as T10.
    apply q_totality_none_iff in T3.
    assert (Hresp : forall e, In e (sch_eqs (aq_dst A)) ->
              q_teq_respected dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel
                (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A) e).
    { intros e He. apply q_teq_check_none_iff.
      unfold ac_teqs_check in E9. rewrite eqc_first_none_iff in E9.
      specialize (E9 e He).
      match type of E9 with
      | match ?x with _ => _ end = _ => destruct x as [err|] eqn:Ee
      end; [|reflexivity].
      exfalso. revert E9.
      repeat (cbv iota; match goal with
        | |- context [match ?x with _ => _ end] => destruct x
        end).
      all: intro E9; discriminate E9. }
    refine (conj eq_refl (conj _ (conj _ (conj Hresp (conj _ _))))).
    - apply q_atts_check_none_iff; [exact (q_total_atts _ _ _ _ _ _ _ _ _ _ _ T3)|exact T7].
    - intros a g Hin. unfold ac_ext_check in E8. rewrite eqc_first_none_iff in E8.
      specialize (E8 (a, g) Hin). simpl in E8.
      destruct (aq_agg_block Att2_eq_dec V_eq_dec En1_eq_dec En2_eq_dec A a)
        as [b'|err] eqn:Eb; [|discriminate E8].
      exists b'. split; [reflexivity|].
      match type of E8 with
      | match ?x with _ => _ end = _ => destruct x eqn:Ec; [discriminate E8|]
      end.
      apply q_block_check_none_iff in Ec. exact Ec.
    - intros k Hk.
      exact (proj1 (@q_fks_again_none_iff V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
               src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel
               (ac_base V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec A)
               (q_total_fks _ _ _ _ _ _ _ _ _ _ _ T3)) T10 k Hk).
    - intros e ty a He Hd Ha.
      assert (Hn : q_att_of Att2_eq_dec
                     (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A) a = None).
      { unfold ac_shape in E0.
        match type of E0 with
        | match ?x with _ => _ end = _ => destruct x as [?|]; [discriminate E0|]
        end.
        rewrite eqc_first_none_iff in E0. specialize (E0 a Ha). simpl in E0.
        destruct (mem_dec Att2_eq_dec a
                    (map fst (q_atts (aq_base A)))) eqn:Em; [discriminate E0|].
        unfold q_att_of. simpl.
        destruct (assoc_lookup Att2_eq_dec a (q_atts (aq_base A))) as [v|] eqn:El;
          [|reflexivity].
        exfalso. apply assoc_in_of_lookup in El.
        assert (Hm : In a (map fst (q_atts (aq_base A))))
          by (apply (in_map fst) in El; exact El).
        apply (proj2 (mem_dec_iff Att2_eq_dec a _)) in Hm. congruence. }
      destruct (Hresp e He) as [[ty' [Hd' [l [r [El [Er _]]]]]]|[rn [br [Hd' _]]]].
      + split; [exact (occ_forall _ a Hn _ l El)|exact (occ_forall _ a Hn _ r Er)].
      + rewrite Hd in Hd'. discriminate Hd'.
  Qed.
End OkVal.

Definition agc_ok_validated_step : agc_ok_validated := okval_sec.
