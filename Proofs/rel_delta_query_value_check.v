(* Proofs for piece rel-delta-query-value-check. Statements live in
   Spec/rel_delta_query_value_check.v. Each <thm>_proof proves <thm>.
   Reuses Proofs.delta_inst_check (reflection of sch_eval_sameb and
   eqs_order_okb). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.delta_inst Spec.rel_query
  Spec.rel_delta_query Spec.delta_inst_check Spec.delta_inst_sat
  Spec.rel_delta_query_value_check.
From CqlCoq Require Import Proofs.delta_inst_check.

(* ---------------------------------------------------------------- *)
(* rdqv_guard_iff                                                    *)
(* ---------------------------------------------------------------- *)

Lemma rdqv_guard_iff_proof :
  Spec.rel_delta_query_value_check.rdqv_guard_iff.
Proof.
  unfold Spec.rel_delta_query_value_check.rdqv_guard_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ.
  cbv beta zeta.
  unfold Spec.rel_delta_query_value_check.rdqv_guard.
  rewrite Bool.andb_true_iff.
  rewrite (Proofs.delta_inst_check.dci_eqs_order_okb_correct_proof
    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst F) EM).
  rewrite (Proofs.delta_inst_check.dci_eqs_order_okb_correct_proof
    V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.rel_query.q_src Q) EQ).
  tauto.
Qed.

(* ---------------------------------------------------------------- *)
(* rdqv_entity_cases                                                 *)
(* ---------------------------------------------------------------- *)

Lemma rdqv_entity_cases_proof :
  Spec.rel_delta_query_value_check.rdqv_entity_cases.
Proof.
  unfold Spec.rel_delta_query_value_check.rdqv_entity_cases.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ.
  cbv beta zeta.
  intro e.
  unfold Spec.rel_delta_query_value_check.rdqv_entity.
  destruct (Spec.rel_query.q_block_of En3_eq_dec Q e) as [b|] eqn:Hb.
  - cbv beta iota.
    destruct (Spec.delta_inst_check.sch_eval_sameb V_eq_dec Ty_eq_dec
      En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst F) EM (Spec.rel_query.q_src Q) EQ) eqn:Hs.
    + cbv beta iota.
      pose proof (proj1 (Proofs.delta_inst_check.dci_sch_eval_sameb_correct_proof
        V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst F)
        (Spec.rel_query.q_src Q) EM EQ) Hs) as Hsm.
      destruct (Spec.rel_delta_query.rdq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2
        Att2 En3 Fk3 Att3 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
        Obj_eq_dec d fuel vname F Q e) as [[rb nb]|w] eqn:Hr.
      * cbv beta iota.
        destruct (Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec En2_eq_dec F (Spec.rel_delta_query.rb_tables rb)
          (qf (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
          pre post (Spec.rel_delta_query.rb_delta rb)) as [o|x1|x2|x3|x4|x5|x6] eqn:Hg.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split; [intro H; discriminate H|].
              intros [_ [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] Hall]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. exfalso. exact (Hall o (eq_sym Hgr)).
           ++ split.
              ** intros _. exists b, rb, nb, o.
                 split; [reflexivity|].
                 split; [exact Hsm|].
                 split; [reflexivity|exact Hg].
              ** intros _. reflexivity.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
        -- cbv beta iota.
           split; [|split; [|split]].
           ++ split; [intro H; discriminate H|].
              intros [H|[b' [w [_ [_ H]]]]]; [discriminate H | discriminate H].
           ++ intros e' s h. split; [intro H; discriminate H|].
              intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
           ++ intros e' r. split.
              ** intro H. injection H as He Hr'.
                 subst e' r.
                 split; [reflexivity|].
                 split.
                 +++ exists b, rb, nb.
                     split; [reflexivity|].
                     split; [exact Hsm|].
                     split; [reflexivity|exact Hg].
                 +++ intros o Ho. discriminate Ho.
              ** intros [He [[b' [rb' [nb' [Hb' [_ [Hr' Hgr]]]]]] _]].
                 subst e'.
                 injection Hb' as <-. injection Hr' as <- <-.
                 rewrite Hg in Hgr. subst r. reflexivity.
           ++ split; [intro H; discriminate H|].
              intros [b' [rb' [nb' [o [Hb' [_ [Hr' Hgr]]]]]]].
              injection Hb' as <-. injection Hr' as <- <-.
              rewrite Hg in Hgr. discriminate Hgr.
      * cbv beta iota.
        split; [|split; [|split]].
        -- split.
           ++ intros _. right. exists b, w.
              split; [reflexivity|].
              split; [exact Hsm|reflexivity].
           ++ intros _. reflexivity.
        -- split; [intro H; discriminate H|].
           intros [_ [_ [_ [_ Hn]]]]. exfalso. exact (Hn Hsm).
        -- split; [intro H; discriminate H|].
           intros [_ [[b' [rb' [nb' [_ [_ [Hr' _]]]]]] _]]. discriminate Hr'.
        -- split; [intro H; discriminate H|].
           intros [b' [rb' [nb' [o [_ [_ [Hr' _]]]]]]]. discriminate Hr'.
    + cbv beta iota.
      assert (Hn : ~ Spec.delta_inst_check.sch_eval_same (Spec.base_mapping.map_dst F)
                       EM (Spec.rel_query.q_src Q) EQ).
      { intro H.
        pose proof (proj2 (Proofs.delta_inst_check.dci_sch_eval_sameb_correct_proof
          V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst F)
          (Spec.rel_query.q_src Q) EM EQ) H) as H2.
        rewrite Hs in H2. discriminate H2. }
      split; [|split; [|split]].
      * split; [intro H; discriminate H|].
        intros [H|[b' [w [_ [Hsm' _]]]]]; [discriminate H | exfalso; exact (Hn Hsm')].
      * intros e' s h. split.
        -- intro H. injection H as H1 H2 H3.
           subst e' s h.
           split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
           split; [exists b; reflexivity|exact Hn].
        -- intros [He [Hs' [Hh' _]]]. subst e' s h. reflexivity.
      * intros e' r. split.
        -- intro H. discriminate H.
        -- intros [_ [[b' [rb' [nb' [_ [Hsm' _]]]]] _]]. exfalso. exact (Hn Hsm').
      * split; [intro H; discriminate H|].
        intros [b' [rb' [nb' [o [_ [Hsm' _]]]]]]. exfalso. exact (Hn Hsm').
  - cbv beta iota.
    split; [|split; [|split]].
    + split; [intros _; left; reflexivity | intros _; reflexivity].
    + intros e' s h. split; [intro H; discriminate H|].
      intros [_ [_ [_ [[b' Hb'] _]]]]. discriminate Hb'.
    + intros e' r. split; [intro H; discriminate H|].
      intros [_ [[b' [rb' [nb' [Hb' _]]]] _]]. discriminate Hb'.
    + split; [intro H; discriminate H|].
      intros [b' [rb' [nb' [o [Hb' _]]]]]. discriminate Hb'.
Qed.

(* ---------------------------------------------------------------- *)
(* walk lemma                                                        *)
(* ---------------------------------------------------------------- *)

Lemma rdqv_walk_iff :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (qf : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj ->
          Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 V V Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj ->
                option E)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (EM EQ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
  forall es why,
    Spec.rel_delta_query_value_check.rdqv_walk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ es = Some why <->
    exists es1 e es2, es = es1 ++ e :: es2
      /\ (forall e', In e' es1 -> (Spec.rel_delta_query_value_check.rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ) e' = rs_pass)
      /\ (Spec.rel_delta_query_value_check.rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ) e = rs_refuse why.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ es why.
  induction es as [|e0 es IH]; simpl.
  - split; [intro H; discriminate H|].
    intros [es1 [e [es2 [H _]]]]. destruct es1; discriminate H.
  - destruct ((Spec.rel_delta_query_value_check.rdqv_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ) e0) as [|w|] eqn:He.
    + rewrite IH. split.
      * intros [es1 [e [es2 [H1 [H2 H3]]]]].
        exists (e0 :: es1), e, es2. split; [rewrite H1; reflexivity|].
        split; [|exact H3].
        intros e' [<-|Hin]; [exact He | exact (H2 e' Hin)].
      * intros [es1 [e [es2 [H1 [H2 H3]]]]].
        destruct es1 as [|e1 es1'].
        -- simpl in H1. injection H1 as <- _. rewrite He in H3. discriminate H3.
        -- simpl in H1. injection H1 as <- H1.
           exists es1', e, es2. split; [exact H1|]. split; [|exact H3].
           intros e' Hin. apply H2. right. exact Hin.
    + split.
      * intro H. injection H as <-.
        exists [], e0, es. split; [reflexivity|]. split; [intros e' [] | exact He].
      * intros [es1 [e [es2 [H1 [H2 H3]]]]].
        destruct es1 as [|e1 es1'].
        -- simpl in H1. injection H1 as <- _. rewrite He in H3.
           injection H3 as <-. reflexivity.
        -- simpl in H1. injection H1 as <- _. 
           pose proof (H2 e0 (or_introl eq_refl)) as H4. rewrite He in H4. discriminate H4.
    + split; [intro H; discriminate H|].
      intros [es1 [e [es2 [H1 [H2 H3]]]]].
      destruct es1 as [|e1 es1'].
      * simpl in H1. injection H1 as <- _. rewrite He in H3. discriminate H3.
      * simpl in H1. injection H1 as <- _.
        pose proof (H2 e0 (or_introl eq_refl)) as H4. rewrite He in H4. discriminate H4.
Qed.

Lemma rdqv_spec_proof : Spec.rel_delta_query_value_check.rdqv_spec.
Proof.
  unfold Spec.rel_delta_query_value_check.rdqv_spec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ.
  cbv beta zeta.
  pose proof (rdqv_walk_iff V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ) as Hw.
  split.
  - intro Hok. unfold Spec.rel_delta_query_value_check.rel_delta_query_value_check.
    rewrite Hok. reflexivity.
  - intro Hok. unfold Spec.rel_delta_query_value_check.rel_delta_query_value_check.
    rewrite Hok. simpl negb. cbv iota.
    set (ens := Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q)) in *.
    destruct (Spec.rel_delta_query_value_check.rdqv_walk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
               Obj E V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Obj_eq_dec d fuel vname qf pre post F Q EM EQ ens) as [w0|] eqn:Hn.
    + split.
      * intro why. split.
        -- intro H. injection H as <-. apply (Hw ens). exact Hn.
        -- intro H. apply (Hw ens) in H. rewrite Hn in H. injection H as <-. reflexivity.
      * intro a. split; [intro H; discriminate H|].
        intros [_ H]. exfalso. apply H.
        destruct (proj1 (Hw ens w0) Hn) as [es1 [e [es2 H1]]].
        exists es1, e, es2, w0. exact H1.
    + split.
      * intro why. split; [intro H; discriminate H|].
        intro H. apply (Hw ens) in H. rewrite Hn in H. discriminate H.
      * intro a. split.
        -- intro H. injection H as <-. split; [reflexivity|].
           intros [es1 [e [es2 [why H1]]]].
           assert (Hs := proj2 (Hw ens why) (ex_intro _ es1 (ex_intro _ e (ex_intro _ es2 H1)))).
           rewrite Hn in Hs. discriminate Hs.
        -- intros [-> _]. reflexivity.
Qed.

Lemma rdqv_stop_agrees_proof : Spec.rel_delta_query_value_check.rdqv_stop_agrees.
Proof.
  unfold Spec.rel_delta_query_value_check.rdqv_stop_agrees.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ.
  cbv beta zeta.
  intros es1 e es2 Hens Hpass Hstop.
  pose proof (rdqv_entity_cases_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ e) as Hc.
  cbv beta zeta in Hc.
  destruct Hc as [Hc1 [_ [_ _]]].
  assert (Hw : exists w, Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q e = Spec.rel_delta_query.rdq_stop w).
  { destruct (proj1 Hc1 Hstop) as [Hn|[b [w [_ [_ H]]]]].
    - unfold Spec.rel_delta_query.rdq_entity. rewrite Hn.
      eexists. reflexivity.
    - exists w. exact H. }
  destruct Hw as [w Hw].
  assert (Hok : forall e', In e' es1 -> exists p, Spec.rel_delta_query.rdq_entity
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                Obj_eq_dec d fuel vname F Q e' = Spec.rel_delta_query.rdq_ok p).
  { intros e' Hin.
    pose proof (rdqv_entity_cases_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
    d fuel vname y qf pre post F Q EM EQ e') as Hc'.
    cbv beta zeta in Hc'.
    destruct Hc' as [_ [_ [_ Hc4]]].
    destruct (proj1 Hc4 (Hpass e' Hin)) as [b [rb [nb [o [_ [_ [H _]]]]]]].
    exists (rb, nb). exact H. }
  exists w. split; [exact Hw|].
  unfold Spec.rel_delta_query.rel_delta_query, Spec.rel_delta_query.rdq_entities.
  rewrite Hens.
  clear Hens Hpass Hstop.
  match goal with |- @Spec.rel_delta_query.rdq_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?m _ = _ =>
    assert (Hm : m = Spec.rel_delta_query.rdq_stop w) end.
  { induction es1 as [|a es1 IH].
    - simpl. rewrite Hw. reflexivity.
    - simpl app. cbn [Spec.rel_delta_query.rdq_map].
      destruct (Hok a (or_introl eq_refl)) as [p Hp]. rewrite Hp.
      cbn [Spec.rel_delta_query.rdq_bind].
      rewrite IH; [reflexivity|].
      intros e' Hin. apply Hok. right. exact Hin. }
  rewrite Hm. reflexivity.
Qed.
