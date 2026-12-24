(* Helper file for piece eval-inst-valid.
   Part (b) of eval_rows_transforms: every valid transform from the
   frozen instance of a block to I is the same transform as the one some
   row names. Nothing here is assumed. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_collage Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_inst_valid.
From CqlCoq Require Spec.pi_universal Spec.pi_inst Spec.eval_query_check
  Spec.base_transform_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_functor Proofs.base_term_type
  Proofs.pi_values_complete Proofs.eval_query_check Proofs.base_saturate_correct
  Proofs.sort_with_check_agree.
From CqlCoq Require Import Proofs.eval_comp_law_loop Proofs.eval_inst_valid_rows
  Proofs.eval_inst_valid_where.
Module E := Spec.eval_inst.

Set Warnings "-register-all".
From CqlCoq Require Import Proofs.eval_inst_valid_parta Proofs.eval_inst_valid_cong.
From CqlCoq Require Spec.declare_monotone Proofs.declare_monotone
  Proofs.check_sort_to_sort_of Proofs.base_decide_sound.

Section LoopB.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation wh := (@ecl_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                              V_eq_dec T q b).

  (* A finished extension ran the WHERE check on every candidate. *)
  Lemma evb_extend_ok (done : list V) (v : V) (en : En1) (tuples ts : list row) :
    E.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (v :: done) v en tuples = E.ev_ok ts ->
    forall t x, In t tuples -> In x (sat_en En1_eq_dec T en) ->
    exists bb, wh (ecl_push t v x) (v :: done) = E.ev_ok bb.
  Proof.
    intros H t x Ht Hx. unfold E.ev_extend in H.
    apply ecl_bind_inv in H as [ls [Hls _]].
    destruct (ecl_map_all _ _ _ Hls t Ht) as [l [Hf _]]. cbn beta in Hf.
    apply ecl_bind_inv in Hf as [ls2 [Hls2 _]].
    destruct (ecl_map_all _ _ _ Hls2 x Hx) as [l2 [Hf2 _]]. cbn beta in Hf2.
    apply ecl_bind_inv in Hf2 as [keep [Hw _]].
    exists keep. exact Hw.
  Qed.

  Lemma evb_ext_lookup : forall vs xs (t : row) g, ~ In g vs ->
    assoc_lookup V_eq_dec g (er_cells (ecl_ext t vs xs))
    = assoc_lookup V_eq_dec g (er_cells t).
  Proof.
    induction vs as [|v vs IH]; intros xs t g Hn; [reflexivity|].
    destruct xs as [|x xs]; [reflexivity|].
    cbn [ecl_ext]. rewrite IH by (intro Hi; apply Hn; right; exact Hi).
    unfold ecl_push. cbn [er_cells assoc_lookup].
    destruct (V_eq_dec g v) as [->|]; [exfalso; apply Hn; left; reflexivity|].
    reflexivity.
  Qed.

  (* The loop keeps every run of rows whose WHERE checks, at each stage,
     never say "drop", once the stages only read cells of the final row. *)
  Lemma evb_loop_passes (rf : row)
      (Hno : forall (r' : row) done',
         (forall g, In g done' ->
            assoc_lookup V_eq_dec g (er_cells r') = assoc_lookup V_eq_dec g (er_cells rf)) ->
         wh r' done' <> E.ev_ok false) :
    forall plan (t : row) xs done tuples rows,
      E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
        T q b (ecl_ent_plan plan) done tuples = E.ev_ok rows ->
      In t tuples ->
      Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) plan xs ->
      NoDup (map fst plan) ->
      (forall g, In g done -> ~ In g (map fst plan)) ->
      ecl_ext t (map fst plan) xs = rf ->
      @ecl_passes V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec En1_eq_dec T q b t plan xs done.
  Proof.
    induction plan as [|[v en] plan IH]; intros t xs done tuples rows H Ht HF Hnd Hdis Hrf.
    - destruct xs; [exact I | inversion HF].
    - destruct xs as [|x xs']; [inversion HF|].
      inversion HF as [|p0 x0 pl xs0 Hx HF']. cbn [snd] in Hx.
      cbn [ecl_ent_plan map E.ev_loop fst snd] in H.
      apply ecl_bind_inv in H as [ts [Hts H']]. cbn beta in H'.
      cbn [map] in Hnd. apply NoDup_cons_iff in Hnd as [Hv Hnd'].
      destruct (evb_extend_ok _ _ _ _ _ Hts t x Ht Hx) as [bb Hw].
      assert (Hbb : bb = true).
      { destruct bb; [reflexivity|]. exfalso.
        apply (Hno (ecl_push t v x) (v :: done)); [|exact Hw].
        intros g Hg. rewrite <- Hrf. cbn [map ecl_ext].
        rewrite evb_ext_lookup; [reflexivity|].
        destruct Hg as [<-|Hg]; [exact Hv|].
        intro Hin. exact (Hdis g Hg (or_intror Hin)). }
      subst bb.
      refine (conj Hx (conj Hw _)).
      apply (IH _ _ _ ts rows H').
      + apply (extend_char V_eq_dec En1_eq_dec T q b _ _ _ _ _ Hts).
        exists t, x. repeat split; assumption.
      + exact HF'.
      + exact Hnd'.
      + intros g [<-|Hg] Hin; [exact (Hv Hin)|]. exact (Hdis g Hg (or_intror Hin)).
      + exact Hrf.
  Qed.

End LoopB.

Section WhereB.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
          (done : list V).

  Local Abbreviation tr :=
    (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done).

  (* The WHERE check drops a row only on an equation both of whose sides
     it read and the decider called "not equal". *)
  Lemma evb_where_false : forall eqs,
    E.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q r done eqs
    = E.ev_ok false ->
    exists w l rr, In w eqs
      /\ tr (Spec.base_instance.ieq_lhs w) = E.ev_ok (Some l)
      /\ tr (Spec.base_instance.ieq_rhs w) = E.ev_ok (Some rr)
      /\ q [] l rr = Spec.base_decide.d_not_equal.
  Proof.
    induction eqs as [|e0 eqs IH]; intro H; [discriminate H|].
    cbn [E.ev_where] in H.
    destruct (tr (Spec.base_instance.ieq_lhs e0)) as [ol|w] eqn:El in H;
      cbn [E.ev_bind] in H; [|discriminate H].
    destruct (tr (Spec.base_instance.ieq_rhs e0)) as [orr|w] eqn:Er in H;
      cbn [E.ev_bind] in H; [|discriminate H].
    destruct ol as [l|]; [|discriminate H]. destruct orr as [rr|]; [|discriminate H].
    destruct (q [] l rr) eqn:Eq.
    - destruct (IH H) as (w & l' & rr' & Hw & H1 & H2 & H3).
      exists w, l', rr'. repeat split; [right; exact Hw | exact H1 | exact H2 | exact H3].
    - exists e0, l, rr. repeat split; [left; reflexivity | exact El | exact Er | exact Eq].
    - discriminate H.
  Qed.

End WhereB.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma evb_row_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x u :
  In (x, (en, u)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. rewrite map_map. apply in_map_iff.
  exists (x, (en, u)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  cbn. destruct (En_eq_dec en en) as [_|n]; [reflexivity | contradiction n; reflexivity].
Qed.

Lemma evb_nodup_ka {K X : Type} (l : list (K * X)) :
  NoDup (map fst l) -> keys_agree l.
Proof.
  induction l as [|[k0 v0] l IH]; intros Hnd k v1 v2 H1 H2; [destruct H1|].
  cbn in Hnd. apply NoDup_cons_iff in Hnd as [Hn Hnd].
  destruct H1 as [E1|H1]; destruct H2 as [E2|H2].
  - inversion E1; inversion E2; subst; reflexivity.
  - exfalso. apply Hn. inversion E1; subst. exact (in_map fst _ _ H2).
  - exfalso. apply Hn. inversion E2; subst. exact (in_map fst _ _ H1).
  - exact (IH Hnd k v1 v2 H1 H2).
Qed.

Lemma evb_choice {A B : Type} (P : A -> B -> Prop) (l : list A) :
  (forall a, In a l -> exists b, P a b) -> exists bs, Forall2 P l bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. constructor.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct IH as [bs Hbs]; [intros a' Ha'; exact (H a' (or_intror Ha'))|].
    exists (b :: bs). constructor; assumption.
Qed.

Lemma evb_f2_combine {A B : Type} (P : A -> B -> Prop) l bs :
  Forall2 P l bs -> forall a b, In (a, b) (combine l bs) -> P a b.
Proof.
  intro HF. induction HF as [|a0 b0 l0 bs0 Hab HF IH]; cbn; intros a b Hin;
    [destruct Hin|].
  destruct Hin as [E|Hin]; [injection E as <- <-; exact Hab | exact (IH a b Hin)].
Qed.

Lemma evb_f2_len {A B : Type} (P : A -> B -> Prop) l bs :
  Forall2 P l bs -> length bs = length l.
Proof.
  intro HF. induction HF as [|a0 b0 l0 bs0 Hab HF IH]; cbn; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma evb_f2_impl {A B : Type} (P R : A -> B -> Prop) l bs :
  (forall a b, P a b -> R a b) -> Forall2 P l bs -> Forall2 R l bs.
Proof.
  intros HPR HF. induction HF as [|a0 b0 l0 bs0 Hab HF IH]; constructor;
    [exact (HPR _ _ Hab) | exact IH].
Qed.

Lemma evb_tv_incl {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}) (sorts : list Ty)
    (ts1 ts2 : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  incl ts1 ts2 ->
  incl (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts1)
       (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts2).
Proof.
  intros Hi p Hp. unfold Spec.pi_universal.pu_term_values in *.
  apply filter_In in Hp as [Hp Ha]. apply filter_In. split; [|exact Ha].
  apply in_flat_map in Hp as (t & Ht & Hpt). apply in_flat_map.
  exists t. split; [exact (Hi t Ht) | exact Hpt].
Qed.

(* ------------------------------------------------------------------ *)
(* A WHERE equation h satisfies is never called "not equal" on the     *)
(* images under h' when h and h' agree, provably, on every generator.  *)
(* ------------------------------------------------------------------ *)

Section EqB.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
          (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
          (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
          (D1 : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
          (h h' : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj)
          (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj).

  Local Abbreviation ap := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h).
  Local Abbreviation ap' := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h').
  Local Abbreviation sorts :=
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage I))).
  Local Abbreviation thI :=
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)).
  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation srt := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma evb_eq_no
      (Hsig : td_sig D1 = Spec.base_typeside.ts_sig
                            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I)))
      (Hatts : td_atts D1 = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I))
      (Hfks : td_fks D1 = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch I))
      (Hjt : td_java_tys D1 = java_tys)
      (Hsk : td_sks D1 = [])
      (Hg1 : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ srt thI [] u = Some (inr en))
      (Hg2 : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u
                /\ srt thI [] u = Some (inr en))
      (Hp : forall g en u1 u2, maps_to (td_gens D1) g en ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u1 ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u2 ->
              pv thI [] u1 u2)
      (H6 : Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec thI q)
      (H7 : forall js : list (Obj * Ty),
              (forall p, In p js ->
                 Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p
                 = true) ->
              Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_saturate_correct.col_theory
                   (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) js)) q) :
    forall lhs rhs s hl hr l r,
      has_sort obj_test D1 [] [] lhs s -> has_sort obj_test D1 [] [] rhs s ->
      ap lhs = inl hl -> ap rhs = inl hr ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I [] hl hr ->
      ap' lhs = inl l -> ap' rhs = inl r ->
      q [] l r <> Spec.base_decide.d_not_equal.
  Proof.
    intros lhs rhs s hl hr l r Hl Hr Ehl Ehr Hpe El Er Hq.
    set (ts := [hl; hr; l; r]).
    remember (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts)
      as J eqn:EJ.
    assert (HJacc : forall p, In p J ->
              Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true).
    { intros p Hp0. rewrite EJ in Hp0. apply filter_In in Hp0. exact (proj2 Hp0). }
    assert (Lift : forall ts1 u v, incl ts1 ts ->
              pv (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec I [] ts1) [] u v ->
              pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                 [] u v).
    { intros ts1 u v Hi Hu.
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
                    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En_eq_dec I [] [] ts1 ts [] u v) as M.
      rewrite EJ. refine (M _ Hu).
      intros p Hp0. unfold Spec.declare_monotone.dm_declared in *. cbn [app] in *.
      exact (evb_tv_incl java_tys obj_test Ty_eq_dec sorts ts1 ts Hi p Hp0). }
    assert (LiftS : forall u en, srt thI [] u = Some (inr en) ->
              Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                [] u = Some (inr en)).
    { intros u en Hu2.
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
                    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En_eq_dec I [] [] [] ts [] u (inr en)) as M.
      rewrite EJ. apply M; [|exact Hu2].
      intros p Hp0. exfalso.
      unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values in Hp0.
      cbn in Hp0. exact Hp0. }
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I J)
      as (Tsym & Tatt & Tfk & _ & _ & Tobj).
    assert (Hinc : forall t u, ap' t = inl u -> has_sort obj_test D1 [] [] t s ->
              In u ts -> incl (Spec.base_collage.term_objs t) J).
    { intros t u Et Ht Hu p Hp0. rewrite EJ. apply filter_In. split.
      - apply in_flat_map. exists u. split; [exact Hu|].
        exact (evw_objs_incl Gen1_eq_dec Sk1_eq_dec h' t u Et p Hp0).
      - destruct (evw_objs_ok obj_test D1 t s Ht p Hp0) as (Hs & c & Hc & Ho).
        unfold Spec.pi_universal.pu_obj_accepted.
        rewrite Hsig in Hs. rewrite Hjt in Hc. change (In (snd p) sorts) in Hs.
        rewrite (Proofs.pi_values_complete.pvc_mem_in Ty_eq_dec _ _ Hs).
        rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Ho.
        reflexivity. }
    assert (Hsym : forall f dom cod,
              maps_to (Spec.base_sig.sig_syms (td_sig D1)) f (dom, cod) -> _)
      by (intros f dom cod Hm; rewrite Hsig in Hm; exact (Tsym f dom cod Hm)).
    assert (Hatt : forall a en ty, maps_to (td_atts D1) a (en, ty) -> _)
      by (intros a en ty Hm; rewrite Hatts in Hm; exact (Tatt a en ty Hm)).
    assert (Hfk : forall k en1 en2, maps_to (td_fks D1) k (en1, en2) -> _)
      by (intros k en1 en2 Hm; rewrite Hfks in Hm; exact (Tfk k en1 en2 Hm)).
    assert (Hg1' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg1 g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1 | exact (LiftS u en Hu2)]. }
    assert (Hg2' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg2 g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1 | exact (LiftS u en Hu2)]. }
    assert (Hp' : forall g en u1 u2, maps_to (td_gens D1) g en ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u1 ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u2 ->
              pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                 [] u1 u2).
    { intros g en u1 u2 Hm E1 E2.
      exact (Lift [] u1 u2 (fun p Hp0 => match Hp0 with end) (Hp g en u1 u2 Hm E1 E2)). }
    pose proof (evc_cong obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec D1 h h'
                  (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                  J Hsym Hatt Hfk Tobj Hsk Hg1' Hg2' Hp') as HC.
    assert (Cl : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hl l).
    { refine (HC lhs s Hl (Hinc lhs l El Hl _) hl l Ehl El).
      subst ts. right. right. left. reflexivity. }
    assert (Cr : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hr r).
    { refine (HC rhs s Hr (Hinc rhs r Er Hr _) hr r Ehr Er).
      subst ts. right. right. right. left. reflexivity. }
    assert (Pe : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hl hr).
    { refine (Lift [hl; hr] hl hr _ Hpe).
      intros p [<-|[<-|[]]]; subst ts; [left | right; left]; reflexivity. }
    assert (Pf : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] l r).
    { eapply Spec.base_decide_sound.pv_trans;
        [eapply Spec.base_decide_sound.pv_symm; exact Cl|].
      eapply Spec.base_decide_sound.pv_trans; [exact Pe | exact Cr]. }
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
                  V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ [] l r Pf) as Hqok.
    clear EJ HC Lift LiftS Hinc Hg1' Hg2' Hp' Cl Cr Pe Tsym Tatt Tfk Tobj Hsym Hatt Hfk.
    destruct J as [|j J'].
    - exact (proj2 (H6 [] l r Hqok) Hq Pf).
    - exact (proj2 (H7 (j :: J') HJacc [] l r Hqok) Hq Pf).
  Qed.

End EqB.

(* ------------------------------------------------------------------ *)
(* Part (b).                                                           *)
(* ------------------------------------------------------------------ *)

Lemma evr_part_b {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  forall h, Spec.base_transform.tf_src h = qb_frozen (q_src Q) b ->
    Spec.base_transform.tf_dst h = I ->
    evv_tf_valid src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec h ->
  exists r h', In r rs /\ evv_row_tf V_eq_dec (q_src Q) b I T r = Some h'
    /\ evv_tf_same src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec En1_eq_dec h h'.
Proof.
  intros Hsc Hb Hl h0 Hsrc Hdst Hval.
  destruct Hsc as (Hsch & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & H6 & H7 & _
                   & Hchk & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & Hen & Hpr & _).
  destruct (evr_block_rows V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o e b vs rs
              Hev Hb Hl) as (_ & Hloop).
  pose proof (Hsk e b Hb) as Hsk'.
  pose proof (Hfd e b Hb) as Hfd'.
  rewrite (evr_from_ent _ Hsk'), evr_ent_plan_keys in Hfd'.
  pose proof Hloop as Hloop'.
  rewrite (evr_from_ent _ Hsk') in Hloop'.
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv false Q (or_introl Hchk)))).
  destruct (Hsorted e b Hb) as (_ & _ & Hws).
  destruct h0 as [hsrc hdst hgs hsks]. cbn in Hsrc, Hdst. subst hsrc hdst.
  set (h := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I hgs hsks) in *.
  destruct Hval as (Hvg & _ & Hveq).
  remember (qb_gens_of (qb_from b)) as gens eqn:Egens.
  try rewrite <- Egens in Hfd'. try rewrite <- Egens in Hloop'.
  pose proof (evb_nodup_ka gens Hfd') as Hka.
  set (thI := Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)).
  set (P := fun (p : V * En1) (x : nat) => exists u v,
        In (x, (snd p, u)) (Spec.base_saturate.sat_rows T)
        /\ Spec.base_transform.tf_gen_img V_eq_dec h (fst p) = Some v
        /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] v u).
  assert (Hch : forall p, In p gens -> exists x, P p x).
  { intros [g en] Hin.
    pose proof (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ V_eq_dec gens g en Hka)
                  Hin) as Hm.
    destruct (Hvg g en) as (v & Hv & Hs). { cbn. rewrite <- Egens. exact Hm. }
    destruct (Hpr en v Hs) as (x & u & _ & Hrow & Hprov).
    exists x, u, v. split; [exact Hrow | split; [exact Hv | exact Hprov]]. }
  destruct (evb_choice P gens Hch) as [xs HF].
  pose proof (evb_f2_len _ _ _ HF) as Hlen.
  assert (Hlen' : length xs = length (map fst gens)).
  { rewrite length_map. exact Hlen. }
  set (cells := evr_cells (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1)
                  (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) (map fst gens) xs).
  assert (KF : forall g en, In (g, en) gens ->
            exists x u v, assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)
              /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
              /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   thI [] v u).
  { intros g en Hin.
    destruct (evp_combine_find gens xs g en Hlen Hin) as [x Hc].
    destruct (evb_f2_combine _ _ _ HF _ _ Hc) as (u & v & Hrow & Hv & Hpv).
    exists x, u, v. split; [|split; [|split; [|split]]].
    - exact (evr_cells_lookup V_eq_dec (map fst gens) xs g x Hfd' Hlen'
               (evp_combine_fst gens xs g en x Hc)).
    - exact (evp_sat_repr T x en u Hnd Hrow).
    - exact Hrow.
    - exact Hv.
    - exact Hpv. }
  destruct (evr_imgs_some V_eq_dec T (E.mk_eval_row e cells) gens) as [l Hl'].
  { intros x en Hin. destruct (KF x en Hin) as (n & t & _ & Hc & Hr & _).
    exists n, t. split; [exact Hc | exact Hr]. }
  assert (KG : forall g en, In (g, en) gens ->
            exists x u v, assoc_lookup V_eq_dec g l = Some u
              /\ assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)
              /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
              /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   thI [] v u).
  { intros g en Hin. destruct (KF g en Hin) as (x & u & v & Hc & Hr & Hrow & Hv & Hpv).
    destruct (evp_assoc_some V_eq_dec g l) as [u' Hu'].
    { rewrite (evr_imgs_keys V_eq_dec T _ gens l Hl').
      exact (in_map fst _ _ Hin). }
    destruct (evr_imgs_in V_eq_dec T _ gens l Hl' g u' (evr_assoc_in V_eq_dec g l u' Hu'))
      as (n & Hc' & Hr').
    cbn [E.er_cells] in Hc'. rewrite Hc in Hc'. injection Hc' as <-.
    rewrite Hr in Hr'. injection Hr' as <-.
    exists x, u, v. repeat split; assumption. }
  set (h' := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I l []).
  set (rf0 := ecl_ext (E.mk_eval_row e [] : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (map fst gens) xs).
  assert (Erf : E.er_cells rf0 = cells).
  { subst rf0. rewrite evr_ext_cells. cbn [E.er_cells]. apply app_nil_r. }
  assert (Hno : forall r' done',
            (forall g, In g done' ->
               assoc_lookup V_eq_dec g (E.er_cells r')
               = assoc_lookup V_eq_dec g (E.er_cells rf0)) ->
            @ecl_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q b
              r' done' <> E.ev_ok false).
  { intros r' done' Hag Hw. unfold ecl_where in Hw.
    destruct (evb_where_false V_eq_dec T q r' done' _ Hw)
      as (w & lw & rw & Hwin & El & Er & Eq).
    destruct (Hws w Hwin) as (s & Hsl & Hsr).
    unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Tl.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Tr.
    set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                 src_java_tys (q_src Q) b) in Tl, Tr.
    assert (Hg' : forall g en u, maps_to (td_gens D1) g en ->
              E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r' done'
                (t_gen g) = E.ev_ok (Some u) ->
              Spec.base_transform.tf_gen_img V_eq_dec h' g = Some u).
    { intros g en u Hm Hu.
      destruct (evc_gen_read V_eq_dec T r' done' g u Hu) as (Hgd & n & Hc & Hr).
      cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u0 & v0 & Hv & Hc' & Hr' & _).
      rewrite (Hag g Hgd), Erf, Hc' in Hc. injection Hc as <-.
      rewrite Hr' in Hr. injection Hr as <-. exact Hv. }
    pose proof (evc_trans_rev obj_test V_eq_dec D1 T r' done' h' Hsk' Hg' _ _ Tl lw El)
      as Al.
    pose proof (evc_trans_rev obj_test V_eq_dec D1 T r' done' h' Hsk' Hg' _ _ Tr rw Er)
      as Ar.
    destruct (Hveq w) as (hl0 & hr0 & Him & Hpe). { cbn. exact Hwin. }
    unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans in Him.
    destruct Him as (Ehl & Ehr).
    refine (evb_eq_no src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec I D1 h h' q _ _ _ eq_refl Hsk' _ _ _ H6 H7
              _ _ s hl0 hr0 lw rw Tl Tr Ehl Ehr Hpe Al Ar Eq).
    all: try (cbn; rewrite Hsch; reflexivity).
    - intros g en Hm. cbn in Hm. rewrite <- Egens in Hm.
      apply (Hvg g en). cbn. rewrite <- Egens. exact Hm.
    - intros g en Hm. cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & v & Hv & _ & _ & Hrow & _).
      exists u. split; [exact Hv | exact (Hen _ _ _ Hrow)].
    - intros g en u1 u2 Hm E1 E2. cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & v & Hv & _ & _ & _ & Hv' & Hpv).
      assert (Hv2 : Spec.base_transform.tf_gen_img V_eq_dec h' g = Some u) by exact Hv.
      rewrite E1 in Hv'. injection Hv' as <-.
      rewrite Hv2 in E2. injection E2 as <-. exact Hpv. }
  assert (HF' : Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) gens xs).
  { refine (evb_f2_impl P _ gens xs _ HF).
    intros p x (u & v & Hrow & _). exact (evb_row_sat_en En1_eq_dec T (snd p) x u Hrow). }
  pose proof (evb_loop_passes V_eq_dec En1_eq_dec T q b rf0 Hno gens
                (E.mk_eval_row e []) xs [] _ rs Hloop' (or_introl eq_refl) HF' Hfd'
                (fun g Hg _ => match Hg with end) eq_refl) as Hpass.
  exists (E.mk_eval_row e cells), h'. split; [|split].
  - apply (proj2 (evr_row_shape V_eq_dec En1_eq_dec T q b e rs Hsk' Hloop _)).
    exists xs. rewrite <- Egens. split; [exact Hpass | reflexivity].
  - rewrite evr_row_tf_eq, <- Egens, Hl'. reflexivity.
  - refine (conj eq_refl (conj eq_refl (conj _ _))).
    + intros g [en Hin]. cbn in Hin. rewrite <- Egens in Hin.
      destruct (KG g en Hin) as (x & u & v & Hv & _ & _ & _ & Hv' & Hpv).
      exists v, u. split; [exact Hv' | split; [exact Hv|]].
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
                    V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls src_java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En1_eq_dec I [] [] [] [v; u] [] v u) as M.
      refine (M _ Hpv).
      intros p Hp0. exfalso.
      unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values in Hp0.
      cbn in Hp0. exact Hp0.
    + intros s [ty Hin]. cbn in Hin. rewrite Hsk' in Hin. destruct Hin.
Qed.
