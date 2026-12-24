(* Piece sbc5_trig_cover of interface 5 (piece sigma-by-chase): trigger completeness for one round.
   Route (generalizes sub_rules_of_no_triggers.v, the case ts = []).
   A. A rule of sbc_rules is the one-variable rule on inl s; its query is
      its own (no redundancy candidate).  At a row n of inl s, the front
      row [(x, inl n)] is either met (then the WHERE check passed at n,
      every conclusion is decided equal at n's representative) or unmet
      (then the trigger (j, Q0, [(x, inl n)]) is in the rule's trigger
      list, j the rule's position).
   B. The trigger lists of all rules are in ts; dedup_by keeps a trigger
      with the same position and row; that trigger's query is the rule's
      Q0 (its position names the rule), and ch_all_parts makes a part of
      it, which is PART C x (inl s) c k r with r n's representative.
   C. Met case: the decider is right (as in rnt_main_of_typed, with
      rnt_typed_goal closed by rnt_assembly).  Unmet case: w is provably
      the representative r (sat_presents). *)
From Stdlib Require Import List Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_query Spec.rel_chase
  Spec.eval_query_redundancy Spec.eval_inst
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_instance_check Spec.base_translate
  Spec.sigma_pointwise Proofs.base_term
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub_rules_of_no_triggers
  Proofs.sigma_by_chase_sub3_parts_shape
  Proofs.sigma_by_chase_rnt_assembly
  Proofs.sigma_by_chase_sub_rnt_map_att Proofs.sigma_by_chase_sub_rnt_map_fk
  Proofs.sigma_by_chase_sub_rnt_C_sorts Proofs.sigma_by_chase_sub_rnt_lit_sort
  Proofs.sigma_by_chase_sub_rnt_lift_sort Proofs.sigma_by_chase_sub_rnt_subst_sort.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* General lists.                                                       *)
(* ------------------------------------------------------------------ *)

(* dedup_by keeps, for each element, one related to it (R an
   equivalence containing eqb). *)
Lemma tc_dedup_rep {A : Type} (eqb : A -> A -> bool) (R : A -> A -> Prop) :
  (forall a b, eqb a b = true -> R a b) -> (forall a, R a a) ->
  (forall a b c, R a b -> R b c -> R a c) ->
  forall l a, In a l -> exists b, In b (dedup_by eqb l) /\ R b a.
Proof.
  intros Hs Hr Ht. induction l as [|b0 l IH]; intros a H; [destruct H|].
  cbn [dedup_by]. destruct H as [<-|H].
  - exists b0. split; [left; reflexivity|apply Hr].
  - destruct (IH a H) as (b & Hb & Hba).
    destruct (eqb b0 b) eqn:E.
    + exists b0. split; [left; reflexivity|]. exact (Ht _ _ _ (Hs _ _ E) Hba).
    + exists b. split; [|exact Hba]. right. apply filter_In.
      split; [exact Hb|]. rewrite E. reflexivity.
Qed.

Lemma tc_cells_sound {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}) :
  forall a b : list (V * eval_cell V Ty Sym Fk Att Gen Sk Obj),
  ch_cells_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec a b = true -> a = b.
Proof.
  induction a as [|[v cx] a IH]; intros [|[w cy] b] H; try discriminate;
    [reflexivity|].
  cbn [ch_cells_eqb] in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  destruct (V_eq_dec v w) as [->|]; [|discriminate].
  rewrite (IH b H3).
  destruct cx as [n|s1], cy as [m|s2]; try discriminate.
  - apply Nat.eqb_eq in H2. subst. reflexivity.
  - apply Proofs.base_term.term_eqb_correct_proof in H2. subst. reflexivity.
Qed.

Lemma tc_trig_eqb_sound {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (a b : ch_trigger V Ty En Sym Fk Att Gen Sk Obj) :
  ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec a b = true ->
  chtr_ed a = chtr_ed b /\ chtr_row a = chtr_row b.
Proof.
  unfold ch_trigger_eqb. intros H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1.
  destruct (ch_en_eq_dec (er_en (chtr_row a)) (er_en (chtr_row b))) as [E|];
    [|discriminate].
  apply tc_cells_sound in H3.
  split; [exact H1|].
  destruct (chtr_row a) as [ea ca], (chtr_row b) as [eb cb].
  cbn in E, H3. subst. reflexivity.
Qed.

Lemma tc_all_parts_in {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) :
  forall (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj)) k ps,
  ch_all_parts V_eq_dec inj_g inj_s T k ts = inl ps ->
  forall t, In t ts -> exists j p, In p ps /\
    ch_trigger_parts V_eq_dec inj_g inj_s T j t = inl p.
Proof.
  induction ts as [|t0 ts IH]; intros k ps H t Ht; [destruct Ht|].
  cbn [ch_all_parts] in H.
  destruct (ch_trigger_parts V_eq_dec inj_g inj_s T k t0) as [p0|w] eqn:E0;
    [|discriminate].
  destruct (ch_all_parts V_eq_dec inj_g inj_s T (Datatypes.S k) ts)
    as [ps'|w] eqn:E1; [|discriminate].
  injection H as <-. destruct Ht as [<-|Ht].
  - exists k, p0. split; [left; reflexivity|exact E0].
  - destruct (IH _ _ E1 t Ht) as (j & p & Hp & Ej).
    exists j, p. split; [right; exact Hp|exact Ej].
Qed.

(* ------------------------------------------------------------------ *)
(* A. Triggers of one-variable rules, with positions.                   *)
(* ------------------------------------------------------------------ *)

Section Trig.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sub x u t :=
    (Spec.base_translate.term_subst1 V_eq_dec x u
       (Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation EQB :=
    (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation FRZ x en c :=
    (ch_freeze_eqs V_eq_dec [(x, s_en en)] (dedup_by EQB c)).
  Local Abbreviation Q0 S x en c :=
    (Build_query S (ch_ed_schema S)
      [(chq_front, Build_q_block [(x, inl en)] []);
       (chq_back, Build_q_block [(x, inl en)] (FRZ x en c))]
      [] [(chq_unit, Build_q_fk [(x, t_gen x)] [])]).
  Local Abbreviation EVI Q T A q :=
    (eval_inst V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       En_eq_dec Fk_eq_dec Att_eq_dec ch_en_eq_dec ch_fk_eq_dec
       Spec.rel_sigma_eds.empty_set_eq_dec Gen_eq_dec Sk_eq_dec Q T A q).
  Local Abbreviation UNMET i Q T A q fr bk :=
    (ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q fr bk).
  Local Abbreviation MET i Q T A q e bk :=
    (ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e bk).
  Local Abbreviation EDT rr rfuel S I i e :=
    (ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i e).
  Local Abbreviation TRF rr rfuel S I i l :=
    (ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i l).

  Lemma tc_unmet_split i Q (T : tables) A q (fr : list row) bk :
    forall es, UNMET i Q T A q fr bk = inl es ->
    forall e, In e fr -> MET i Q T A q e bk = inl true \/ In e es.
  Proof.
    induction fr as [|e0 fr IH]; intros es H e He; [destruct He|].
    cbn [ch_unmet] in H.
    destruct (MET i Q T A q e0 bk) as [[|]|w] eqn:Em; [| |discriminate].
    - destruct He as [<-|He]; [left; exact Em|exact (IH es H e He)].
    - destruct (UNMET i Q T A q fr bk) as [r|w] eqn:Er; [|discriminate].
      injection H as <-. destruct He as [<-|He].
      + right. left. reflexivity.
      + destruct (IH r eq_refl e He) as [Hm|Hin]; [left; exact Hm|].
        right. right. exact Hin.
  Qed.

  (* At a row n of en, a one-variable rule is met (every conclusion is
     decided equal at n's representative) or n's front row is one of its
     triggers. *)
  Lemma tc_ed_cover rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) i x en c ts :
    qr_first_cand (qr_gen_cand V_eq_dec) (FRZ x en c) = None ->
    qr_first_cand (qr_sk_cand V_eq_dec) (FRZ x en c) = None ->
    EDT None rfuel S I i (Build_ed [(x, s_en en)] [] [] c false) = inl ts ->
    forall n, In n (sat_en En_eq_dec (chi_tables I) en) ->
    exists u, sat_repr (chi_tables I) n = Some u /\
      ((forall l r, In (l, r) c -> chi_q I [] (sub x u l) (sub x u r) = d_equal) \/
       In (mk_ch_trigger i (Q0 S x en c) (mk_eval_row chq_front [(x, inl n)])) ts).
  Proof.
    intros Hg Hs H n Hn.
    destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sat_en_repr
                En_eq_dec _ _ _ Hn) as (u & Hu). exists u.
    split; [exact Hu|].
    unfold ch_ed_triggers in H.
    assert (Hne : ch_front_is_empty V_eq_dec En_eq_dec (chi_tables I)
                    (Build_ed [(x, s_en en)] [] [] c false) = false).
    { unfold ch_front_is_empty, ch_front_ctx, dedup_keys.
      cbn [dedup_by filter existsb snd ed_as]. unfold sat_size.
      destruct (sat_en En_eq_dec (chi_tables I) en); [destruct Hn|reflexivity]. }
    rewrite Hne, (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_get_q
                    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                    S x en c rfuel Hg Hs) in H.
    destruct (EVI (Q0 S x en c) (chi_tables I) (chi_talg I) (chi_q I))
      as [o|w] eqn:Ev; [|discriminate].
    destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_eval_rows
                V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ Ev)
      as (fr & bk & Hf & Hb & Ef & Eb).
    rewrite Hf, Hb in H.
    destruct (UNMET i (Q0 S x en c) (chi_tables I) (chi_talg I) (chi_q I) fr bk)
      as [es|w] eqn:Eu; [|discriminate].
    injection H as <-.
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_extend_in
                  V_eq_dec En_eq_dec _ _ _ _ _ _ _ _
                  (eq_refl : qb_where (Build_q_block [(x, inl en)] []) = [])
                  Ef n Hn) as Hfr.
    destruct (tc_unmet_split _ _ _ _ _ _ _ _ Eu _ Hfr) as [Hm|Hin].
    - left. intros l r Hlr.
      destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_met_true
                  V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec _ _ _ _ _ _ _ Hm)
        as (a & aa & Ha & Hfk & Hreq).
      destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_extend_out
                  V_eq_dec En_eq_dec _ _ _ _ _ _ _ _ Eb a Ha)
        as (tu & n' & Htu & Hn' & Ea & Hw).
      destruct Htu as [<-|[]]. cbn [er_en er_cells] in Ea. subst a.
      pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_eval_fk
                 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
                 Obj_eq_dec S x en c (chi_tables I) (chi_talg I) n') as Efk.
      pose proof (eq_trans (eq_sym Efk) Hfk) as Hfk2.
      injection Hfk2 as <-.
      apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_row_eq in Hreq.
      subst n'.
      cbn [qb_where] in Hw.
      eapply (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_where V_eq_dec);
        [|exact Hu|exact Hw|].
      + cbn. destruct (V_eq_dec x x) as [_|Hx]; [reflexivity|contradiction].
      + apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_in;
          [apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_pair_eqb_sound
          |exact Hlr].
    - right. apply in_map_iff. exists (mk_eval_row chq_front [(x, inl n)]).
      split; [reflexivity|exact Hin].
  Qed.

  Lemma tc_ed_idx rr rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) i e ts t :
    EDT rr rfuel S I i e = inl ts -> In t ts -> chtr_ed t = i.
  Proof.
    unfold ch_ed_triggers. intros H Ht.
    destruct (ch_front_is_empty V_eq_dec En_eq_dec (chi_tables I) e).
    { injection H as <-. destruct Ht. }
    destruct (ch_get_q V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                rr rfuel S e) as [Q|er]; [|discriminate].
    destruct (EVI Q (chi_tables I) (chi_talg I) (chi_q I)) as [o|w];
      [|discriminate].
    destruct (assoc_lookup ch_en_eq_dec chq_front (evo_ens o)) as [[? fr]|];
      [|discriminate].
    destruct (assoc_lookup ch_en_eq_dec chq_back (evo_ens o)) as [[? bk]|];
      [|discriminate].
    destruct (UNMET i Q (chi_tables I) (chi_talg I) (chi_q I) fr bk) as [es|w];
      [|discriminate].
    injection H as <-. apply in_map_iff in Ht as (e' & <- & _). reflexivity.
  Qed.

  Lemma tc_from_fwd rr rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) :
    forall (l : list (ed V Ty En Sym Fk Att Obj)) i ts,
    TRF rr rfuel S I i l = inl ts ->
    forall k e, nth_error l k = Some e ->
    exists tsj, EDT rr rfuel S I (i + k) e = inl tsj /\
      (forall t, In t tsj -> In t ts).
  Proof.
    induction l as [|a l IH]; intros i ts H k e Hk; [destruct k; discriminate|].
    cbn [ch_triggers_from] in H.
    destruct (EDT rr rfuel S I i a) as [ts1|w] eqn:E1; [|discriminate].
    destruct (TRF rr rfuel S I (Datatypes.S i) l) as [ts2|w] eqn:E2;
      [|discriminate].
    injection H as <-.
    destruct k as [|k]; cbn [nth_error] in Hk.
    - injection Hk as <-. exists ts1. rewrite Nat.add_0_r.
      split; [exact E1|]. intros t Ht. apply in_or_app. left. exact Ht.
    - destruct (IH _ _ E2 k e Hk) as (tsj & Ej & Hs). exists tsj. split.
      + rewrite Nat.add_succ_r. exact Ej.
      + intros t Ht. apply in_or_app. right. exact (Hs t Ht).
  Qed.

  Lemma tc_from_bwd rr rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) :
    forall (l : list (ed V Ty En Sym Fk Att Obj)) i ts,
    TRF rr rfuel S I i l = inl ts ->
    forall t, In t ts -> exists k e tsj,
      chtr_ed t = i + k /\ nth_error l k = Some e /\
      EDT rr rfuel S I (i + k) e = inl tsj /\ In t tsj.
  Proof.
    induction l as [|a l IH]; intros i ts H t Ht.
    { cbn in H. injection H as <-. destruct Ht. }
    cbn [ch_triggers_from] in H.
    destruct (EDT rr rfuel S I i a) as [ts1|w] eqn:E1; [|discriminate].
    destruct (TRF rr rfuel S I (Datatypes.S i) l) as [ts2|w] eqn:E2;
      [|discriminate].
    injection H as <-. apply in_app_or in Ht. destruct Ht as [Ht|Ht].
    - exists 0, a, ts1. rewrite Nat.add_0_r.
      split; [exact (tc_ed_idx _ _ _ _ _ _ _ _ E1 Ht)|].
      split; [reflexivity|split; [exact E1|exact Ht]].
    - destruct (IH _ _ E2 t Ht) as (k & e & tsj & Hk & He & Ej & Hj).
      exists (Datatypes.S k), e, tsj. rewrite Nat.add_succ_r.
      split; [exact Hk|split; [exact He|split; [exact Ej|exact Hj]]].
  Qed.
End Trig.

(* ------------------------------------------------------------------ *)
(* The piece.                                                           *)
(* ------------------------------------------------------------------ *)

Definition tc_typed : Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal :=
  Proofs.sigma_by_chase_rnt_assembly.rnt_assembly
    Proofs.sigma_by_chase_sub_rnt_map_att.rnt_map_att_proof
    Proofs.sigma_by_chase_sub_rnt_map_fk.rnt_map_fk_proof
    Proofs.sigma_by_chase_sub_rnt_C_sorts.rnt_C_sorts_proof
    Proofs.sigma_by_chase_sub_rnt_lit_sort.rnt_lit_sort_proof
    Proofs.sigma_by_chase_sub_rnt_lift_sort.rnt_lift_sort_proof
    Proofs.sigma_by_chase_sub_rnt_subst_sort.rnt_subst_sort_proof.

Theorem sbc5_trig_cover_proof : Proofs.sigma_by_chase_iface5.sbc5_trig_cover.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_trig_cover.
  intros _ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps e0 s w He0 Hs Hw.
  destruct Hctx as (_ & _ & Hpre & Htr & _ & _).
  pose proof (tc_typed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec
    S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb
    isb J t Hpre) as HT1.
  set (En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec) in *.
  set (Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) in *.
  set (Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) in *.
  unfold sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as (_ & _ & Heds & _ & Hsat & (fuel' & d & Hdr & Hq) & _).
  destruct Hsat as (_ & _ & Hpres & _).
  destruct Hpres as (Hnd & Hrep & Hall & _).
  destruct (Hall (inl s) w Hw) as (n0 & r' & _ & Hrow & Hwr).
  pose proof (Hrep _ _ _ Hrow) as Hr'.
  set (rules := sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) in *.
  destruct (In_nth_error _ _ He0) as (k0 & Hk0).
  destruct (Proofs.sigma_by_chase_sub3_parts_shape.psh_rule_shape En1_eq_dec x
              (sch_ens (map_src M)) eds0 e0 He0) as (s2 & c & Hs2 & He0c & Hc).
  subst e0. cbn in Hs. injection Hs as Hss. subst s2.
  assert (Hs : sbc_ed_en (Build_ed [(x, @s_en Ty (En1 + En2) (inl s))] [] [] c false)
                 = Some s) by reflexivity.
  assert (Hhead : forall l0 r0, In (l0, r0) c ->
            Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_headed x l0).
  { intros l0 r0 H. destruct (Hc _ H) as (ed0 & Hed & Hin).
    exact (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_eds_headed
             V_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0 Heds ed0 l0 r0 Hed Hin). }
  destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_frz_none
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec x (inl s : En1 + En2) c Hhead) as [Hg Hk].
  unfold ch_triggers in Htr. cbn [cs_schema cs_eds] in Htr.
  destruct (tc_from_fwd V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec None rfuel C J _ 0 ts Htr
              k0 _ Hk0) as (tsj & Ej & Hsub).
  cbn [Nat.add] in Ej.
  destruct (tc_ed_cover V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rfuel C J k0 x (inl s) c
              tsj Hg Hk Ej n0
              (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_in_sat_en
                 En_eq_dec _ _ _ _ Hrow)) as (u0 & Hu & [Heq|Htrig]).
  - (* met: every conclusion holds at w *)
    rewrite (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_repr_nodup
               _ _ _ _ Hnd Hrow) in Hu.
    injection Hu as <-.
    left. intros l r Hlr.
    destruct (HT1 _ s l r He0 Hs Hlr) as (tau & Htl & Htr2).
    cbn [ed_ewh] in Hlr.
    specialize (Heq l r Hlr).
    rewrite Hq in Heq. unfold ask in Heq.
    destruct (d fuel' (inst_collage (chi_pres J))) as [q|why] eqn:Ed;
      [|discriminate].
    pose proof (Hdr _ _ _ Ed) as Hright.
    unfold Spec.base_saturate_correct.pres_en_term in Hw, Hr'.
    unfold Spec.base_saturate_correct.pres_provable in Hwr.
    unfold Spec.base_decide_sound.sort_of in Hw, Hr', Htl, Htr2.
    unfold Spec.base_saturate_correct.col_theory in *.
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_sort_subst
                  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x _ _ Hr') as E1.
    assert (Hqok : Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
              (col_to_kb (inst_collage (chi_pres J))) []
              (Spec.base_translate.term_subst1 V_eq_dec x r'
                 (Spec.base_translate.sch_term_lift l))
              (Spec.base_translate.term_subst1 V_eq_dec x r'
                 (Spec.base_translate.sch_term_lift r))).
    { split; [intros ? ? []|]. exists tau.
      unfold Spec.base_decide_sound.sort_of. rewrite !E1. split; assumption. }
    destruct (Hright [] _ _ Hqok) as [Hp _].
    specialize (Hp Heq).
    assert (Hwr' : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
              (col_to_kb (inst_collage (chi_pres J))) [] w r') by exact Hwr.
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_subst_cong
                  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x w r' _ Hw Hr' Hwr'
                  _ _ Htl) as Cl.
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_subst_cong
                  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x w r' _ Hw Hr' Hwr'
                  _ _ Htr2) as Cr.
    unfold sbc2_litp, Spec.sigma_pointwise.lit_provable.
    exists []. split; [constructor|].
    unfold Spec.base_saturate_correct.col_theory.
    rewrite Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_with_nil.
    eapply Spec.base_decide_sound.pv_trans; [exact Cl|].
    eapply Spec.base_decide_sound.pv_trans; [exact Hp|].
    apply Spec.base_decide_sound.pv_symm. exact Cr.
  - (* unmet: a part of the round is the trigger at w's row *)
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_repr_nodup
                  _ _ _ _ Hnd Hrow) as Hrepr.
    rewrite Hrepr in Hu. injection Hu as <-.
    right.
    pose proof (Hsub _ Htrig) as Hts.
    destruct (tc_dedup_rep
                (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   G_eq_dec S_eq_dec Obj_eq_dec)
                (fun a b => chtr_ed a = chtr_ed b /\ chtr_row a = chtr_row b)
                (tc_trig_eqb_sound V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                   Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec)
                (fun a => conj eq_refl eq_refl)
                (fun a b c0 H1 H2 => conj (eq_trans (proj1 H1) (proj1 H2))
                                          (eq_trans (proj2 H1) (proj2 H2)))
                ts _ Hts) as (t1 & Ht1 & Ht1ed & Ht1row).
    cbn [chtr_ed chtr_row] in Ht1ed, Ht1row.
    destruct (tc_all_parts_in V_eq_dec inj_g inj_s (chi_tables J) _ 0 ps Hps t1 Ht1)
      as (j & p & Hp & Ept).
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_sub
                  _ _ _ Ht1) as Ht1ts.
    destruct (tc_from_bwd V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec None rfuel C J _ 0 ts Htr
                t1 Ht1ts) as (k1 & e1 & tsj1 & Hk1 & Hn1 & Ej1 & Hin1).
    cbn [Nat.add] in Hk1, Ej1.
    rewrite Ht1ed in Hk1. subst k1.
    rewrite Hk0 in Hn1. injection Hn1 as <-.
    destruct (Proofs.sigma_by_chase_sub3_parts_shape.psh_ed_trig V_eq_dec
                Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec
                S_eq_dec Obj_eq_dec rfuel C J k0 x (inl s) c tsj1 Hg Hk Ej1 t1 Hin1)
      as (Hq1 & _).
    rewrite (Proofs.sigma_by_chase_sub3_parts_shape.psh_trigger_parts V_eq_dec
               Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec (Gen := Gen)
               (Sk := Sk) inj_g inj_s (chi_tables J) j t1 C x (inl s : En1 + En2) c n0 r'
               Hq1 Ht1row Hrepr) in Ept.
    injection Ept as <-.
    eexists; exists r'.
    split; [exact Hp|split].
    + unfold Proofs.sigma_by_chase_iface5.sbc5_part.
      cbn [chp_pos chp_xxx chp_aaa chp_yyy chp_bbb chp_front chp_back
           inst_sch inst_gens inst_sks inst_eqs ed_ewh].
      split; [exact Hs2|].
      split; [exact He0|]. split; [exact Hs|].
      split; [exact Hr'|].
      do 8 (split; [reflexivity|]).
      intros q. unfold ch_freeze_eqs. rewrite in_map_iff. split.
      * intros ([l r0] & <- & Hin).
        apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_sub in Hin.
        exists l, r0. split; [exact Hin|reflexivity].
      * intros (l & r0 & Hin & ->). exists (l, r0). split; [reflexivity|].
        apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_in;
          [|exact Hin].
        apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_pair_eqb_sound.
    + unfold sbc2_litp, Spec.sigma_pointwise.lit_provable.
      exists []. split; [constructor|].
      unfold Spec.base_saturate_correct.col_theory.
      rewrite Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_with_nil.
      exact Hwr.
Qed.

Print Assumptions sbc5_trig_cover_proof.
