(* rel-delta-eq-eval, sh lits: rdec_lits_rows, and with it
   rdec_sh_lits. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_typeside Spec.base_transform Spec.pi_repr.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_iface Proofs.eval_id_law_c4_lits
  Proofs.pi_coquery.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_lits
  Proofs.rel_delta_eq_eval_cv_sh_lits_cq.
Import Proofs.eval_id_law_c4_lits.
From CqlCoq Require Import Spec.base_schema_check Spec.base_instance_check.

Set Warnings "-register-all".

Lemma ce_all_in {A B E : Type} (f : A -> list B + E) : forall l r,
  Spec.eval_coeval_pres.ce_all f l = inl r ->
  forall x, In x r -> exists a r', In a l /\ f a = inl r' /\ In x r'.
Proof.
  induction l as [|a l IH]; intros r H x Hx; cbn in H.
  - injection H as <-. destruct Hx.
  - destruct (f a) as [bs|e0] eqn:Ef; [|discriminate H].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e0] eqn:El; [|discriminate H].
    injection H as <-. apply in_app_or in Hx as [Hx|Hx].
    + exists a, bs. split; [left; reflexivity|split; [exact Ef|exact Hx]].
    + destruct (IH cs eq_refl x Hx) as (a' & r' & H1 & H2 & H3).
      exists a', r'. split; [right; exact H1|split; [exact H2|exact H3]].
Qed.

Lemma ent_image_objs {V Ty Sym Fk Att Gen Sk Gen' Sk' Obj : Type} (fg : Gen -> Gen') :
  forall (u : term V Ty Sym Fk Att Gen Sk Obj) r,
  Spec.eval_coeval_pres.ce_ent_image (Sk' := Sk') fg u = Some r -> term_objs r = [].
Proof.
  intros u. induction u as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros r H;
    cbn in H; try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (Spec.eval_coeval_pres.ce_ent_image fg arg) eqn:E; [|discriminate H].
    injection H as <-. cbn. exact (IH _ eq_refl).
  - injection H as <-. reflexivity.
Qed.

Lemma fk_tf_inv {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) fk T :
  Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q fk = inl T ->
  exists c, Spec.rel_query.q_fk_of Fk2_eq_dec Q fk = Some c
    /\ Spec.base_transform.tf_sks T = Spec.rel_query.qk_sks c.
Proof.
  unfold Spec.rel_query.q_fk_transform. intros H.
  destruct (Spec.base_term_type.assoc_lookup _ _ _) as [[e1 e2]|]; [|discriminate H].
  destruct (Spec.rel_query.q_block_of _ Q e2); [|discriminate H].
  destruct (Spec.rel_query.q_block_of _ Q e1); [|discriminate H].
  destruct (Spec.rel_query.q_fk_of _ Q fk) as [c|]; [|discriminate H].
  injection H as <-. exists c. split; reflexivity.
Qed.

Ltac dsum H :=
  match type of H with
  | context [match ?X with inl _ => _ | inr _ => _ end] =>
      let E := fresh "E" in destruct X eqn:E; try discriminate H
  end; cbv beta iota zeta in H.
Ltac dopt H :=
  match type of H with
  | context [match ?X with Some _ => _ | None => _ end] =>
      let E := fresh "E" in destruct X eqn:E; try discriminate H
  end; cbv beta iota zeta in H.
Ltac dif H :=
  match type of H with
  | In _ (if ?x then _ else _) => destruct x; [destruct H|]
  end.

Theorem rdec_lits_rows_proof : rdec_lits_rows.
Proof.
  unfold rdec_lits_rows. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    t j es Hes e He p Hp.
  set (acc := accd Ty Obj Cls Ty_eq_dec java_tys obj_test
    (sig_sorts (Spec.base_typeside.ts_sig
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F))))).
  (* F's attribute images *)
  assert (HM : forall att img,
    Spec.base_mapping.map_att_img Att1_eq_dec F att = Some img ->
    forall q, In q (term_objs (Spec.base_mapping.ai_term img)) -> acc q).
  { intros att img Hi q Hq.
    unfold Spec.base_mapping.map_att_img in Hi.
    apply Proofs.pi_coquery.assoc_lookup_in in Hi.
    destruct Hmw as (_ & _ & _ & _ & _ & Hat & _).
    destruct (Hat _ _ Hi) as (en & ty & _ & _ & Hs).
    exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ Hs q Hq). }
  (* the type algebras of the y(e) *)
  assert (HY : forall e0 YT YA DO qY,
    Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec dY fuelY F e0 = Spec.pi_coquery.cq_ok (YT, YA, DO, qY) ->
    forall x, In x (talg_eqs YA) ->
    forall q, In q (term_objs (fst x)) \/ In q (term_objs (snd x)) -> acc q).
  { intros e0 YT YA DO qY Hp0 [a b] Hx q Hq.
    apply prep_inv in Hp0 as [_ [Hta _]].
    refine (talg_of_acc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ YT acc
      (Spec.base_mapping.map_dst F) _ YA _
      (sch_ok_wf _ _ _ _ _ _ _ _ _ Cls _ _ _ _ java_tys obj_test YT
         (Spec.base_mapping.map_dst F) HwfT)
      Hta a b Hx q Hq).
    intros ce Hce _ q' Hq'.
    unfold inst_collage in Hce.
    cbn [col_eqs Spec.pi_repr.repr_pres inst_eqs inst_sch map] in Hce.
    rewrite app_nil_r in Hce.
    exact (sch_col_lits _ _ _ _ _ _ _ _ _ _ Ty_eq_dec java_tys obj_test
      (Spec.base_mapping.map_dst F) HwfT ce Hce q' Hq'). }
  (* the co-query's entities *)
  unfold Spec.pi_coquery.to_coquery in HQ.
  apply Proofs.pi_coquery.coquery_inv in HQ as (cs & Hcs & Hens & Hatts & Hfks).
  apply Proofs.pi_coquery.entities_inv in Hcs as [_ Hcs].
  assert (Hent : forall c, In c cs ->
    (forall x, In x (Spec.pi_coquery.ce_surj _ _ _ _ _ _ _ _ _ _ c) ->
       term_objs (snd x) = [])
    /\ (forall w, In w (Spec.rel_query.qb_where (Spec.pi_coquery.ce_block _ _ _ _ _ _ _ _ _ _ c)) ->
          forall q, In q (term_objs (ieq_lhs w)) \/ In q (term_objs (ieq_rhs w)) -> acc q)).
  { intros c Hc. destruct (Hcs c Hc) as (e0 & sk & Hc').
    eapply entity_objs; [exact Hc' | exact HM | exact (HY e0)]. }
  (* the row equations *)
  unfold Spec.eval_coeval_pres.ce_row_eqs in Hes.
  destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ Q t) as [b|]
    eqn:Eb; [|discriminate Hes].
  dsum Hes. dsum Hes.
  injection Hes as <-.
  apply in_app_or in He as [He|He]; [|apply in_app_or in He as [He|He]].
  - (* WHERE *)
    unfold Spec.eval_coeval_pres.ce_where_eqs in He.
    apply in_flat_map in He as [w [Hw He]].
    unfold Spec.eval_coeval_pres.ce_eq_if in He. dif He.
    destruct He as [<-|[]]. cbn [ieq_lhs ieq_rhs] in Hp.
    unfold Spec.eval_coeval_pres.ce_copy in Hp. rewrite !objs_ce_term_map in Hp.
    unfold Spec.eval_coeval_pres.ce_block in Eb.
    destruct (Spec.rel_query.q_block_of _ Q t) as [b0|] eqn:Eq; [|discriminate Eb].
    injection Eb as <-.
    unfold Spec.rel_query.q_block_of in Eq.
    apply Proofs.pi_coquery.assoc_lookup_in in Eq.
    rewrite Hens in Eq. apply in_map_iff in Eq as [c [Ec Hc]].
    injection Ec as _ Ecb. subst b0.
    exact (proj2 (Hent c Hc) w Hw p Hp).
  - (* foreign keys *)
    match goal with Ef : Spec.eval_coeval_pres.ce_all _ _ = inl _ |- _ =>
        match type of He with In _ ?r =>
          match type of Ef with _ = inl r =>
            destruct (ce_all_in _ _ _ Ef e He) as ([fk tt] & r' & _ & Hf & He') end end end.
    cbn [fst snd] in Hf. clear He. rename He' into He.
    unfold Spec.eval_coeval_pres.ce_fk_eqs in Hf.
    destruct (Spec.rel_query.q_fk_transform _ _ Q fk) as [T0|m] eqn:ET; [|discriminate Hf].
    cbv beta iota zeta in Hf.
    dsum Hf. dsum Hf. injection Hf as <-.
    apply in_app_or in He as [He|He].
    + match goal with Eg : Spec.eval_coeval_pres.ce_all _ _ = inl _ |- _ =>
        match type of He with In _ ?r =>
          match type of Eg with _ = inl r =>
            destruct (ce_all_in _ _ _ Eg e He) as ([v0 en] & r2 & _ & Hg & He2) end end end.
      cbv beta iota zeta in Hg. cbn [fst snd] in Hg.
      dopt Hg. dopt Hg. dopt Hg. injection Hg as <-.
      unfold Spec.eval_coeval_pres.ce_eq_if in He2. dif He2.
      destruct He2 as [<-|[]]. cbn [ieq_lhs ieq_rhs term_objs] in Hp.
      match goal with Ei : Spec.eval_coeval_pres.ce_ent_image _ _ = Some ?r |- _ =>
        rewrite (ent_image_objs _ _ _ Ei) in Hp end.
      destruct Hp as [[]|[]].
    + match goal with Eg : Spec.eval_coeval_pres.ce_all _ _ = inl _ |- _ =>
        match type of He with In _ ?r =>
          match type of Eg with _ = inl r =>
            destruct (ce_all_in _ _ _ Eg e He) as ([v0 ty0] & r2 & _ & Hg & He2) end end end.
      cbv beta iota zeta in Hg. cbn [fst snd] in Hg.
      dopt Hg. dopt Hg. injection Hg as <-.
      unfold Spec.eval_coeval_pres.ce_eq_if in He2. dif He2.
      destruct He2 as [<-|[]]. cbn [ieq_lhs ieq_rhs term_objs] in Hp.
      unfold Spec.eval_coeval_pres.ce_copy in Hp. rewrite objs_ce_term_map in Hp.
      destruct (fk_tf_inv _ _ _ _ _ ET) as (c & Hc & Hsks).
      match goal with Eu : Spec.base_transform.tf_sk_img _ T0 v0 = Some ?u |- _ =>
        unfold Spec.base_transform.tf_sk_img in Eu;
        apply Proofs.pi_coquery.assoc_lookup_in in Eu;
        rewrite Hsks in Eu;
        unfold Spec.rel_query.q_fk_of in Hc;
        apply Proofs.pi_coquery.assoc_lookup_in in Hc;
        destruct (Proofs.pi_coquery.cq_map_in _ _ _ _ Hfks Hc) as [kd [_ Hkd]];
        pose proof (fk_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs kd fk c Hkd (v0, u) Eu) as Hu0
      end.
      cbn [snd] in Hu0. rewrite Hu0 in Hp. destruct Hp as [[]|[]].
  - (* attributes *)
    match goal with Ea : Spec.eval_coeval_pres.ce_all _ _ = inl _ |- _ =>
        match type of He with In _ ?r =>
          match type of Ea with _ = inl r =>
            destruct (ce_all_in _ _ _ Ea e He) as ([att ty] & r' & _ & Hf & He') end end end.
    cbn [fst snd] in Hf. clear He. rename He' into He.
    unfold Spec.eval_coeval_pres.ce_att_eqs in Hf.
    destruct (Spec.rel_query.q_att_of _ Q att) as [r|] eqn:Er; [|discriminate Hf].
    destruct (talg_att_value _ _ JA j att) as [y|] eqn:Ey; [|discriminate Hf].
    injection Hf as <-.
    unfold Spec.eval_coeval_pres.ce_eq_if in He. dif He.
    destruct He as [<-|[]]. cbn [ieq_lhs ieq_rhs] in Hp.
    unfold Spec.eval_coeval_pres.ce_copy, Spec.eval_coeval_pres.ce_up in Hp.
    rewrite !objs_ce_term_map in Hp.
    eapply att_value_sk in Ey. rewrite Ey in Hp.
    unfold Spec.rel_query.q_att_of in Er.
    apply Proofs.pi_coquery.assoc_lookup_in in Er.
    destruct (Proofs.pi_coquery.cq_map_in _ _ _ _ Hatts Er) as [ad [_ Had]].
    pose proof (att_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs ad att r Had
      (fun c Hc => proj1 (Hent c Hc))) as Hr0.
    rewrite Hr0 in Hp. destruct Hp as [[]|[]].
Qed.

Print Assumptions rdec_lits_rows_proof.

Theorem rdec_sh_lits_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_lits.
Proof. exact (rdec_sh_lits_cond rdec_lits_rows_proof). Qed.

Print Assumptions rdec_sh_lits_proof.
