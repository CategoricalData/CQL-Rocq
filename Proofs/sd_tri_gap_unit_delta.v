(* Gap G1 of the right triangle law (sd-3): the unit at D = delta_M(J)
   finishes its delta step.  Proof: sigma_tables_ok_iff unpacks sigma_M(D)
   into a saturation and a type algebra over map_dst M of the collage of
   sigma_pres M D; then delta_inst_finishes applies.  Its side conditions:
   W1, W2, F, A1 from map_wf / sch_wf (F and A1 through the helpers of
   delta_comp_nested_finishes); E2 from sch_wf of M's target (equation
   sides have sorts in the context (x: en), so mention only x); E1 because
   every equation of D's presentation is variable-free (delta_embed refuses
   variables) and translation along M keeps terms variable-free (attribute
   images mention only their own variable, by map_wf). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_translate Spec.delta_inst Spec.sigma_pres
  Spec.sigma_tables Spec.delta_inst_valid.
From CqlCoq Require Proofs.sd_tri_gaps Proofs.delta_inst_valid
  Proofs.delta_comp_nested_finishes Proofs.sigma_tables Proofs.sigma_pres
  Proofs.sigma_types_iff_base Proofs.base_term Proofs.base_saturate
  Spec.base_mapping_check Spec.base_schema_check.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Variable-free terms (Proofs.delta_inst_valid.nvt).                  *)
(* ------------------------------------------------------------------ *)

Lemma sdg1_nvt_vars_nil {V Ty Sym Fk Att Gen Sk Obj X : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) :
  forall t : term V Ty Sym Fk Att Gen Sk Obj,
  Proofs.delta_inst_valid.nvt t = true ->
  term_vars_in V_eq_dec ([] : list (V * X)) t = true.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x H. discriminate H.
  - intros f args HF H. cbn [Proofs.delta_inst_valid.nvt term_vars_in] in H |- *.
    rewrite forallb_forall in H |- *. rewrite Forall_forall in HF.
    intros u Hu. exact (HF u Hu (H u Hu)).
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g _. reflexivity.
  - intros s _. reflexivity.
  - intros o ty _. reflexivity.
Qed.

Lemma sdg1_ov_bool {V Ty Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (y : V) :
  forall t : sch_term V Ty Sym Fk Att Obj,
  Proofs.sigma_types_iff_base.only_var y t ->
  Spec.delta_inst_valid.only_var V_eq_dec y t = true.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    match goal with |- context [V_eq_dec ?a ?b] =>
      destruct (V_eq_dec a b) as [_|N]; [reflexivity|contradiction N; reflexivity] end.
  - intros f args HF H. inversion H; subst.
    cbn [Spec.delta_inst_valid.only_var]. apply forallb_forall.
    rewrite Forall_forall in *. intros u Hu. apply (HF u Hu). auto.
  - intros a arg IH H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    apply IH. assumption.
  - intros k arg IH H. inversion H; subst. cbn [Spec.delta_inst_valid.only_var].
    apply IH. assumption.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty _. reflexivity.
Qed.

Lemma sdg1_subst_nvt {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (v : V)
    (q : term V Ty Sym Fk Att Gen Sk Obj) (Hq : Proofs.delta_inst_valid.nvt q = true) :
  forall s : sch_term V Ty Sym Fk Att Obj,
  Spec.delta_inst_valid.only_var V_eq_dec v s = true ->
  Proofs.delta_inst_valid.nvt (term_subst1 V_eq_dec v q (sch_term_lift s)) = true.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros w H. cbn [Spec.delta_inst_valid.only_var] in H.
    destruct (V_eq_dec w v) as [->|N]; [|discriminate H].
    cbn [sch_term_lift term_subst1].
    destruct (V_eq_dec v v) as [_|N]; [exact Hq|contradiction N; reflexivity].
  - intros f args HF H. cbn [Spec.delta_inst_valid.only_var] in H.
    cbn [sch_term_lift term_subst1 Proofs.delta_inst_valid.nvt].
    rewrite forallb_forall in H |- *. rewrite Forall_forall in HF.
    intros u Hu. apply in_map_iff in Hu. destruct Hu as [u1 [<- Hu1]].
    apply in_map_iff in Hu1. destruct Hu1 as [u2 [<- Hu2]].
    exact (HF u2 Hu2 (H u2 Hu2)).
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty _. reflexivity.
Qed.

Lemma sdg1_apply_path_nvt {V Ty Sym Fk Att Gen Sk Obj : Type} (p : list Fk) :
  forall t : term V Ty Sym Fk Att Gen Sk Obj,
  Proofs.delta_inst_valid.nvt t = true ->
  Proofs.delta_inst_valid.nvt (apply_path p t) = true.
Proof.
  unfold apply_path. induction p as [|k p IH]; intros t H; cbn [fold_left].
  - exact H.
  - apply IH. exact H.
Qed.

Lemma sdg1_if_in {X : Type} (b : bool) (e l : X) :
  In e (if b then [] else [l]) -> e = l.
Proof.
  destruct b; cbn; intro H; [contradiction|].
  destruct H as [<-|[]]. reflexivity.
Qed.

(* Translation along M keeps a term variable-free, when every attribute
   image mentions only its own variable. *)
Lemma sdg1_trans_nvt {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (HOV : forall a img, map_att_img Att1_eq_dec M a = Some img ->
       Spec.delta_inst_valid.only_var V_eq_dec (ai_var img) (ai_term img) = true) :
  forall (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) t',
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t' ->
  Proofs.delta_inst_valid.nvt t = true -> Proofs.delta_inst_valid.nvt t' = true.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x t' _ H. discriminate H.
  - intros f args HF t' H Hn.
    rewrite Proofs.sigma_types_iff_base.map_trans_sym in H.
    match type of H with (match ?X with _ => _ end) = _ =>
      destruct X as [rs|e] eqn:Hm; [|discriminate H] end.
    injection H as <-.
    cbn [Proofs.delta_inst_valid.nvt] in Hn |- *.
    revert rs Hm Hn. induction HF as [|u us Hu HF IH]; intros rs Hm Hn.
    + cbn in Hm. injection Hm as <-. reflexivity.
    + cbn [Proofs.sigma_types_iff_base.mtrs] in Hm.
      match type of Hm with (match ?X with _ => _ end) = _ =>
        destruct X as [u'|e] eqn:Hu'; [|discriminate Hm] end.
      match type of Hm with (match ?X with _ => _ end) = _ =>
        destruct X as [rs'|e] eqn:Hus; [|discriminate Hm] end.
      injection Hm as <-.
      cbn [forallb] in Hn |- *. apply andb_prop in Hn. destruct Hn as [Hn1 Hn2].
      rewrite (Hu u' eq_refl Hn1), (IH rs' eq_refl Hn2). reflexivity.
  - intros a arg IH t' H Hn. cbn [map_trans_term] in H.
    match type of H with (match ?X with _ => _ end) = _ =>
      destruct X as [r|e] eqn:Hr; [|discriminate H] end.
    destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Himg; [|discriminate H].
    injection H as <-.
    apply sdg1_subst_nvt; [exact (IH r eq_refl Hn)|exact (HOV a img Himg)].
  - intros k arg IH t' H Hn. cbn [map_trans_term] in H.
    match type of H with (match ?X with _ => _ end) = _ =>
      destruct X as [r|e] eqn:Hr; [|discriminate H] end.
    destruct (map_fk_img Fk1_eq_dec M k) as [[q p]|] eqn:Hk; [|discriminate H].
    injection H as <-.
    apply sdg1_apply_path_nvt. exact (IH r eq_refl Hn).
  - intros g t' H _. cbn in H. injection H as <-. reflexivity.
  - intros s t' H _. cbn in H. injection H as <-. reflexivity.
  - intros o ty t' H _. cbn in H. injection H as <-. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Every equation of a delta_inst output is variable-free.             *)
(* ------------------------------------------------------------------ *)

Lemma sdg1_embed_out_nvt {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (w : talg_term V Ty Sym Sk Att2 Obj) : forall e,
  delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w = dl_ok e ->
  Proofs.delta_inst_valid.nvt e = true.
Proof.
  revert w.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
    (fun w => forall e, delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w = dl_ok e
       -> Proofs.delta_inst_valid.nvt e = true) _ _ _ _ _ _ _).
  - intros v e H. discriminate H.
  - intros f args HF e H. rewrite Proofs.delta_inst_valid.EMB_sym in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [es [Hes He]]. clear H.
    cbn beta in He. injection He as <-.
    cbn [Proofs.delta_inst_valid.nvt]. revert es Hes.
    induction HF as [|u us Hu HF IH]; intros es Hes.
    + cbv [Proofs.delta_inst_valid.goEm] in Hes. injection Hes as <-. reflexivity.
    + destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _
        (eq_trans (eq_sym (Proofs.delta_inst_valid.goEm_cons u us)) Hes)) as [u' [Eu E1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [us' [Eus E2]].
      cbn beta in E2. injection E2 as <-.
      cbn [forallb]. rewrite (Hu u' Eu), (IH us' Eus). reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s e H. cbn in H. injection H as <-. reflexivity.
  - intros o ty e H. cbn in H. injection H as <-. reflexivity.
Qed.

Section DE.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
  (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
Context (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att2 Obj).

Lemma sdg1_row_nvt r en d :
  delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A r en = dl_ok d ->
  forall q, In q (snd d) ->
    Proofs.delta_inst_valid.nvt (ieq_lhs q) = true
    /\ Proofs.delta_inst_valid.nvt (ieq_rhs q) = true.
Proof.
  unfold delta_row_data, dl_bind. intro H.
  destruct (dl_map _ (fks_from _ _ _ _)) as [fks|w] eqn:Hf; [|discriminate].
  destruct (dl_map _ (atts_from _ _ _ _)) as [atts|w] eqn:Ha; [|discriminate].
  cbv zeta in H. injection H as <-. cbn [snd]. intros q Hq.
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  - apply in_flat_map in Hq. destruct Hq as [p [_ Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg1_if_in in Hq. subst q.
    split; reflexivity.
  - apply in_flat_map in Hq. destruct Hq as [p [Hp Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg1_if_in in Hq. subst q.
    cbn [ieq_lhs ieq_rhs]. split; [reflexivity|].
    destruct (Proofs.delta_comp_nested_finishes.dcn_forall2_in_r _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Ha) _ Hp) as [x [_ Hx]].
    cbn beta in Hx.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [v [_ H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [e [He H2]].
    cbn beta in H2. injection H2 as <-. cbn [snd].
    exact (sdg1_embed_out_nvt _ _ He).
Qed.

Lemma sdg1_delta_eqs_nvt o :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = dl_ok o ->
  forall q, In q (inst_eqs (dlo_pres o)) ->
    Proofs.delta_inst_valid.nvt (ieq_lhs q) = true
    /\ Proofs.delta_inst_valid.nvt (ieq_rhs q) = true.
Proof.
  intro H0.
  unfold Spec.delta_inst.delta_inst, dl_bind in H0.
  unfold Spec.delta_inst.delta_rows, dl_bind in H0.
  destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w]; [|discriminate].
  destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w] eqn:Hs; [|discriminate].
  cbv zeta in H0. injection H0 as <-. cbn [dlo_pres inst_eqs]. intros q Hq.
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_flat_map in Hq. destruct Hq as [p [_ Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg1_if_in in Hq. subst q. split; reflexivity. }
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_flat_map in Hq. destruct Hq as [d [Hdd Hq]].
    destruct (Proofs.delta_comp_nested_finishes.dcn_forall2_in_r _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Hd) _ Hdd) as [p [_ Hp]].
    cbn beta in Hp. exact (sdg1_row_nvt _ _ _ Hp q Hq). }
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_concat in Hq. destruct Hq as [l [Hl Hq]].
    destruct (Proofs.delta_comp_nested_finishes.dcn_forall2_in_r _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ He) _ Hl) as [x [_ Hx]].
    cbn beta in Hx.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [a [Ha H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [b [Hb H2]].
    cbn beta in H2. injection H2 as <-.
    unfold delta_eq_if in Hq. apply sdg1_if_in in Hq. subst q. cbn [ieq_lhs ieq_rhs].
    split; [exact (sdg1_embed_out_nvt _ _ Ha)|exact (sdg1_embed_out_nvt _ _ Hb)]. }
  { apply in_concat in Hq. destruct Hq as [l [Hl Hq]].
    destruct (Proofs.delta_comp_nested_finishes.dcn_forall2_in_r _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Hs) _ Hl) as [x [_ Hx]].
    cbn beta in Hx.
    cbn [delta_embed] in Hx. injection Hx as <-.
    unfold delta_eq_if in Hq. apply sdg1_if_in in Hq. subst q. cbn [ieq_lhs ieq_rhs].
    split; reflexivity. }
Qed.
End DE.

(* ------------------------------------------------------------------ *)
(* The gap.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma sdt_gap_unit_delta_proof : Proofs.sd_tri_gaps.sdt_gap_unit_delta.
Proof.
  unfold Proofs.sd_tri_gaps.sdt_gap_unit_delta.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s
    HM _ _ _ _ _ _ HD Hs.
  destruct HM as (HSs & HSd & _ & HW).
  pose proof HW as HW'. destruct HW' as (_ & _ & _ & W4 & _ & W6 & W7 & _ & W9).
  pose proof HSd as HSd'. destruct HSd' as (_ & _ & _ & _ & D5 & D6).
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [HP [HC [_ [HS HA]]]].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HP) as (_ & _ & _ & HE).
  assert (HOV : forall a img, map_att_img Att1_eq_dec M a = Some img ->
     Spec.delta_inst_valid.only_var V_eq_dec (ai_var img) (ai_term img) = true).
  { intros a img Him. unfold map_att_img in Him.
    apply Proofs.delta_comp_nested_finishes.dcn_assoc_in in Him.
    destruct (W6 _ _ Him) as (en & ty & _ & _ & Hs0).
    unfold Spec.base_mapping_check.att_img_has_sort,
      Spec.base_mapping_check.dst_decls in Hs0.
    apply sdg1_ov_bool.
    exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hs0). }
  eapply (Proofs.delta_inst_valid.delta_inst_finishes_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec (delta_row_eq_dec En1_eq_dec)
    (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
    M dA fuelA (sgt_out_col s) (sgt_out_tables s) (sgt_out_talg s) HS HA).
  - (* W1 *)
    intros en Hen.
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc En1_eq_dec _ en
      (W7 en Hen)) as [en2 He].
    exists en2. split; [exact He|].
    exact (proj1 (W4 en en2 (Proofs.delta_comp_nested_finishes.dcn_assoc_in _ _ _ _ He))).
  - (* W2 *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    exact (proj1 (D5 k e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk))).
  - (* F *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    assert (Hh : has_key (sch_fks (map_src M)) k)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k (W9 k Hh))
      as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW (map_dst M)
      (fun _ _ => iff_refl _) k e e' q p Hk Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe].
  - (* A1 *)
    exact (Proofs.delta_comp_nested_finishes.dcn_A1 En1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW (map_dst M)
      (fun _ _ => iff_refl _) (fun _ _ => iff_refl _)).
  - (* E1 *)
    intros ce Hce. rewrite HC in Hce. unfold sigma_collage in Hce.
    cbn [col_eqs] in Hce. apply in_map_iff in Hce. destruct Hce as [q [<- Hq]].
    unfold inst_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
    destruct (Proofs.delta_comp_nested_finishes.dcn_forall2_in_r _ _ _ HE _ Hq)
      as [q0 [Hq0 [Hl Hr]]].
    destruct (sdg1_delta_eqs_nvt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ HD q0 Hq0) as [Nl Nr].
    split; apply sdg1_nvt_vars_nil.
    + exact (sdg1_trans_nvt V_eq_dec Fk1_eq_dec Att1_eq_dec M HOV _ _ Hl Nl).
    + exact (sdg1_trans_nvt V_eq_dec Fk1_eq_dec Att1_eq_dec M HOV _ _ Hr Nr).
  - (* E2 *)
    intros e He. destruct (D6 e He) as [_ [s0 [Hl Hr]]].
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in Hl, Hr.
    split; apply sdg1_ov_bool.
    + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hl).
    + exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hr).
Qed.
