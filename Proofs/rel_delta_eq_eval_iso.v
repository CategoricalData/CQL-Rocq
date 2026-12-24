(* Helpers for piece rel-delta-eq-eval: what to_query builds, eval of it
   (Sections TQ, EvalTQ), and rel_delta_eval_iso_proof (closed). Kept apart from Proofs/rel_delta_eq_eval.v so
   that step files can import it; Proofs/rel_delta_eq_eval.v re-exports.
   No axioms, nothing admitted. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval.
From CqlCoq Require Proofs.eval_id_law Proofs.delta_inst_valid Proofs.delta_id_comp
  Proofs.talg_nf_sorts Proofs.base_term Proofs.base_saturate Proofs.base_saturate_correct
  Proofs.delta_comp_nested_finishes Proofs.sigma_types_iff_base
  Proofs.sd_tri_gap_unit_delta.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* toQuery: the entries of the built query.                           *)
(* ------------------------------------------------------------------ *)

Section TQ.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (v : V) (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

Lemma rde_tq_ens (l : list En1) ens :
  Spec.rel_toquery.tq_ens En1_eq_dec v F l = inl ens ->
  forall e, In e l -> exists en2,
    Spec.base_mapping.map_en_img En1_eq_dec F e = Some en2 /\
    Spec.base_term_type.assoc_lookup En1_eq_dec e ens
      = Some (Spec.rel_toquery.tq_block v en2).
Proof.
  revert ens. induction l as [|e0 l IH]; intros ens H e Hin; [contradiction|].
  cbn [Spec.rel_toquery.tq_ens] in H.
  destruct (Spec.base_mapping.map_en_img En1_eq_dec F e0) as [en0|] eqn:He0;
    [|discriminate].
  destruct (Spec.rel_toquery.tq_ens En1_eq_dec v F l) as [r|err] eqn:Hr;
    [|discriminate].
  injection H as <-. cbn [Spec.base_term_type.assoc_lookup].
  destruct (En1_eq_dec e e0) as [->|N].
  - exists en0. split; [exact He0|reflexivity].
  - destruct Hin as [->|Hin]; [contradiction N; reflexivity|].
    exact (IH r eq_refl e Hin).
Qed.

Lemma rde_tq_atts (l : list (Att1 * (En1 * Ty))) atts :
  Spec.rel_toquery.tq_atts V_eq_dec Att1_eq_dec v F l = inl atts ->
  forall a p, In (a, p) l -> exists img,
    Spec.base_mapping.map_att_img Att1_eq_dec F a = Some img /\
    Spec.base_term_type.assoc_lookup Att1_eq_dec a atts
      = Some (Spec.rel_toquery.tq_att_term V_eq_dec
                (Spec.base_mapping.ai_var img) v (Spec.base_mapping.ai_term img)).
Proof.
  revert atts. induction l as [|[a0 p0] l IH]; intros atts H a p Hin; [contradiction|].
  cbn [Spec.rel_toquery.tq_atts] in H.
  destruct (Spec.base_mapping.map_att_img Att1_eq_dec F a0) as [i0|] eqn:He0;
    [|discriminate].
  destruct (Spec.rel_toquery.tq_atts V_eq_dec Att1_eq_dec v F l) as [r|err] eqn:Hr;
    [|discriminate].
  injection H as <-. cbn [Spec.base_term_type.assoc_lookup].
  destruct (Att1_eq_dec a a0) as [->|N].
  - exists i0. split; [exact He0|reflexivity].
  - destruct Hin as [Hin|Hin]; [injection Hin as -> _; contradiction N; reflexivity|].
    exact (IH r eq_refl a p Hin).
Qed.

Lemma rde_tq_fks (l : list (Fk1 * (En1 * En1))) fks :
  Spec.rel_toquery.tq_fks Fk1_eq_dec v F l = inl fks ->
  forall k p, In (k, p) l -> exists q path,
    Spec.base_mapping.map_fk_img Fk1_eq_dec F k = Some (q, path) /\
    Spec.base_term_type.assoc_lookup Fk1_eq_dec k fks
      = Some (Spec.rel_toquery.tq_fk_clause v path).
Proof.
  revert fks. induction l as [|[k0 p0] l IH]; intros fks H k p Hin; [contradiction|].
  cbn [Spec.rel_toquery.tq_fks] in H.
  destruct (Spec.base_mapping.map_fk_img Fk1_eq_dec F k0) as [[q0 pa0]|] eqn:He0;
    [|discriminate].
  destruct (Spec.rel_toquery.tq_fks Fk1_eq_dec v F l) as [r|err] eqn:Hr;
    [|discriminate].
  injection H as <-. cbn [Spec.base_term_type.assoc_lookup].
  destruct (Fk1_eq_dec k k0) as [->|N].
  - exists q0, pa0. split; [exact He0|reflexivity].
  - destruct Hin as [Hin|Hin]; [injection Hin as -> _; contradiction N; reflexivity|].
    exact (IH r eq_refl k p Hin).
Qed.

Lemma rde_to_query Q :
  Spec.rel_toquery.to_query V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec v F = inl Q ->
  exists ens atts fks,
    Spec.rel_toquery.tq_ens En1_eq_dec v F
      (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F)) = inl ens /\
    Spec.rel_toquery.tq_atts V_eq_dec Att1_eq_dec v F
      (Spec.base_schema.sch_atts (Spec.base_mapping.map_src F)) = inl atts /\
    Spec.rel_toquery.tq_fks Fk1_eq_dec v F
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_src F)) = inl fks /\
    Q = Spec.rel_query.Build_query (Spec.base_mapping.map_dst F)
          (Spec.base_mapping.map_src F) ens atts fks.
Proof.
  unfold Spec.rel_toquery.to_query.
  destruct (Spec.rel_toquery.tq_ens En1_eq_dec v F _) as [ens|]; [|discriminate].
  destruct (Spec.rel_toquery.tq_atts V_eq_dec Att1_eq_dec v F _) as [atts|];
    [|discriminate].
  destruct (Spec.rel_toquery.tq_fks Fk1_eq_dec v F _) as [fks|]; [|discriminate].
  intro H. injection H as <-. exists ens, atts, fks. auto.
Qed.
End TQ.

(* ------------------------------------------------------------------ *)
(* Eval of toQuery F on J: blocks, foreign keys, attributes.          *)
(* ------------------------------------------------------------------ *)

Section EvalTQ.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
  (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
  (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
  (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
  (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
  (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (JA : talg V Ty Sym Sk Att2 Obj)
  (v : V).

Local Abbreviation run X :=
  (Spec.eval_inst.eval_run V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj X).
Local Abbreviation ok := (@Spec.eval_inst.ev_ok V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj).
Local Abbreviation QTM := (Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TM := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation ROW := (Spec.eval_inst.eval_row V Ty En1 Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation rowof := (@Proofs.eval_id_law.rowof V Ty Sym En1 Fk2 Att2 Gen Sk Obj v).
Local Abbreviation T1X := (Spec.eval_inst.ev_trans1x V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                             Gen Sk Obj V_eq_dec JT).
Local Abbreviation ITY := (Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                             Gen Sk Obj Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA).
Local Abbreviation TR2 := (Spec.eval_inst.ev_trans2 V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                             Gen Sk Obj V_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec JT JA).
Local Abbreviation TEV := (Spec.delta_inst_valid.tables_eval Fk2_eq_dec Att2_eq_dec
                             Sk_eq_dec JT JA).

Lemma rde_ev_block (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : En1) (en2 : En2) :
  Spec.eval_inst.ev_block V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec En2_eq_dec JT q e (Spec.rel_toquery.tq_block v en2)
  = ok ([v], map (rowof e) (sat_en En2_eq_dec JT en2)).
Proof.
  unfold Spec.eval_inst.ev_block. cbn [Spec.rel_toquery.tq_block
    Spec.eval_inst.ev_first_type_var Spec.rel_query.qb_sks_of
    Spec.rel_query.qb_from].
  cbn [Spec.eval_inst.ev_loop Spec.rel_query.qb_from Spec.rel_toquery.tq_block].
  unfold Spec.eval_inst.ev_extend.
  cbn [Spec.rel_query.qb_where Spec.rel_toquery.tq_block].
  cbn [Spec.eval_inst.ev_map].
  cbv [Spec.eval_inst.er_en Spec.eval_inst.er_cells].
  rewrite Proofs.eval_id_law.ev_map_congr with (g := fun x => [rowof e x]).
  2:{ intros; reflexivity. }
  cbn [Spec.eval_inst.ev_bind].
  rewrite Proofs.eval_id_law.concat_map_single. cbn [Spec.eval_inst.ev_bind].
  cbn [map fst concat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma rde_cell_v e x : Spec.eval_inst.ev_cell V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec (rowof e x) v = ok (inl x).
Proof.
  unfold Spec.eval_inst.ev_cell, Proofs.eval_id_law.rowof.
  cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup].
  destruct (V_eq_dec v v) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma rde_trans2_path (r : ROW) (p : list Fk2) :
  forall (t0 : QTM) n y, TR2 r t0 = ok (inl n) ->
  Spec.delta_inst_valid.tables_path Fk2_eq_dec JT p n = Some y ->
  TR2 r (fold_left (fun r k => t_fk k r) p t0) = ok (inl y).
Proof.
  induction p as [|k p IH]; intros t0 n y H Hp; cbn [fold_left].
  - cbn in Hp. injection Hp as <-. exact H.
  - cbn [Spec.delta_inst_valid.tables_path] in Hp.
    destruct (sat_fk Fk2_eq_dec JT k n) as [m|] eqn:Hm; [|discriminate].
    apply (IH _ m y); [|exact Hp].
    cbn [Spec.eval_inst.ev_trans2]. rewrite H.
    cbn [Spec.eval_inst.ev_bind Spec.eval_inst.ev_of_option]. rewrite Hm. reflexivity.
Qed.

Lemma rde_eval_fk (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (T : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    ens atts fks k e e' en2 en2' path x y :
  Spec.base_term_type.assoc_lookup Fk1_eq_dec k (Spec.base_schema.sch_fks S) = Some (e, e') ->
  Spec.base_term_type.assoc_lookup En1_eq_dec e' ens = Some (Spec.rel_toquery.tq_block v en2') ->
  Spec.base_term_type.assoc_lookup En1_eq_dec e ens = Some (Spec.rel_toquery.tq_block v en2) ->
  Spec.base_term_type.assoc_lookup Fk1_eq_dec k fks = Some (Spec.rel_toquery.tq_fk_clause v path) ->
  Spec.delta_inst_valid.tables_path Fk2_eq_dec JT path x = Some y ->
  Spec.eval_inst.eval_fk V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec Fk1_eq_dec Sk_eq_dec
    (Spec.rel_query.Build_query T S ens atts fks) JT JA k (rowof e x)
  = ok (rowof e' y).
Proof.
  intros Hk He' He Hc Hp.
  unfold Spec.eval_inst.eval_fk, Spec.rel_query.q_fk_transform,
    Spec.rel_query.q_block_of, Spec.rel_query.q_fk_of.
  cbn [Spec.rel_query.q_dst Spec.rel_query.q_src Spec.rel_query.q_ens
    Spec.rel_query.q_fks].
  rewrite Hk, He', He, Hc.
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind snd].
  rewrite He'.
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind
    Spec.base_instance.inst_gens Spec.rel_query.qb_frozen
    Spec.base_transform.tf_src Spec.base_transform.tf_gens
    Spec.base_transform.tf_sks Spec.rel_query.qk_gens Spec.rel_query.qk_sks
    Spec.rel_toquery.tq_fk_clause Spec.rel_toquery.tq_block
    Spec.rel_query.qb_gens_of Spec.rel_query.qb_from map fst
    Spec.eval_inst.ev_map Spec.eval_inst.ev_mem existsb].
  destruct (V_eq_dec v v) as [_|N]; [|contradiction N; reflexivity].
  cbn [orb Spec.base_term_type.assoc_lookup Spec.eval_inst.ev_of_option
    Spec.eval_inst.ev_bind].
  unfold Spec.rel_toquery.tq_path_term.
  destruct (V_eq_dec v v) as [_|N]; [|contradiction N; reflexivity].
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
  rewrite (rde_trans2_path (rowof e x) path _ x y); [|exact (rde_cell_v e x)|exact Hp].
  cbn [Spec.eval_inst.ev_bind rev app]. reflexivity.
Qed.

(* Named inner loops. *)
Definition goT1 (r : ROW) : list QTM -> run (list TM) :=
  fix go ts := match ts with
    | [] => ok []
    | u :: us => Spec.eval_inst.ev_bind (T1X r u) (fun u' =>
                   Spec.eval_inst.ev_bind (go us) (fun us' => ok (u' :: us')))
    end.
Lemma T1X_sym r f args : T1X r (t_sym f args)
  = Spec.eval_inst.ev_bind (goT1 r args) (fun a => ok (t_sym f a)).
Proof. reflexivity. Qed.

Definition goY : list TM -> run (list TTM) :=
  fix go ts := match ts with
    | [] => ok []
    | u :: us => Spec.eval_inst.ev_bind (ITY u) (fun u' =>
                   Spec.eval_inst.ev_bind (go us) (fun us' => ok (u' :: us')))
    end.
Lemma ITY_sym f args : ITY (t_sym f args)
  = Spec.eval_inst.ev_bind (goY args) (fun a => ok (t_sym f a)).
Proof. reflexivity. Qed.

Definition goE (x : nat) : list STM -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match TEV u x with
                 | Some (inr w) => match go us with Some ws => Some (w :: ws) | None => None end
                 | _ => None end
    end.
Lemma TEV_sym f args x : TEV (t_sym f args) x =
  match goE x args with Some ws => Some (inr (t_sym f ws)) | None => None end.
Proof. reflexivity. Qed.

Context (Hrepr : forall i u, sat_repr JT i = Some u ->
                   talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some i).

Lemma rde_att_val (e : En1) (x : nat) (xv : V) : forall t : STM,
  Spec.delta_inst_valid.only_var V_eq_dec xv t = true ->
  forall u c,
  T1X (rowof e x) (Spec.rel_toquery.tq_att_term V_eq_dec xv v t) = ok u ->
  TEV t x = Some c ->
  match c with
  | inl y => talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some y
  | inr w => ITY u = ok w
  end.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros y Hov u c H Hc. cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term] in H.
    destruct (V_eq_dec y xv) as [_|N]; [|discriminate Hov].
    cbn in Hc. injection Hc as <-.
    cbn [Spec.eval_inst.ev_trans1x] in H.
    unfold Spec.eval_inst.ev_cell_row in H. rewrite rde_cell_v in H.
    cbn [Spec.eval_inst.ev_bind] in H. unfold Spec.eval_inst.ev_repr in H.
    destruct (sat_repr JT x) as [u0|] eqn:Hu; cbn in H; [|discriminate H].
    injection H as <-. exact (Hrepr x u0 Hu).
  - intros f args HF Hov u c H Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term] in H. rewrite T1X_sym in H.
    apply Proofs.eval_id_law.ev_bind_ok_inv in H. destruct H as [us [Hus H]].
    cbn in H. injection H as <-.
    rewrite TEV_sym in Hc.
    destruct (goE x args) as [ws|] eqn:Hws; [|discriminate Hc].
    injection Hc as <-.
    rewrite ITY_sym.
    enough (E : goY us = ok ws) by (rewrite E; reflexivity).
    revert us ws Hus Hws. induction HF as [|a args Ha HF IH]; intros us ws Hus Hws.
    + cbn in Hus, Hws. injection Hus as <-. injection Hws as <-. reflexivity.
    + cbn [forallb] in Hov. apply andb_prop in Hov. destruct Hov as [Hov1 Hov2].
      cbn [map goT1] in Hus. fold (goT1 (rowof e x)) in Hus.
      apply Proofs.eval_id_law.ev_bind_ok_inv in Hus. destruct Hus as [u1 [Hu1 Hus]].
      apply Proofs.eval_id_law.ev_bind_ok_inv in Hus. destruct Hus as [us1 [Hus1 Hus]].
      cbn in Hus. injection Hus as <-.
      cbn [goE] in Hws. fold (goE x) in Hws.
      destruct (TEV a x) as [[y1|w1]|] eqn:Ha1; try discriminate Hws.
      destruct (goE x args) as [ws1|] eqn:Hws1; [|discriminate Hws].
      injection Hws as <-.
      pose proof (Ha Hov1 u1 (inr w1) Hu1 eq_refl) as K. cbv beta iota in K.
      cbn [goY]. fold goY. rewrite K. cbn [Spec.eval_inst.ev_bind].
      rewrite (IH Hov2 us1 ws1 Hus1 eq_refl). reflexivity.
  - intros a arg IH Hov u c H Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term Spec.eval_inst.ev_trans1x] in H.
    apply Proofs.eval_id_law.ev_bind_ok_inv in H. destruct H as [u0 [Hu0 H]].
    injection H as <-.
    cbn [Spec.delta_inst_valid.tables_eval] in Hc.
    destruct (TEV arg x) as [[y0|w0]|] eqn:Ha; try discriminate Hc.
    destruct (talg_att_value Att2_eq_dec Sk_eq_dec JA y0 a) as [w|] eqn:Hw;
      cbn in Hc; [|discriminate Hc].
    injection Hc as <-.
    pose proof (IH Hov u0 (inl y0) Hu0 eq_refl) as K. cbv beta iota in K.
    cbn [Spec.eval_inst.ev_intoY]. rewrite K.
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind]. rewrite Hw. reflexivity.
  - intros k arg IH Hov u c H Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term Spec.eval_inst.ev_trans1x] in H.
    apply Proofs.eval_id_law.ev_bind_ok_inv in H. destruct H as [u0 [Hu0 H]].
    injection H as <-.
    cbn [Spec.delta_inst_valid.tables_eval] in Hc.
    destruct (TEV arg x) as [[y0|w0]|] eqn:Ha; try discriminate Hc.
    destruct (sat_fk Fk2_eq_dec JT k y0) as [y|] eqn:Hy; cbn in Hc; [|discriminate Hc].
    injection Hc as <-.
    pose proof (IH Hov u0 (inl y0) Hu0 eq_refl) as K. cbv beta iota in K.
    cbn [talg_nf]. rewrite K. exact Hy.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty _ u c H Hc. cbn in H. injection H as <-. cbn in Hc. injection Hc as <-.
    reflexivity.
Qed.

Lemma rde_eval_att (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (T : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    ens atts fks a (img : Spec.base_mapping.att_image V Ty En2 Sym Fk2 Att2 Obj) e x w2 w :
  Spec.base_term_type.assoc_lookup Att1_eq_dec a atts
    = Some (Spec.rel_toquery.tq_att_term V_eq_dec (Spec.base_mapping.ai_var img) v
              (Spec.base_mapping.ai_term img)) ->
  Spec.delta_inst_valid.only_var V_eq_dec (Spec.base_mapping.ai_var img)
    (Spec.base_mapping.ai_term img) = true ->
  TEV (Spec.base_mapping.ai_term img) x = Some (inr w) ->
  Spec.eval_inst.eval_att V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec Fk2_eq_dec Att2_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    (Spec.rel_query.Build_query T S ens atts fks) JT JA a (rowof e x) = ok w2 ->
  w2 = w.
Proof.
  intros Ha Hov Hte H.
  unfold Spec.eval_inst.eval_att, Spec.rel_query.q_att_of in H.
  cbn [Spec.rel_query.q_atts Spec.rel_query.q_dst] in H. rewrite Ha in H.
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind] in H.
  destruct (Spec.base_term_type.assoc_lookup Att1_eq_dec a (Spec.base_schema.sch_atts S));
    cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind] in H; [|discriminate H].
  apply Proofs.eval_id_law.ev_bind_ok_inv in H. destruct H as [u [Hu H]].
  pose proof (rde_att_val e x _ _ Hov u (inr w) Hu Hte) as K. cbv beta iota in K.
  rewrite K in H. injection H as <-. reflexivity.
Qed.

Definition rde_ensg (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (e : En1) : list V * list ROW :=
  ([v], match Spec.base_mapping.map_en_img En1_eq_dec F e with
        | Some en2 => map (rowof e) (sat_en En2_eq_dec JT en2)
        | None => []
        end).

Lemma rde_ev_ens (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    ens atts fks (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  Spec.rel_toquery.tq_ens En1_eq_dec v F
    (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F)) = inl ens ->
  Spec.eval_inst.ev_ens V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec En2_eq_dec En1_eq_dec
    (Spec.rel_query.Build_query (Spec.base_mapping.map_dst F)
       (Spec.base_mapping.map_src F) ens atts fks) JT q
  = ok (map (fun e => (e, rde_ensg F e))
          (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F))).
Proof.
  intro Hens. unfold Spec.eval_inst.ev_ens. cbn [Spec.rel_query.q_dst].
  apply Proofs.eval_id_law.ev_map_congr. intros e Hin.
  destruct (rde_tq_ens En1_eq_dec v F _ ens Hens e Hin) as [en2 [Hm Ha]].
  unfold Spec.rel_query.q_block_of. cbn [Spec.rel_query.q_ens]. rewrite Ha.
  cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind].
  rewrite rde_ev_block. cbn [Spec.eval_inst.ev_bind]. unfold rde_ensg. rewrite Hm.
  reflexivity.
Qed.

Lemma rde_rows_in (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (L : list En1) (r : ROW) :
  In r (concat (map (fun p => snd (snd p)) (map (fun e => (e, rde_ensg F e)) L)))
  <-> exists e en2 x, In e L /\ Spec.base_mapping.map_en_img En1_eq_dec F e = Some en2
        /\ In x (sat_en En2_eq_dec JT en2) /\ r = rowof e x.
Proof.
  rewrite in_concat. split.
  - intros [l [Hl Hr]]. rewrite map_map in Hl. apply in_map_iff in Hl.
    destruct Hl as [e [Hl He]]. subst l. unfold rde_ensg in Hr. cbn [snd] in Hr.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec F e) as [en2|] eqn:Hm;
      [|contradiction].
    apply in_map_iff in Hr. destruct Hr as [x [Hx1 Hx]].
    exists e, en2, x. auto.
  - intros (e & en2 & x & He & Hm & Hx & Hr).
    exists (snd (rde_ensg F e)). split.
    + rewrite map_map. apply in_map_iff. exists e. split; [reflexivity|exact He].
    + unfold rde_ensg. cbn [snd]. rewrite Hm. subst r. apply in_map. exact Hx.
Qed.

End EvalTQ.

Lemma rde_row_lookup_dec {R X : Type} (dec : forall x y : R, {x = y} + {x <> y})
    (r : R) (l : list (R * X)) :
  Spec.eval_id_law.eil_row_lookup (fun r s => if dec r s then true else false) r l
  = key_lookup dec r l.
Proof.
  induction l as [|[r' x] l IH]; cbn; [reflexivity|].
  destruct (dec r r'); [reflexivity|exact IH].
Qed.

Lemma rde_nodup_map {A B : Type} (f : A -> B) (l : list A) :
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction l as [|a l IH]; intros Hn Hi; cbn; [constructor|].
  inversion Hn as [|a' l' Ha Hl]; subst.
  constructor.
  - intro H. apply in_map_iff in H. destruct H as [y [Hy Hyl]].
    assert (y = a) by (apply Hi; [right; exact Hyl|left; reflexivity|exact Hy]).
    subst y. contradiction.
  - apply IH; [exact Hl|]. intros x y Hx Hy. apply Hi; right; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* rel_delta_eval_iso.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma rel_delta_eval_iso_proof : Spec.rel_delta_eq_eval.rel_delta_eval_iso.
Proof.
  unfold Spec.rel_delta_eq_eval.rel_delta_eval_iso.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var v F IJ dJ fuelJ JT JA Q q d o.
  cbv zeta.
  intros HSs HSt HW HIsch HIwf Hsat Htalg HQ Hd Ho.
  destruct (rde_to_query V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec v F Q HQ)
    as (ens & atts & fks & Hens & Hatts & Hfks & HQe).
  subst Q.
  unfold Spec.eval_inst.eval_inst in Ho.
  rewrite (rde_ev_ens V_eq_dec En1_eq_dec En2_eq_dec JT v F ens atts fks q Hens) in Ho.
  cbn [Spec.eval_inst.ev_bind] in Ho.
  apply Proofs.eval_id_law.ev_bind_ok_inv in Ho. destruct Ho as [fks0 [Hfks0 Ho]].
  apply Proofs.eval_id_law.ev_bind_ok_inv in Ho. destruct Ho as [atts0 [Hatts0 Ho]].
  injection Ho as Ho. subst o.
  match type of Hfks0 with Spec.eval_inst.ev_map _ ?rs = _ => set (rows := rs) in * end.
  assert (Hdt : Spec.delta_inst.dlo_talg d = JA).
  { clear - Hd.
    unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind,
      Spec.delta_inst.delta_rows in Hd.
    repeat (match type of Hd with context [match ?x with _ => _ end] =>
              destruct x; try discriminate Hd end).
    injection Hd as Hd. subst d. reflexivity. }
  assert (Hrepr : forall i u, sat_repr JT i = Some u ->
                    talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some i).
  { intros i u H. exact (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En2 Sym Fk2
      Att2 Gen Sk Obj En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ JT i u Hsat H). }
  assert (Hsat2 : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                    (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in Hsat. rewrite HIsch in Hsat. exact Hsat. }
  pose proof HW as HW'. destruct HW' as (_ & _ & _ & _ & _ & W6 & _ & _ & _).
  assert (HOV : forall a img, Spec.base_mapping.map_att_img Att1_eq_dec F a = Some img ->
     Spec.delta_inst_valid.only_var V_eq_dec (Spec.base_mapping.ai_var img)
       (Spec.base_mapping.ai_term img) = true).
  { intros a img Him. unfold Spec.base_mapping.map_att_img in Him.
    apply Proofs.delta_comp_nested_finishes.dcn_assoc_in in Him.
    destruct (W6 _ _ Him) as (en & ty & _ & _ & Hs0).
    unfold Spec.base_mapping_check.att_img_has_sort,
      Spec.base_mapping_check.dst_decls in Hs0.
    apply Proofs.sd_tri_gap_unit_delta.sdg1_ov_bool.
    exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hs0). }
  destruct HSs as (_ & _ & _ & Hsa & Hsf & _).
  pose proof (rde_rows_in En1_eq_dec En2_eq_dec JT v F
                (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F))) as Hrin.
  fold rows in Hrin.
  set (eqb := Spec.eval_inst.eval_row_eqb V Ty Sym Fk2 Att2 En1 Gen Sk Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec).
  assert (Heq : forall r r', In r rows -> In r' rows -> eqb r r' = true -> r = r').
  { intros r r' H1 H2 H3.
    apply Hrin in H1. destruct H1 as (e & en2 & x & _ & _ & _ & ->).
    apply Hrin in H2. destruct H2 as (e' & en2' & x' & _ & _ & _ & ->).
    apply (Proofs.eval_id_law.rowof_eqb (Ty_eq_dec := Ty_eq_dec) (Sym_eq_dec := Sym_eq_dec)
      (Obj_eq_dec := Obj_eq_dec) (V_eq_dec := V_eq_dec) (En_eq_dec := En1_eq_dec)
      (Fk_eq_dec := Fk2_eq_dec) (Att_eq_dec := Att2_eq_dec)
      (Gen_eq_dec := Gen_eq_dec) (Sk_eq_dec := Sk_eq_dec)) in H3.
    destruct H3 as [<- <-]. reflexivity. }
  assert (Hrefl : forall r, In r rows -> eqb r r = true).
  { intros r H1. apply Hrin in H1. destruct H1 as (e & en2 & x & _ & _ & _ & ->).
    apply (Proofs.eval_id_law.rowof_eqb (Ty_eq_dec := Ty_eq_dec) (Sym_eq_dec := Sym_eq_dec)
      (Obj_eq_dec := Obj_eq_dec) (V_eq_dec := V_eq_dec) (En_eq_dec := En1_eq_dec)
      (Fk_eq_dec := Fk2_eq_dec) (Att_eq_dec := Att2_eq_dec)
      (Gen_eq_dec := Gen_eq_dec) (Sk_eq_dec := Sk_eq_dec)).
    split; reflexivity. }
  pose proof (Proofs.eval_id_law.ev_map_comb_lookup eqb _ _ _ Hfks0 Heq Hrefl) as HF.
  pose proof (Proofs.eval_id_law.ev_map_comb_lookup eqb _ _ _ Hatts0 Heq Hrefl) as HG.
  pose proof (fun r en => Proofs.delta_inst_valid.delta_inst_rows_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    F JT JA d r en Hd) as Hdr.
  assert (Hl1 : forall e r,
    In r (nodup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (map fst (filter (fun p => if En1_eq_dec (snd p) e then true else false)
                        (Spec.delta_inst.dlo_rows d))))
    <-> In e (Spec.base_schema.sch_ens (Spec.base_mapping.map_src F))
        /\ exists en2 x, Spec.base_mapping.map_en_img En1_eq_dec F e = Some en2
             /\ In x (sat_en En2_eq_dec JT en2) /\ r = (e, x)).
  { intros e r. rewrite nodup_In, in_map_iff. split.
    - intros [[r' e'] [Hr Hf]]. cbn [fst] in Hr. subst r'.
      apply filter_In in Hf. destruct Hf as [Hin Hb]. cbn [snd] in Hb.
      destruct (En1_eq_dec e' e) as [He|]; [subst e'|discriminate Hb].
      exact (proj1 (Hdr r e) Hin).
    - intros H. exists (r, e). split; [reflexivity|].
      apply filter_In. split; [exact (proj2 (Hdr r e) H)|].
      cbn [snd]. destruct (En1_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
  split; [exact Hdt|]. split; [reflexivity|].
  exists (fun e r => Proofs.eval_id_law.rowof v e (snd r)).
  unfold Spec.rel_delta_eq_eval.rde_delta_view, Spec.rel_delta_eq_eval.rde_eval_view.
  cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_att
    Spec.eval_inst.evo_ens Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
  refine (conj _ (conj _ _));
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_att
      Spec.eval_inst.evo_ens Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
  - intros e He.
    rewrite (Proofs.eval_id_law.key_lookup_map_fn En1_eq_dec
      (rde_ensg En1_eq_dec En2_eq_dec JT v F) _ e He).
    eexists _, _. split; [reflexivity|]. split; [reflexivity|].
    split.
    + apply NoDup_Permutation.
      * apply rde_nodup_map; [apply NoDup_nodup|].
        intros x y Hx Hy Hxy. apply Hl1 in Hx, Hy.
        destruct Hx as (_ & ? & x' & _ & _ & ->). destruct Hy as (_ & ? & y' & _ & _ & ->).
        cbn [snd] in Hxy. unfold Proofs.eval_id_law.rowof in Hxy.
        inversion Hxy. reflexivity.
      * unfold rde_ensg. cbn [snd].
        destruct (Spec.base_mapping.map_en_img En1_eq_dec F e) as [en2|] eqn:Hm;
          [|constructor].
        apply rde_nodup_map;
          [exact (Proofs.delta_id_comp.dic_sat_en_nodup En2_eq_dec Fk2_eq_dec Gen_eq_dec
                    dJ fuelJ IJ JT en2 Hsat)|].
        intros x y _ _ H. unfold Proofs.eval_id_law.rowof in H. inversion H. reflexivity.
      * intros y. rewrite in_map_iff. split.
        -- intros [r [Hy Hr]]. subst y. apply Hl1 in Hr.
           destruct Hr as (_ & en2 & x & Hm & Hx & ->).
           unfold rde_ensg. cbn [snd]. rewrite Hm. apply in_map. exact Hx.
        -- unfold rde_ensg. cbn [snd].
           destruct (Spec.base_mapping.map_en_img En1_eq_dec F e) as [en2|] eqn:Hm;
             [|intros []].
           intro Hy. apply in_map_iff in Hy. destruct Hy as [x [Hy Hx]]. subst y.
           exists (e, x). split; [reflexivity|].
           apply Hl1. split; [exact He|]. exists en2, x. auto.
    + intros x y Hx Hy Hxy. apply Hl1 in Hx, Hy.
      destruct Hx as (_ & ? & x' & _ & _ & ->). destruct Hy as (_ & ? & y' & _ & _ & ->).
      cbn [snd] in Hxy. unfold Proofs.eval_id_law.rowof in Hxy.
      inversion Hxy. reflexivity.
  - intros k e e' x l1 Hk Hrw Hin.
    injection Hrw as Hrw. subst l1.
    apply Hl1 in Hin. destruct Hin as (He & en2 & x2 & Hm & Hx & ->).
    pose proof (Proofs.eval_id_law.key_lookup_in _ _ _ _ Hk) as Hkin0.
    destruct (Hsf k e e' Hkin0) as [He' _].
    assert (Hkf : In (k, e') (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                                (Spec.base_mapping.map_src F) e)).
    { unfold Spec.base_saturate.fks_from. apply in_map_iff. exists (k, (e, e')).
      split; [reflexivity|]. apply filter_In.
      split; [exact (Proofs.base_saturate_correct.key_first _ _ _ _ _ _ Hk)|].
      cbn [fst snd]. destruct (En1_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    assert (Hrow : In ((e, x2), e) (Spec.delta_inst.dlo_rows d)).
    { apply (Hdr (e, x2) e). split; [exact He|]. exists en2, x2. auto. }
    destruct (Proofs.delta_inst_valid.delta_inst_fks_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA d (e, x2) e e' k Hd Hrow Hkf) as (q0 & p & y & fl & Hfk & Hp & Hfl & Hkl).
    exists (e', y). split.
    + rewrite rde_row_lookup_dec, Hfl. exact Hkl.
    + cbv beta. cbn [snd].
      assert (Hr : In (Proofs.eval_id_law.rowof v e x2) rows).
      { apply Hrin. exists e, en2, x2. auto. }
      destruct (HF _ Hr) as [l [Hl Hlk]]. unfold eqb in Hlk. rewrite Hlk. cbv beta in Hl.
      assert (Hkin : In k (Spec.eval_inst.ev_fks_from V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Obj
                En1_eq_dec (Spec.rel_query.Build_query (Spec.base_mapping.map_dst F)
                  (Spec.base_mapping.map_src F) ens atts fks)
                e)).
      { unfold Spec.eval_inst.ev_fks_from.
        cbn [Spec.eval_inst.er_en Proofs.eval_id_law.rowof Spec.rel_query.q_dst].
        apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
        apply filter_In. split; [exact Hkin0|].
        cbn [fst snd]. destruct (En1_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
      destruct (Proofs.eval_id_law.ev_map_pair_lookup Fk1_eq_dec _ _ _ Hl k Hkin)
        as [y' [Hfy Hkl']].
      rewrite Hkl'.
      destruct (rde_tq_ens En1_eq_dec v F _ ens Hens e He) as [en2a [Hma Hea]].
      destruct (rde_tq_ens En1_eq_dec v F _ ens Hens e' He') as [en2b [Hmb Heb]].
      destruct (rde_tq_fks Fk1_eq_dec v F _ fks Hfks k (e, e') Hkin0)
        as (q1 & path & Hfk' & Hc).
      rewrite Hfk in Hfk'. injection Hfk' as Hq1 Hpath. subst q1 path.
      pose proof Hk as Hk'. rewrite Proofs.eval_id_law.key_lookup_assoc in Hk'.
      pose proof (rde_eval_fk V_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
        JT JA v (Spec.base_mapping.map_src F) (Spec.base_mapping.map_dst F) ens atts fks
        k e e' en2a en2b p x2 y Hk' Heb Hea Hc Hp) as K.
      rewrite K in Hfy. injection Hfy as Hfy. subst y'. reflexivity.
  - intros a e ty x l1 Ha Hrw Hin.
    injection Hrw as Hrw. subst l1.
    apply Hl1 in Hin. destruct Hin as (He & en2 & x2 & Hm & Hx & ->).
    pose proof (Proofs.eval_id_law.key_lookup_in _ _ _ _ Ha) as Hain0.
    assert (Hrow : In ((e, x2), e) (Spec.delta_inst.dlo_rows d)).
    { apply (Hdr (e, x2) e). split; [exact He|]. exists en2, x2. auto. }
    pose proof (Proofs.delta_inst_valid.atts_from_of_key En1_eq_dec Att1_eq_dec
                  (Spec.base_mapping.map_src F) e a ty Ha) as Haf.
    destruct (Proofs.delta_inst_valid.delta_inst_atts_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F dJ fuelJ (Spec.base_mapping.map_dst F) (inst_collage IJ) JT JA d (e, x2) e a ty
      Hsat2 Htalg Hd Hrow Haf) as (img & w & al & Him & Hev & Hal & Hkl).
    exists w, w. split; [rewrite rde_row_lookup_dec, Hal; exact Hkl|].
    split; [|reflexivity].
    cbv beta. cbn [snd].
    assert (Hr : In (Proofs.eval_id_law.rowof v e x2) rows).
    { apply Hrin. exists e, en2, x2. auto. }
    destruct (HG _ Hr) as [l [Hl Hlk]]. unfold eqb in Hlk. rewrite Hlk. cbv beta in Hl.
    assert (Hain : In a (Spec.eval_inst.ev_atts_from V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Obj
              En1_eq_dec (Spec.rel_query.Build_query (Spec.base_mapping.map_dst F)
                (Spec.base_mapping.map_src F) ens atts fks)
              e)).
    { unfold Spec.eval_inst.ev_atts_from.
      cbn [Spec.eval_inst.er_en Proofs.eval_id_law.rowof Spec.rel_query.q_dst].
      apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
      apply filter_In. split; [exact Hain0|].
      cbn [fst snd]. destruct (En1_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (Proofs.eval_id_law.ev_map_pair_lookup Att1_eq_dec _ _ _ Hl a Hain)
      as [w2 [Hfw Hkl']].
    rewrite Hkl'. f_equal.
    destruct (rde_tq_atts V_eq_dec Att1_eq_dec v F _ atts Hatts a (e, ty) Hain0)
      as [img' [Him' Hta]].
    rewrite Him in Him'. injection Him' as Him'. subst img'.
    exact (rde_eval_att V_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      JT JA v Hrepr (Spec.base_mapping.map_src F) (Spec.base_mapping.map_dst F)
      ens atts fks a img e x2 w2 w Hta (HOV a img Him) Hev Hfw).
Qed.
