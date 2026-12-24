(* Proofs for piece eval-coeval-types. Statement: Spec/eval_coeval_types.v
  . Proves coeval_types_repr_proof: Spec.eval_coeval_types.coeval_types_repr. *)

From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_typeside Spec.rel_query
  Spec.eval_coeval_pres Spec.eval_coeval_check Spec.sigma_check
  Spec.base_talg_simplify Spec.eval_coeval.
From CqlCoq Require Import Spec.eval_coeval_types.

(* ------------------------------------------------------------------ *)
(* Helpers.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma ce_all_nil_when {A B E : Type} (f : A -> list B + E) (l : list A) :
  (forall a, f a = inl []) -> Spec.eval_coeval_pres.ce_all f l = inl [].
Proof.
  intro H. induction l as [|a l IH]; simpl.
  - reflexivity.
  - rewrite H. simpl. rewrite IH. reflexivity.
Qed.

Lemma flat_map_nil_when {A B : Type} (f : A -> list B) (l : list A) :
  (forall a, f a = []) -> flat_map f l = [].
Proof.
  intro H. induction l as [|a l IH]; simpl.
  - reflexivity.
  - rewrite H. simpl. exact IH.
Qed.

Lemma sat_en_nil_of {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (en : En) :
  Spec.base_saturate.sat_rows T = [] ->
  Spec.base_saturate.sat_en En_eq_dec T en = [].
Proof.
  intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  rewrite H. reflexivity.
Qed.

Lemma ts_pick_nil {X : Type} (order : list nat) (r : list X) :
  Spec.base_talg_simplify.ts_pick (@nil X) order = Some r -> r = [] /\ order = [].
Proof.
  destruct order as [|i o]; simpl; intro H.
  - injection H as <-. split; reflexivity.
  - destruct (nth_error (@nil X) i) eqn:N.
    + destruct i; simpl in N; discriminate.
    + discriminate.
Qed.

Lemma ts_reorder_nil {X : Type} (order : list nat) (r : list X) :
  Spec.base_talg_simplify.ts_reorder order (@nil X) = Some r -> r = [].
Proof.
  intro H. unfold Spec.base_talg_simplify.ts_reorder in H. simpl in H.
  destruct (Spec.base_talg_simplify.ts_is_order 0 order) eqn:Eo.
  - apply ts_pick_nil in H. exact (proj1 H).
  - discriminate.
Qed.

Lemma ce_nested_nil {A B E : Type} (f : A -> nat -> list B + E) (l : list A)
    (g : A -> list nat) :
  (forall a, g a = []) ->
  Spec.eval_coeval_pres.ce_all (fun a => Spec.eval_coeval_pres.ce_all (f a) (g a)) l
  = inl [].
Proof.
  intro H. apply ce_all_nil_when. intro a. rewrite H. reflexivity.
Qed.

Section Sat.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Lemma saturate1_nil q sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) n st :
    col_gens C = [] -> st_rows st = [] ->
    saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st = run_ok (st, false).
  Proof.
    intros Hg Hr. unfold saturate1. rewrite Hg. cbn.
    generalize (first_keys Fk_eq_dec (Spec.base_schema.sch_fks sc)) as l.
    induction l as [|[fk [e1 e2]] l IH]; cbn.
    - reflexivity.
    - rewrite Hr. cbn. exact IH.
  Qed.

  Lemma sat_loop_nil q sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) n rounds st st' :
    col_gens C = [] -> st_rows st = [] ->
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    st_rows st' = [].
  Proof.
    intros Hg Hr H. destruct rounds as [|r]; cbn in H.
    - discriminate.
    - rewrite (saturate1_nil q sc C n st Hg Hr) in H. cbn in H.
      injection H as <-. exact Hr.
  Qed.

  Lemma saturate_nil d fuel sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) T :
    col_gens C = [] ->
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
    sat_rows T = [].
  Proof.
    intros Hg H. unfold saturate in H.
    destruct (sat_en_collage sc C) as [Z|w]; [|discriminate].
    destruct (d fuel Z) as [q|why]; [|discriminate].
    destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
                (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:E; [|discriminate].
    injection H as <-. cbn.
    exact (sat_loop_nil q sc C fuel (S fuel) (mk_sat_state [] [] [] 0 fuel) st Hg eq_refl E).
  Qed.
End Sat.

Lemma talg_simplify_noeqs {V Ty Sym Sk Att Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
    (sks : list (talg_gen Sk Att * Ty)) (reduction : Z) :
  Spec.base_talg_simplify.talg_simplify (Obj := Obj) (Sym := Sym) (V := V)
    V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
    (mk_talg sks []) reduction
  = Spec.base_talg_simplify.ts_ok
      (Spec.base_talg_simplify.mk_ts_result (mk_talg sks []) []).
Proof.
  unfold Spec.base_talg_simplify.talg_simplify.
  cbn [Spec.base_talg_simplify.ts_rounds].
  destruct (Z.leb reduction 0); [reflexivity|].
  cbn. reflexivity.
Qed.

Section Ta.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Lemma talg_sch_eqs_nil T es :
    sat_rows T = [] ->
    talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok [].
  Proof.
    intro H. induction es as [|e es IH]; cbn.
    - reflexivity.
    - destruct (sch_side_is_entity (Spec.base_schema.sch_eq_lhs e)); [exact IH|].
      unfold talg_sch_eq. rewrite (sat_en_nil_of En_eq_dec T _ H). cbn.
      rewrite IH. reflexivity.
  Qed.

  Lemma talg_of_nil sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) T k t :
    sat_rows T = [] -> col_eqs C = [] -> col_sks C = [(k, t)] ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T
    = ta_ok (mk_talg [(inl k, t)] []).
  Proof.
    intros Hr He Hs. unfold talg_of. rewrite He. cbn.
    rewrite (talg_sch_eqs_nil T _ Hr).
    unfold talg_gens. rewrite Hs. cbn.
    rewrite (flat_map_nil_when _ (Spec.base_schema.sch_ens sc)).
    - reflexivity.
    - intro en. rewrite (sat_en_nil_of En_eq_dec T en Hr). reflexivity.
  Qed.
End Ta.

Theorem coeval_types_repr_proof : Spec.eval_coeval_types.coeval_types_repr.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec o d fuel order reduction
    require fast XJ XQ JS JT Q s t out S k Hin Hrows H.
  unfold Spec.eval_coeval.coeval_tables, Spec.eval_coeval_check.coeval_checked,
    Spec.eval_coeval_pres.coeval_pres, Spec.eval_coeval_pres.ce_per_row in H.
  rewrite !ce_nested_nil in H
    by (intro a; exact (sat_en_nil_of En2_eq_dec JT a Hrows)).
  match type of H with context[if ?c then _ else _] => destruct c eqn:E1 end;
    [|discriminate].
  match type of H with context[if ?c then _ else _] => destruct c eqn:E2 end;
    [|discriminate].
  unfold ty_repr_talg in H.
  cbv iota beta zeta in H.
  unfold Spec.eval_coeval_pres.ce_talg_sks, Spec.eval_coeval_pres.ce_talg_eqs in H.
  cbn [talg_sks talg_eqs map flat_map app] in H.
  match type of H with context[match ?c with Some _ => _ | None => _ end] =>
    destruct c as [C|] eqn:Ec end; [|discriminate].
  cbn [fst snd] in H.
  assert (HC : C = Spec.sigma_tables.sigma_collage
     (Build_inst_pres (Spec.rel_query.q_src Q) []
        [(inr (inl s), t)] [])).
  { unfold Spec.eval_coeval.coeval_collage,
      Spec.base_talg_simplify.ts_inst_in_order in Ec.
    cbn [inst_eqs] in Ec.
    match type of Ec with context[Spec.base_talg_simplify.ts_reorder order ?l] =>
      destruct (Spec.base_talg_simplify.ts_reorder order l) as [es|] eqn:Er end;
      [|discriminate].
    apply ts_reorder_nil in Er. subst es. cbn in Ec.
    injection Ec as <-. reflexivity. }
  match type of H with context[match ?c with gr_may_diverge _ => _ | _ => _ end] =>
    destruct c as [fk|[T|w]] eqn:Es end; try discriminate.
  assert (HT : sat_rows T = []).
  { unfold saturate_guarded in Es.
    destruct (diverge_guard En1_eq_dec Fk1_eq_dec _ o (Spec.rel_query.q_src Q) C)
      as [[|fk]|w]; [..|discriminate].
    all: try discriminate.
    - injection Es as Es. rewrite HC in Es.
      eapply saturate_nil; [|exact Es]. subst C. reflexivity. }
  rewrite (talg_of_nil _ _ _ _ _ _ _ _ _ _ C T (inr (inl s)) t) in H;
    [|exact HT|rewrite HC; reflexivity|rewrite HC; reflexivity].
  rewrite talg_simplify_noeqs in H.
  match type of H with context[match Spec.base_consistency.consistency_check_sized ?a ?b ?c ?e ?f ?g ?h ?i ?j ?k ?l with _ => _ end] =>
    destruct (Spec.base_consistency.consistency_check_sized a b c e f g h i j k l) eqn:Ecc end;
    [|discriminate].
  injection H as <-. cbn.
  repeat split; try assumption; reflexivity.
Qed.
