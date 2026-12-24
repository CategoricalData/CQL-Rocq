(* Piece rel-delta-eq-eval, step e1: every equation of the collage of a
   well-formed presentation mentions only its context's variables. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_term_type Spec.base_typeside Spec.base_typeside_check
  Spec.base_schema Spec.base_schema_check.
From CqlCoq Require Spec.base_instance_check Spec.delta_inst_valid.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.base_instance_check Proofs.sigma_types_iff_base
  Proofs.rel_delta_eq_eval_fin_iface.

Set Warnings "-register-all".

Lemma rde1_forall2_in {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall u, In u l -> exists d, R u d.
Proof.
  intro H. induction H as [|a b l m Hab H IH]; intros u Hu.
  - contradiction.
  - destruct Hu as [<-|Hu]; [exists b; exact Hab|exact (IH u Hu)].
Qed.

(* Ground terms. *)
Lemma rde1_ground {V Ty Sym Fk Att Gen Sk Obj X : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) :
  forall t : term V Ty Sym Fk Att Gen Sk Obj,
  Spec.base_instance_check.term_has_var t = false ->
  Spec.delta_inst_valid.term_vars_in V_eq_dec ([] : list (V * X)) t = true.
Proof.
  refine (term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x H. discriminate H.
  - intros f args HF H.
    change (existsb (fun b => b) (map Spec.base_instance_check.term_has_var args) = false) in H.
    cbn [Spec.delta_inst_valid.term_vars_in].
    rewrite forallb_forall. rewrite Forall_forall in HF.
    intros u Hu. apply HF; [exact Hu|].
    apply Bool.not_true_iff_false. intro Hc.
    assert (Hx : existsb (fun b => b) (map Spec.base_instance_check.term_has_var args) = true).
    { apply existsb_exists. exists true. split; [|reflexivity].
      apply in_map_iff. exists u. split; [exact Hc|exact Hu]. }
    rewrite H in Hx. discriminate Hx.
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g _. reflexivity.
  - intros s _. reflexivity.
  - intros o ty _. reflexivity.
Qed.

Lemma rde1_key_in {V X : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (c : list (V * X)) (x : V) :
  (exists v, In (x, v) c) ->
  existsb (fun p => if V_eq_dec (fst p) x then true else false) c = true.
Proof.
  intros [v Hv]. apply existsb_exists. exists (x, v). split; [exact Hv|].
  cbn. destruct (V_eq_dec x x) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

(* Schema equations. *)
Lemma rde1_sch {V Ty Sym Fk Att Gen Sk Obj X : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (y : V) (v : X) :
  forall t : sch_term V Ty Sym Fk Att Obj,
  Proofs.sigma_types_iff_base.only_var y t ->
  Spec.delta_inst_valid.term_vars_in V_eq_dec [(y, v)]
    (col_sch_lift (Gen := Gen) (Sk := Sk) t) = true.
Proof.
  refine (term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x H. inversion H; subst. cbn [col_sch_lift Spec.delta_inst_valid.term_vars_in].
    apply rde1_key_in. exists v. left. reflexivity.
  - intros f args HF H. inversion H; subst.
    cbn [col_sch_lift Spec.delta_inst_valid.term_vars_in].
    rewrite forallb_forall. rewrite Forall_forall in HF.
    match goal with Hf : Forall _ args |- _ => rewrite Forall_forall in Hf; rename Hf into Hov end.
    intros u Hu. apply in_map_iff in Hu. destruct Hu as [u0 [<- Hu0]].
    exact (HF u0 Hu0 (Hov u0 Hu0)).
  - intros a arg IH H. inversion H; subst. exact (IH ltac:(assumption)).
  - intros k arg IH H. inversion H; subst. exact (IH ltac:(assumption)).
  - intros g _. destruct g.
  - intros s _. destruct s.
  - intros o ty _. reflexivity.
Qed.

(* Typeside equations. *)
Lemma rde1_ts {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (S : base_sig Ty Sym) (ctx : ts_ctx V Ty) (En : Type) :
  forall t : ts_term V Ty Sym Obj, forall s,
  has_sort obj_test (ts_decls java_tys S) ctx (no_en_ctx (V := V)) t s ->
  Spec.delta_inst_valid.term_vars_in V_eq_dec (ts_ctx_to_col (En := En) ctx)
    (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen)
       (Sk := Sk) t) = true.
Proof.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall s, has_sort obj_test (ts_decls java_tys S) ctx (no_en_ctx (V := V)) t s ->
       Spec.delta_inst_valid.term_vars_in V_eq_dec (ts_ctx_to_col (En := En) ctx)
         (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen)
            (Sk := Sk) t) = true) _ _ _ _ _ _ _).
  - intros x s H. inversion H; subst.
    + match goal with Hm : maps_to ctx x _ |- _ => destruct Hm as [l1 [l2 [Hl _]]] end.
      cbn [col_ts_lift Spec.delta_inst_valid.term_vars_in].
      apply rde1_key_in. unfold ts_ctx_to_col. rewrite Hl.
      eexists. rewrite map_app. apply in_or_app. right. left. reflexivity.
    + match goal with Hm : maps_to no_en_ctx x _ |- _ => destruct Hm as [l1 [l2 [Hl _]]] end.
      unfold no_en_ctx in Hl. destruct l1; discriminate Hl.
  - intros f args HF s H. inversion H; subst.
    cbn [col_ts_lift Spec.delta_inst_valid.term_vars_in].
    rewrite forallb_forall. rewrite Forall_forall in HF.
    match goal with Hf : Forall2 _ args _ |- _ =>
      pose proof (rde1_forall2_in _ _ _ Hf) as Hin end.
    intros u Hu. apply in_map_iff in Hu. destruct Hu as [u0 [<- Hu0]].
    destruct (Hin u0 Hu0) as [d Hd]. exact (HF u0 Hu0 _ Hd).
  - intros a arg _ s _. destruct a.
  - intros k arg _ s _. destruct k.
  - intros g s _. destruct g.
  - intros k s _. destruct k.
  - intros o ty s _. reflexivity.
Qed.

Lemma rdef_step_e1_proof : Proofs.rel_delta_eq_eval_fin_iface.rdef_step_e1.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls V_eq_dec java_tys obj_test T IJ HT HS HI ce Hce.
  subst T.
  unfold inst_collage in Hce. cbn [col_eqs] in Hce.
  apply in_app_iff in Hce. destruct Hce as [Hce|Hce].
  - unfold sch_collage in Hce. cbn [col_eqs] in Hce.
    apply in_app_iff in Hce. destruct Hce as [Hce|Hce].
    + apply in_map_iff in Hce. destruct Hce as [e [<- He]].
      destruct HT as (_ & _ & _ & _ & _ & H6).
      destruct (H6 e He) as [_ [s [Hl Hr]]].
      unfold sch_has_sort, eq_ctxt, eq_ctxe in Hl, Hr.
      unfold sch_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
      split; eapply rde1_sch.
      * exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hl).
      * exact (Proofs.sigma_types_iff_base.only_var_of_has_sort obj_test _ _ _ _ _ Hr).
    + apply in_map_iff in Hce. destruct Hce as [e [<- He]].
      destruct HT as (Hts & _). destruct Hts as (_ & Hts).
      destruct (Hts e He) as (_ & _ & ty & Hl & Hr).
      unfold ts_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
      split; eapply rde1_ts; [exact Hl|exact Hr].
  - apply in_map_iff in Hce. destruct Hce as [e [<- He]].
    destruct HI as (_ & _ & _ & _ & H5).
    destruct (H5 e He) as [s [Hl Hr]].
    unfold inst_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
    split; apply rde1_ground.
    + exact (Proofs.base_instance_check.ic_has_sort_ground_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl).
    + exact (Proofs.base_instance_check.ic_has_sort_ground_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
Qed.

Print Assumptions rdef_step_e1_proof.
