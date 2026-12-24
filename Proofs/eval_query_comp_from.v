(* Proofs for piece eval-query-comp, part "from": query_comp_from and
   query_comp_fk_vars. Statements: Spec/eval_query_comp.v.
   Collected by Proofs/eval_query_comp.v. No axioms. *)

From CqlCoq Require Import Spec.eval_query_comp.
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.rel_query Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_query_comp_core.
Import Spec.eval_query_comp.

(* Implicit type arguments, for this file only. *)
#[local] Arguments qc_map {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B} f l.
#[local] Arguments qc_fold {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A St} f s l.
#[local] Arguments qc_add {V Ty En1 Sym Fk1 Att1 Obj} nm v st p.
#[local] Arguments st_from {V Ty En1 Sym Fk1 Att1 Obj} q.
#[local] Arguments st_i {V Ty En1 Sym Fk1 Att1 Obj} q.
#[local] Arguments st_iso {V Ty En1 Sym Fk1 Att1 Obj} q.

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

(* A lookup in the output of a successful qc_map whose outputs are keyed
   by their inputs. *)
Lemma qcf_map_lookup_key {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A B : Type}
  {eqd : forall a b : A, {a = b} + {a <> b}}
  {f : A -> (A * B) + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {l : list A} {r : list (A * B)} {k : A} {c : B} :
  assoc_lookup eqd k r = Some c -> qc_map f l = inl r ->
  (forall x y, f x = inl y -> fst y = x) ->
  f k = inl (k, c).
Proof.
  intros Hl Hm Hk. apply qc_map_forall2 in Hm. revert Hl.
  induction Hm as [|x [k0 c0] l' r' Hxy Hm IH]; simpl.
  - intro H; discriminate H.
  - pose proof (Hk _ _ Hxy) as E. simpl in E. subst k0.
    destruct (eqd k x) as [->|Hn]; intro Hl.
    + injection Hl as <-. exact Hxy.
    + apply IH. exact Hl.
Qed.

(* A lookup in the output of a successful qc_map that keeps keys comes
   from a lookup in its input. *)
Lemma qcf_map_assoc_back {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls K A B : Type}
  {eqd : forall a b : K, {a = b} + {a <> b}}
  {f : (K * A) -> (K * B) + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {l : list (K * A)} {r : list (K * B)} {k : K} {c : B} :
  assoc_lookup eqd k r = Some c -> qc_map f l = inl r ->
  (forall x y, f x = inl y -> fst y = fst x) ->
  exists v, assoc_lookup eqd k l = Some v /\ f (k, v) = inl (k, c).
Proof.
  intros Hl Hm Hk. apply qc_map_forall2 in Hm. revert Hl.
  induction Hm as [|[k0 v0] [k1 c1] l' r' Hxy Hm IH]; simpl.
  - intro H; discriminate H.
  - pose proof (Hk _ _ Hxy) as E. simpl in E. subst k1.
    destruct (eqd k k0) as [->|Hn]; intro Hl.
    + injection Hl as <-. exists v0. split; [|exact Hxy].
      destruct (eqd k0 k0); [reflexivity | congruence].
    + destruct (IH Hl) as [v [Hv Hf]]. exists v. split; [|exact Hf].
      destruct (eqd k k0); [congruence | exact Hv].
Qed.

(* An invariant of a successful fold. *)
Lemma qcf_fold_inv {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A St : Type}
  {f : St -> A -> St + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {I : St -> Prop} {l : list A} {s s' : St} :
  qc_fold f s l = inl s' -> I s ->
  (forall s0 x s1, I s0 -> f s0 x = inl s1 -> I s1) -> I s'.
Proof.
  revert s. induction l as [|a l IH]; simpl; intros s H HI Hs.
  - injection H as <-. exact HI.
  - destruct (f s a) as [s0|er] eqn:E; [|discriminate H].
    exact (IH _ H (Hs _ _ _ HI E) Hs).
Qed.

(* A successful fold whose step appends h x to g of the state. *)
Lemma qcf_fold_app {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A St C : Type}
  {f : St -> A -> St + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {g : St -> list C} {h : A -> list C} {l : list A} {s s' : St} :
  qc_fold f s l = inl s' ->
  (forall s0 x s1, f s0 x = inl s1 -> g s1 = g s0 ++ h x) ->
  g s' = g s ++ concat (map h l).
Proof.
  revert s. induction l as [|a l IH]; simpl; intros s H Hs.
  - injection H as <-. rewrite app_nil_r. reflexivity.
  - destruct (f s a) as [s0|er] eqn:E; [|discriminate H].
    rewrite (IH _ H Hs), (Hs _ _ _ E). rewrite app_assoc. reflexivity.
Qed.

(* A successful fold whose step appends h b for some b related to x. *)
Lemma qcf_fold_cat {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A St B C : Type}
  {f : St -> A -> St + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {g : St -> list C} {R : A -> B -> Prop} {h : B -> list C}
  {l : list A} {s s' : St} :
  qc_fold f s l = inl s' ->
  (forall s0 x s1, f s0 x = inl s1 -> exists b, R x b /\ g s1 = g s0 ++ h b) ->
  exists bs, Forall2 R l bs /\ g s' = g s ++ concat (map h bs).
Proof.
  revert s. induction l as [|a l IH]; simpl; intros s H Hs.
  - injection H as <-. exists []. split; [constructor | rewrite app_nil_r; reflexivity].
  - destruct (f s a) as [s0|er] eqn:E; [|discriminate H].
    destruct (Hs _ _ _ E) as [b [Hb Hg]].
    destruct (IH _ H Hs) as [bs [HF Hg']].
    exists (b :: bs). split; [constructor; assumption|].
    rewrite Hg', Hg. simpl. rewrite app_assoc. reflexivity.
Qed.

Lemma qcf_concat_inr {V En1 Ty : Type} (l : list (V * Ty)) :
  concat (map (fun p : V * Ty => [@inr En1 Ty (snd p)]) l)
  = map (fun p : V * Ty => @inr En1 Ty (snd p)) l.
Proof. induction l as [|a l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* The name of an entity-sorted entry, as a list; the same for a
   type-sorted one. *)
Definition qcf_gname {V En1 Ty : Type} (ws : V * (En1 + Ty)) : list V :=
  match snd ws with inl _ => [fst ws] | inr _ => [] end.
Definition qcf_sname {V En1 Ty : Type} (ws : V * (En1 + Ty)) : list V :=
  match snd ws with inl _ => [] | inr _ => [fst ws] end.

Lemma qcf_concat_gname {V En1 Ty : Type} (l : list (V * (En1 + Ty))) :
  concat (map qcf_gname l) = map fst (qb_gens_of l).
Proof.
  induction l as [|[x [en|ty]] l IH]; [reflexivity| |]; simpl;
    rewrite <- IH; reflexivity.
Qed.

Lemma qcf_concat_sname {V En1 Ty : Type} (l : list (V * (En1 + Ty))) :
  concat (map qcf_sname l) = map fst (qb_sks_of l).
Proof.
  induction l as [|[x [en|ty]] l IH]; [reflexivity| |]; simpl;
    rewrite <- IH; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The FROM of a block state.                                          *)
(* ------------------------------------------------------------------ *)

(* The FROM names are nm 0,..., nm (st_i - 1). *)
Definition qcf_inv {V Ty En1 Sym Fk1 Att1 Obj : Type} (nm : nat -> V)
  (s : qc_st V Ty En1 Sym Fk1 Att1 Obj) : Prop :=
  map fst (st_from s) = map nm (seq 0 (st_i s)).

Lemma qcf_inv_add {V Ty En1 Sym Fk1 Att1 Obj : Type} (nm : nat -> V) (v : V)
  (st : qc_st V Ty En1 Sym Fk1 Att1 Obj) (p : V * (En1 + Ty)) :
  qcf_inv nm st -> qcf_inv nm (qc_add nm v st p).
Proof.
  unfold qcf_inv, qc_add. cbn [st_from st_i]. intro H.
  rewrite map_app, H, seq_S, map_app. reflexivity.
Qed.

Lemma qcf_add_fold {V Ty En1 Sym Fk1 Att1 Obj : Type} (nm : nat -> V) (v : V)
  (l : list (V * (En1 + Ty))) (st : qc_st V Ty En1 Sym Fk1 Att1 Obj) :
  map snd (st_from (fold_left (qc_add nm v) l st))
    = map snd (st_from st) ++ map snd l /\
  (qcf_inv nm st -> qcf_inv nm (fold_left (qc_add nm v) l st)).
Proof.
  revert st. induction l as [|p l IH]; intro st; simpl.
  - split; [rewrite app_nil_r; reflexivity | exact (fun H => H)].
  - destruct (IH (qc_add nm v st p)) as [H1 H2]. split.
    + rewrite H1. unfold qc_add. cbn [st_from]. rewrite map_app, <- app_assoc.
      reflexivity.
    + intro H. apply H2. apply qcf_inv_add. exact H.
Qed.

Lemma qcf_add_eqs {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
  (dec : forall x z : V, {x = z} + {x <> z}) (e : En3) (v : V)
  (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (st st' : qc_st V Ty En1 Sym Fk1 Att1 Obj) :
  qc_add_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls dec e v b1 st
    = inl st' ->
  st_from st' = st_from st /\ st_i st' = st_i st.
Proof.
  unfold qc_add_eqs. intro H.
  apply qc_bind_inv in H as [es [_ H]]. injection H as <-.
  split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition: query_comp_from.                                       *)
(* ------------------------------------------------------------------ *)

Lemma query_comp_from_proof : query_comp_from.
Proof.
  unfold query_comp_from.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q e b b2 Hq Hb Hb2.
  cbv zeta.
  unfold query_comp in Hq.
  apply qc_bind_inv in Hq as [tabs [E1 Hq]].
  apply qc_bind_inv in Hq as [ens [E2 Hq]].
  apply qc_bind_inv in Hq as [fks [E3 Hq]].
  apply qc_bind_inv in Hq as [atts [E4 Hq]].
  injection Hq as <-.
  unfold Spec.rel_query.q_block_of in Hb. simpl in Hb.
  destruct (qcf_map_assoc_back Hb E2
              ltac:(intros x w H; cbv beta in H;
                    apply qc_bind_inv in H as [? [_ H]];
                    injection H as <-; reflexivity))
    as [st [Hst Hf]].
  cbv beta in Hf. apply qc_bind_inv in Hf as [es [_ Hf]].
  cbn [fst snd] in Hf. injection Hf; intros; subst b. clear Hf.
  pose proof (qcf_map_lookup_key Hst E1
                ltac:(intros x w H; cbv beta in H;
                      apply qc_bind_inv in H as [? [_ H]];
                      injection H as <-; reflexivity)) as Hp.
  cbv beta in Hp. apply qc_bind_inv in Hp as [st' [Hph Hp]].
  injection Hp; intros; subst st'. clear Hp.
  unfold qc_phase1, qc_q2_block in Hph. rewrite Hb2 in Hph.
  cbv beta iota zeta in Hph.
  apply qc_bind_inv in Hph as [s1 [E5 Hph]].
  apply qc_bind_inv in Hph as [s2 [E6 E7]].
  destruct (qcf_fold_cat
              (g := fun s => map snd (st_from s))
              (R := fun (p : V * En2) b1 =>
                      Spec.rel_query.q_block_of En2_eq_dec Q1 (snd p) = Some b1)
              (h := fun b1 => map snd (qc_q1_vars ent1_cmp entT_cmp V_eq_dec b1))
              E5
              ltac:(intros s0 x s1' H; revert H;
                    unfold qc_gen_step, qc_q1_block;
                    destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 (snd x))
                      as [b1|]; [|intro H; discriminate H];
                    intro H; exists b1; split; [reflexivity|];
                    apply qcf_add_eqs in H as [Hf _]; cbv beta; rewrite Hf;
                    exact (proj1 (qcf_add_fold _ _ _ _))))
    as [bs [HF H5]].
  pose proof (qcf_fold_app
                (g := fun s => map snd (st_from s))
                (h := fun p : V * Ty => [@inr En1 Ty (snd p)])
                E6
                ltac:(intros s0 x s1' H; revert H; unfold qc_sk_step;
                      match goal with |- context [if ?c then _ else _] =>
                        destruct c end; [|intro H; discriminate H];
                      intro H; injection H as <-; cbv beta;
                      unfold qc_add; simpl; rewrite map_app; reflexivity))
    as H6.
  destruct (qcf_fold_inv
              (I := fun s => st_from s = st_from s2 /\ st_i s = st_i s2)
              E7 (conj eq_refl eq_refl)
              ltac:(intros s0 x s1' [HI1 HI2] H; revert H;
                    unfold qc_eqs_again, qc_q1_block;
                    destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 (snd x));
                    [|intro H; discriminate H];
                    intro H; apply qcf_add_eqs in H as [Hf Hi];
                    rewrite Hf, Hi; split; assumption))
    as [H7f H7i].
  pose proof (qcf_fold_inv (I := qcf_inv nm) E5 eq_refl
                ltac:(intros s0 x s1' HI H; revert H;
                      unfold qc_gen_step, qc_q1_block;
                      destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 (snd x));
                      [|intro H; discriminate H];
                      intro H; apply qcf_add_eqs in H as [Hf Hi];
                      unfold qcf_inv; rewrite Hf, Hi;
                      exact (proj2 (qcf_add_fold _ _ _ _) HI))) as I1.
  pose proof (qcf_fold_inv (I := qcf_inv nm) E6 I1
                ltac:(intros s0 x s1' HI H; revert H; unfold qc_sk_step;
                      match goal with |- context [if ?c then _ else _] =>
                        destruct c end; [|intro H; discriminate H];
                      intro H; injection H as <-;
                      apply qcf_inv_add; exact HI)) as I2.
  cbv beta in H5, H6.
  cbn [Spec.rel_query.qb_from].
  exists bs. split; [exact HF|]. split.
  - rewrite H7f, H6, H5, qcf_concat_inr. reflexivity.
  - assert (IS : qcf_inv nm st).
    { unfold qcf_inv. rewrite H7f, H7i. exact I2. }
    unfold qcf_inv in IS.
    assert (L : length (st_from st) = st_i st).
    { pose proof (f_equal (@length V) IS) as HL.
      rewrite length_map, length_map, length_seq in HL. exact HL. }
    rewrite L. exact IS.
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition: query_comp_fk_vars.                                    *)
(* ------------------------------------------------------------------ *)

Lemma query_comp_fk_vars_proof : query_comp_fk_vars.
Proof.
  unfold query_comp_fk_vars.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q k e1 e2 c b Hq Hk Hc Hb.
  unfold query_comp in Hq.
  apply qc_bind_inv in Hq as [tabs [E1 Hq]].
  apply qc_bind_inv in Hq as [ens [E2 Hq]].
  apply qc_bind_inv in Hq as [fks [E3 Hq]].
  apply qc_bind_inv in Hq as [atts [E4 Hq]].
  injection Hq as <-.
  unfold Spec.rel_query.q_block_of in Hb. simpl in Hb.
  unfold Spec.rel_query.q_fk_of in Hc. simpl in Hc.
  (* the clause *)
  pose proof (fun HK => qc_map_assoc Fk3_eq_dec _ _ _ k (e1, e2) HK E3 Hk) as HH.
  specialize (HH ltac:(intros x w H; cbv beta in H;
                       apply qc_bind_inv in H as [? [_ H]];
                       injection H as <-; reflexivity)).
  destruct HH as [c' [Hc' Hf]].
  rewrite Hc' in Hc. injection Hc as <-.
  cbv beta in Hf. cbn [fst snd] in Hf.
  apply qc_bind_inv in Hf as [c0 [Hfk Hf]].
  injection Hf; intros; subst c0. clear Hf.
  (* the block *)
  destruct (qcf_map_assoc_back Hb E2
              ltac:(intros x w H; cbv beta in H;
                    apply qc_bind_inv in H as [? [_ H]];
                    injection H as <-; reflexivity))
    as [st2 [Hst Hf]].
  cbv beta in Hf. apply qc_bind_inv in Hf as [es [_ Hf]].
  cbn [fst snd] in Hf. injection Hf; intros; subst b. clear Hf.
  cbn [Spec.rel_query.qb_from].
  revert Hfk. unfold qc_fk.
  destruct (Spec.rel_query.q_fk_of Fk3_eq_dec Q2 k) as [h|];
    [|intro H; discriminate H].
  rewrite Hst.
  destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e1 tabs) as [s1|];
    [|intro H; discriminate H].
  unfold qc_q2_block.
  destruct (Spec.rel_query.q_block_of En3_eq_dec Q2 e2) as [b2|];
    [|intro H; discriminate H].
  cbv beta iota zeta.
  intro H. apply qc_bind_inv in H as [[gs ss] [Hfold H]].
  injection H as <-. cbn [Spec.rel_query.qk_gens Spec.rel_query.qk_sks].
  pose proof (qcf_fold_app
                (g := fun acc => map fst (fst acc)) (h := qcf_gname)
                Hfold
                ltac:(intros acc [w srt] acc' H; revert H; cbn [fst snd];
                      destruct (qc_iso_bwd _ _ _ _) as [[p1 p2]|];
                      [|intro H; discriminate H];
                      intro H; apply qc_bind_inv in H as [x [_ H]];
                      destruct srt; injection H as <-; cbn [fst snd];
                      unfold qcf_gname; simpl;
                      [rewrite map_app; reflexivity
                      | rewrite app_nil_r; reflexivity]))
    as HG.
  pose proof (qcf_fold_app
                (g := fun acc => map fst (snd acc)) (h := qcf_sname)
                Hfold
                ltac:(intros acc [w srt] acc' H; revert H; cbn [fst snd];
                      destruct (qc_iso_bwd _ _ _ _) as [[p1 p2]|];
                      [|intro H; discriminate H];
                      intro H; apply qc_bind_inv in H as [x [_ H]];
                      destruct srt; injection H as <-; cbn [fst snd];
                      unfold qcf_sname; simpl;
                      [rewrite app_nil_r; reflexivity
                      | rewrite map_app; reflexivity]))
    as HS.
  cbv beta in HG, HS. cbn [fst snd map app] in HG, HS.
  rewrite qcf_concat_gname in HG. rewrite qcf_concat_sname in HS.
  split; assumption.
Qed.
