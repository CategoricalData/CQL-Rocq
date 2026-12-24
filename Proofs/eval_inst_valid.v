(* Proofs for piece eval-inst-valid.
   Statements: Spec/eval_inst_valid.v (eval_inst_valid,
   eval_rows_transforms). eval_rows_transforms_proof is given (Print
   Assumptions: closed under the global context); eval_inst_valid has no
   proof in this file.
   Proved here (all compiled, nothing admitted, no axiom):
     - ev_bind_inv', ev_map_keys': plumbing for the eval_run monad;
     - evv_ens_keys: a finished ev_ens has exactly the entities of
       sch_ens (q_dst Q), in order;
     - evv_part1: part (1) of eval_out_valid (entities) holds for the
       result of a finished eval_inst;
     - eval_rows_transforms_proof, from evr_part_a
       (eval_inst_valid_parta.v), evr_part_b (eval_inst_valid_partb.v)
       and evr_part_c (eval_inst_valid_rows.v); helpers also in
       eval_inst_valid_where.v and eval_inst_valid_cong.v.
   Parts (2)-(4) of eval_out_valid are not proved in this file. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term_type Spec.base_schema
  Spec.rel_query Spec.eval_inst Spec.eval_inst_valid.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

Lemma evv_bind_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (m : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  E.ev_bind m f = E.ev_ok b -> exists a, m = E.ev_ok a /\ f a = E.ev_ok b.
Proof.
  destruct m as [a|w]; cbn [E.ev_bind]; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

(* ev_map with a function that keeps a key: the keys of the result are the input. *)
Lemma evv_map_keys {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A K X : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (K * X))
    (key : A -> K)
    (Hf : forall a p, f a = E.ev_ok p -> fst p = key a)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs -> map fst bs = map key l.
Proof.
  induction l as [|a l IH]; intros bs H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [E.ev_map] in H.
    destruct (f a) as [b|w] eqn:Efa; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    cbn. rewrite (Hf _ _ Efa). f_equal. exact (IH _ eq_refl).
Qed.

Lemma evv_assoc_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  In k (map fst l) -> exists v, assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intro H.
  - contradiction.
  - cbn. destruct (dec k k') as [->|Hne].
    + exists v'. reflexivity.
    + apply IH. destruct H as [H|H]; [cbn in H; congruence | exact H].
Qed.

Section Part1.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

  Lemma evv_ens_keys ens :
    E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      En2_eq_dec Q T q = E.ev_ok ens ->
    map fst ens = sch_ens (q_dst Q).
  Proof.
    intro H. unfold E.ev_ens in H.
    rewrite <- (map_id (sch_ens (q_dst Q))).
    refine (evv_map_keys _ (fun e => e) _ _ _ H).
    intros e p Hp. cbn beta in Hp.
    apply evv_bind_inv in Hp as [b [_ Hp]]. cbn beta in Hp.
    apply evv_bind_inv in Hp as [pr [_ Hp]]. cbn beta in Hp.
    injection Hp as <-. reflexivity.
  Qed.
End Part1.

(* Part (1) of eval_out_valid, from the keys of evo_ens. *)
Lemma evv_part1_of_keys {En2 X : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (ens : list (En2 * X)) (D : list En2) :
  map fst ens = D ->
  (forall e, In e D -> exists p, assoc_lookup En2_eq_dec e ens = Some p)
  /\ (forall e p, In (e, p) ens -> In e D).
Proof.
  intro H. subst D. split.
  - intros e He. exact (evv_assoc_keys En2_eq_dec ens e He).
  - intros e p Hp. apply in_map_iff. exists (e, p). split; [reflexivity | exact Hp].
Qed.

Lemma evv_part1 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  E.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Q T A q = E.ev_ok o ->
  (forall e, In e (sch_ens (q_dst Q)) ->
     exists p, assoc_lookup En2_eq_dec e (E.evo_ens o) = Some p)
  /\ (forall e p, In (e, p) (E.evo_ens o) -> In e (sch_ens (q_dst Q))).
Proof.
  intro H. unfold E.eval_inst in H.
  apply evv_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
  apply evv_bind_inv in H as [fks [_ H]]. cbn beta in H.
  apply evv_bind_inv in H as [atts [_ H]]. cbn beta in H.
  injection H as <-. cbn [E.evo_ens].
  exact (evv_part1_of_keys En2_eq_dec _ _
           (evv_ens_keys V_eq_dec En1_eq_dec En2_eq_dec Q T q ens Hens)).
Qed.

(* ------------------------------------------------------------------ *)
(* eval_rows_transforms: parts (a), (b), (c) from the helper files.    *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Proofs.eval_inst_valid_parta Proofs.eval_inst_valid_partb
  Proofs.eval_inst_valid_rows.

Theorem eval_rows_transforms_proof : eval_rows_transforms.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls src_java_tys dst_java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs Hsc Hb Hl.
  cbv zeta.
  split; [|split].
  - exact (Proofs.eval_inst_valid_parta.evr_part_a src_java_tys dst_java_tys obj_test
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             Q I d fuel T A q d_of qfuel fk_dv o e b vs rs Hsc Hb Hl).
  - exact (Proofs.eval_inst_valid_partb.evr_part_b src_java_tys dst_java_tys obj_test
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             Q I d fuel T A q d_of qfuel fk_dv o e b vs rs Hsc Hb Hl).
  - exact (Proofs.eval_inst_valid_rows.evr_part_c src_java_tys dst_java_tys obj_test
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             Q I d fuel T A q d_of qfuel fk_dv o e b vs rs Hsc Hb Hl).
Qed.

