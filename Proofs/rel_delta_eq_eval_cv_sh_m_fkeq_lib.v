(* Helper lemmas for the m_fkeq cores (piece rel-delta-eq-eval):
   inversion of toCoQuery's fk clauses, entities and preps, row numbers,
   and the walk along a shifted path. Nothing assumed. *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_term_type
  Spec.rel_query Spec.delta_inst Spec.pi_coquery Spec.pi_repr.
From CqlCoq Require Import Proofs.pi_coquery.
From CqlCoq Require Proofs.base_saturate Proofs.delta_functor.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Import Spec.pi_coquery.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_ytab {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_yalg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

(* ---- lists ---- *)

Lemma mfl_numbered_nth {A : Type} (l : list A) :
  forall m n x, In (n, x) (cq_numbered m l) ->
  m <= n /\ nth_error l (n - m) = Some x.
Proof.
  induction l as [| a l IH]; intros m n x H.
  - unfold cq_numbered in H. cbn in H. contradiction.
  - unfold cq_numbered in H. cbn [length seq combine] in H.
    destruct H as [H | H].
    + injection H as <- <-. split; [lia|]. rewrite Nat.sub_diag. reflexivity.
    + destruct (IH (Datatypes.S m) n x H) as [H1 H2]. split; [lia|].
      replace (n - m) with (Datatypes.S (n - Datatypes.S m)) by lia. exact H2.
Qed.

Lemma mfl_key_assoc {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  key_lookup Kd k l = Spec.base_term_type.assoc_lookup Kd k l.
Proof.
  induction l as [| [k' v'] l IH]; cbn; [reflexivity|].
  destruct (Kd k k'); [reflexivity | exact IH].
Qed.

Lemma mfl_first_go_lookup {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y}) :
  forall (l : list (K * X)) (seen : list K) (b : K * X),
  In b (cq_first_go Kd fst seen l) ->
  Spec.base_term_type.assoc_lookup Kd (fst b) l = Some (snd b).
Proof.
  induction l as [| [ka va] l IH]; intros seen b H; [destruct H|].
  pose proof (first_go_not_seen Kd fst ((ka, va) :: l) seen b H) as NS.
  cbn [cq_first_go fst] in H. cbn [Spec.base_term_type.assoc_lookup].
  destruct (existsb (fun k => if Kd ka k then true else false) seen) eqn:Hs.
  - apply (proj1 (existsb_key_in Kd _ _)) in Hs.
    destruct (Kd (fst b) ka) as [E | N].
    + exfalso. apply NS. rewrite E. exact Hs.
    + exact (IH seen b H).
  - destruct H as [<- | H].
    + cbn [fst snd]. destruct (Kd ka ka) as [_ | N]; [reflexivity | contradiction].
    + pose proof (first_go_not_seen Kd fst l (ka :: seen) b H) as NS'.
      destruct (Kd (fst b) ka) as [E | N].
      * exfalso. apply NS'. left. symmetry. exact E.
      * exact (IH (ka :: seen) b H).
Qed.

Lemma mfl_fks_from {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj) t k t2 :
  In (k, t2) (fks_from En_eq_dec Fk_eq_dec T t) ->
  Spec.base_term_type.assoc_lookup Fk_eq_dec k (Spec.base_schema.sch_fks T)
    = Some (t, t2).
Proof.
  unfold fks_from. intros H.
  apply in_map_iff in H as [[k' [a b]] [E Hin]]. cbn in E.
  injection E as -> ->.
  apply filter_In in Hin as [Hin Hf]. cbn in Hf.
  destruct (En_eq_dec a t) as [-> | _]; [| discriminate Hf].
  rewrite <- mfl_key_assoc.
  exact (Proofs.base_saturate.first_keys_key _ _ Fk_eq_dec _ _ (t, t2) Hin).
Qed.

(* ---- cq_run ---- *)

Section Run.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma mfl_opt {A : Type} (o : option A) w (a : A) :
  @cq_of_option V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A o w = cq_ok a ->
  o = Some a.
Proof.
  destruct o as [a'|]; cbn; intro H; [injection H as ->; reflexivity | discriminate H].
Qed.

Lemma mfl_ent_of (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}) :
  forall cs e c,
  cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs e = Some c ->
  In c cs /\ ce_en c = e.
Proof.
  induction cs as [| c0 cs IH]; intros e c H; cbn in H; [discriminate H|].
  destruct (En2_eq_dec e (ce_en c0)) as [E | N].
  - injection H as <-. split; [left; reflexivity | symmetry; exact E].
  - destruct (IH e c H) as [H1 H2]. split; [right; exact H1 | exact H2].
Qed.

(* Walking the shifted path k. p from j is walking p from k(j). *)
Lemma mfl_shift_walk {Gen Sk : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) k j j' :
  sat_fk Fk2_eq_dec JT k j = Some j' ->
  forall p b,
  cq_shift0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj k p = cq_ok b ->
  rsh_walk Fk2_eq_dec JT j b = rsh_walk Fk2_eq_dec JT j' p.
Proof.
  intros Hk p. induction p; intros b H; cbn [cq_shift0] in H; try discriminate H.
  - apply bind_inv in H as [x' [Hx H]]. injection H as <-.
    cbn [rsh_walk]. rewrite (IHp x' Hx). reflexivity.
  - injection H as <-. cbn [rsh_walk]. exact Hk.
Qed.
End Run.

(* ---- entities ---- *)

Section Ent.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Lemma mfl_ent_prep e sk0 c :
  cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = cq_ok c ->
  ce_en c = e /\ ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c = sk0 /\
  exists qY,
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (ce_ytab c, ce_yalg c, ce_delta c, qY).
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  split; [reflexivity|]. split; [reflexivity|]. exists qY. exact Hprep.
Qed.

Lemma mfl_coquery_inv Q :
  to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
  exists cs fks,
    cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M
        (cq_first_by En2_eq_dec (fun x => x)
           (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) 0 = cq_ok cs
    /\ cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
         (cq_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec gen_name sk_name cs)
         (cq_first_by Fk2_eq_dec fst
            (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)))
       = cq_ok fks
    /\ Spec.rel_query.q_fks Q = fks
    /\ Spec.rel_query.q_dst Q = Spec.base_mapping.map_dst M.
Proof.
  intros H. unfold to_coquery_n in H.
  apply bind_inv in H as [cs [Hcs H]]. cbn in H.
  apply bind_inv in H as [fks [Hfks H]]. cbn in H.
  apply bind_inv in H as [atts [Hatts H]]. cbn in H.
  injection H as <-.
  exists cs, fks. repeat split; assumption.
Qed.

(* The entity c of e among the built entities cs: its prep is cq_prep e. *)
Lemma mfl_ent_in cs e c :
  cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M
        (cq_first_by En2_eq_dec (fun x => x)
           (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) 0 = cq_ok cs ->
  cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs e = Some c ->
  exists qY,
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (ce_ytab c, ce_yalg c, ce_delta c, qY).
Proof.
  intros Hcs Hc.
  destruct (mfl_ent_of En2_eq_dec cs e c Hc) as [Hin He].
  destruct (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M _ _ _ Hcs) as [_ Hall].
  destruct (Hall c Hin) as [e0 [sk Hent]].
  destruct (mfl_ent_prep e0 sk c Hent) as [He0 [_ Hp]].
  rewrite He0 in He. subst e0. exact Hp.
Qed.

End Ent.

(* ---- nulls ---- *)

Lemma mfl_rsh_null {V Y Ty : Type} (Vd : forall x y : V, {x = y} + {x <> y})
    (sk_name : nat -> V) (v : V) :
  forall (l : list (Y * Ty)) m y, rsh_null Vd sk_name v m l = Some y ->
  exists i ty, sk_name i = v /\ m <= i /\ nth_error l (i - m) = Some (y, ty).
Proof.
  induction l as [| [p ty] l IH]; intros m y H; cbn in H; [discriminate H|].
  destruct (Vd (sk_name m) v) as [E | N].
  - injection H as <-. exists m, ty. split; [exact E|]. split; [lia|].
    rewrite Nat.sub_diag. reflexivity.
  - destruct (IH _ _ H) as [i [ty' [E [L N']]]]. exists i, ty'.
    split; [exact E|]. split; [lia|].
    replace (i - m) with (Datatypes.S (i - Datatypes.S m)) by lia. exact N'.
Qed.

Lemma mfl_index_null {Ty Att2 : Type} (Ad : forall x y : Att2, {x = y} + {x <> y})
    (p : talg_gen Empty_set Att2) :
  forall (l : list (talg_gen Empty_set Att2 * Ty)) n m,
  cq_index_null Ty Att2 Ad p l n = Some m ->
  exists ty, n <= m /\ nth_error l (m - n) = Some (p, ty).
Proof.
  induction l as [| [p' ty] l IH]; intros n m H; cbn in H; [discriminate H|].
  destruct (talg_gen_eq_dec Ad empty_set_eq_dec p p') as [E | N].
  - injection H as <-. subst p'. exists ty. split; [lia|].
    rewrite Nat.sub_diag. reflexivity.
  - destruct (IH _ _ H) as [ty' [L N']]. exists ty'. split; [lia|].
    replace (m - n) with (Datatypes.S (m - Datatypes.S n)) by lia. exact N'.
Qed.

Section Run2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma mfl_of_delta {A : Type}
    (r : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj A)
    f (a : A) :
  @cq_of_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A r f = cq_ok a ->
  r = Spec.delta_inst.dl_ok a.
Proof.
  destruct r as [a'|w]; cbn; intro H; [injection H as ->; reflexivity | discriminate H].
Qed.

(* Walking cq_shift k p from j is walking p from k(j). *)
Lemma mfl_shift_walk_all {Gen Sk : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) k j j' :
  sat_fk Fk2_eq_dec JT k j = Some j' ->
  forall p : term V Ty Sym Fk2 Att2 unit Empty_set Obj,
  rsh_walk Fk2_eq_dec JT j (cq_shift V Ty Sym Fk2 Att2 Obj k p)
    = rsh_walk Fk2_eq_dec JT j' p.
Proof.
  intros Hk p. induction p; cbn [cq_shift rsh_walk]; try reflexivity.
  - rewrite IHp. reflexivity.
  - exact Hk.
  - destruct s.
Qed.
End Run2.
