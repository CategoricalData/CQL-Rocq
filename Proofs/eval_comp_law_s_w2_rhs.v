(* Step ecl_s_w2 of eval-comp-law, helpers.
   Paths t_fk k1 (... (t_fk kn x)), how ev_trans1 and eval_intoX read
   them, and the representatives of the read-back tables T2. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_comp_law_s_read.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* The path t_fk k1 (t_fk k2 (... t)), the keys outside-in. *)
Fixpoint w2_wrap {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : term V Ty Sym Fk Att Gen Sk Obj :=
  match ks with
  | [] => t
  | k :: ks' => t_fk k (w2_wrap ks' t)
  end.

Lemma w2_wrap_app {V Ty Sym Fk Att Gen Sk Obj : Type} (ks ls : list Fk)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  w2_wrap (ks ++ ls) t = w2_wrap ks (w2_wrap ls t).
Proof. induction ks as [|k ks IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma w2_trans1_wrap {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) done
    (t : term V Ty Sym Fk1 Att1 V V Obj) u (ks : list Fk1) :
  ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done t
    = ev_ok (Some u) ->
  ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done
    (w2_wrap ks t) = ev_ok (Some (w2_wrap ks u)).
Proof.
  intro H. induction ks as [|k ks IH]; cbn [w2_wrap]; [exact H|].
  cbn [ev_trans1]. rewrite IH. reflexivity.
Qed.

(* A term with a path is a path over a variable or a generator. *)
Lemma w2_path_shape {V Ty Sym Fk2 Att2 Obj : Type}
    (t : term V Ty Sym Fk2 Att2 V V Obj) ks :
  Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj t
    = Some ks ->
  exists x, t = w2_wrap ks (t_var x) \/ t = w2_wrap ks (t_gen x).
Proof.
  revert ks. induction t as [x|f args|a t0 IH0|k t0 IH0|g|s|o ty];
    intros ks H; cbn in H; try discriminate.
  - injection H as <-. exists x. left. reflexivity.
  - destruct (Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj t0)
      as [l|] eqn:E0; [|discriminate].
    injection H as <-. destruct (IH0 _ eq_refl) as (x & [->| ->]); exists x;
      [left|right]; reflexivity.
  - injection H as <-. exists g. right. reflexivity.
Qed.

Lemma w2_path_wrap {V Ty Sym Fk2 Att2 Obj : Type}
    (ks : list Fk2) (g : V) :
  Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj
    (w2_wrap ks (t_gen g)) = Some ks.
Proof. induction ks as [|k ks IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma w2_get0_wrap {V Ty Sym Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (ks : list Fk2) (g : V) :
  Spec.eval_query_comp.qc_get0 V Ty Sym Fk2 Att2 Obj
    V_eq_dec (w2_wrap ks (t_gen g)) = Some g.
Proof.
  assert (H : Spec.eval_query_comp.qc_gens2 V Ty Sym Fk2 Att2 Obj
                (w2_wrap ks (t_gen g)) = [g]).
  { induction ks as [|k ks IH]; cbn; [reflexivity|exact IH]. }
  unfold Spec.eval_query_comp.qc_get0. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Key lists.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma w2_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k x :
  key_lookup dec k l = Some x -> In (k, x) l.
Proof.
  induction l as [|[k' x'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [<-|N]; [intro H; injection H as <-; left; reflexivity|].
  intro H. right. exact (IH H).
Qed.

Lemma w2_kl_unique {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k x :
  In (k, x) l -> (forall z, In (k, z) l -> z = x) -> key_lookup dec k l = Some x.
Proof.
  induction l as [|[k' x'] l IH]; cbn; [intros []|]. intros Hin Hu.
  destruct (dec k k') as [<-|N].
  - f_equal. apply Hu. left. reflexivity.
  - apply IH.
    + destruct Hin as [E0|Hin]; [injection E0 as E1 _; congruence|exact Hin].
    + intros z Hz. apply Hu. right. exact Hz.
Qed.

(* ------------------------------------------------------------------ *)
(* The read-back tables.                                               *)
(* ------------------------------------------------------------------ *)

Section ReadBack.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation IDX := (ecl_index V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
Local Abbreviation NUM := (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
Local Abbreviation RID := (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

Lemma w2_num_in (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (R : row) j :
  RID o1 R = Some j -> In (j, R) (NUM o1).
Proof.
  intro Hj. unfold NUM.
  apply (Proofs.eval_comp_law_s_read.ecl_read_s_number_iff V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  destruct (Proofs.eval_comp_law_s_read.ecl_read_s_index_spec V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    R _ 0 j Hj) as [_ Hn].
  exists j. rewrite Nat.sub_0_r in Hn. split; [exact Hn|split; [reflexivity|exact Hj]].
Qed.

Lemma w2_num_key (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (R S : row) j :
  In (j, R) (NUM o1) -> In (j, S) (NUM o1) -> R = S.
Proof.
  intros H1 H2. unfold NUM in H1, H2.
  apply Proofs.eval_comp_law_s_read.ecl_read_s_number_iff in H1 as (k1 & _ & _ & I1).
  apply Proofs.eval_comp_law_s_read.ecl_read_s_number_iff in H2 as (k2 & _ & _ & I2).
  exact (Proofs.eval_comp_law_s_read.ecl_read_s_index_inj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    _ _ _ _ I1 I2).
Qed.

Lemma w2_rid_total (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (R : row) :
  In R (ecl_rows o1) -> exists j, RID o1 R = Some j.
Proof.
  intro H. exact (Proofs.eval_comp_law_s_read.ecl_read_s_index_total V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec R _ H 0).
Qed.

Lemma w2_read_repr (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    T2 A2 (R : row) j :
  ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
  RID o1 R = Some j ->
  sat_repr T2 j = Some (t_gen R).
Proof.
  intros Hr Hj. unfold ecl_read, ecl_tables in Hr.
  destruct (ecl_fks _ _ _ _ _ _ _ _ _ o1) as [fks|er]; [|discriminate].
  injection Hr as <- _. unfold sat_repr. cbn [sat_rows].
  rewrite (w2_kl_unique Nat.eq_dec _ j (er_en R, t_gen R)).
  - reflexivity.
  - exact (in_map (fun p => (fst p, (er_en (snd p), t_gen (snd p)))) _ (j, R)
             (w2_num_in o1 R j Hj)).
  - intros z Hz. apply in_map_iff in Hz as ([j' S] & E0 & Hin).
    cbn in E0. injection E0 as -> <-.
    rewrite (w2_num_key o1 S R j Hin (w2_num_in o1 R j Hj)). reflexivity.
Qed.

End ReadBack.

Print Assumptions w2_read_repr.
Print Assumptions w2_trans1_wrap.
Print Assumptions w2_path_shape.
