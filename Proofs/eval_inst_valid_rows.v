(* Helper file for piece eval-inst-valid.
   The rows of one target entity, read off a finished eval_inst run:
   their shape (a starting row extended along the FROM variables by
   rows of I) and that they are pairwise distinct.
   Nothing here is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_collage Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_inst_valid.
From CqlCoq Require Spec.pi_universal Spec.pi_inst.
From CqlCoq Require Proofs.base_saturate Proofs.eval_functor.
From CqlCoq Require Import Proofs.eval_comp_law_loop.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Lists.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma evr_f2_in {A B : Type} (R : A -> B -> Prop) xs ys :
  Forall2 R xs ys -> forall y, In y ys -> exists x, In x xs /\ R x y.
Proof.
  induction 1 as [|x y xs ys Hr _ IH]; intros y0 Hy; [contradiction|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity | exact Hr].
  - destruct (IH y0 Hy) as [x0 [Hx0 Hr0]]. exists x0. split; [right; exact Hx0 | exact Hr0].
Qed.

Lemma evr_nodup_concat {A B : Type} (f : A -> B -> Prop) (xs : list A)
    (ls : list (list B)) :
  Forall2 (fun x l => NoDup l /\ forall b, In b l -> f x b) xs ls ->
  NoDup xs -> (forall x x' b, f x b -> f x' b -> x = x') ->
  NoDup (concat ls).
Proof.
  intros H2 Hnd Hf. induction H2 as [|x l xs ls [Hl Hlf] H2 IH]; [constructor|].
  cbn [concat]. inversion Hnd as [|? ? Hnin Hnd']; subst.
  apply NoDup_app; [exact Hl | exact (IH Hnd') |].
  intros b Hb Hb'. apply in_concat in Hb' as [l' [Hl' Hb']].
  destruct (evr_f2_in _ _ _ H2 l' Hl') as [x' [Hx' [_ Hf']]].
  apply Hnin. rewrite (Hf x x' b (Hlf b Hb) (Hf' b Hb')). exact Hx'.
Qed.

Lemma evr_nodup_map_fst_filter {A B : Type} (p : A * B -> bool) (l : list (A * B)) :
  NoDup (map fst l) -> NoDup (map fst (filter p l)).
Proof.
  induction l as [|a l IH]; intro H; [constructor|].
  cbn in H. inversion H as [|? ? Hnin Hnd]; subst.
  cbn. destruct (p a).
  - cbn. constructor; [|exact (IH Hnd)].
    intro Hin. apply Hnin. apply in_map_iff in Hin as [a' [Ha' Hin]].
    apply filter_In in Hin as [Hin _]. rewrite <- Ha'. apply in_map. exact Hin.
  - exact (IH Hnd).
Qed.

(* ------------------------------------------------------------------ *)
(* Rows.                                                               *)
(* ------------------------------------------------------------------ *)

Lemma evr_row_eta {V Ty En2 Sym Fk1 Att1 Gen Sk Obj : Type}
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  r = mk_eval_row (er_en r) (er_cells r).
Proof. destruct r; reflexivity. Qed.

Lemma evr_push_inj {V Ty En2 Sym Fk1 Att1 Gen Sk Obj : Type}
    (t t' : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) v x v' x' :
  ecl_push t v x = ecl_push t' v' x' -> t = t' /\ x = x'.
Proof.
  unfold ecl_push. intro H. injection H as He Hv Hx Hc.
  split; [|exact Hx].
  rewrite (evr_row_eta t), (evr_row_eta t'), He, Hc. reflexivity.
Qed.

(* The cells of a row extended along vs by xs. *)
Definition evr_cells {V Ty Sym Fk1 Att1 Gen Sk Obj : Type} (vs : list V)
    (xs : list nat) : list (V * eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj) :=
  rev (map (fun p => (fst p, @inl nat (term V Ty Sym Fk1 Att1 Gen Sk Obj) (snd p)))
           (combine vs xs)).

Lemma evr_ext_cells {V Ty En2 Sym Fk1 Att1 Gen Sk Obj : Type} :
  forall (vs : list V) (t : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) xs,
  ecl_ext t vs xs = mk_eval_row (er_en t) (evr_cells vs xs ++ er_cells t).
Proof.
  induction vs as [|v vs IH]; intros t xs.
  - cbn. apply evr_row_eta.
  - destruct xs as [|x xs]; [cbn; apply evr_row_eta|].
    cbn [ecl_ext]. rewrite IH. unfold evr_cells. cbn [combine map rev].
    rewrite <- app_assoc. reflexivity.
Qed.

Section Block.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec  : forall x y : V,   {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}).
  Context (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).

  Lemma evr_extend_nodup (done : list V) (v : V) (en : En1) (tuples ts : list row) :
    E.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (v :: done) v en tuples = E.ev_ok ts ->
    NoDup tuples -> NoDup (sat_en En1_eq_dec T en) -> NoDup ts.
  Proof.
    intros H Hnd Hen. unfold E.ev_extend in H.
    apply ecl_bind_inv in H as [ls [Hls H]]. cbn beta in H. injection H as <-.
    apply ecl_map_forall2 in Hls.
    apply (evr_nodup_concat (fun t r => exists x, r = ecl_push t v x) tuples ls);
      [| exact Hnd |].
    - eapply Forall2_impl; [|exact Hls]. intros t l Hf. cbn beta in Hf.
      apply ecl_bind_inv in Hf as [ls2 [Hls2 Hf]]. cbn beta in Hf.
      injection Hf as <-. apply ecl_map_forall2 in Hls2.
      assert (HF : Forall2 (fun x l => NoDup l /\ forall r, In r l -> r = ecl_push t v x)
                     (sat_en En1_eq_dec T en) ls2).
      { eapply Forall2_impl; [|exact Hls2]. intros x l2 Hf2. cbn beta in Hf2.
        apply ecl_bind_inv in Hf2 as [keep [_ Hf2]]. cbn beta in Hf2.
        destruct keep; injection Hf2 as <-.
        - split; [constructor; [intros []|constructor]|].
          intros r [<-|[]]. reflexivity.
        - split; [constructor | intros r []]. }
      split.
      + apply (evr_nodup_concat (fun x r => r = ecl_push t v x) _ _ HF Hen).
        intros x x' r -> Hr. exact (proj2 (evr_push_inj _ _ _ _ _ _ Hr)).
      + intros r Hr. apply in_concat in Hr as [l2 [Hl2 Hr]].
        destruct (evr_f2_in _ _ _ HF l2 Hl2) as [x [_ [_ Hx]]].
        exists x. exact (Hx r Hr).
    - intros t t' r [x ->] [x' Hx']. exact (proj1 (evr_push_inj _ _ _ _ _ _ Hx')).
  Qed.

  Lemma evr_loop_nodup (Hsat : forall en, NoDup (sat_en En1_eq_dec T en)) :
    forall (plan : list (V * En1)) (done : list V) (tuples rows : list row),
    E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (ecl_ent_plan plan) done tuples = E.ev_ok rows ->
    NoDup tuples -> NoDup rows.
  Proof.
    induction plan as [|[v en] plan IH]; intros done tuples rows H Hnd.
    - cbn in H. injection H as <-. exact Hnd.
    - cbn [ecl_ent_plan map E.ev_loop fst snd] in H.
      apply ecl_bind_inv in H as [ts [Hts H]]. cbn beta in H.
      exact (IH _ _ _ H (evr_extend_nodup _ _ _ _ _ Hts Hnd (Hsat en))).
  Qed.

End Block.

Lemma evr_sat_en_nodup {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  NoDup (map fst (sat_rows T)) -> forall en, NoDup (sat_en En_eq_dec T en).
Proof.
  intros H en. unfold sat_en, rows_of. rewrite map_map. cbn.
  exact (evr_nodup_map_fst_filter _ _ H).
Qed.

(* A FROM clause with no type-sorted variable is its entity plan. *)
Lemma evr_from_ent {V Ty En1 : Type} (l : list (V * (En1 + Ty))) :
  qb_sks_of l = [] -> l = ecl_ent_plan (qb_gens_of l).
Proof.
  induction l as [|[x [en|ty]] l IH]; cbn; intro H.
  - reflexivity.
  - f_equal. exact (IH H).
  - discriminate H.
Qed.

Lemma evr_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k') as [<-|_].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

(* The rows of a target entity e, read off a finished eval_inst run:
   the loop of its block from the one empty row of e. *)
Lemma evr_block_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (e : En2) (b : q_block V Ty En1 Sym Fk1 Att1 Obj) vs rs :
  E.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Q T A q = E.ev_ok o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  vs = map fst (qb_from b)
  /\ E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
       T q b (qb_from b) [] [mk_eval_row e []] = E.ev_ok rs.
Proof.
  intros H Hb Hl. unfold E.eval_inst in H.
  apply ecl_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
  apply ecl_bind_inv in H as [fks [_ H]]. cbn beta in H.
  apply ecl_bind_inv in H as [atts [_ H]]. cbn beta in H.
  injection H as <-. cbn [E.evo_ens] in Hl.
  apply evr_assoc_in in Hl. unfold E.ev_ens in Hens.
  destruct (ecl_map_in _ _ _ Hens _ Hl) as [e' [_ Hf]]. cbn beta in Hf.
  apply ecl_bind_inv in Hf as [b' [Hb' Hf]].
  destruct (q_block_of En2_eq_dec Q e') eqn:E'; cbn in Hb'; [|discriminate Hb'].
  injection Hb' as <-.
  apply ecl_bind_inv in Hf as [pr [Hpr Hf]]. cbn beta in Hf.
  injection Hf as -> ->.
  rewrite Hb in E'. injection E' as <-.
  unfold E.ev_block in Hpr.
  destruct (E.ev_first_type_var _ _ _ _ _ _ _ b) as [[x ty]|];
    [discriminate Hpr|].
  apply ecl_bind_inv in Hpr as [rs' [Hloop Hpr]]. injection Hpr as <- <-.
  split; [reflexivity | exact Hloop].
Qed.

(* ------------------------------------------------------------------ *)
(* Facts about lists, terms and tables.                                *)
(* ------------------------------------------------------------------ *)

Lemma evr_lookup_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  NoDup (map fst l) -> In (k, v) l -> assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intros Hnd Hin; [contradiction|].
  inversion Hnd as [|? ? Hnot Hnd']; subst.
  destruct (dec k k') as [->|Hne].
  - destruct Hin as [Heq|Hin]; [injection Heq as <-; reflexivity|].
    exfalso. apply Hnot. exact (in_map fst _ _ Hin).
  - destruct Hin as [Heq|Hin]; [injection Heq as Hk _; congruence|].
    exact (IH Hnd' Hin).
Qed.

Lemma evr_combine_eq {A B : Type} (vs : list A) :
  forall (xs xs' : list B),
  length xs = length vs -> length xs' = length vs ->
  (forall v x x', In (v, x) (combine vs xs) -> In (v, x') (combine vs xs') -> x = x') ->
  xs = xs'.
Proof.
  induction vs as [|v vs IH]; intros [|x xs] [|x' xs'] H1 H2 Hf; cbn in H1, H2;
    try discriminate; [reflexivity|].
  f_equal.
  - apply (Hf v); left; reflexivity.
  - apply IH; [congruence | congruence |].
    intros w y y' Hy Hy'. apply (Hf w); right; assumption.
Qed.

Lemma evr_cells_keys {V Ty Sym Fk1 Att1 Gen Sk Obj : Type} (vs : list V) :
  forall xs : list nat, length xs = length vs ->
  map fst (@evr_cells V Ty Sym Fk1 Att1 Gen Sk Obj vs xs) = rev vs.
Proof.
  induction vs as [|v vs IH]; intros [|x xs] H; cbn in H; try discriminate;
    [reflexivity|].
  unfold evr_cells in *. cbn [combine map rev]. rewrite map_app.
  rewrite IH by (injection H as H; exact H). reflexivity.
Qed.

Lemma evr_cells_lookup {V Ty Sym Fk1 Att1 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (vs : list V) (xs : list nat) v x :
  NoDup vs -> length xs = length vs -> In (v, x) (combine vs xs) ->
  assoc_lookup V_eq_dec v (@evr_cells V Ty Sym Fk1 Att1 Gen Sk Obj vs xs)
  = Some (inl x).
Proof.
  intros Hnd Hlen Hin. apply evr_lookup_nodup.
  - rewrite (evr_cells_keys vs xs Hlen). apply NoDup_rev. exact Hnd.
  - unfold evr_cells. apply -> in_rev.
    exact (in_map (fun p => (fst p, inl (snd p))) _ _ Hin).
Qed.

Lemma evr_nf_no_objs {V Ty En Sym Fk Att Gen Sk Obj : Type} Fk_eq_dec Gen_eq_dec
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  forall x, talg_nf Fk_eq_dec Gen_eq_dec T t = Some x -> term_objs t = [].
Proof.
  induction t; intros x0 H; cbn [talg_nf term_objs] in H |- *;
    try discriminate; try reflexivity.
  destruct (talg_nf Fk_eq_dec Gen_eq_dec T t) as [y|] eqn:E; [|discriminate].
  eauto.
Qed.

Lemma evr_sat_row_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) n t :
  sat_repr T n = Some t -> exists en, In (n, (en, t)) (sat_rows T).
Proof.
  unfold sat_repr.
  destruct (key_lookup Nat.eq_dec n (sat_rows T)) as [[en t0]|] eqn:E;
    [|discriminate].
  intro H. injection H as <-. exists en.
  exact (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ E).
Qed.

Lemma evr_pu_nil {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u v : term V Ty Sym Fk Att Gen Sk Obj) :
  term_objs u = [] -> term_objs v = [] ->
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] u v
  <-> pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec En_eq_dec P u v.
Proof.
  intros Hu Hv.
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with,
    Spec.pi_universal.pu_term_values, pres_provable.
  cbn [flat_map app]. rewrite Hu, Hv.
  cbn [app filter Spec.pi_inst.pi_dec_collage]. reflexivity.
Qed.

(* The images of a row, as the local fixpoint of evv_row_tf. *)
Section Imgs.
  Context {V Ty En1 En2 Sym Fk1 Att1 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).

  Fixpoint evr_imgs (gs : list (V * En1))
      : option (list (V * term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
    match gs with
    | [] => Some []
    | (x, _) :: gs' =>
        match assoc_lookup V_eq_dec x (er_cells r) with
        | Some (inl n) =>
            match sat_repr T n, evr_imgs gs' with
            | Some t, Some l => Some ((x, t) :: l)
            | _, _ => None
            end
        | _ => None
        end
    end.

  Lemma evr_imgs_in : forall gs l, evr_imgs gs = Some l ->
    forall y t, In (y, t) l ->
    exists n, assoc_lookup V_eq_dec y (er_cells r) = Some (inl n)
              /\ sat_repr T n = Some t.
  Proof.
    induction gs as [|[x en] gs IH]; cbn; intros l H y t Hin.
    - injection H as <-. contradiction.
    - destruct (assoc_lookup V_eq_dec x (er_cells r)) as [[n|c]|] eqn:Ex;
        try discriminate.
      destruct (sat_repr T n) as [t0|] eqn:Et; [|discriminate].
      destruct (evr_imgs gs) as [l0|] eqn:El; [|discriminate].
      injection H as <-. destruct Hin as [Heq|Hin].
      + injection Heq as -> ->. exists n. split; assumption.
      + exact (IH _ eq_refl _ _ Hin).
  Qed.

  Lemma evr_imgs_keys : forall gs l, evr_imgs gs = Some l -> map fst l = map fst gs.
  Proof.
    induction gs as [|[x en] gs IH]; cbn; intros l H.
    - injection H as <-. reflexivity.
    - destruct (assoc_lookup V_eq_dec x (er_cells r)) as [[n|c]|] eqn:Ex;
        try discriminate.
      destruct (sat_repr T n) as [t0|] eqn:Et; [|discriminate].
      destruct (evr_imgs gs) as [l0|] eqn:El; [|discriminate].
      injection H as <-. cbn. rewrite (IH _ eq_refl). reflexivity.
  Qed.

  Lemma evr_imgs_some : forall gs,
    (forall x en, In (x, en) gs ->
       exists n t, assoc_lookup V_eq_dec x (er_cells r) = Some (inl n)
                   /\ sat_repr T n = Some t) ->
    exists l, evr_imgs gs = Some l.
  Proof.
    induction gs as [|[x en] gs IH]; intro Hall.
    - exists []. reflexivity.
    - destruct (Hall x en (or_introl eq_refl)) as (n & t & Hx & Ht).
      destruct IH as [l Hl].
      { intros x0 en0 H0. exact (Hall x0 en0 (or_intror H0)). }
      exists ((x, t) :: l). cbn. rewrite Hx, Ht, Hl. reflexivity.
  Qed.

End Imgs.

Lemma evr_row_tf_eq {V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (S : schema V Ty En1 Sym Fk1 Att1 Obj) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  evv_row_tf V_eq_dec S b I T r
  = match evr_imgs V_eq_dec T r (qb_gens_of (qb_from b)) with
    | Some l => Some (Build_transform (qb_frozen S b) I l [])
    | None => None
    end.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The rows of one block: shape, distinctness, injectivity.           *)
(* ------------------------------------------------------------------ *)

Section Rows.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (src_java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict).
  Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
          (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
          (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
          (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
          (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
          (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (S : schema V Ty En1 Sym Fk1 Att1 Obj)
          (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation passes :=
    (@ecl_passes V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec T q b).

  Lemma evr_passes_len : forall plan (t : row) xs done,
    passes t plan xs done -> length xs = length plan.
  Proof.
    induction plan as [|[v en] plan IH]; intros t xs done H;
      destruct xs as [|x xs]; cbn in H |- *; try contradiction; try reflexivity.
    f_equal. exact (IH _ _ _ (proj2 (proj2 H))).
  Qed.

  Lemma evr_passes_sat : forall plan (t : row) xs done,
    passes t plan xs done ->
    forall v en x, In ((v, en), x) (combine plan xs) -> In x (sat_en En1_eq_dec T en).
  Proof.
    induction plan as [|[v0 en0] plan IH]; intros t xs done H v en x Hin;
      destruct xs as [|x0 xs]; cbn in H, Hin; try contradiction.
    destruct H as (Hx & _ & Hp). destruct Hin as [Heq|Hin].
    - injection Heq as -> -> ->. exact Hx.
    - exact (IH _ _ _ Hp _ _ _ Hin).
  Qed.

  Lemma evr_row_shape (e : En2) (rs : list row) :
    qb_sks_of (qb_from b) = [] ->
    E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (qb_from b) [] [mk_eval_row e []] = E.ev_ok rs ->
    forall r, In r rs <->
      exists xs, passes (mk_eval_row e []) (qb_gens_of (qb_from b)) xs []
                 /\ r = mk_eval_row e (evr_cells (map fst (qb_gens_of (qb_from b))) xs).
  Proof.
    intros Hsk H r. rewrite (evr_from_ent _ Hsk) in H.
    rewrite (loop_char V_eq_dec En1_eq_dec T q b _ _ _ _ H r).
    split.
    - intros (t & xs & [<-|[]] & Hp & ->). exists xs. split; [exact Hp|].
      rewrite evr_ext_cells. cbn. rewrite app_nil_r. reflexivity.
    - intros (xs & Hp & ->). exists (mk_eval_row e []), xs.
      split; [left; reflexivity|]. split; [exact Hp|].
      rewrite evr_ext_cells. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma evr_rows_nodup (e : En2) (rs : list row) :
    qb_sks_of (qb_from b) = [] ->
    E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (qb_from b) [] [mk_eval_row e []] = E.ev_ok rs ->
    NoDup (map fst (sat_rows T)) -> NoDup rs.
  Proof.
    intros Hsk H Hsat. rewrite (evr_from_ent _ Hsk) in H.
    refine (evr_loop_nodup V_eq_dec En1_eq_dec T q b
              (evr_sat_en_nodup En1_eq_dec T Hsat) _ _ _ _ H _).
    constructor; [intros [] | constructor].
  Qed.

  Lemma evr_rows_inj (e : En2) (rs : list row)
      (Hsk : qb_sks_of (qb_from b) = [])
      (Hloop : E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
                 En1_eq_dec T q b (qb_from b) [] [mk_eval_row e []] = E.ev_ok rs)
      (Hnd : NoDup (map fst (qb_gens_of (qb_from b))))
      (Hobj : forall n t, sat_repr T n = Some t -> term_objs t = [])
      (Hrows : forall n m en en' t t',
         In (n, (en, t)) (sat_rows T) -> In (m, (en', t')) (sat_rows T) ->
         pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I t t' -> n = m) :
    forall r r' h h', In r rs -> In r' rs ->
      evv_row_tf V_eq_dec S b I T r = Some h ->
      evv_row_tf V_eq_dec S b I T r' = Some h' ->
      evv_tf_same src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        h h' ->
      r = r'.
  Proof.
    intros r r' h h' Hr Hr' Hh Hh' Hsame.
    pose proof (evr_row_shape e rs Hsk Hloop) as Hsh.
    apply Hsh in Hr as (xs & Hp & ->). apply Hsh in Hr' as (xs' & Hp' & ->).
    clear Hsh.
    rewrite evr_row_tf_eq in Hh, Hh'.
    destruct (evr_imgs V_eq_dec T _ (qb_gens_of (qb_from b))) as [l|] eqn:El
      in Hh; [|discriminate Hh].
    destruct (evr_imgs V_eq_dec T _ (qb_gens_of (qb_from b))) as [l'|] eqn:El'
      in Hh'; [|discriminate Hh'].
    injection Hh as <-. injection Hh' as <-.
    destruct Hsame as (_ & _ & Hg & _).
    cbn [tf_src tf_dst qb_frozen inst_gens] in Hg.
    pose proof (evr_passes_len _ _ _ _ Hp) as Hl1.
    pose proof (evr_passes_len _ _ _ _ Hp') as Hl2.
    set (vars := map fst (qb_gens_of (qb_from b))) in *.
    assert (Hlv : length vars = length (qb_gens_of (qb_from b)))
      by (unfold vars; apply length_map).
    assert (xs = xs') as <-; [|reflexivity].
    apply (evr_combine_eq vars); [congruence | congruence |].
    intros v x x' Hx Hx'.
    assert (Hk : has_key (qb_gens_of (qb_from b)) v).
    { apply in_combine_l in Hx. unfold vars in Hx.
      apply in_map_iff in Hx as [[v0 en] [Hv Hin]]. cbn in Hv. subst v0.
      exists en. exact Hin. }
    destruct (Hg v Hk) as (t & t' & Ht & Ht' & Hprov).
    unfold tf_gen_img in Ht, Ht'. cbn [tf_gens] in Ht, Ht'.
    apply evr_assoc_in in Ht. apply evr_assoc_in in Ht'.
    destruct (evr_imgs_in _ _ _ _ _ El _ _ Ht) as (n & Hn & Hrep).
    destruct (evr_imgs_in _ _ _ _ _ El' _ _ Ht') as (n' & Hn' & Hrep').
    cbn [er_cells] in Hn, Hn'.
    rewrite (evr_cells_lookup V_eq_dec vars xs v x Hnd ltac:(congruence) Hx) in Hn.
    rewrite (evr_cells_lookup V_eq_dec vars xs' v x' Hnd ltac:(congruence) Hx') in Hn'.
    injection Hn as <-. injection Hn' as <-.
    destruct (evr_sat_row_in _ _ _ Hrep) as [en1 Hin1].
    destruct (evr_sat_row_in _ _ _ Hrep') as [en2 Hin2].
    apply (Hrows _ _ _ _ _ _ Hin1 Hin2).
    refine (proj1 (evr_pu_nil src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                     En1_eq_dec I t t' (Hobj _ _ Hrep) (Hobj _ _ Hrep')) _).
    exact Hprov.
  Qed.

End Rows.

Lemma evr_ent_plan_keys {V Ty En1 : Type} (l : list (V * En1)) :
  map fst (@ecl_ent_plan V Ty En1 l) = map fst l.
Proof.
  unfold ecl_ent_plan. rewrite map_map. reflexivity.
Qed.

(* Part (c) of eval_rows_transforms, assembled from the scope. *)
Lemma evr_part_c {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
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
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  NoDup rs
  /\ (forall r r' h h',
        In r rs -> In r' rs ->
        evv_row_tf V_eq_dec (q_src Q) b I T r = Some h ->
        evv_row_tf V_eq_dec (q_src Q) b I T r' = Some h' ->
        evv_tf_same src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec En1_eq_dec h h' -> r = r').
Proof.
  intros Hsc Hb Hl.
  destruct Hsc as (_ & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & _ & _ & _ & _
                   & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & _ & _ & Hrows & _).
  destruct (evr_block_rows V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o e b vs rs
              Hev Hb Hl) as (_ & Hloop).
  pose proof (Hsk e b Hb) as Hsk'.
  split.
  - exact (evr_rows_nodup V_eq_dec En1_eq_dec T q b e rs Hsk' Hloop Hnd).
  - intros r r' h h' Hr Hr' Hh Hh' Hs.
    refine (evr_rows_inj src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              (q_src Q) I T q b e rs Hsk' Hloop _ _ Hrows r r' h h' Hr Hr' Hh Hh' Hs).
    + pose proof (Hfd e b Hb) as Hfd'.
      rewrite (evr_from_ent _ Hsk'), evr_ent_plan_keys in Hfd'. exact Hfd'.
    + intros n t Hn.
      exact (evr_nf_no_objs Fk1_eq_dec Gen_eq_dec T t n
               (Proofs.eval_functor.sat_inst_repr_nf En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec d fuel I T n t Hsat Hn)).
Qed.
