(* Proofs for piece eval-query-check. Statements: Spec/eval_query_check.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside Spec.base_term Spec.base_term_type Spec.base_transform_check
  Spec.base_decide Spec.base_collage Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.rel_query Spec.eval_query_check.

(* ------------------------------------------------------------------ *)
(* Generic helpers (no spec definitions).                              *)
(* ------------------------------------------------------------------ *)

Lemma eqc_first_none_iff {A B : Type} (f : A -> option B) (l : list A) :
  eqc_first f l = None <-> forall x, In x l -> f x = None.
Proof.
  induction l as [|x l IH]; simpl.
  - split; [intros _ y Hy; contradiction | intros _; reflexivity].
  - destruct (f x) as [b|] eqn:Hfx.
    + split; [discriminate | intros H; specialize (H x (or_introl eq_refl)); congruence].
    + rewrite IH. split.
      * intros H y [<-|Hy]; [exact Hfx | apply H; exact Hy].
      * intros H y Hy. apply H. right. exact Hy.
Qed.

Lemma assoc_in_of_lookup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - discriminate.
  - destruct (dec k k') as [e|n]; intro H.
    + injection H as <-. subst k'. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma lookup_of_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (v : X) (l : list (K * X)) :
  In (k, v) l -> exists v', assoc_lookup dec k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - intros [].
  - intros [H|H].
    + injection H as Hk Hv. subst k' v'.
      destruct (dec k k) as [_|n].
      * exists v. reflexivity.
      * exfalso. apply n. reflexivity.
    + destruct (dec k k') as [_|_].
      * exists v'. reflexivity.
      * apply IH. exact H.
Qed.

Lemma has_key_iff_lookup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list (K * X)) :
  has_key l k <-> exists v, assoc_lookup dec k l = Some v.
Proof.
  split.
  - intros [v Hin]. exact (lookup_of_in dec k v l Hin).
  - intros [v Hv]. exists v. apply assoc_in_of_lookup with (dec := dec). exact Hv.
Qed.

Lemma mem_dec_iff {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (dec x y) as [e|n]; simpl.
    + split; [intros _; left; symmetry; exact e | intros _; reflexivity].
    + rewrite IH. split.
      * intro H. right. exact H.
      * intros [H|H]; [exfalso; apply n; symmetry; exact H | exact H].
Qed.

Lemma sort_eqb_iff {Ty En : Type} (Td : forall x y : Ty, {x = y} + {x <> y})
    (Ed : forall x y : En, {x = y} + {x <> y}) (s1 s2 : sort Ty En) :
  sort_eqb Td Ed s1 s2 = true <-> s1 = s2.
Proof.
  split.
  - destruct s1 as [a|a]; destruct s2 as [b|b]; unfold sort_eqb; intro H;
      try discriminate H.
    + destruct (Td a b); [congruence | discriminate H].
    + destruct (Ed a b); [congruence | discriminate H].
  - intros <-. destruct s1 as [a|a]; unfold sort_eqb.
    + destruct (Td a a) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
    + destruct (Ed a a) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
Qed.

Lemma opt_bind_none {A : Type} (x y : option A) :
  (match x with Some e => Some e | None => y end) = None <-> x = None /\ y = None.
Proof.
  destruct x as [e|]; simpl; split.
  - intro H. discriminate H.
  - intros [H _]. discriminate H.
  - intro H. split; [reflexivity | exact H].
  - intros [_ H]. exact H.
Qed.


Lemma and_iff2 (A B C D : Prop) : (A <-> B) -> (C <-> D) -> (A /\ C <-> B /\ D).
Proof. tauto. Qed.

Lemma part_iff_has {K X Y B : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l1 : list (K * X)) (l2 : list (K * Y)) (mk : K * X -> B) :
  (forall p, In p l1 ->
     match assoc_lookup dec (fst p) l2 with Some _ => None | None => Some (mk p) end = None)
  <-> (forall a, has_key l1 a -> has_key l2 a).
Proof.
  split.
  - intros H a [v Hv]. specialize (H (a, v) Hv). simpl in H.
    apply has_key_iff_lookup with (dec := dec).
    destruct (assoc_lookup dec a l2) as [y|] eqn:E; [exists y; reflexivity | discriminate H].
  - intros H [a v] Hp. simpl.
    destruct (proj1 (has_key_iff_lookup dec a l2) (H a (ex_intro _ v Hp))) as [y Hy].
    rewrite Hy. reflexivity.
Qed.

Lemma part_iff_list {K Y B : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l1 : list K) (l2 : list (K * Y)) (mk : K -> B) :
  (forall p, In p l1 ->
     match assoc_lookup dec p l2 with Some _ => None | None => Some (mk p) end = None)
  <-> (forall a, In a l1 -> has_key l2 a).
Proof.
  split.
  - intros H a Ha. specialize (H a Ha).
    apply has_key_iff_lookup with (dec := dec).
    destruct (assoc_lookup dec a l2) as [y|] eqn:E; [exists y; reflexivity | discriminate H].
  - intros H a Ha.
    destruct (proj1 (has_key_iff_lookup dec a l2) (H a Ha)) as [y Hy].
    rewrite Hy. reflexivity.
Qed.

Lemma part_iff_mem {K X B : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l1 : list (K * X)) (l2 : list K) (mk : K * X -> B) :
  (forall p, In p l1 -> (if mem_dec dec (fst p) l2 then None else Some (mk p)) = None)
  <-> (forall a, has_key l1 a -> In a l2).
Proof.
  split.
  - intros H a [v Hv]. specialize (H (a, v) Hv). simpl in H.
    destruct (mem_dec dec a l2) eqn:E.
    + apply mem_dec_iff in E. exact E.
    + discriminate H.
  - intros H [a v] Hp. simpl.
    destruct (mem_dec dec a l2) eqn:E; [reflexivity|].
    exfalso. assert (Hin := H a (ex_intro _ v Hp)).
    apply (proj2 (mem_dec_iff dec a l2)) in Hin. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Sub-lemmas: each check answers None exactly when its condition.     *)
(* ------------------------------------------------------------------ *)


Section Sub.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
  Variables (src_java_tys dst_java_tys : list (Ty * Cls))
            (obj_test : Cls -> Obj -> obj_verdict).
  Variables (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
            (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
            (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
            (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
            (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
            (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
            (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
            (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
            (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
  Variables (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                       (collage V Ty En1 Sym Fk1 Att1 V V Obj))
            (fuel : nat).

  Local Abbreviation QRY := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).

  Local Abbreviation q_totality := (@q_totality V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation q_blocks_check := (@q_blocks_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec).
  Local Abbreviation q_block_check := (@q_block_check V Ty En1 Sym Fk1 Att1 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_block_eq_check := (@q_block_eq_check V Ty En1 Sym Fk1 Att1 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_fk_check := (@q_fk_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation q_atts_check := (@q_atts_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec).
  Local Abbreviation q_att_check := (@q_att_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec).
  Local Abbreviation q_teq_check := (@q_teq_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel).
  Local Abbreviation q_teqs_check := (@q_teqs_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel).
  Local Abbreviation q_frozen_type := (@q_frozen_type V Ty En1 Sym Fk1 Att1 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_dp := (@q_dp V Ty En1 Sym Fk1 Att1 En2 Obj d_of fuel).
  Local Abbreviation q_dst_type := (@q_dst_type V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation q_carry := (@q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En2_eq_dec Fk2_eq_dec).
  Local Abbreviation q_transT := (@q_transT V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation q_block_proves := (@q_block_proves V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec d_of fuel).
  Local Abbreviation q_tf_dst_type := (@q_tf_dst_type V Ty En1 Sym Fk1 Att1 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_tf_gens_check := (@q_tf_gens_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_tf_sks_check := (@q_tf_sks_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation q_fks_built := (@q_fks_built V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation q_fks_again := (@q_fks_again V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation q_teq_at := (@q_teq_at V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls V_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation q_teq_ask := (@q_teq_ask V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls En2_eq_dec d_of fuel).
  Local Abbreviation q_blocks_sorted := (q_blocks_sorted src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec).
  Local Abbreviation q_fk_valid := (q_fk_valid src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation q_returns_sorted := (q_returns_sorted src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec).
  Local Abbreviation q_teq_respected := (q_teq_respected dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel).

  Lemma q_totality_none_iff (Q : QRY) :
    q_totality Q = None <-> q_total Q.
  Proof.
    unfold q_totality, q_total.
    rewrite !opt_bind_none, !eqc_first_none_iff.
    simpl.
    apply and_iff2; [apply part_iff_list|].
    apply and_iff2; [apply part_iff_mem|].
    apply and_iff2; [apply part_iff_has|].
    apply and_iff2; [apply part_iff_has|].
    apply and_iff2; [apply part_iff_has|].
    apply part_iff_has.
  Qed.

  Lemma q_block_eq_check_none_iff (S : schema V Ty En1 Sym Fk1 Att1 Obj) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (w : q_eq V Ty Sym Fk1 Att1 Obj) :
    q_block_eq_check S b w = None <->
    exists s, q_frozen_type S b (ieq_lhs w) = type_ok s
           /\ q_frozen_type S b (ieq_rhs w) = type_ok s.
  Proof.
    unfold q_block_eq_check.
    destruct (q_frozen_type S b (ieq_lhs w)) as [sl|wl rl] eqn:El.
    - destruct (q_frozen_type S b (ieq_rhs w)) as [sr|wr rr] eqn:Er.
      + destruct (sort_eqb Ty_eq_dec En1_eq_dec sl sr) eqn:Es.
        * apply sort_eqb_iff in Es. subst sr.
          split; [intros _; exists sl; split; reflexivity | intros _; reflexivity].
        * split; [discriminate|].
          intros [s [H1 H2]]. injection H1 as <-. injection H2 as <-.
          rewrite (proj2 (sort_eqb_iff Ty_eq_dec En1_eq_dec _ _) eq_refl) in Es.
          discriminate Es.
      + split; [discriminate|]. intros [s [H1 H2]]. discriminate H2.
    - split; [discriminate|]. intros [s [H1 H2]]. discriminate H1.
  Qed.

  Lemma q_block_check_none_iff (S : schema V Ty En1 Sym Fk1 Att1 Obj) (b : q_block V Ty En1 Sym Fk1 Att1 Obj) :
    q_block_check S b = None <->
    ((forall x en, In (x, en) (qb_gens_of (qb_from b)) -> In en (sch_ens S))
     /\ (forall x ty, In (x, ty) (qb_sks_of (qb_from b)) ->
            In ty (sig_sorts (ts_sig (sch_ts S))))
     /\ (forall w, In w (qb_where b) ->
            exists s, q_frozen_type S b (ieq_lhs w) = type_ok s
                   /\ q_frozen_type S b (ieq_rhs w) = type_ok s)).
  Proof.
    unfold q_block_check.
    rewrite !opt_bind_none, !eqc_first_none_iff.
    apply and_iff2.
    - split.
      + intros H x en Hin. specialize (H (x, en) Hin). simpl in H.
        destruct (mem_dec En1_eq_dec en (sch_ens S)) eqn:E.
        * apply mem_dec_iff in E. exact E.
        * discriminate H.
      + intros H [x en] Hin. simpl.
        destruct (mem_dec En1_eq_dec en (sch_ens S)) eqn:E; [reflexivity|].
        exfalso. pose proof (H x en Hin) as H1.
        apply (proj2 (mem_dec_iff En1_eq_dec en _)) in H1. congruence.
    - apply and_iff2.
      + split.
        * intros H x ty Hin. specialize (H (x, ty) Hin). simpl in H.
          destruct (mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts S)))) eqn:E.
          -- apply mem_dec_iff in E. exact E.
          -- discriminate H.
        * intros H [x ty] Hin. simpl.
          destruct (mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts S)))) eqn:E; [reflexivity|].
          exfalso. pose proof (H x ty Hin) as H1.
          apply (proj2 (mem_dec_iff Ty_eq_dec ty _)) in H1. congruence.
      + split.
        * intros H w Hw. apply q_block_eq_check_none_iff. apply H. exact Hw.
        * intros H w Hw. apply q_block_eq_check_none_iff. apply H. exact Hw.
  Qed.

  Lemma q_blocks_check_none_iff (Q : QRY) :
    q_blocks_check Q = None <-> q_blocks_sorted Q.
  Proof.
    unfold q_blocks_check, q_blocks_sorted.
    rewrite eqc_first_none_iff.
    split.
    - intros H e b Hb.
      assert (Hk : has_key (q_ens Q) e).
      { apply has_key_iff_lookup with (dec := En2_eq_dec). exists b. exact Hb. }
      destruct Hk as [bb Hin].
      specialize (H (e, bb) Hin). simpl in H.
      rewrite Hb in H.
      destruct (q_block_check (q_src Q) b) eqn:E; [discriminate H|].
      apply q_block_check_none_iff. exact E.
    - intros H [e bb] Hin. simpl.
      destruct (lookup_of_in En2_eq_dec e bb (q_ens Q) Hin) as [b Hb].
      assert (Hb' : q_block_of En2_eq_dec Q e = Some b) by exact Hb.
      rewrite Hb'.
      specialize (H e b Hb').
      destruct (q_block_check (q_src Q) b) eqn:E; [|reflexivity].
      exfalso.
      assert (Hn : q_block_check (q_src Q) b = None)
        by (apply q_block_check_none_iff; exact H).
      congruence.
  Qed.

  Local Abbreviation TF := (transform V Ty En1 Sym Fk1 Att1 V V V V Obj).

  Lemma q_tf_gens_check_none_iff (T : TF) :
    q_tf_gens_check T = None <->
    (forall x en, In (x, en) (inst_gens (tf_src T)) ->
       exists u, assoc_lookup V_eq_dec x (tf_gens T) = Some u
              /\ q_tf_dst_type T u = type_ok (s_en en)).
  Proof.
    unfold q_tf_gens_check. rewrite eqc_first_none_iff.
    split.
    - intros H x en Hin. specialize (H (x, en) Hin). simpl in H.
      destruct (assoc_lookup V_eq_dec x (tf_gens T)) as [u|] eqn:E;
        [|discriminate H].
      exists u. split; [reflexivity|].
      destruct (q_tf_dst_type T u) as [s0|w r] eqn:Et; [|discriminate H].
      destruct (sort_eqb Ty_eq_dec En1_eq_dec s0 (s_en en)) eqn:Es;
        [|discriminate H].
      apply sort_eqb_iff in Es. rewrite Es. reflexivity.
    - intros H [x en] Hin. simpl.
      destruct (H x en Hin) as [u [E Et]].
      rewrite E. rewrite Et.
      rewrite (proj2 (sort_eqb_iff Ty_eq_dec En1_eq_dec _ _) eq_refl).
      reflexivity.
  Qed.

  Lemma q_tf_sks_check_none_iff (T : TF) :
    q_tf_sks_check T = None <->
    (forall x ty, In (x, ty) (inst_sks (tf_src T)) ->
       exists u, assoc_lookup V_eq_dec x (tf_sks T) = Some u
              /\ q_tf_dst_type T u = type_ok (s_ty ty)).
  Proof.
    unfold q_tf_sks_check. rewrite eqc_first_none_iff.
    split.
    - intros H x ty Hin. specialize (H (x, ty) Hin). simpl in H.
      destruct (assoc_lookup V_eq_dec x (tf_sks T)) as [u|] eqn:E;
        [|discriminate H].
      exists u. split; [reflexivity|].
      destruct (q_tf_dst_type T u) as [s0|w r] eqn:Et; [|discriminate H].
      destruct (sort_eqb Ty_eq_dec En1_eq_dec s0 (s_ty ty)) eqn:Es;
        [|discriminate H].
      apply sort_eqb_iff in Es. rewrite Es. reflexivity.
    - intros H [x ty] Hin. simpl.
      destruct (H x ty Hin) as [u [E Et]].
      rewrite E. rewrite Et.
      rewrite (proj2 (sort_eqb_iff Ty_eq_dec En1_eq_dec _ _) eq_refl).
      reflexivity.
  Qed.

  Lemma tf_eqs_check_shape dv dp (T : TF) :
    (exists err, tf_eqs_check src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec V_eq_dec V_eq_dec
        dv dp T = tfc_bad err)
    \/ tf_eqs_check src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec V_eq_dec V_eq_dec
        dv dp T = (if dv then tfc_types_only else tfc_ok).
  Proof.
    unfold tf_eqs_check.
    destruct (tfc_pass1 _ _ _ _ _ _ _ _ _ _ _ _ T (inst_eqs (tf_src T))) as [e|].
    - left. exists e. reflexivity.
    - destruct dv; [right; reflexivity|].
      destruct (tfc_pass2 _ _ _ _ _ _ _ _ _ _ _ _ dp T (inst_eqs (tf_src T))) as [e|].
      + left. exists e. reflexivity.
      + right. reflexivity.
  Qed.

  Lemma q_fk_check_none_iff (dv : bool) (Q : QRY) (k : Fk2) :
    has_key (sch_fks (q_dst Q)) k ->
    (q_fk_check dv Q k = None <-> q_fk_valid dv Q k).
  Proof.
    intro Hk.
    destruct (proj1 (has_key_iff_lookup Fk2_eq_dec k _) Hk) as [[e1 e2] Hlk].
    unfold q_fk_check, q_fk_valid.
    destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [T|m] eqn:Ht.
    - split.
      + intro H.
        destruct (q_tf_gens_check T) as [e|] eqn:Eg; [discriminate H|].
        destruct (q_tf_sks_check T) as [e|] eqn:Es; [discriminate H|].
        rewrite Hlk in H.
        intros e1' e2' Hl'. rewrite Hlk in Hl'. injection Hl' as <- <-.
        exists T. split; [reflexivity|].
        split; [apply q_tf_gens_check_none_iff; exact Eg|].
        split; [apply q_tf_sks_check_none_iff; exact Es|].
        destruct (tf_eqs_check_shape dv (q_dp e1 (tf_dst T)) T) as [[err Herr]|Hok].
        * rewrite Herr in H. discriminate H.
        * exact Hok.
      + intro Hv.
        destruct (Hv e1 e2 Hlk) as [T' [HT' [Hg [Hs He]]]].
        injection HT' as <-.
        assert (Eg : q_tf_gens_check T = None)
          by (apply q_tf_gens_check_none_iff; exact Hg).
        assert (Es : q_tf_sks_check T = None)
          by (apply q_tf_sks_check_none_iff; exact Hs).
        rewrite Eg, Es, Hlk, He.
        destruct dv; reflexivity.
    - split.
      + discriminate.
      + intro Hv. destruct (Hv e1 e2 Hlk) as [T [HT _]]. congruence.
  Qed.

  Lemma q_atts_check_none_iff (Q : QRY) :
    (forall a, has_key (q_atts Q) a -> has_key (sch_atts (q_dst Q)) a) ->
    (q_atts_check Q = None <-> q_returns_sorted Q).
  Proof.
    intro Htot.
    unfold q_atts_check, q_returns_sorted. rewrite eqc_first_none_iff.
    split.
    - intros H a t e ty Hat Hlk.
      assert (Hat' : assoc_lookup Att2_eq_dec a (q_atts Q) = Some t) by exact Hat.
      pose proof (assoc_in_of_lookup Att2_eq_dec a t _ Hat') as Hin.
      specialize (H (a, t) Hin). simpl in H.
      unfold q_att_check in H. rewrite Hlk in H. rewrite Hat in H.
      destruct (q_block_of En2_eq_dec Q e) as [b|] eqn:Eb; [|discriminate H].
      destruct (q_frozen_type (q_src Q) b t) as [s0|w r] eqn:Et; [|discriminate H].
      exists b, s0. split; [reflexivity | exact Et].
    - intros H [a t] Hin. simpl.
      destruct (lookup_of_in Att2_eq_dec a t _ Hin) as [t' Hat'].
      destruct (proj1 (has_key_iff_lookup Att2_eq_dec a _) (Htot a (ex_intro _ t Hin)))
        as [[e ty] Hlk].
      assert (Hat : q_att_of Att2_eq_dec Q a = Some t') by exact Hat'.
      destruct (H a t' e ty Hat Hlk) as [b [s0 [Eb Et]]].
      unfold q_att_check. rewrite Hlk, Hat, Eb, Et. reflexivity.
  Qed.

  Lemma q_teq_ask_none_iff (Q : QRY) e start l r :
    q_teq_ask Q e start l r = None <-> q_block_proves Q (sch_eq_en e) l r.
  Proof.
    unfold q_teq_ask, q_block_proves. cbv zeta.
    destruct (q_block_of En2_eq_dec Q (sch_eq_en e)) as [b|] eqn:Eb.
    - destruct (ask (q_dp (sch_eq_en e) (qb_frozen (q_src Q) b)) [] l r) eqn:Ea.
      + split; [intros _; exists b; split; [reflexivity | exact Ea]|intros _; reflexivity].
      + split; [discriminate|]. intros [b' [Hb Hc]]. injection Hb as <-. congruence.
      + split; [discriminate|]. intros [b' [Hb Hc]]. injection Hb as <-. congruence.
    - split; [discriminate|]. intros [b' [Hb _]]. discriminate Hb.
  Qed.

  Lemma q_teq_check_none_iff (Q : QRY) e :
    q_teq_check Q e = None <-> q_teq_respected Q e.
  Proof.
    unfold q_teq_check, q_teq_respected. cbv zeta.
    destruct (q_dst_type Q e (sch_eq_lhs e)) as [s|w r] eqn:Ed.
    - destruct s as [ty|rn].
      + split.
        * intro H. left. exists ty. split; [reflexivity|].
          destruct (q_transT Q (sch_eq_lhs e)) as [l|f] eqn:El; [|discriminate H].
          destruct (q_transT Q (sch_eq_rhs e)) as [r|f] eqn:Er; [|discriminate H].
          exists l, r. split; [reflexivity|]. split; [reflexivity|].
          apply q_teq_ask_none_iff with (start := None). exact H.
        * intros [[ty' [_ [l [r [El [Er Hp]]]]]]|[rn [br [Hty _]]]].
          -- rewrite El, Er. apply q_teq_ask_none_iff. exact Hp.
          -- discriminate Hty.
      + destruct (q_block_of En2_eq_dec Q rn) as [br|] eqn:Eb.
        * split.
          -- intro H. right. exists rn, br.
             split; [reflexivity|]. split; [exact Eb|].
             rewrite eqc_first_none_iff in H.
             intros u en1 Hin. specialize (H (u, en1) Hin). simpl in H.
             unfold q_teq_at in H.
             destruct (q_carry Q (sch_eq_lhs e) (t_gen V Ty Sym Fk1 Att1 V V Obj u) rn) as [l|f] eqn:El;
               [|discriminate H].
             destruct (q_carry Q (sch_eq_rhs e) (t_gen V Ty Sym Fk1 Att1 V V Obj u) rn) as [r|f] eqn:Er;
               [|discriminate H].
             exists l, r. split; [reflexivity|]. split; [reflexivity|].
             apply q_teq_ask_none_iff with (start := Some u). exact H.
          -- intros [[ty [Hty _]]|[rn' [br' [Hty [Hb Hall]]]]].
             ++ discriminate Hty.
             ++ injection Hty as <-. rewrite Eb in Hb. injection Hb as <-.
                apply eqc_first_none_iff. intros [u en1] Hin. simpl.
                unfold q_teq_at.
                destruct (Hall u en1 Hin) as [l [r [El [Er Hp]]]].
                rewrite El, Er. apply q_teq_ask_none_iff. exact Hp.
        * split; [discriminate|].
          intros [[ty [Hty _]]|[rn' [br [Hty [Hb _]]]]].
          -- discriminate Hty.
          -- injection Hty as <-. rewrite Eb in Hb. discriminate Hb.
    - split; [discriminate|].
      intros [[ty [Hty _]]|[rn [br [Hty _]]]]; discriminate Hty.
  Qed.

  Lemma q_teqs_check_none_iff (Q : QRY) :
    q_teqs_check Q = None <->
    (forall e, In e (sch_eqs (q_dst Q)) -> q_teq_respected Q e).
  Proof.
    unfold q_teqs_check. rewrite eqc_first_none_iff.
    split; intros H e He; apply q_teq_check_none_iff; apply H; exact He.
  Qed.

  Local Abbreviation eqc := (eval_query_check src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel).

  Lemma q_total_atts (Q : QRY) : q_total Q ->
    forall a, has_key (q_atts Q) a -> has_key (sch_atts (q_dst Q)) a.
  Proof. intro H. cbv zeta in H. destruct H as (_ & _ & _ & H & _ & _). exact H. Qed.

  Lemma q_total_fks (Q : QRY) : q_total Q ->
    forall k, has_key (q_fks Q) k -> has_key (sch_fks (q_dst Q)) k.
  Proof. intro H. cbv zeta in H. destruct H as (_ & _ & _ & _ & _ & H). exact H. Qed.

  Lemma q_fks_built_none_iff (fk_dv : Fk2 -> bool) (Q : QRY) :
    (forall k, has_key (q_fks Q) k -> has_key (sch_fks (q_dst Q)) k) ->
    (q_fks_built fk_dv Q = None <->
     forall k, has_key (q_fks Q) k -> q_fk_valid (fk_dv k) Q k).
  Proof.
    intro Htot. unfold q_fks_built. rewrite eqc_first_none_iff.
    split.
    - intros H k [c Hin]. specialize (H (k, c) Hin). simpl in H.
      apply q_fk_check_none_iff; [exact (Htot k (ex_intro _ c Hin))|].
      destruct (q_fk_check (fk_dv k) Q k); [discriminate H | reflexivity].
    - intros H [k c] Hin. simpl.
      destruct (q_fk_check (fk_dv k) Q k) as [err|] eqn:E; [|reflexivity].
      exfalso.
      pose proof (proj2 (q_fk_check_none_iff (fk_dv k) Q k (Htot k (ex_intro _ c Hin)))
                    (H k (ex_intro _ c Hin))) as Hn.
      congruence.
  Qed.

  Lemma q_fks_again_none_iff (Q : QRY) :
    (forall k, has_key (q_fks Q) k -> has_key (sch_fks (q_dst Q)) k) ->
    (q_fks_again Q = None <->
     forall k, has_key (q_fks Q) k -> q_fk_valid false Q k).
  Proof.
    intro Htot. unfold q_fks_again. rewrite eqc_first_none_iff.
    split.
    - intros H k [c Hin]. specialize (H (k, c) Hin). simpl in H.
      apply q_fk_check_none_iff; [exact (Htot k (ex_intro _ c Hin))|].
      destruct (q_fk_check false Q k); [discriminate H | reflexivity].
    - intros H [k c] Hin. simpl.
      destruct (q_fk_check false Q k) as [err|] eqn:E; [|reflexivity].
      exfalso.
      pose proof (proj2 (q_fk_check_none_iff false Q k (Htot k (ex_intro _ c Hin)))
                    (H k (ex_intro _ c Hin))) as Hn.
      congruence.
  Qed.

  Lemma eqc_stage1 (fk_dv : Fk2 -> bool) (q_dv : bool) (Q : QRY) :
    (eqc fk_dv q_dv Q = eqc_ok \/ eqc fk_dv q_dv Q = eqc_skipped) ->
    q_totality Q = None /\ q_blocks_check Q = None /\ q_fks_built fk_dv Q = None.
  Proof.
    intro H.
    destruct (q_totality Q) as [e1|] eqn:E1;
      [exfalso; destruct H as [H|H]; unfold eval_query_check in H; rewrite E1 in H; discriminate H|].
    destruct (q_blocks_check Q) as [e2|] eqn:E2;
      [exfalso; destruct H as [H|H]; unfold eval_query_check in H; rewrite E1, E2 in H; discriminate H|].
    destruct (q_fks_built fk_dv Q) as [e3|] eqn:E3;
      [exfalso; destruct H as [H|H]; unfold eval_query_check in H; rewrite E1, E2, E3 in H; discriminate H|].
    exact (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  Lemma eqc_ok_stages (fk_dv : Fk2 -> bool) (Q : QRY) :
    eqc fk_dv false Q = eqc_ok ->
    q_totality Q = None /\ q_blocks_check Q = None /\ q_fks_built fk_dv Q = None
    /\ q_atts_check Q = None /\ q_teqs_check Q = None /\ q_fks_again Q = None.
  Proof.
    intro H.
    destruct (eqc_stage1 fk_dv false Q (or_introl H)) as (E1 & E2 & E3).
    unfold eval_query_check in H. rewrite E1, E2, E3 in H. cbv iota in H.
    destruct (q_atts_check Q) as [e4|] eqn:E4; [discriminate H|].
    destruct (q_teqs_check Q) as [e5|] eqn:E5; [discriminate H|].
    destruct (q_fks_again Q) as [e6|] eqn:E6; [discriminate H|].
    exact (conj E1 (conj E2 (conj E3 (conj eq_refl (conj eq_refl eq_refl))))).
  Qed.

  Lemma eqc_accepted_built_sec (fk_dv : Fk2 -> bool) (q_dv : bool) (Q : QRY) :
    (eqc fk_dv q_dv Q = eqc_ok \/ eqc fk_dv q_dv Q = eqc_skipped) ->
    q_total Q /\ q_blocks_sorted Q
    /\ (forall k, has_key (q_fks Q) k -> q_fk_valid (fk_dv k) Q k).
  Proof.
    intro H. destruct (eqc_stage1 fk_dv q_dv Q H) as (E1 & E2 & E3).
    apply q_totality_none_iff in E1.
    split; [exact E1|]. split.
    - apply q_blocks_check_none_iff. exact E2.
    - apply q_fks_built_none_iff; [exact (q_total_fks Q E1)|exact E3].
  Qed.

  Lemma eqc_ok_validated_sec (fk_dv : Fk2 -> bool) (Q : QRY) :
    eqc fk_dv false Q = eqc_ok ->
    q_returns_sorted Q
    /\ (forall e, In e (sch_eqs (q_dst Q)) -> q_teq_respected Q e)
    /\ (forall k, has_key (q_fks Q) k -> q_fk_valid false Q k).
  Proof.
    intro H. destruct (eqc_ok_stages fk_dv Q H) as (E1 & E2 & E3 & E4 & E5 & E6).
    apply q_totality_none_iff in E1.
    split; [|split].
    - apply q_atts_check_none_iff; [exact (q_total_atts Q E1)|exact E4].
    - apply q_teqs_check_none_iff. exact E5.
    - apply q_fks_again_none_iff; [exact (q_total_fks Q E1)|exact E6].
  Qed.

  Lemma eqc_ok_complete_sec (fk_dv : Fk2 -> bool) (Q : QRY) :
    q_total Q -> q_blocks_sorted Q ->
    (forall k, has_key (q_fks Q) k -> q_fk_valid (fk_dv k) Q k) ->
    q_returns_sorted Q ->
    (forall e, In e (sch_eqs (q_dst Q)) -> q_teq_respected Q e) ->
    (forall k, has_key (q_fks Q) k -> q_fk_valid false Q k) ->
    eqc fk_dv false Q = eqc_ok.
  Proof.
    intros Ht Hb Hf Hr He Hf2.
    assert (E1 : q_totality Q = None) by (apply q_totality_none_iff; exact Ht).
    assert (E2 : q_blocks_check Q = None) by (apply q_blocks_check_none_iff; exact Hb).
    assert (E3 : q_fks_built fk_dv Q = None)
      by (apply q_fks_built_none_iff; [exact (q_total_fks Q Ht)|exact Hf]).
    assert (E4 : q_atts_check Q = None)
      by (apply q_atts_check_none_iff; [exact (q_total_atts Q Ht)|exact Hr]).
    assert (E5 : q_teqs_check Q = None) by (apply q_teqs_check_none_iff; exact He).
    assert (E6 : q_fks_again Q = None)
      by (apply q_fks_again_none_iff; [exact (q_total_fks Q Ht)|exact Hf2]).
    unfold eval_query_check. rewrite E1, E2, E3. cbv iota. rewrite E4, E5, E6.
    reflexivity.
  Qed.

  Lemma eqc_skipped_complete_sec (fk_dv : Fk2 -> bool) (Q : QRY) :
    q_total Q -> q_blocks_sorted Q ->
    (forall k, has_key (q_fks Q) k -> q_fk_valid (fk_dv k) Q k) ->
    eqc fk_dv true Q = eqc_skipped.
  Proof.
    intros Ht Hb Hf.
    assert (E1 : q_totality Q = None) by (apply q_totality_none_iff; exact Ht).
    assert (E2 : q_blocks_check Q = None) by (apply q_blocks_check_none_iff; exact Hb).
    assert (E3 : q_fks_built fk_dv Q = None)
      by (apply q_fks_built_none_iff; [exact (q_total_fks Q Ht)|exact Hf]).
    unfold eval_query_check. rewrite E1, E2, E3. reflexivity.
  Qed.
End Sub.

(* ------------------------------------------------------------------ *)
(* The two switch statements.                                          *)
(* ------------------------------------------------------------------ *)

Lemma eqc_flag_on_not_ok_proof : eqc_flag_on_not_ok.
Proof.
  unfold eqc_flag_on_not_ok.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q.
  intro H.
  unfold eval_query_check in H.
  simpl in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x eqn:?E
  end; discriminate.
Qed.

Lemma eqc_flag_off_not_skipped_proof : eqc_flag_off_not_skipped.
Proof.
  unfold eqc_flag_off_not_skipped.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q.
  intro H.
  unfold eval_query_check in H.
  simpl in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x eqn:?E
  end; discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* The four remaining statements.                                      *)
(* ------------------------------------------------------------------ *)

Lemma eqc_accepted_built_proof : eqc_accepted_built.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv q_dv Q.
  exact (eqc_accepted_built_sec V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv q_dv Q).
Qed.

Lemma eqc_ok_validated_proof : eqc_ok_validated.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q.
  exact (eqc_ok_validated_sec V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q).
Qed.

Lemma eqc_ok_complete_proof : eqc_ok_complete.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q.
  exact (eqc_ok_complete_sec V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q).
Qed.

Lemma eqc_skipped_complete_proof : eqc_skipped_complete.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q.
  exact (eqc_skipped_complete_sec V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src dst ot
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv Q).
Qed.

