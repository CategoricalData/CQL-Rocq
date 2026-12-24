(* Proofs for piece eval-query-comp-check. Statements: Spec/eval_query_comp_check.v
  . For each proposition <thm> of the spec, a proof <thm>_proof: <thm>.
   Helper lemmas come first (generic list facts, then the sameb lemma).
   No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_shape Spec.rel_query Spec.eval_query_comp Spec.eval_query_comp_check.
From CqlCoq Require Import Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* Generic list helpers (no spec definitions except mem_dec).          *)
(* ------------------------------------------------------------------ *)

Lemma mem_true_iff {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (dec x y) as [e|n]; simpl.
    + split; [intros _; left; symmetry; exact e | intros _; reflexivity].
    + rewrite IH. split.
      * intro H. right. exact H.
      * intros [H|H]; [exfalso; apply n; symmetry; exact H | exact H].
Qed.

Lemma mem_false_iff {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = false <-> ~ In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [intros _ [] | intros _; reflexivity].
  - destruct (dec x y) as [e|n]; simpl.
    + split; [intro H; discriminate H | intro H; exfalso; apply H; left; symmetry; exact e].
    + rewrite IH. split.
      * intros H [Hy|Hy]; [apply n; symmetry; exact Hy | exact (H Hy)].
      * intros H Hl. apply H. right. exact Hl.
Qed.

Lemma find_none_of {A : Type} (f : A -> bool) (l : list A) :
  (forall x, In x l -> f x = false) -> find f l = None.
Proof.
  induction l as [|a l IH]; intro H; simpl.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)). simpl. apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma find_none_elim {A : Type} (f : A -> bool) (l : list A) :
  find f l = None -> forall x, In x l -> f x = false.
Proof.
  induction l as [|a l IH]; intros H x Hx.
  - simpl in Hx. contradiction.
  - simpl in H. destruct (f a) eqn:Efa.
    + discriminate H.
    + destruct Hx as [Hx | Hx].
      * subst x. exact Efa.
      * exact (IH H x Hx).
Qed.

Lemma find_some_my {A : Type} (f : A -> bool) (l : list A) (x : A) :
  find f l = Some x -> In x l /\ f x = true.
Proof.
  induction l as [|a l IH]; intro H.
  - simpl in H. discriminate H.
  - simpl in H. destruct (f a) eqn:Efa.
    + injection H as <-. split; [left; reflexivity | exact Efa].
    + destruct (IH H) as [Hin Hfx]. split; [right; exact Hin | exact Hfx].
Qed.

(* Facts about qcc_first_agg1 (the first attribute of l2 that lies in l1). *)
Lemma qfa_none_gen {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (l1 l2 : list A) :
  (forall a, In a l2 -> ~ In a l1) ->
  Spec.eval_query_comp_check.qcc_first_agg1 A dec l1 l2 = None.
Proof.
  intro H. unfold Spec.eval_query_comp_check.qcc_first_agg1.
  apply find_none_of. intros x Hx. apply mem_false_iff. exact (H x Hx).
Qed.

Lemma qfa_some_gen {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (l1 l2 : list A) (a : A) :
  Spec.eval_query_comp_check.qcc_first_agg1 A dec l1 l2 = Some a -> In a l2 /\ In a l1.
Proof.
  unfold Spec.eval_query_comp_check.qcc_first_agg1. intro H.
  destruct (find_some_my _ _ _ H) as [Hin Hf]. split.
  - exact Hin.
  - apply (proj1 (mem_true_iff dec a l1)). exact Hf.
Qed.

Lemma qfa_none_elim {A : Type} (dec : forall x y : A, {x = y} + {x <> y}) (l1 l2 : list A) (a : A) :
  Spec.eval_query_comp_check.qcc_first_agg1 A dec l1 l2 = None -> In a l2 -> In a l1 -> False.
Proof.
  unfold Spec.eval_query_comp_check.qcc_first_agg1. intros H Hin2 Hin1.
  pose proof (find_none_elim _ _ H a Hin2) as Hf. cbn in Hf.
  rewrite (proj2 (mem_true_iff dec a l1) Hin1) in Hf. discriminate Hf.
Qed.

Lemma in_reached_of_R {X : Type} (e f c : list X) (x : X) :
  In x (e ++ f) -> In x (e ++ (f ++ c)).
Proof.
  intro H. apply in_app_or in H. apply in_or_app.
  destruct H as [H | H]; [left; exact H | right; apply in_or_app; left; exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* qcc_sx_sameb_correct: from the base_transform_shape lemma.   *)
(* ------------------------------------------------------------------ *)

Definition qcc_sx_sameb_correct_proof : Spec.eval_query_comp_check.qcc_sx_sameb_correct.
Proof.
  intros TE IM OK OV NM RT QE OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    qe_eqb ox_eqb.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb_prop.
  intros x1 x2.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb, Spec.eval_query_comp_check.qcc_sx_same.
  destruct x1 as [a|a|a]; destruct x2 as [b|b|b].
  - exact (Proofs.base_transform_shape.sch_xp_sameb_correct_proof TE IM OK OV NM RT
             TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec a b).
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. tauto.
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. split; [intro H; discriminate H | intros []].
  - cbn. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* qcc_type_correct (QueryExpCompose.type).                            *)
(* ------------------------------------------------------------------ *)

Definition qcc_type_correct_proof : Spec.eval_query_comp_check.qcc_type_correct.
Proof.
  intros V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls TE IM OK OV NM RT QE OX
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.
  pose proof (qcc_sx_sameb_correct_proof TE IM OK OV NM RT QE OX TE_eq_dec IM_eq_dec
    OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb) as Hc.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb_prop in Hc.
  unfold Spec.eval_query_comp_check.qcc_type_prop.
  intros t1 t2. split.
  - intro Hn.
    unfold Spec.eval_query_comp_check.qcc_type.
    match goal with |- context [if ?b then _ else _] => destruct b eqn:Eb end.
    + exfalso. apply Hn. exact (proj1 (Hc _ _) Eb).
    + reflexivity.
  - intro Hs.
    unfold Spec.eval_query_comp_check.qcc_type.
    match goal with |- context [if ?b then _ else _] => destruct b eqn:Eb end.
    + reflexivity.
    + exfalso. pose proof (proj2 (Hc _ _) Hs) as E2. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* qcc_refuses_mismatch.                                               *)
(* ------------------------------------------------------------------ *)

Definition qcc_refuses_mismatch_proof : Spec.eval_query_comp_check.qcc_refuses_mismatch.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
    Att3_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.
  pose proof (qcc_sx_sameb_correct_proof TE IM OK OV NM RT QE OX TE_eq_dec IM_eq_dec
    OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb) as Hc.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb_prop in Hc.
  unfold Spec.eval_query_comp_check.qcc_mismatch_prop.
  intros ag1 ag2 X1 X2 Q1 Q2 Hn.
  unfold Spec.eval_query_comp_check.qcc_check.
  match goal with |- context [if ?b then _ else _] => destruct b eqn:Eb end.
  + exfalso. apply Hn. exact (proj1 (Hc _ _) Eb).
  + reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* qcc_accepts.                                                        *)
(* ------------------------------------------------------------------ *)

Definition qcc_accepts_proof : Spec.eval_query_comp_check.qcc_accepts.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
    Att3_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.
  pose proof (qcc_sx_sameb_correct_proof TE IM OK OV NM RT QE OX TE_eq_dec IM_eq_dec
    OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb) as Hc.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb_prop in Hc.
  unfold Spec.eval_query_comp_check.qcc_accept_prop.
  intros ag1 ag2 X1 X2 Q1 Q2 Hs HA HB.
  unfold Spec.eval_query_comp_check.qcc_check.
  match goal with |- context [if ?b then _ else _] => destruct b eqn:Eb end.
  + (* the middle expressions are the same: the scan decides *)
    unfold Spec.eval_query_comp_check.qcc_agg_scan.
    rewrite qfa_none_gen.
    2: { intros a Ha Hin. apply (HB a).
         + unfold Spec.eval_query_comp_check.qcc_reached.
           apply in_reached_of_R. exact Ha.
         + exact Hin. }
    simpl.
    (* every attribute of U is unaggregated in Q2 and transT meets no aggregate of Q1 *)
    assert (Hgood : forall p, In p (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) ->
      Spec.base_term_type.mem_dec Att3_eq_dec (fst p) ag2 = false /\
      Spec.eval_query_comp_check.qcc_first_agg1 Att2 Att2_eq_dec ag1
        (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj
           Att3_eq_dec Q2 (fst p)) = None).
    { intros p Hp. split.
      - apply mem_false_iff. intro Hin. exact (HA (fst p) (in_map fst _ _ Hp) Hin).
      - apply qfa_none_gen. intros a Ha Hin. apply (HB a).
        + unfold Spec.eval_query_comp_check.qcc_reached.
          apply in_or_app. right. apply in_or_app. right.
          apply in_concat. exists (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Att3_eq_dec Q2 (fst p)).
          split.
          * exact (in_map (fun q => Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Att3_eq_dec Q2 (fst q)) _ p Hp).
          * exact Ha.
        + exact Hin. }
    revert Hgood.
    remember (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) as SA eqn:HSA.
    clear HSA HA.
    induction SA as [|p SA IH]; intro Hg.
    * reflexivity.
    * simpl.
      destruct (Hg p (or_introl eq_refl)) as [Hm Hq].
      rewrite Hm, Hq. simpl.
      apply IH. intros q Hq'. apply Hg. right. exact Hq'.
  + exfalso. pose proof (proj2 (Hc _ _) Hs) as E2. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* qcc_refuses_aggregation.                                            *)
(* ------------------------------------------------------------------ *)

Definition qcc_refuses_aggregation_proof : Spec.eval_query_comp_check.qcc_refuses_aggregation.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
    Att3_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.
  pose proof (qcc_sx_sameb_correct_proof TE IM OK OV NM RT QE OX TE_eq_dec IM_eq_dec
    OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb) as Hc.
  unfold Spec.eval_query_comp_check.qcc_sx_sameb_prop in Hc.
  unfold Spec.eval_query_comp_check.qcc_agg_prop.
  intros ag1 ag2 X1 X2 Q1 Q2 Hs Hcond.
  (* every attribute of U is reached from the composite's terms *)
  assert (Hsub : forall p, In p (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) ->
      forall a, In a (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj
                        Att3_eq_dec Q2 (fst p)) ->
                In a (Spec.eval_query_comp_check.qcc_reached V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
                        mid_java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                        Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q2)).
  { intros p Hp a Ha. unfold Spec.eval_query_comp_check.qcc_reached.
    apply in_or_app. right. apply in_or_app. right.
    apply in_concat. exists (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Att3_eq_dec Q2 (fst p)).
    split.
    - exact (in_map (fun q => Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Att3_eq_dec Q2 (fst q)) _ p Hp).
    - exact Ha. }
  unfold Spec.eval_query_comp_check.qcc_check.
  match goal with |- context [if ?b then _ else _] => destruct b eqn:Eb end.
  + unfold Spec.eval_query_comp_check.qcc_agg_scan.
    match goal with |- context [Spec.eval_query_comp_check.qcc_first_agg1 ?A ?d ?l1 ?l2] =>
      destruct (Spec.eval_query_comp_check.qcc_first_agg1 A d l1 l2) as [b|] eqn:Hf end.
    * (* an attribute of U-terms in Q1's aggregates, found in the WHERE/foreign-key part *)
      simpl.
      pose proof (qfa_some_gen _ _ _ _ Hf) as [Hr Hb].
      exists (Spec.eval_query_comp_check.qcc_agg1 b). split; [reflexivity |].
      unfold Spec.eval_query_comp_check.qcc_agg_true. split.
      -- unfold Spec.eval_query_comp_check.qcc_reached. apply in_reached_of_R. exact Hr.
      -- exact Hb.
    * (* the WHERE/foreign-key part has no such attribute: scan the attributes of U *)
      assert (Hbad : exists p, In p (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) /\
          (Spec.base_term_type.mem_dec Att3_eq_dec (fst p) ag2 = true \/
           exists a, In a (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj
                             Att3_eq_dec Q2 (fst p)) /\ In a ag1)).
      { destruct Hcond as [[a [Ha2 Hin2]] | [a [Ha Hin1]]].
        - apply in_map_iff in Ha2. destruct Ha2 as [p [Hfp Hp]].
          exists p. split; [exact Hp|]. left.
          apply (proj2 (mem_true_iff Att3_eq_dec (fst p) ag2)). rewrite Hfp. exact Hin2.
        - unfold Spec.eval_query_comp_check.qcc_reached in Ha.
          apply in_app_or in Ha. destruct Ha as [HE | HF].
          + exfalso. apply (qfa_none_elim _ _ _ a Hf); [apply in_or_app; left; exact HE | exact Hin1].
          + apply in_app_or in HF. destruct HF as [HFk | HC].
            * exfalso. apply (qfa_none_elim _ _ _ a Hf); [apply in_or_app; right; exact HFk | exact Hin1].
            * apply in_concat in HC. destruct HC as [l' [Hl' Hal']].
              apply in_map_iff in Hl'. destruct Hl' as [p [Hfp Hp]].
              subst l'. exists p. split; [exact Hp|]. right. exists a. split; [exact Hal' | exact Hin1]. }
      clear Hcond.
      revert Hbad.
      remember (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) as SA eqn:HSA.
      assert (Hmem : forall p, In p SA -> In p (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)))
        by (intros p Hp; subst SA; exact Hp).
      intro Hbad0.
      clear HSA.
      revert Hmem Hbad0.
      induction SA as [|p SA IH]; intros Hmem Hbad0.
      -- destruct Hbad0 as [p [Hp _]]. simpl in Hp. contradiction.
      -- simpl.
         destruct (Spec.base_term_type.mem_dec Att3_eq_dec (fst p) ag2) eqn:Hm.
         ++ simpl.
            exists (Spec.eval_query_comp_check.qcc_agg2 (fst p)). split; [reflexivity |].
            unfold Spec.eval_query_comp_check.qcc_agg_true. simpl. split.
            ** apply in_map. apply Hmem. left. reflexivity.
            ** exact (proj1 (mem_true_iff Att3_eq_dec (fst p) ag2) Hm).
         ++ destruct (Spec.eval_query_comp_check.qcc_first_agg1 Att2 Att2_eq_dec ag1
                        (Spec.eval_query_comp_check.qcc_reach_att V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj
                           Att3_eq_dec Q2 (fst p))) as [b|] eqn:Hq.
            ** simpl.
               pose proof (qfa_some_gen _ _ _ _ Hq) as [Hr Hb].
               exists (Spec.eval_query_comp_check.qcc_agg1 b). split; [reflexivity |].
               unfold Spec.eval_query_comp_check.qcc_agg_true. simpl. split.
               --- exact (Hsub p (or_introl eq_refl) b Hr).
               --- exact Hb.
            ** simpl.
               destruct Hbad0 as [p' [Hp' HBad]]. simpl in Hp'.
               destruct Hp' as [Hp1 | Hp1].
               --- subst p'. destruct HBad as [Hb | [a [Ha Hin]]].
                   +++ rewrite Hm in Hb. discriminate Hb.
                   +++ exfalso. apply (qfa_none_elim _ _ _ a Hq); [exact Ha | exact Hin].
               --- exact (IH (fun p0 Hp0 a0 Ha0 => Hsub p0 (or_intror Hp0) a0 Ha0)
                              (fun q Hq' => Hmem q (or_intror Hq'))
                              (ex_intro _ p' (conj Hp1 HBad))).
  + exfalso. pose proof (proj2 (Hc _ _) Hs) as E2. congruence.
Qed.
