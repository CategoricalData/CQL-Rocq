(* Proofs for piece base-map-comp. Statements: Spec/base_map_comp.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas (prefix bt_ / cm_) are above the proofs. No axioms.
   All nine _proof terms are present and axiom-free (checked with Print
   Assumptions). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate
  Spec.base_transform_shape Spec.base_map_comp.
From CqlCoq Require Proofs.base_transform_shape Proofs.base_translate.

(* ------------------------------------------------------------------ *)
(* Step 1: the resolved schema expressions and the schema records.     *)
(* ------------------------------------------------------------------ *)

Lemma bt_sch_rxp_sameb_correct : sch_rxp_sameb_correct.
Proof.
  unfold sch_rxp_sameb_correct.
  intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.
  destruct x1 as [t1|l1], x2 as [t2|l2]; unfold sch_rxp_same; simpl.
  - exact (Proofs.base_transform_shape.bt_dec_eqb_iff TE_eq_dec t1 t2).
  - split; [discriminate | intros []].
  - split; [discriminate | intros []].
  - exact (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
             TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
             l1 l2).
Qed.

Definition sch_rxp_sameb_correct_proof : sch_rxp_sameb_correct := bt_sch_rxp_sameb_correct.

Lemma bt_sch_equalsb_correct : sch_equalsb_correct.
Proof.
  unfold sch_equalsb_correct.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec S1 S2.
  unfold sch_equalsb, sch_equals.
  rewrite !andb_true_iff.
  rewrite (Proofs.base_transform_shape.bt_same_elemsb_iff En_eq_dec).
  assert (H1 : forall a b : En * En,
            Spec.base_transform_shape.pair_eqb
              (Spec.base_transform_shape.dec_eqb En_eq_dec)
              (Spec.base_transform_shape.dec_eqb En_eq_dec) a b = true <-> a = b).
  { intros a b. apply Proofs.base_transform_shape.bt_pair_eqb_iff;
      exact (Proofs.base_transform_shape.bt_dec_eqb_iff En_eq_dec). }
  assert (H2 : forall a b : En * Ty,
            Spec.base_transform_shape.pair_eqb
              (Spec.base_transform_shape.dec_eqb En_eq_dec)
              (Spec.base_transform_shape.dec_eqb Ty_eq_dec) a b = true <-> a = b).
  { intros a b. apply Proofs.base_transform_shape.bt_pair_eqb_iff;
      [exact (Proofs.base_transform_shape.bt_dec_eqb_iff En_eq_dec)
      | exact (Proofs.base_transform_shape.bt_dec_eqb_iff Ty_eq_dec)]. }
  rewrite (Proofs.base_transform_shape.bt_same_mapb_gen Fk_eq_dec _ H1),
    (Proofs.base_transform_shape.bt_same_mapb_gen Att_eq_dec _ H2),
    (Proofs.base_transform_shape.bt_ts_sameb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec).
  assert (H3 : Spec.base_transform_shape.list_eqb
                 (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
                    Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
                 (sch_eqs S1) (sch_eqs S2) = true <-> sch_eqs S1 = sch_eqs S2).
  { exact (Proofs.base_transform_shape.bt_list_eqb_iff _
             (Proofs.base_transform_shape.bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec) _ _). }
  rewrite H3. tauto.
Qed.

Definition sch_equalsb_correct_proof : sch_equalsb_correct := bt_sch_equalsb_correct.

(* ------------------------------------------------------------------ *)
(* Typing of the composition.                                          *)
(* ------------------------------------------------------------------ *)

Lemma bt_map_exp_comp_type_correct : map_exp_comp_type_correct.
Proof.
  unfold map_exp_comp_type_correct.
  intros TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec ty1 ty2.
  pose proof (bt_sch_rxp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
                OV_eq_dec NM_eq_dec RT_eq_dec (snd ty1) (fst ty2)) as Hc.
  unfold map_exp_comp_type.
  destruct (sch_rxp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
              (snd ty1) (fst ty2)) eqn:E; simpl.
  - split.
    + intros _. reflexivity.
    + intro Hn. exfalso. apply Hn. exact (proj1 Hc eq_refl).
  - split.
    + intro HP. exfalso. pose proof (proj2 Hc HP) as F. congruence.
    + intros _. reflexivity.
Qed.

Definition map_exp_comp_type_correct_proof : map_exp_comp_type_correct :=
  bt_map_exp_comp_type_correct.

Lemma bt_map_exp_comp_steps : map_exp_comp_steps.
Proof.
  unfold map_exp_comp_steps.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    ty1 ty2 M1 M2.
  destruct (bt_map_exp_comp_type_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec ty1 ty2) as [Hp Hn].
  unfold map_exp_comp.
  split.
  - intro H. rewrite (Hn H). reflexivity.
  - intro H. rewrite (Hp H). reflexivity.
Qed.

Definition map_exp_comp_steps_proof : map_exp_comp_steps := bt_map_exp_comp_steps.

(* ------------------------------------------------------------------ *)
(* Composition: the error values.                                      *)
(* ------------------------------------------------------------------ *)

(* A failing traversal fails with an error of f. *)
Lemma cm_traverse_inr {A B E : Type} (P : E -> Prop) (f : A -> B + E) (l : list A) :
  (forall x y, f x = inr y -> P y) ->
  forall e, mc_traverse f l = inr e -> P e.
Proof.
  intro Hf. induction l as [|x l IH]; intros e H; simpl in H.
  - discriminate H.
  - destruct (f x) as [y|e0] eqn:Ef.
    + destruct (mc_traverse f l) as [ys|e1] eqn:El.
      * simpl in H. discriminate H.
      * simpl in H. injection H as H'. rewrite <- H'. exact (IH _ eq_refl).
    + simpl in H. injection H as H'. rewrite <- H'. exact (Hf x _ Ef).
Qed.

Lemma cm_en_err {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (e2 : En2)
    (y : comp_error En2 Fk2 Att2) :
  mc_en En2_eq_dec M2 e2 = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_en. destruct (map_en_img En2_eq_dec M2 e2) as [e3|] eqn:Em; simpl.
  - intro H. discriminate H.
  - intro H. injection H as H'. rewrite <- H'. intro Hc. discriminate Hc.
Qed.

Lemma cm_fk_err {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (k2 : Fk2)
    (y : comp_error En2 Fk2 Att2) :
  mc_fk_path Fk2_eq_dec M2 k2 = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_fk_path. destruct (map_fk_img Fk2_eq_dec M2 k2) as [[e3 p]|] eqn:Em; simpl.
  - intro H. discriminate H.
  - intro H. injection H as H'. rewrite <- H'. intro Hc. discriminate Hc.
Qed.

Lemma cm_path_err {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : list Fk2)
    (y : comp_error En2 Fk2 Att2) :
  mc_path Fk2_eq_dec M2 p = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_path.
  destruct (mc_traverse (mc_fk_path Fk2_eq_dec M2) p) as [ps|e] eqn:Et; simpl.
  - intro H. discriminate H.
  - intro H. injection H as H'. rewrite <- H'.
    exact (cm_traverse_inr (fun z : comp_error En2 Fk2 Att2 => z <> ce_schemas_differ)
             (mc_fk_path Fk2_eq_dec M2) p
             (fun x z Hz => cm_fk_err Fk2_eq_dec M2 x z Hz) e Et).
Qed.

Lemma cm_mc_en_entry_err {V Ty Sym En1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : En1 * En2)
    (y : comp_error En2 Fk2 Att2) :
  mc_en_entry En2_eq_dec M2 p = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_en_entry. destruct (mc_en En2_eq_dec M2 (snd p)) as [e3|e] eqn:Em; simpl.
  - intro H. discriminate H.
  - intro H. injection H as H'. rewrite <- H'. exact (cm_en_err En2_eq_dec M2 (snd p) e Em).
Qed.

Lemma cm_mc_fk_entry_err {V Ty Sym Fk1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (p : Fk1 * (En2 * list Fk2))
    (y : comp_error En2 Fk2 Att2) :
  mc_fk_entry En2_eq_dec Fk2_eq_dec M2 p = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_fk_entry.
  destruct (mc_en En2_eq_dec M2 (fst (snd p))) as [e3|e] eqn:Em; simpl.
  - destruct (mc_path Fk2_eq_dec M2 (snd (snd p))) as [l|e'] eqn:Ep; simpl.
    + intro H. discriminate H.
    + intro H. injection H as H'. rewrite <- H'. exact (cm_path_err Fk2_eq_dec M2 _ e' Ep).
  - intro H. injection H as H'. rewrite <- H'. exact (cm_en_err En2_eq_dec M2 _ e Em).
Qed.

Lemma cm_term_err {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (t : sch_term V Ty Sym Fk2 Att2 Obj)
    (y : comp_error En2 Fk2 Att2) :
  mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = inr y -> y <> ce_schemas_differ.
Proof.
  unfold mc_term.
  destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
              V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t) as [u|[k|a]] eqn:Et; simpl.
  - intro H. discriminate H.
  - intro H. injection H as H'. rewrite <- H'. intro Hc. discriminate Hc.
  - intro H. injection H as H'. rewrite <- H'. intro Hc. discriminate Hc.
Qed.

Lemma cm_mc_att_entry_err {V Ty Sym Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (p : Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj)
    (y : comp_error En2 Fk2 Att2) :
  mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 p = inr y ->
  y <> ce_schemas_differ.
Proof.
  unfold mc_att_entry.
  destruct (mc_en En2_eq_dec M2 (ai_en (snd p))) as [e3|e] eqn:Em; simpl.
  - destruct (mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term (snd p))) as [t|e'] eqn:Et;
      simpl.
    + intro H. discriminate H.
    + intro H. injection H as H'. rewrite <- H'. exact (cm_term_err V_eq_dec Fk2_eq_dec Att2_eq_dec M2 _ e' Et).
  - intro H. injection H as H'. rewrite <- H'. exact (cm_en_err En2_eq_dec M2 _ e Em).
Qed.


(* Each entry traversal of Mapping.compose fails only with a missing image. *)
Lemma cm_trav_en {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj En1 : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (l : list (En1 * En2)) (e : comp_error En2 Fk2 Att2) :
  mc_traverse (mc_en_entry En2_eq_dec M2) l = inr e -> e <> ce_schemas_differ.
Proof.
  exact (cm_traverse_inr (fun z : comp_error En2 Fk2 Att2 => z <> ce_schemas_differ)
           (mc_en_entry En2_eq_dec M2) l
           (fun x z Hz => cm_mc_en_entry_err En2_eq_dec M2 x z Hz) e).
Qed.

Lemma cm_trav_fk {V Ty Sym Fk1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (l : list (Fk1 * (En2 * list Fk2))) (e : comp_error En2 Fk2 Att2) :
  mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) l = inr e -> e <> ce_schemas_differ.
Proof.
  exact (cm_traverse_inr (fun z : comp_error En2 Fk2 Att2 => z <> ce_schemas_differ)
           (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) l
           (fun x z Hz => cm_mc_fk_entry_err En2_eq_dec Fk2_eq_dec M2 x z Hz) e).
Qed.

Lemma cm_trav_att {V Ty Sym Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (l : list (Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj)) (e : comp_error En2 Fk2 Att2) :
  mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2) l = inr e ->
  e <> ce_schemas_differ.
Proof.
  exact (cm_traverse_inr (fun z : comp_error En2 Fk2 Att2 => z <> ce_schemas_differ)
           (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2) l
           (fun x z Hz => cm_mc_att_entry_err V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 x z Hz) e).
Qed.

(* Mapping.compose refuses with "schemas differ" exactly when M1's target
   record is not Schema.equals to M2's source record. *)
Lemma bt_map_compose_schemas_differ : map_compose_schemas_differ.
Proof.
  unfold map_compose_schemas_differ.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2.
  pose proof (bt_sch_equalsb_correct V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (map_dst M1) (map_src M2)) as Hs.
  unfold map_compose.
  destruct (sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec (map_dst M1) (map_src M2)) eqn:E.
  - simpl. split.
    + destruct (mc_traverse (mc_en_entry En2_eq_dec M2) (map_ens M1)) as [ens|e1] eqn:E1;
        simpl.
      * destruct (mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1)) as [fks|e2]
          eqn:E2; simpl.
        -- destruct (mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
                       (map_atts M1)) as [atts|e3] eqn:E3; simpl.
           ++ intro H. discriminate H.
           ++ intro H. injection H as H'. exfalso.
              exact (cm_trav_att V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 _ e3 E3 H').
        -- intro H. injection H as H'. exfalso.
           exact (cm_trav_fk En2_eq_dec Fk2_eq_dec M2 _ e2 E2 H').
      * intro H. injection H as H'. exfalso.
        exact (cm_trav_en En2_eq_dec M2 _ e1 E1 H').
    + intro Hn. exfalso. apply Hn. exact (proj1 Hs eq_refl).
  - simpl. split.
    + intros _ Hse. pose proof (proj2 Hs Hse) as F. discriminate F.
    + intros _. reflexivity.
Qed.

Definition map_compose_schemas_differ_proof : map_compose_schemas_differ :=
  bt_map_compose_schemas_differ.


(* ------------------------------------------------------------------ *)
(* Traversal lemmas.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma mt_inr_in {A B E : Type} (f : A -> B + E) (l : list A) (e : E) :
  mc_traverse f l = inr e -> exists x, In x l /\ f x = inr e.
Proof.
  induction l as [|x l IH]; simpl; intro H.
  - discriminate H.
  - destruct (f x) as [y|e0] eqn:Ef.
    + destruct (mc_traverse f l) as [ys|e1] eqn:El.
      * discriminate H.
      * injection H as H'. subst e1. destruct (IH eq_refl) as [x0 [Hin Hx0]].
        exists x0. split; [right; exact Hin | exact Hx0].
    + injection H as H'. subst e0. exists x. split; [left; reflexivity | exact Ef].
Qed.

Lemma mt_inl_all {A B E : Type} (f : A -> B + E) (l : list A) (ys : list B) :
  mc_traverse f l = inl ys -> forall x, In x l -> exists y, f x = inl y.
Proof.
  revert ys. induction l as [|a l IH]; intros ys H x Hx; simpl in H.
  - destruct Hx.
  - destruct (f a) as [y|e0] eqn:Ef; [|discriminate H].
    destruct (mc_traverse f l) as [ys'|e1] eqn:El; [|discriminate H].
    destruct Hx as [Hx|Hx].
    + subst x. exists y. exact Ef.
    + exact (IH ys' eq_refl x Hx).
Qed.

Lemma mt_all_inl {A B E : Type} (f : A -> B + E) (l : list A) :
  (forall x, In x l -> exists y, f x = inl y) -> exists ys, mc_traverse f l = inl ys.
Proof.
  induction l as [|a l IH]; intro H; simpl.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [y Hy]. rewrite Hy.
    destruct (IH (fun x Hx => H x (or_intror Hx))) as [ys Hys]. rewrite Hys.
    exists (y :: ys). reflexivity.
Qed.

Lemma mt_assoc {K X Y E : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : K * X -> (K * Y) + E) (l : list (K * X)) (ys : list (K * Y)) :
  (forall p q, f p = inl q -> fst q = fst p) ->
  mc_traverse f l = inl ys ->
  forall k, (assoc_lookup dec k l = None -> assoc_lookup dec k ys = None)
    /\ (forall v, assoc_lookup dec k l = Some v ->
          exists w, f (k, v) = inl (k, w) /\ assoc_lookup dec k ys = Some w).
Proof.
  intro Hf. revert ys. induction l as [|[k' v'] l IH]; intros ys H k; simpl in H.
  - injection H as <-. simpl. split; [intros _; reflexivity | intros v Hv; discriminate Hv].
  - destruct (f (k', v')) as [q|e0] eqn:Eq; [|discriminate H].
    destruct (mc_traverse f l) as [ys'|e1] eqn:El; [|discriminate H].
    injection H as <-.
    pose proof (Hf _ _ Eq) as Hq. simpl in Hq.
    destruct q as [kq wq]. simpl in Hq. subst kq.
    destruct (IH ys' eq_refl k) as [IH1 IH2].
    simpl. destruct (dec k k') as [e|Hne]; simpl.
    + subst k'. split; [intro Hd; discriminate Hd |]. intros v Hv. injection Hv as <-.
      exists wq. split; [exact Eq | reflexivity].
    + split; [exact IH1 | exact IH2].
Qed.

(* ------------------------------------------------------------------ *)
(* The images of M2 behind each step.                                  *)
(* ------------------------------------------------------------------ *)

Lemma mc_en_inl {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (e2 : En2) (e3 : En3) :
  mc_en D M2 e2 = inl e3 -> map_en_img D M2 e2 = Some e3.
Proof.
  unfold mc_en. destruct (map_en_img D M2 e2) as [x|] eqn:E; cbv iota; intro H.
  - injection H as <-. reflexivity.
  - discriminate H.
Qed.

Lemma mc_en_intro {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (e2 : En2) (e3 : En3) :
  map_en_img D M2 e2 = Some e3 -> mc_en D M2 e2 = inl e3.
Proof. unfold mc_en. intro H. rewrite H. reflexivity. Qed.

Lemma mt_fkpath {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : list Fk2)
    (ps : list (list Fk3)) :
  mc_traverse (mc_fk_path D M2) p = inl ps ->
  exists imgs, map (map_fk_img D M2) p = map Some imgs /\ ps = map snd imgs.
Proof.
  revert ps. induction p as [|k p IH]; intros ps H; simpl in H.
  - injection H as <-. exists []. split; reflexivity.
  - destruct (mc_fk_path D M2 k) as [pk|e] eqn:Ek; [|discriminate H].
    destruct (mc_traverse (mc_fk_path D M2) p) as [ps'|e'] eqn:Ep; [|discriminate H].
    injection H as <-.
    unfold mc_fk_path in Ek.
    destruct (map_fk_img D M2 k) as [[e3 q]|] eqn:Ei; [|discriminate Ek].
    injection Ek as <-.
    destruct (IH ps' eq_refl) as [imgs' [H1 H2]].
    exists ((e3, q) :: imgs'). split.
    + simpl. rewrite Ei, H1. reflexivity.
    + simpl. rewrite H2. reflexivity.
Qed.

Lemma mt_fkpath_intro {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : list Fk2) :
  (forall k2, In k2 p -> exists i, map_fk_img D M2 k2 = Some i) ->
  exists l, mc_path D M2 p = inl l.
Proof.
  intro H. unfold mc_path.
  destruct (mt_all_inl (mc_fk_path D M2) p) as [ps Hps].
  - intros k Hk. destruct (H k Hk) as [[e3 q] Hi]. exists q.
    unfold mc_fk_path. rewrite Hi. reflexivity.
  - rewrite Hps. exists (concat ps). reflexivity.
Qed.

Lemma mc_path_inl {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : list Fk2) (l : list Fk3) :
  mc_path D M2 p = inl l ->
  exists imgs, map (map_fk_img D M2) p = map Some imgs /\ l = concat (map snd imgs)
    /\ (forall k2, In k2 p -> exists i, map_fk_img D M2 k2 = Some i).
Proof.
  unfold mc_path.
  destruct (mc_traverse (mc_fk_path D M2) p) as [ps|e] eqn:Ep; cbv iota; intro H;
    [|discriminate H].
  injection H as <-.
  destruct (mt_fkpath D M2 p ps Ep) as [imgs [H1 H2]].
  exists imgs. split; [exact H1 | split; [rewrite H2; reflexivity |]].
  intros k2 Hk2.
  destruct (mt_inl_all _ _ _ Ep k2 Hk2) as [y Hy].
  unfold mc_fk_path in Hy.
  destruct (map_fk_img D M2 k2) as [[e3 q]|] eqn:Ei; [|discriminate Hy].
  exists (e3, q). reflexivity.
Qed.

Lemma mc_term_inl {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (t : sch_term V Ty Sym Fk2 Att2 Obj) (u : sch_term V Ty Sym Fk3 Att3 Obj) :
  mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = inl u ->
  map_trans_term (Gen := Empty_set) (Sk := Empty_set)
    V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = tr_ok u.
Proof.
  unfold mc_term.
  destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
              V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t) as [u'|[k|a]] eqn:Et; cbv iota; intro H.
  - injection H as <-. reflexivity.
  - discriminate H.
  - discriminate H.
Qed.

Lemma mc_term_intro {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (t : sch_term V Ty Sym Fk2 Att2 Obj) u :
  map_trans_term (Gen := Empty_set) (Sk := Empty_set)
    V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = tr_ok u ->
  mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = inl u.
Proof. unfold mc_term. intro H. rewrite H. reflexivity. Qed.

Lemma mc_term_cov {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (t : sch_term V Ty Sym Fk2 Att2 Obj) u :
  map_trans_term (Gen := Empty_set) (Sk := Empty_set)
    V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = tr_ok u ->
  (forall k2, In k2 (term_fks t) -> exists i, map_fk_img Fk2_eq_dec M2 k2 = Some i)
  /\ (forall a2, In a2 (term_atts t) -> exists i, map_att_img Att2_eq_dec M2 a2 = Some i).
Proof.
  intro H. split.
  - intros k2 Hk. destruct (map_fk_img Fk2_eq_dec M2 k2) as [i|] eqn:Ei; [exists i; reflexivity|].
    exfalso.
    destruct (Proofs.base_translate.map_trans_term_err_if_missing_proof
                V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Empty_set Empty_set Obj
                V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t
                (or_introl (ex_intro _ k2 (conj Hk Ei)))) as [e He].
    rewrite H in He. discriminate He.
  - intros a2 Ha. destruct (map_att_img Att2_eq_dec M2 a2) as [i|] eqn:Ei; [exists i; reflexivity|].
    exfalso.
    destruct (Proofs.base_translate.map_trans_term_err_if_missing_proof
                V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Empty_set Empty_set Obj
                V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t
                (or_intror (ex_intro _ a2 (conj Ha Ei)))) as [e He].
    rewrite H in He. discriminate He.
Qed.

(* The entries of the composite. *)

Lemma mc_en_entry_inl {V Ty Sym En1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : En2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) (p : En1 * En2) y :
  mc_en_entry D M2 p = inl y ->
  fst y = fst p /\ map_en_img D M2 (snd p) = Some (snd y).
Proof.
  unfold mc_en_entry.
  destruct (mc_en D M2 (snd p)) as [e3|e] eqn:Em; cbv iota; intro H;
    [|discriminate H].
  injection H as <-. split; [reflexivity|]. exact (mc_en_inl D M2 _ _ Em).
Qed.

Lemma mc_fk_entry_inl {V Ty Sym Fk1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (D : forall x y : En2, {x = y} + {x <> y})
    (D2 : forall x y : Fk2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (p : Fk1 * (En2 * list Fk2)) y :
  mc_fk_entry D D2 M2 p = inl y ->
  fst y = fst p /\
  exists e3 l, mc_en D M2 (fst (snd p)) = inl e3 /\ mc_path D2 M2 (snd (snd p)) = inl l
    /\ snd y = (e3, l).
Proof.
  unfold mc_fk_entry.
  destruct (mc_en D M2 (fst (snd p))) as [e3|e] eqn:Em; cbv iota; [|intro H; discriminate H].
  destruct (mc_path D2 M2 (snd (snd p))) as [l|e'] eqn:Ep; cbv iota; intro H;
    [|discriminate H].
  injection H as <-. split; [reflexivity|]. exists e3, l. split; [reflexivity | split; [reflexivity | reflexivity]].
Qed.

Lemma mc_att_entry_inl {V Ty Sym Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (D : forall x y : En2, {x = y} + {x <> y})
    (D2 : forall x y : Fk2, {x = y} + {x <> y})
    (D3 : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (p : Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj) y :
  mc_att_entry V_eq_dec D D2 D3 M2 p = inl y ->
  fst y = fst p /\
  exists e3 t, mc_en D M2 (ai_en (snd p)) = inl e3
    /\ mc_term V_eq_dec D2 D3 M2 (ai_term (snd p)) = inl t
    /\ snd y = Build_att_image (ai_var (snd p)) e3 t.
Proof.
  unfold mc_att_entry.
  destruct (mc_en D M2 (ai_en (snd p))) as [e3|e] eqn:Em; cbv iota; [|intro H; discriminate H].
  destruct (mc_term V_eq_dec D2 D3 M2 (ai_term (snd p))) as [t|e'] eqn:Et; cbv iota; intro H;
    [|discriminate H].
  injection H as <-. split; [reflexivity|]. exists e3, t. split; [reflexivity | split; [reflexivity | reflexivity]].
Qed.

(* ------------------------------------------------------------------ *)
(* Inverting and building a composite.                                 *)
(* ------------------------------------------------------------------ *)

Lemma cm_ok_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj) :
  map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec M1 M2 = cr_ok M ->
  sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec (map_dst M1) (map_src M2) = true
  /\ exists ens fks atts,
       mc_traverse (mc_en_entry En2_eq_dec M2) (map_ens M1) = inl ens
    /\ mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1) = inl fks
    /\ mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
         (map_atts M1) = inl atts
    /\ M = Build_mapping (map_src M1) (map_dst M2) ens fks atts.
Proof.
  intro H. unfold map_compose in H.
  destruct (sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec (map_dst M1) (map_src M2)) eqn:Eq; cbv iota in H;
    [|discriminate H].
  destruct (mc_traverse (mc_en_entry En2_eq_dec M2) (map_ens M1)) as [ens|e1] eqn:E1;
    cbv iota in H; [|discriminate H].
  destruct (mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1)) as [fks|e2]
    eqn:E2; cbv iota in H; [|discriminate H].
  destruct (mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
              (map_atts M1)) as [atts|e3] eqn:E3; cbv iota in H; [|discriminate H].
  injection H as <-.
  split; [reflexivity|]. exists ens, fks, atts. repeat split; assumption.
Qed.

Lemma cm_ok_intro {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) ens fks atts :
  sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec (map_dst M1) (map_src M2) = true ->
  mc_traverse (mc_en_entry En2_eq_dec M2) (map_ens M1) = inl ens ->
  mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1) = inl fks ->
  mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
    (map_atts M1) = inl atts ->
  map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec M1 M2
  = cr_ok (Build_mapping (map_src M1) (map_dst M2) ens fks atts).
Proof.
  intros Hs H1 H2 H3. unfold map_compose. rewrite Hs, H1, H2, H3. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* map_compose_error_true.                                             *)
(* ------------------------------------------------------------------ *)

Definition cm_errT {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (e : comp_error En2 Fk2 Att2) : Prop :=
  match e with
  | ce_cod_dom => False
  | ce_schemas_differ => True
  | ce_no_en_image e2 => map_en_img En2_eq_dec M2 e2 = None
  | ce_no_fk_image k2 => map_fk_img Fk2_eq_dec M2 k2 = None
  | ce_no_att_image a2 => map_att_img Att2_eq_dec M2 a2 = None
  end.

Section ErrT.

  Context {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj.

  Local Abbreviation ET := (cm_errT En2_eq_dec Fk2_eq_dec Att2_eq_dec M2).

  Lemma et_en e2 y : mc_en En2_eq_dec M2 e2 = inr y -> ET y.
  Proof.
    unfold mc_en. destruct (map_en_img En2_eq_dec M2 e2) as [x|] eqn:E; cbv iota; intro H.
    - discriminate H.
    - injection H as <-. exact E.
  Qed.

  Lemma et_fk k2 y : mc_fk_path Fk2_eq_dec M2 k2 = inr y -> ET y.
  Proof.
    unfold mc_fk_path.
    destruct (map_fk_img Fk2_eq_dec M2 k2) as [[e3 q]|] eqn:E; cbv iota; intro H.
    - discriminate H.
    - injection H as <-. exact E.
  Qed.

  Lemma et_path p y : mc_path Fk2_eq_dec M2 p = inr y -> ET y.
  Proof.
    unfold mc_path.
    destruct (mc_traverse (mc_fk_path Fk2_eq_dec M2) p) as [ps|e] eqn:Et; cbv iota; intro H.
    - discriminate H.
    - injection H as <-.
      exact (cm_traverse_inr (fun z => ET z) (mc_fk_path Fk2_eq_dec M2) p
               (fun x z Hz => et_fk x z Hz) e Et).
  Qed.

  Lemma et_term t y : mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t = inr y -> ET y.
  Proof.
    unfold mc_term.
    destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t) as [u|[k|a]] eqn:Et; cbv iota; intro H.
    - discriminate H.
    - injection H as <-.
      exact (Proofs.base_translate.map_trans_term_error_true_proof
               V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Empty_set Empty_set Obj
               V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t (te_no_fk_image k) Et).
    - injection H as <-.
      exact (Proofs.base_translate.map_trans_term_error_true_proof
               V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Empty_set Empty_set Obj
               V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t (te_no_att_image a) Et).
  Qed.

  Lemma et_en_entry {En1 : Type} (p : En1 * En2) y :
    mc_en_entry En2_eq_dec M2 p = inr y -> ET y.
  Proof.
    unfold mc_en_entry. destruct (mc_en En2_eq_dec M2 (snd p)) as [e3|e] eqn:Em; cbv iota;
      intro H.
    - discriminate H.
    - injection H as <-. exact (et_en _ _ Em).
  Qed.

  Lemma et_fk_entry {Fk1 : Type} (p : Fk1 * (En2 * list Fk2)) y :
    mc_fk_entry En2_eq_dec Fk2_eq_dec M2 p = inr y -> ET y.
  Proof.
    unfold mc_fk_entry.
    destruct (mc_en En2_eq_dec M2 (fst (snd p))) as [e3|e] eqn:Em; cbv iota.
    - destruct (mc_path Fk2_eq_dec M2 (snd (snd p))) as [l|e'] eqn:Ep; cbv iota; intro H.
      + discriminate H.
      + injection H as <-. exact (et_path _ _ Ep).
    - intro H. injection H as <-. exact (et_en _ _ Em).
  Qed.

  Lemma et_att_entry {Att1 : Type} (p : Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj) y :
    mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 p = inr y -> ET y.
  Proof.
    unfold mc_att_entry.
    destruct (mc_en En2_eq_dec M2 (ai_en (snd p))) as [e3|e] eqn:Em; cbv iota.
    - destruct (mc_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term (snd p)))
        as [t|e'] eqn:Et; cbv iota; intro H.
      + discriminate H.
      + injection H as <-. exact (et_term _ _ Et).
    - intro H. injection H as <-. exact (et_en _ _ Em).
  Qed.

End ErrT.

Lemma bt_map_compose_error_true : map_compose_error_true.
Proof.
  unfold map_compose_error_true.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 e H.
  unfold map_compose in H.
  destruct (sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec (map_dst M1) (map_src M2)) eqn:Eq; cbv iota in H.
  - destruct (mc_traverse (mc_en_entry En2_eq_dec M2) (map_ens M1)) as [ens|e1] eqn:E1;
      cbv iota in H.
    + destruct (mc_traverse (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1)) as [fks|e2]
        eqn:E2; cbv iota in H.
      * destruct (mc_traverse (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
                    (map_atts M1)) as [atts|e3] eqn:E3; cbv iota in H.
        -- discriminate H.
        -- injection H as <-.
           exact (cm_traverse_inr (fun z => cm_errT En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 z)
                    _ _ (fun x z Hz => et_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                           M2 x z Hz) _ E3).
      * injection H as <-.
        exact (cm_traverse_inr (fun z => cm_errT En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 z)
                 _ _ (fun x z Hz => et_fk_entry En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 x z Hz)
                 _ E2).
    + injection H as <-.
      exact (cm_traverse_inr (fun z => cm_errT En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 z)
               _ _ (fun x z Hz => et_en_entry En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 x z Hz)
               _ E1).
  - injection H as <-. exact I.
Qed.

Definition map_compose_error_true_proof : map_compose_error_true := bt_map_compose_error_true.


(* ------------------------------------------------------------------ *)
(* map_compose_ok_iff.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma bt_map_compose_ok_iff : map_compose_ok_iff.
Proof.
  unfold map_compose_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2.
  pose proof (bt_sch_equalsb_correct V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (map_dst M1) (map_src M2)) as Hs.
  split.
  - intros [M H].
    destruct (cm_ok_inv V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Obj_eq_dec M1 M2 M H) as [Eq [ens [fks [atts [E1 [E2 [E3 _]]]]]]].
    split; [exact (proj1 Hs Eq) |].
    unfold mc_covered. split; [|split].
    + intros e1 e2 Hin.
      destruct (mt_inl_all _ _ _ E1 _ Hin) as [y Hy].
      exists (snd y). exact (proj2 (mc_en_entry_inl En2_eq_dec M2 _ _ Hy)).
    + intros k e2 p Hin.
      destruct (mt_inl_all _ _ _ E2 _ Hin) as [y Hy].
      destruct (mc_fk_entry_inl _ _ _ _ _ Hy) as [_ [e3 [l [Em [Ep _]]]]].
      cbn [fst snd] in Em, Ep.
      destruct (mc_path_inl _ _ _ _ Ep) as [imgs [_ [_ H3]]].
      split; [exists e3; exact (mc_en_inl _ _ _ _ Em) | exact H3].
    + intros a img Hin.
      destruct (mt_inl_all _ _ _ E3 _ Hin) as [y Hy].
      destruct (mc_att_entry_inl _ _ _ _ _ _ _ Hy) as [_ [e3 [t [Em [Et _]]]]].
      cbn [fst snd] in Em, Et.
      pose proof (mc_term_cov _ _ _ _ _ _ (mc_term_inl _ _ _ _ _ _ Et)) as [Hk Ha].
      split; [exists e3; exact (mc_en_inl _ _ _ _ Em) | split; assumption].
  - intros [Hs' [Hen [Hfk Hat]]].
    destruct (mt_all_inl (mc_en_entry En2_eq_dec M2) (map_ens M1)) as [ens E1].
    { intros x Hx. destruct x as [e1 e2].
      destruct (Hen e1 e2 Hx) as [e3 He3].
      exists (e1, e3). unfold mc_en_entry. cbn [snd].
      rewrite (mc_en_intro _ _ _ _ He3). reflexivity. }
    destruct (mt_all_inl (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1)) as [fks E2].
    { intros x Hx. destruct x as [k [e2 p]].
      destruct (Hfk k e2 p Hx) as [[e3 He3] Hp].
      destruct (mt_fkpath_intro _ _ p Hp) as [l Hl].
      exists (k, (e3, l)). unfold mc_fk_entry. cbn [fst snd].
      rewrite (mc_en_intro _ _ _ _ He3), Hl. reflexivity. }
    destruct (mt_all_inl (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
                (map_atts M1)) as [atts E3].
    { intros x Hx. destruct x as [a img].
      destruct (Hat a img Hx) as [[e3 He3] [Hk Ha]].
      destruct (Proofs.base_translate.map_trans_term_ok_if_images_proof
                  V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Empty_set Empty_set Obj
                  V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term img) Hk Ha) as [t Ht].
      exists (a, Build_att_image (ai_var img) e3 t).
      unfold mc_att_entry. cbn [fst snd].
      rewrite (mc_en_intro _ _ _ _ He3), (mc_term_intro _ _ _ _ _ _ Ht). reflexivity. }
    exists (Build_mapping (map_src M1) (map_dst M2) ens fks atts).
    exact (cm_ok_intro V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
             Obj_eq_dec M1 M2 ens fks atts (proj2 Hs Hs') E1 E2 E3).
Qed.

Definition map_compose_ok_iff_proof : map_compose_ok_iff := bt_map_compose_ok_iff.

(* ------------------------------------------------------------------ *)
(* map_compose_images.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma cm_facts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj) :
  map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec M1 M2 = cr_ok M ->
  (forall k, map_fk_img Fk1_eq_dec M1 k = None -> map_fk_img Fk1_eq_dec M k = None)
  /\ (forall k e2 p, map_fk_img Fk1_eq_dec M1 k = Some (e2, p) ->
        exists e3 imgs,
          map_en_img En2_eq_dec M2 e2 = Some e3
          /\ map (map_fk_img Fk2_eq_dec M2) p = map Some imgs
          /\ map_fk_img Fk1_eq_dec M k = Some (e3, concat (map snd imgs)))
  /\ (forall a, map_att_img Att1_eq_dec M1 a = None -> map_att_img Att1_eq_dec M a = None)
  /\ (forall a img, map_att_img Att1_eq_dec M1 a = Some img ->
        exists e3 t,
          map_en_img En2_eq_dec M2 (ai_en img) = Some e3
          /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set)
               V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term img) = tr_ok t
          /\ map_att_img Att1_eq_dec M a
             = Some (Build_att_image (ai_var img) e3 t)).
Proof.
  intro H.
  destruct (cm_ok_inv V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec M1 M2 M H) as [_ [ens [fks [atts [E1 [E2 [E3 HM]]]]]]].
  subst M.
  assert (Hfst : forall (p : Fk1 * (En2 * list Fk2)) q, mc_fk_entry En2_eq_dec Fk2_eq_dec M2 p = inl q -> fst q = fst p).
  { intros p q Hq. exact (proj1 (mc_fk_entry_inl _ _ _ _ _ Hq)). }
  pose proof (mt_assoc Fk1_eq_dec (mc_fk_entry En2_eq_dec Fk2_eq_dec M2) (map_fks M1) fks
                Hfst E2) as Hf.
  assert (Hfsta : forall (p : Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj) q, mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 p = inl q
                    -> fst q = fst p).
  { intros p q Hq. exact (proj1 (mc_att_entry_inl _ _ _ _ _ _ _ Hq)). }
  pose proof (mt_assoc Att1_eq_dec (mc_att_entry V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2)
                (map_atts M1) atts Hfsta E3) as Ha.
  split; [|split; [|split]].
  - intros k Hk. exact (proj1 (Hf k) Hk).
  - intros k e2 p Hk.
    destruct (proj2 (Hf k) (e2, p) Hk) as [w [Hw Hlw]].
    destruct (mc_fk_entry_inl _ _ _ _ _ Hw) as [_ [e3 [l [Em [Ep Hsnd]]]]].
    cbn [fst snd] in Em, Ep, Hsnd.
    destruct (mc_path_inl _ _ _ _ Ep) as [imgs [Himgs [Hl _]]].
    exists e3, imgs. split; [exact (mc_en_inl _ _ _ _ Em) |]. split; [exact Himgs |].
    rewrite Hsnd, Hl in Hlw. exact Hlw.
  - intros a Hk. exact (proj1 (Ha a) Hk).
  - intros a img Hk.
    destruct (proj2 (Ha a) img Hk) as [w [Hw Hlw]].
    destruct (mc_att_entry_inl _ _ _ _ _ _ _ Hw) as [_ [e3 [t [Em [Et Hsnd]]]]].
    cbn [fst snd] in Em, Et, Hsnd.
    exists e3, t. split; [exact (mc_en_inl _ _ _ _ Em) |].
    split; [exact (mc_term_inl _ _ _ _ _ _ Et) |].
    rewrite Hsnd in Hlw. exact Hlw.
Qed.

Lemma bt_map_compose_images : map_compose_images.
Proof.
  unfold map_compose_images.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
    V_eq_dec Ty_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec M1 M2 M H.
  destruct (cm_facts V_eq_dec Ty_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 M H) as [Hf0 [Hf1 [Ha0 Ha1]]].
  destruct (cm_ok_inv V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec M1 M2 M H) as [_ [ens [fks [atts [E1 [E2 [E3 HM]]]]]]].
  assert (Hfst : forall (p : En1 * En2) q, mc_en_entry En2_eq_dec M2 p = inl q -> fst q = fst p).
  { intros p q Hq. exact (proj1 (mc_en_entry_inl _ _ _ _ Hq)). }
  pose proof (mt_assoc En1_eq_dec (mc_en_entry En2_eq_dec M2) (map_ens M1) ens Hfst E1) as Hen.
  subst M.
  split; [reflexivity |]. split; [reflexivity |]. split; [|exact (conj Hf0 (conj Hf1 (conj Ha0 Ha1)))].
  intro e1.
  destruct (Hen e1) as [Hn Hs].
  destruct (map_en_img En1_eq_dec M1 e1) as [e2|] eqn:Ee; cbv iota.
  - destruct (Hs e2 Ee) as [w [Hw Hl]].
    pose proof (proj2 (mc_en_entry_inl _ _ _ _ Hw)) as H2. cbn [fst snd] in H2.
    rewrite H2. exact Hl.
  - exact (Hn Ee).
Qed.

Definition map_compose_images_proof : map_compose_images := bt_map_compose_images.


(* ------------------------------------------------------------------ *)
(* map_compose_trans.                                                  *)
(* ------------------------------------------------------------------ *)

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments Proofs.base_translate.tr_list
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.
#[local] Arguments Proofs.base_translate.eq_sym
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _ _.
#[local] Arguments Proofs.base_translate.eq_fk
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _ _.
#[local] Arguments Proofs.base_translate.eq_att
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _ _.
#[local] Arguments Proofs.base_translate.term_ind_loc
  {V Ty Sym Fk1 Att1 Gen Sk Obj} P _ _ _ _ _ _ _ _.
Local Notation tr_list := Proofs.base_translate.tr_list.
Local Notation eq_sym := Proofs.base_translate.eq_sym.
Local Notation eq_fk := Proofs.base_translate.eq_fk.
Local Notation eq_att := Proofs.base_translate.eq_att.
Local Notation term_ind_loc := Proofs.base_translate.term_ind_loc.

Lemma assoc_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H.
  - discriminate H.
  - destruct (dec k k') as [e|n].
    + subst k'. injection H as <-. left. reflexivity.
    + right. exact (IH H).
Qed.

Section TrLemmas.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  Lemma lift_id (t : sch_term V Ty Sym Fk1 Att1 Obj) :
    sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t = t.
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t => sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t = t)
      _ _ _ _ _ _ _).
    - intro x. reflexivity.
    - intros f args Hargs.
      assert (Hl : sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (t_sym f args)
                   = t_sym f (map (sch_term_lift (Gen := Empty_set) (Sk := Empty_set)) args))
        by reflexivity.
      rewrite Hl. f_equal.
      transitivity (map (fun x => x) args); [|apply map_id].
      apply map_ext_in. intros a Ha. exact (proj1 (Forall_forall _ _) Hargs a Ha).
    - intros a arg IH. 
      assert (Hl : sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (t_att a arg)
                   = t_att a (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) arg))
        by reflexivity.
      rewrite Hl, IH. reflexivity.
    - intros k arg IH.
      assert (Hl : sch_term_lift (Gen := Empty_set) (Sk := Empty_set) (t_fk k arg)
                   = t_fk k (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) arg))
        by reflexivity.
      rewrite Hl, IH. reflexivity.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty. reflexivity.
  Qed.

  Lemma lift_subst {G S : Type} (x : V) (r : sch_term V Ty Sym Fk1 Att1 Obj)
      (s : sch_term V Ty Sym Fk1 Att1 Obj) :
    sch_term_lift (Gen := G) (Sk := S) (term_subst1 V_eq_dec x r s)
    = term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
        (sch_term_lift (Gen := G) (Sk := S) s).
  Proof.
    revert s.
    refine (term_ind_loc
      (fun s => sch_term_lift (Gen := G) (Sk := S) (term_subst1 V_eq_dec x r s)
        = term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
            (sch_term_lift (Gen := G) (Sk := S) s))
      _ _ _ _ _ _ _).
    - intro y.
      assert (H1 : term_subst1 V_eq_dec x r (t_var y) = if V_eq_dec x y then r else t_var y)
        by reflexivity.
      assert (H2 : term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
                     (sch_term_lift (Gen := G) (Sk := S) (t_var y))
                   = if V_eq_dec x y then sch_term_lift (Gen := G) (Sk := S) r else t_var y)
        by reflexivity.
      rewrite H1, H2. destruct (V_eq_dec x y); reflexivity.
    - intros f args Hargs.
      assert (H1 : term_subst1 V_eq_dec x r (t_sym f args)
                   = t_sym f (map (term_subst1 V_eq_dec x r) args)) by reflexivity.
      assert (H2 : sch_term_lift (Gen := G) (Sk := S) (t_sym f (map (term_subst1 V_eq_dec x r) args))
                   = t_sym f (map (sch_term_lift (Gen := G) (Sk := S))
                                (map (term_subst1 V_eq_dec x r) args))) by reflexivity.
      assert (H3 : sch_term_lift (Gen := G) (Sk := S) (t_sym f args)
                   = t_sym f (map (sch_term_lift (Gen := G) (Sk := S)) args)) by reflexivity.
      assert (H4 : term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
                     (t_sym f (map (sch_term_lift (Gen := G) (Sk := S)) args))
                   = t_sym f (map (term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r))
                                (map (sch_term_lift (Gen := G) (Sk := S)) args))) by reflexivity.
      rewrite H1, H2, H3, H4. f_equal. rewrite !map_map. apply map_ext_in.
      intros a Ha. exact (proj1 (Forall_forall _ _) Hargs a Ha).
    - intros a arg IH.
      assert (H1 : term_subst1 V_eq_dec x r (t_att a arg) = t_att a (term_subst1 V_eq_dec x r arg))
        by reflexivity.
      rewrite H1.
      change (t_att a (sch_term_lift (Gen := G) (Sk := S) (term_subst1 V_eq_dec x r arg))
              = t_att a (term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
                           (sch_term_lift (Gen := G) (Sk := S) arg))).
      rewrite IH. reflexivity.
    - intros k arg IH.
      assert (H1 : term_subst1 V_eq_dec x r (t_fk k arg) = t_fk k (term_subst1 V_eq_dec x r arg))
        by reflexivity.
      rewrite H1.
      change (t_fk k (sch_term_lift (Gen := G) (Sk := S) (term_subst1 V_eq_dec x r arg))
              = t_fk k (term_subst1 V_eq_dec x (sch_term_lift (Gen := G) (Sk := S) r)
                           (sch_term_lift (Gen := G) (Sk := S) arg))).
      rewrite IH. reflexivity.
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty. reflexivity.
  Qed.

  Lemma lift_apply_path {G S : Type} (p : list Fk1) (r : sch_term V Ty Sym Fk1 Att1 Obj) :
    sch_term_lift (Gen := G) (Sk := S) (apply_path p r)
    = apply_path p (sch_term_lift (Gen := G) (Sk := S) r).
  Proof.
    revert r. induction p as [|k p IH]; intro r.
    - reflexivity.
    - unfold apply_path in *. simpl. exact (IH (t_fk k r)).
  Qed.

  Lemma subst_apply_path {G S : Type} (x : V) (u : term V Ty Sym Fk1 Att1 G S Obj)
      (p : list Fk1) (r : term V Ty Sym Fk1 Att1 G S Obj) :
    term_subst1 V_eq_dec x u (apply_path p r)
    = apply_path p (term_subst1 V_eq_dec x u r).
  Proof.
    revert r. induction p as [|k p IH]; intro r.
    - reflexivity.
    - unfold apply_path in *. simpl. exact (IH (t_fk k r)).
  Qed.

  (* Substitutions into a term with one variable commute. *)
  Lemma subst_commute {G S : Type} (x y : V)
      (r' u : term V Ty Sym Fk1 Att1 G S Obj) (t : sch_term V Ty Sym Fk1 Att1 Obj) :
    (forall z, In z (mc_term_vars t) -> z = y) ->
    term_subst1 V_eq_dec x r' (term_subst1 V_eq_dec y u (sch_term_lift t))
    = term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u) (sch_term_lift t).
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t => (forall z, In z (mc_term_vars t) -> z = y) ->
        term_subst1 V_eq_dec x r' (term_subst1 V_eq_dec y u (sch_term_lift t))
        = term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u) (sch_term_lift t))
      _ _ _ _ _ _ _).
    - intros z Hv.
      pose proof (Hv z (or_introl eq_refl)) as Hz. subst z.
      assert (H1 : term_subst1 V_eq_dec y u (sch_term_lift (Gen := G) (Sk := S) (t_var y))
                   = if V_eq_dec y y then u else t_var y) by reflexivity.
      assert (H2 : term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u)
                     (sch_term_lift (Gen := G) (Sk := S) (t_var y))
                   = if V_eq_dec y y then term_subst1 V_eq_dec x r' u else t_var y)
        by reflexivity.
      rewrite H1, H2. destruct (V_eq_dec y y) as [_|n]; [reflexivity | contradiction (n eq_refl)].
    - intros f args Hargs Hv.
      assert (H3 : sch_term_lift (Gen := G) (Sk := S) (t_sym f args)
                   = t_sym f (map (sch_term_lift (Gen := G) (Sk := S)) args)) by reflexivity.
      rewrite H3.
      change (t_sym f (map (term_subst1 V_eq_dec x r')
                (map (term_subst1 V_eq_dec y u) (map (sch_term_lift (Gen := G) (Sk := S)) args)))
              = t_sym f (map (term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u))
                (map (sch_term_lift (Gen := G) (Sk := S)) args))).
      f_equal. rewrite !map_map. apply map_ext_in.
      intros a Ha. refine (proj1 (Forall_forall _ _) Hargs a Ha _).
      intros z Hz. apply Hv. apply in_flat_map. exists a. split; assumption.
    - intros a arg IH Hv.
      assert (H3 : sch_term_lift (Gen := G) (Sk := S) (t_att a arg)
                   = t_att a (sch_term_lift (Gen := G) (Sk := S) arg)) by reflexivity.
      rewrite H3.
      change (t_att a (term_subst1 V_eq_dec x r' (term_subst1 V_eq_dec y u
                (sch_term_lift (Gen := G) (Sk := S) arg)))
              = t_att a (term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u)
                (sch_term_lift (Gen := G) (Sk := S) arg))).
      rewrite (IH Hv). reflexivity.
    - intros k arg IH Hv.
      assert (H3 : sch_term_lift (Gen := G) (Sk := S) (t_fk k arg)
                   = t_fk k (sch_term_lift (Gen := G) (Sk := S) arg)) by reflexivity.
      rewrite H3.
      change (t_fk k (term_subst1 V_eq_dec x r' (term_subst1 V_eq_dec y u
                (sch_term_lift (Gen := G) (Sk := S) arg)))
              = t_fk k (term_subst1 V_eq_dec y (term_subst1 V_eq_dec x r' u)
                (sch_term_lift (Gen := G) (Sk := S) arg))).
      rewrite (IH Hv). reflexivity.
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty Hv. reflexivity.
  Qed.

  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma tr_list_map {G1 S1 G2 S2 : Type}
      (F : term V Ty Sym Fk1 Att1 G1 S1 Obj -> term V Ty Sym Fk1 Att1 G2 S2 Obj)
      (h : term V Ty Sym Fk2 Att2 G1 S1 Obj -> term V Ty Sym Fk2 Att2 G2 S2 Obj)
      (args : list (term V Ty Sym Fk1 Att1 G1 S1 Obj)) :
    (forall a, In a args ->
       map_trans_term (Gen := G2) (Sk := S2) V_eq_dec Fk1_eq_dec Att1_eq_dec M (F a)
       = match map_trans_term (Gen := G1) (Sk := S1) V_eq_dec Fk1_eq_dec Att1_eq_dec M a with
         | tr_ok u => tr_ok (h u)
         | tr_err e => tr_err e
         end) ->
    tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M (map F args)
    = match tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args with
      | inl us => inl (map h us)
      | inr e => inr e
      end.
  Proof.
    induction args as [|a l IH]; intro H.
    - reflexivity.
    - simpl. rewrite (H a (or_introl eq_refl)).
      destruct (map_trans_term (Gen := G1) (Sk := S1) V_eq_dec Fk1_eq_dec Att1_eq_dec M a)
        as [r|e]; cbv iota.
      + rewrite (IH (fun x Hx => H x (or_intror Hx))).
        destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M l) as [rs|e]; reflexivity.
      + reflexivity.
  Qed.


End TrLemmas.

Section TrLemmas2.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  (* Translating a lifted schema term. *)
  Lemma trans_lift {G S : Type} (s : sch_term V Ty Sym Fk1 Att1 Obj) :
    map_trans_term (Gen := G) (Sk := S) V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (sch_term_lift (Gen := G) (Sk := S) s)
    = match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
              V_eq_dec Fk1_eq_dec Att1_eq_dec M s with
      | tr_ok u => tr_ok (sch_term_lift (Gen := G) (Sk := S) u)
      | tr_err e => tr_err e
      end.
  Proof.
    revert s.
    refine (term_ind_loc
      (fun s => map_trans_term (Gen := G) (Sk := S) V_eq_dec Fk1_eq_dec Att1_eq_dec M
                  (sch_term_lift (Gen := G) (Sk := S) s)
        = match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M s with
          | tr_ok u => tr_ok (sch_term_lift (Gen := G) (Sk := S) u)
          | tr_err e => tr_err e
          end)
      _ _ _ _ _ _ _).
    - intro x. reflexivity.
    - intros f args Hargs.
      assert (Hl : sch_term_lift (Gen := G) (Sk := S) (t_sym f args)
                   = t_sym f (map (sch_term_lift (Gen := G) (Sk := S)) args)) by reflexivity.
      rewrite Hl. rewrite eq_sym, eq_sym.
      assert (E : tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M
                    (map (sch_term_lift (Gen := G) (Sk := S)) args)
                  = match tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args with
                    | inl us => inl (map (sch_term_lift (Gen := G) (Sk := S)) us)
                    | inr e => inr e
                    end)
        by exact (tr_list_map (G1 := Empty_set) (S1 := Empty_set) (G2 := G) (S2 := S)
                 V_eq_dec Fk1_eq_dec Att1_eq_dec M
                 (sch_term_lift (Gen := G) (Sk := S)) (sch_term_lift (Gen := G) (Sk := S)) args
                 (fun a Ha => proj1 (Forall_forall _ _) Hargs a Ha)).
      rewrite E.
      destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [us|e]; reflexivity.
    - intros a arg IH.
      assert (Hl : sch_term_lift (Gen := G) (Sk := S) (t_att a arg)
                   = t_att a (sch_term_lift (Gen := G) (Sk := S) arg)) by reflexivity.
      rewrite Hl, eq_att, eq_att, IH.
      destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e]; cbv iota; [|reflexivity].
      destruct (map_att_img Att1_eq_dec M a) as [img|]; cbv iota; [|reflexivity].
      rewrite (lift_id (ai_term img)), lift_subst. reflexivity.
    - intros k arg IH.
      assert (Hl : sch_term_lift (Gen := G) (Sk := S) (t_fk k arg)
                   = t_fk k (sch_term_lift (Gen := G) (Sk := S) arg)) by reflexivity.
      rewrite Hl, eq_fk, eq_fk, IH.
      destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e]; cbv iota; [|reflexivity].
      destruct (map_fk_img Fk1_eq_dec M k) as [[en path]|]; cbv iota; [|reflexivity].
      rewrite lift_apply_path. reflexivity.
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty. reflexivity.
  Qed.

  (* Translating after a substitution. *)
  Lemma trans_subst {G S : Type} (Hov : att_images_one_var M) (x : V)
      (r : term V Ty Sym Fk1 Att1 G S Obj) (r' : term V Ty Sym Fk2 Att2 G S Obj) :
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r = tr_ok r' ->
    forall s : term V Ty Sym Fk1 Att1 G S Obj,
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (term_subst1 V_eq_dec x r s)
    = match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M s with
      | tr_ok u => tr_ok (term_subst1 V_eq_dec x r' u)
      | tr_err e => tr_err e
      end.
  Proof.
    intro Hr.
    refine (term_ind_loc
      (fun s => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (term_subst1 V_eq_dec x r s)
        = match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M s with
          | tr_ok u => tr_ok (term_subst1 V_eq_dec x r' u)
          | tr_err e => tr_err e
          end)
      _ _ _ _ _ _ _).
    - intro y.
      assert (H1 : term_subst1 V_eq_dec x r (t_var y) = if V_eq_dec x y then r else t_var y)
        by reflexivity.
      rewrite H1. destruct (V_eq_dec x y) as [e|n].
      + subst y.
        assert (H5 : term_subst1 V_eq_dec x r' (t_var x) = r').
        { cbn. destruct (V_eq_dec x x) as [_|n]; [reflexivity | contradiction (n eq_refl)]. }
        change (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r
                = tr_ok (term_subst1 V_eq_dec x r' (t_var x))).
        rewrite H5. exact Hr.
      + assert (H5 : term_subst1 V_eq_dec x r' (t_var y) = t_var y).
        { cbn. destruct (V_eq_dec x y) as [e|_]; [contradiction (n e) | reflexivity]. }
        change (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_var y)
                = tr_ok (term_subst1 V_eq_dec x r' (t_var y))).
        rewrite H5. reflexivity.
    - intros f args Hargs.
      assert (H1 : term_subst1 V_eq_dec x r (t_sym f args)
                   = t_sym f (map (term_subst1 V_eq_dec x r) args)) by reflexivity.
      rewrite H1. rewrite eq_sym, eq_sym.
      rewrite (tr_list_map V_eq_dec Fk1_eq_dec Att1_eq_dec M
                 (term_subst1 V_eq_dec x r) (term_subst1 V_eq_dec x r') args
                 (fun a Ha => proj1 (Forall_forall _ _) Hargs a Ha)).
      destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [us|e]; reflexivity.
    - intros a arg IH.
      assert (H1 : term_subst1 V_eq_dec x r (t_att a arg) = t_att a (term_subst1 V_eq_dec x r arg))
        by reflexivity.
      rewrite H1, eq_att, eq_att, IH.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [u|e]; cbv iota;
        [|reflexivity].
      destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Hi; cbv iota; [|reflexivity].
      assert (Hin : In (a, img) (map_atts M)) by exact (assoc_lookup_in _ _ _ _ Hi).
      rewrite (subst_commute V_eq_dec x (ai_var img) r' u (ai_term img)
                 (fun z Hz => Hov a img z Hin Hz)).
      reflexivity.
    - intros k arg IH.
      assert (H1 : term_subst1 V_eq_dec x r (t_fk k arg) = t_fk k (term_subst1 V_eq_dec x r arg))
        by reflexivity.
      rewrite H1, eq_fk, eq_fk, IH.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [u|e]; cbv iota;
        [|reflexivity].
      destruct (map_fk_img Fk1_eq_dec M k) as [[en path]|]; cbv iota; [|reflexivity].
      rewrite subst_apply_path. reflexivity.
    - intros g. reflexivity.
    - intros s0. reflexivity.
    - intros o ty. reflexivity.
  Qed.

End TrLemmas2.

Section TrMain.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj.

  Lemma apply_path_trans {G S : Type} (p : list Fk2)
      (imgs : list (En3 * list Fk3)) :
    map (map_fk_img Fk2_eq_dec M2) p = map Some imgs ->
    forall (u : term V Ty Sym Fk2 Att2 G S Obj) (t' : term V Ty Sym Fk3 Att3 G S Obj),
    map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 u = tr_ok t' ->
    map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (apply_path p u)
    = tr_ok (apply_path (concat (map snd imgs)) t').
  Proof.
    revert imgs. induction p as [|k p IH]; intros imgs Himgs u t' Hu.
    - destruct imgs as [|i imgs]; [|discriminate Himgs].
      simpl. exact Hu.
    - destruct imgs as [|[e3 pk] imgs]; [discriminate Himgs|].
      simpl in Himgs. injection Himgs as Hk Hrest.
      unfold apply_path in *. simpl.
      assert (Hf : map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (t_fk k u)
                   = tr_ok (fold_left (fun r k0 => t_fk k0 r) pk t')).
      { rewrite eq_fk, Hu, Hk. reflexivity. }
      rewrite (IH imgs Hrest (t_fk k u) _ Hf).
      simpl. rewrite fold_left_app. reflexivity.
  Qed.

  Lemma tr_list_ok {G S : Type}
      (Hov : att_images_one_var M2) (args : list (term V Ty Sym Fk1 Att1 G S Obj)) :
    (forall a, In a args ->
       forall t1, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 a = tr_ok t1 ->
         exists t3, map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t1 = tr_ok t3
                    /\ map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok t3) ->
    forall rs, tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 args = inl rs ->
    exists ts, tr_list V_eq_dec Fk2_eq_dec Att2_eq_dec M2 rs = inl ts
               /\ tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args = inl ts.
  Proof.
    induction args as [|a l IH]; intros H rs Hl; simpl in Hl.
    - injection Hl as <-. exists []. split; reflexivity.
    - destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 a) as [r|e] eqn:Ha;
        [|discriminate Hl].
      destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 l) as [rs'|e] eqn:Hl';
        [|discriminate Hl].
      injection Hl as <-.
      destruct (H a (or_introl eq_refl) r Ha) as [t3 [H2 H3]].
      destruct (IH (fun x Hx => H x (or_intror Hx)) rs' eq_refl) as [ts' [H4 H5]].
      exists (t3 :: ts'). split.
      + simpl. rewrite H2, H4. reflexivity.
      + simpl. rewrite H3, H5. reflexivity.
  Qed.

  Lemma tr_list_err {G S : Type} (args : list (term V Ty Sym Fk1 Att1 G S Obj)) :
    (forall a, In a args ->
       (forall t1, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 a = tr_ok t1 ->
         exists t3, map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t1 = tr_ok t3
                    /\ map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok t3)
       /\ (forall e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 a = tr_err e ->
             map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_err e)) ->
    forall e, tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 args = inr e ->
    tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M args = inr e.
  Proof.
    induction args as [|a l IH]; intros H e Hl; simpl in Hl.
    - discriminate Hl.
    - destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 a) as [r|e0] eqn:Ha.
      + destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 l) as [rs'|e1] eqn:Hl';
          [discriminate Hl|].
        injection Hl as <-.
        destruct (proj1 (H a (or_introl eq_refl)) r Ha) as [t3 [_ H3]].
        simpl. rewrite H3. rewrite (IH (fun x Hx => H x (or_intror Hx)) _ eq_refl). reflexivity.
      + injection Hl as <-.
        simpl. rewrite (proj2 (H a (or_introl eq_refl)) _ Ha). reflexivity.
  Qed.

  Lemma trans_main {G S : Type} (Hov : att_images_one_var M2)
      (Hf0 : forall k, map_fk_img Fk1_eq_dec M1 k = None -> map_fk_img Fk1_eq_dec M k = None)
      (Hf1 : forall k e2 p, map_fk_img Fk1_eq_dec M1 k = Some (e2, p) ->
        exists e3 imgs,
          map_en_img En2_eq_dec M2 e2 = Some e3
          /\ map (map_fk_img Fk2_eq_dec M2) p = map Some imgs
          /\ map_fk_img Fk1_eq_dec M k = Some (e3, concat (map snd imgs)))
      (Ha0 : forall a, map_att_img Att1_eq_dec M1 a = None -> map_att_img Att1_eq_dec M a = None)
      (Ha1 : forall a img, map_att_img Att1_eq_dec M1 a = Some img ->
        exists e3 t,
          map_en_img En2_eq_dec M2 (ai_en img) = Some e3
          /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set)
               V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term img) = tr_ok t
          /\ map_att_img Att1_eq_dec M a
             = Some (Build_att_image (ai_var img) e3 t))
      (t : term V Ty Sym Fk1 Att1 G S Obj) :
    (forall t1, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_ok t1 ->
       exists t3, map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t1 = tr_ok t3
                  /\ map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t3)
    /\ (forall e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_err e ->
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e).
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t =>
        (forall t1, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_ok t1 ->
           exists t3, map_trans_term V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t1 = tr_ok t3
                      /\ map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t3)
        /\ (forall e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_err e ->
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e))
      _ _ _ _ _ _ _).
    - intro x. split.
      + intros t1 H. simpl in H. injection H as <-. eexists. split; reflexivity.
      + intros e H. simpl in H. discriminate H.
    - intros f args Hargs. split.
      + intros t1 H. rewrite eq_sym in H.
        destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 args) as [rs|e] eqn:Hl;
          [|discriminate H].
        injection H as <-.
        destruct (tr_list_ok Hov args
                    (fun a Ha => proj1 (proj1 (Forall_forall _ _) Hargs a Ha)) rs Hl)
          as [ts [H2 H3]].
        exists (t_sym f ts). split.
        * rewrite eq_sym, H2. reflexivity.
        * rewrite eq_sym, H3. reflexivity.
      + intros e H. rewrite eq_sym in H.
        destruct (tr_list V_eq_dec Fk1_eq_dec Att1_eq_dec M1 args) as [rs|e'] eqn:Hl;
          [discriminate H|].
        injection H as <-.
        rewrite eq_sym, (tr_list_err args (fun a Ha => proj1 (Forall_forall _ _) Hargs a Ha)
                           _ Hl).
        reflexivity.
    - intros a arg IH. split.
      + intros t1 H. rewrite eq_att in H.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 arg) as [r|e] eqn:Ea;
          [|discriminate H].
        destruct (map_att_img Att1_eq_dec M1 a) as [img|] eqn:Hi; [|discriminate H].
        injection H as <-.
        destruct (proj1 IH r eq_refl) as [t3' [H2 H3]].
        destruct (Ha1 a img Hi) as [e3 [tt [_ [Hct Hm]]]].
        pose proof (trans_lift V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (G := G) (S := S) (ai_term img))
          as HA.
        rewrite Hct in HA.
        pose proof (trans_subst V_eq_dec Fk2_eq_dec Att2_eq_dec M2 Hov (ai_var img) r t3' H2
                      (sch_term_lift (ai_term img))) as HB.
        rewrite HA in HB.
        exists (term_subst1 V_eq_dec (ai_var img) t3' (sch_term_lift tt)). split.
        * exact HB.
        * rewrite eq_att, H3, Hm. reflexivity.
      + intros e H. rewrite eq_att in H.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 arg) as [r|e'] eqn:Ea.
        * destruct (map_att_img Att1_eq_dec M1 a) as [img|] eqn:Hi; [discriminate H|].
          injection H as <-.
          destruct (proj1 IH r eq_refl) as [t3' [H2 H3]].
          rewrite eq_att, H3, (Ha0 a Hi). reflexivity.
        * injection H as <-.
          rewrite eq_att, (proj2 IH _ eq_refl). reflexivity.
    - intros k arg IH. split.
      + intros t1 H. rewrite eq_fk in H.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 arg) as [r|e] eqn:Ea;
          [|discriminate H].
        destruct (map_fk_img Fk1_eq_dec M1 k) as [[e2 path]|] eqn:Hi; [|discriminate H].
        injection H as <-.
        destruct (proj1 IH r eq_refl) as [t3' [H2 H3]].
        destruct (Hf1 k e2 path Hi) as [e3 [imgs [_ [Himgs Hm]]]].
        exists (apply_path (concat (map snd imgs)) t3'). split.
        * exact (apply_path_trans path imgs Himgs r t3' H2).
        * rewrite eq_fk, H3, Hm. reflexivity.
      + intros e H. rewrite eq_fk in H.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M1 arg) as [r|e'] eqn:Ea.
        * destruct (map_fk_img Fk1_eq_dec M1 k) as [[e2 path]|] eqn:Hi; [discriminate H|].
          injection H as <-.
          destruct (proj1 IH r eq_refl) as [t3' [H2 H3]].
          rewrite eq_fk, H3, (Hf0 k Hi). reflexivity.
        * injection H as <-.
          rewrite eq_fk, (proj2 IH _ eq_refl). reflexivity.
    - intro g. split.
      + intros t1 H. simpl in H. injection H as <-. eexists. split; reflexivity.
      + intros e H. simpl in H. discriminate H.
    - intro s0. split.
      + intros t1 H. simpl in H. injection H as <-. eexists. split; reflexivity.
      + intros e H. simpl in H. discriminate H.
    - intros o ty. split.
      + intros t1 H. simpl in H. injection H as <-. eexists. split; reflexivity.
      + intros e H. simpl in H. discriminate H.
  Qed.

End TrMain.

Lemma bt_map_compose_trans : map_compose_trans.
Proof.
  unfold map_compose_trans.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
    V_eq_dec Ty_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec M1 M2 M t H Hov.
  destruct (cm_facts V_eq_dec Ty_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 M H) as [Hf0 [Hf1 [Ha0 Ha1]]].
  exact (trans_main V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           M1 M2 M Hov Hf0 Hf1 Ha0 Ha1 t).
Qed.

Definition map_compose_trans_proof : map_compose_trans := bt_map_compose_trans.

