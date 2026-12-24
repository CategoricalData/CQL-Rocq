(* Proofs for piece base-mapping-check. Statements: Spec/base_mapping_check.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Helper lemmas are above the theorems. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check Spec.base_mapping Spec.base_mapping_check.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_typeside_check Proofs.base_schema_check.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

(* ------------------------------------------------------------------ *)
(* Generic facts about lists and maps.                                 *)
(* ------------------------------------------------------------------ *)

Lemma first_err_in_none {X E : Type} (f : X -> option E) (l : list X) :
  first_err_in f l = None <-> forall x, In x l -> f x = None.
Proof.
  induction l as [|x l IH].
  - split; [intros _ y [] | reflexivity].
  - cbn [first_err_in]. destruct (f x) as [e|] eqn:Ex.
    + split.
      * discriminate.
      * intro H. specialize (H x (or_introl eq_refl)). congruence.
    + split.
      * intros H y [Hy|Hy].
        -- subst y. exact Ex.
        -- exact (proj1 IH H y Hy).
      * intro H. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma maps_to_nil (K X : Type) (k : K) (v : X) : ~ maps_to [] k v.
Proof.
  intros [l1 [l2 [H _]]]. destruct l1 as [|a l1]; simpl in H; discriminate H.
Qed.

Lemma maps_to_single (K X : Type) (k : K) (v w : X) :
  maps_to [(k, v)] k w -> w = v.
Proof.
  intros [l1 [l2 [H _]]].
  destruct l1 as [|a l1]; simpl in H.
  - injection H as Hw _. symmetry. exact Hw.
  - injection H as _ Hr. destruct l1; simpl in Hr; discriminate Hr.
Qed.

Lemma maps_to_intro_single (K X : Type) (k : K) (v : X) :
  maps_to [(k, v)] k v.
Proof.
  exists [], []. split; [reflexivity | intros w Hw; contradiction].
Qed.

(* ------------------------------------------------------------------ *)
(* The foreign-key path: renaming its variable keeps its sort.         *)
(* ------------------------------------------------------------------ *)

(* A path of foreign keys, the last one applied last. *)
Lemma fk_path_term_snoc {V Ty Sym Fk Att Obj : Type}
    (p : list Fk) (k : Fk) (arg : sch_term V Ty Sym Fk Att Obj) :
  fk_path_term (p ++ [k]) arg = t_fk k (fk_path_term p arg).
Proof.
  revert arg. induction p as [|a p IH]; intro arg; cbn [app fk_path_term].
  - reflexivity.
  - apply IH.
Qed.

Lemma fk_path_has_sort_rename
    {V Ty En Sym Fk Att Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
    (p : list Fk) (x y : V) (st : En) :
  forall s : sort Ty En,
  has_sort obj_test D [] [(x, st)] (fk_path_term p (t_var x)) s ->
  has_sort obj_test D [] [(y, st)] (fk_path_term p (t_var y)) s.
Proof.
  induction p using rev_ind; intros s H.
  - cbn [fk_path_term] in H |- *.
    inversion H.
    + exfalso. eapply maps_to_nil. eassumption.
    + match goal with
      | [ H1 : maps_to [(x, st)] x ?en |- _ ] =>
          assert (Hen : en = st) by (apply (maps_to_single _ _ x st en); exact H1);
          subst en
      end.
      apply hs_var_en.
      * apply maps_to_intro_single.
      * intros v Hv; contradiction.
      * assumption.
  - rewrite fk_path_term_snoc in H |- *.
    inversion H.
    apply hs_fk with (en1 := en1) (en2 := en2).
    + assumption.
    + apply IHp. assumption.
    + assumption.
Qed.

Lemma fk_image_ok_rename
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (v1 v2 : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (k : Fk1) (st : En2) (path : list Fk2) :
  fk_image_ok java_tys obj_test v1 M k st path ->
  fk_image_ok java_tys obj_test v2 M k st path.
Proof.
  unfold fk_image_ok, fk_img_has_sort.
  intros (s1 & t1 & t2 & H1 & H2 & H3 & H4).
  exists s1, t1, t2. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  exact (fk_path_has_sort_rename obj_test (dst_decls java_tys M) path v1 v2 st
           (s_en t2) H4).
Qed.

(* ------------------------------------------------------------------ *)
(* map_wf does not depend on the name of the foreign-key variable.     *)
(* ------------------------------------------------------------------ *)

Lemma map_wf_fk_var_irrelevant_proof : map_wf_fk_var_irrelevant.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test v1 v2 M.
  unfold map_wf.
  split.
  - intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 H9)))))))).
    intros k st path Hin. apply (fk_image_ok_rename java_tys obj_test v1 v2 M).
    apply H5. exact Hin.
  - intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 H9)))))))).
    intros k st path Hin. apply (fk_image_ok_rename java_tys obj_test v2 v1 M).
    apply H5. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma first_err_in_some {X E : Type} (f : X -> option E) (l : list X) (e : E) :
  first_err_in f l = Some e -> exists x, In x l /\ f x = Some e.
Proof.
  induction l as [|x l IH]; cbn [first_err_in]; [discriminate|].
  destruct (f x) as [e'|] eqn:Ex.
  - intro H. injection H as H. subst e'. exists x. split; [left; reflexivity | exact Ex].
  - intro H. destruct (IH H) as (y & Hy & Hf).
    exists y. split; [right; exact Hy | exact Hf].
Qed.

Lemma has_sort_declared (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (ctxt : list (V * Ty)) (ctxe : list (V * En))
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  has_sort obj_test D ctxt ctxe t s -> sort_declared D s.
Proof. intro H. destruct H; assumption. Qed.

Lemma fkc_none_iff (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
  (Xe : X -> X -> bool) (Xr : forall a b, Xe a b = true -> a = b)
  (Xf : forall a, Xe a a = true) (es : list (K * X)) :
  first_key_conflict Kd Xe [] es = None <-> keys_agree es.
Proof.
  split.
  - intro H.
    pose proof (sch_fkc_none K X Kd Xe Xr es [] H) as G.
    simpl in G. apply G. intros k v1 v2 H1; contradiction.
  - intro Hk.
    destruct (first_key_conflict Kd Xe [] es) as [[[k a] b]|] eqn:E; [|reflexivity].
    exfalso.
    destruct (sch_fkc_sound K X Kd Xe Xf es k a b [] es
                (fun p H => match H with end) (fun p H => H) E) as (H1 & H2 & H3).
    exact (H3 (Hk _ _ _ H1 H2)).
Qed.

Section Main.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma dst_type_ok_iff (ctxe : list (V * En2))
      (t : sch_term V Ty Sym Fk2 Att2 Obj) (s : sort Ty En2) :
    dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec M ctxe t = type_ok s
    <-> has_sort obj_test (dst_decls java_tys M) [] ctxe t s.
  Proof.
    unfold dst_type.
    exact (term_type_correct_proof V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls
             obj_test (dst_decls java_tys M) [] ctxe V_eq_dec Ty_eq_dec En2_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec empty_eq_dec empty_eq_dec t s).
  Qed.

  Lemma dst_type_bad_iff (ctxe : list (V * En2))
      (t w : sch_term V Ty Sym Fk2 Att2 Obj)
      (r : type_reason V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls) :
    dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec M ctxe t = type_bad w r
    <-> first_fault obj_test (dst_decls java_tys M) [] ctxe t w r.
  Proof.
    unfold dst_type.
    exact (term_type_first_fault_proof V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls
             obj_test (dst_decls java_tys M) [] ctxe V_eq_dec Ty_eq_dec En2_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec empty_eq_dec empty_eq_dec t w r).
  Qed.

  (* Comparison of images. *)
  Lemma en_img_eqb_iff (x y : En2) : en_img_eqb En2_eq_dec x y = true <-> x = y.
  Proof.
    unfold en_img_eqb. destruct (En2_eq_dec x y) as [E|N]; split; intro H;
      first [discriminate | exact E | reflexivity | (exfalso; apply N; exact H)].
  Qed.

  Lemma fk_img_eqb_iff (p q : En2 * list Fk2) :
    fk_img_eqb En2_eq_dec Fk2_eq_dec p q = true <-> p = q.
  Proof.
    destruct p as [a l], q as [b m]. unfold fk_img_eqb. cbn [fst snd].
    destruct (En2_eq_dec a b) as [E|N].
    - destruct (list_eq_dec Fk2_eq_dec l m) as [E2|N2].
      + split; intros _; [subst; reflexivity | reflexivity].
      + split; intro H; [discriminate | injection H as _ H; exfalso; apply N2; exact H].
    - split; intro H; [discriminate | injection H as H _; exfalso; apply N; exact H].
  Qed.

  Lemma att_img_eqb_iff (i j : att_image V Ty En2 Sym Fk2 Att2 Obj) :
    att_img_eqb V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec i j = true <-> i = j.
  Proof.
    destruct i as [v e t], j as [v' e' t']. unfold att_img_eqb. cbn [ai_var ai_en ai_term].
    pose proof (term_eqb_correct_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  empty_eq_dec empty_eq_dec Obj_eq_dec t t') as Ht.
    destruct (V_eq_dec v v') as [E1|N1].
    - destruct (En2_eq_dec e e') as [E2|N2].
      + rewrite Ht. split; intro H.
        * subst. reflexivity.
        * injection H as _ _ H. exact H.
      + split; intro H; [discriminate | injection H as _ H _; exfalso; apply N2; exact H].
    - split; intro H; [discriminate | injection H as H _ _; exfalso; apply N1; exact H].
  Qed.

  Lemma en_img_eqb_refl (x : En2) : en_img_eqb En2_eq_dec x x = true.
  Proof. apply en_img_eqb_iff. reflexivity. Qed.
  Lemma fk_img_eqb_refl (x : En2 * list Fk2) : fk_img_eqb En2_eq_dec Fk2_eq_dec x x = true.
  Proof. apply fk_img_eqb_iff. reflexivity. Qed.
  Lemma att_img_eqb_refl (x : att_image V Ty En2 Sym Fk2 Att2 Obj) :
    att_img_eqb V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec x x = true.
  Proof. apply att_img_eqb_iff. reflexivity. Qed.

  (* ---------------- step 2: entity entries ---------------- *)
  Lemma cen_none (e : En1) (e2 : En2) :
    check_en_entry (Cls:=Cls) En1_eq_dec En2_eq_dec M (e, e2) = None
    <-> In e2 (sch_ens (map_dst M)) /\ In e (sch_ens (map_src M)).
  Proof.
    unfold check_en_entry. cbv beta iota zeta.
    destruct (mem_dec En2_eq_dec e2 (sch_ens (map_dst M))) eqn:H1;
      [apply mem_dec_in in H1 | apply mem_dec_notin in H1].
    - destruct (mem_dec En1_eq_dec e (sch_ens (map_src M))) eqn:H2;
        [apply mem_dec_in in H2 | apply mem_dec_notin in H2].
      + split; [intros _; split; assumption | reflexivity].
      + split; [discriminate | intros [_ H]; contradiction].
    - split; [discriminate | intros [H _]; contradiction].
  Qed.

  Lemma cen_err (e : En1) (e2 : En2) err :
    In (e, e2) (map_ens M) ->
    check_en_entry (Cls:=Cls) En1_eq_dec En2_eq_dec M (e, e2) = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_en_entry in H. cbv beta iota zeta in H.
    destruct (mem_dec En2_eq_dec e2 (sch_ens (map_dst M))) eqn:H1.
    - destruct (mem_dec En1_eq_dec e (sch_ens (map_src M))) eqn:H2; [discriminate|].
      injection H as H. subst err. apply mem_false in H2.
      cbn. split; [exists e2; exact Hin | exact H2].
    - injection H as H. subst err. apply mem_false in H1.
      cbn. split; assumption.
  Qed.

  (* ---------------- step 3: foreign-key entries ---------------- *)
  Lemma cfk_none (k : Fk1) (st : En2) (path : list Fk2) :
    check_fk_entry java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M (k, (st, path)) = None
    <-> fk_image_ok java_tys obj_test fk_var M k st path.
  Proof.
    unfold check_fk_entry, map_en_img. cbv beta iota zeta.
    split.
    - intro H.
      destruct (assoc_lookup Fk1_eq_dec k (sch_fks (map_src M))) as [[s1 t1]|] eqn:Hk;
        [|discriminate].
      destruct (assoc_lookup En1_eq_dec s1 (map_ens M)) as [e2s|] eqn:Hs; [|discriminate].
      destruct (En2_eq_dec st e2s) as [Heq|Hne]; [|discriminate]. subst e2s.
      destruct (dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                  Fk2_eq_dec Att2_eq_dec M [(fk_var, st)]
                  (fk_path_term path (t_var fk_var))) as [s|w r] eqn:Hd; [|discriminate].
      destruct (assoc_lookup En1_eq_dec t1 (map_ens M)) as [e2t|] eqn:Ht; [|discriminate].
      destruct (sort_eqb Ty_eq_dec En2_eq_dec s (s_en e2t)) eqn:Hse; [|discriminate].
      apply sort_eqb_true in Hse. subst s.
      exists s1, t1, e2t.
      refine (conj (lk_some _ _ _ _ Hk) (conj (lk_some _ _ _ _ Hs) (conj (lk_some _ _ _ _ Ht) _))).
      unfold fk_img_has_sort. apply dst_type_ok_iff. exact Hd.
    - intros (s1 & t1 & t2 & H1 & H2 & H3 & H4).
      rewrite (maps_to_lookup Fk1_eq_dec _ _ _ H1).
      rewrite (maps_to_lookup En1_eq_dec _ _ _ H2).
      destruct (En2_eq_dec st st) as [_|n]; [|exfalso; apply n; reflexivity].
      assert (Hd : dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                  Fk2_eq_dec Att2_eq_dec M [(fk_var, st)]
                  (fk_path_term path (t_var fk_var)) = type_ok (s_en t2)).
      { apply dst_type_ok_iff. exact H4. }
      rewrite Hd.
      rewrite (maps_to_lookup En1_eq_dec _ _ _ H3).
      rewrite (sort_eqb_refl Ty En2 Ty_eq_dec En2_eq_dec). reflexivity.
  Qed.

  Lemma cfk_err (k : Fk1) (st : En2) (path : list Fk2) err :
    In (k, (st, path)) (map_fks M) ->
    check_fk_entry java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M (k, (st, path)) = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_fk_entry, map_en_img in H. cbv beta iota zeta in H.
    destruct (assoc_lookup Fk1_eq_dec k (sch_fks (map_src M))) as [[s1 t1]|] eqn:Hk.
    2: { injection H as H. subst err. cbn.
         split; [exists (st, path); exact Hin | exact (lk_none _ _ _ Hk)]. }
    destruct (assoc_lookup En1_eq_dec s1 (map_ens M)) as [e2s|] eqn:Hs.
    2: { injection H as H. subst err. cbn.
         refine (conj _ (conj _ _)).
         - exists (st, path). exact Hin.
         - exists t1. exact (lk_some _ _ _ _ Hk).
         - exact (lk_none _ _ _ Hs). }
    destruct (En2_eq_dec st e2s) as [Heq|Hne].
    2: { injection H as H. subst err. cbn.
         refine (conj _ (conj _ _)).
         - exists path. exact Hin.
         - exists s1, t1. exact (conj (lk_some _ _ _ _ Hk) (lk_some _ _ _ _ Hs)).
         - exact Hne. }
    subst e2s.
    destruct (dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec M [(fk_var, st)]
                (fk_path_term path (t_var fk_var))) as [s|w r] eqn:Hd.
    - destruct (assoc_lookup En1_eq_dec t1 (map_ens M)) as [e2t|] eqn:Ht.
      + destruct (sort_eqb Ty_eq_dec En2_eq_dec s (s_en e2t)) eqn:Hse; [discriminate|].
        injection H as H. subst err. cbn.
        refine (conj _ (conj _ _)).
        * exists st, path. split; [exact Hin|].
          unfold fk_img_has_sort. apply dst_type_ok_iff. exact Hd.
        * exists s1, t1. exact (conj (lk_some _ _ _ _ Hk) (lk_some _ _ _ _ Ht)).
        * intro E. rewrite E in Hse. rewrite sort_eqb_refl in Hse. discriminate.
      + injection H as H. subst err. cbn.
        refine (conj _ (conj _ _)).
        * exists (st, path). exact Hin.
        * exists s1. exact (lk_some _ _ _ _ Hk).
        * exact (lk_none _ _ _ Ht).
    - injection H as H. subst err. cbn.
      exists st, path. split; [exact Hin|].
      apply dst_type_bad_iff. exact Hd.
  Qed.

  (* ---------------- step 4: attribute entries ---------------- *)
  Lemma cat_none (a : Att1) (i : att_image V Ty En2 Sym Fk2 Att2 Obj) :
    check_att_entry java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M (a, i) = None
    <-> att_image_ok java_tys obj_test M a i.
  Proof.
    unfold check_att_entry, map_en_img. cbv beta iota zeta.
    split.
    - intro H.
      destruct (assoc_lookup Att1_eq_dec a (sch_atts (map_src M))) as [[en ty]|] eqn:Ha;
        [|discriminate].
      destruct (assoc_lookup En1_eq_dec en (map_ens M)) as [e2|] eqn:Hs; [|discriminate].
      destruct (En2_eq_dec (ai_en i) e2) as [Heq|Hne]; [|discriminate]. subst e2.
      destruct (mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts (map_dst M))))) eqn:Hm;
        [|discriminate].
      destruct (dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                  Fk2_eq_dec Att2_eq_dec M [(ai_var i, ai_en i)] (ai_term i))
        as [s|w r] eqn:Hd; [|discriminate].
      destruct (sort_eqb Ty_eq_dec En2_eq_dec s (s_ty ty)) eqn:Hse; [|discriminate].
      apply sort_eqb_true in Hse. subst s.
      exists en, ty.
      refine (conj (lk_some _ _ _ _ Ha) (conj (lk_some _ _ _ _ Hs) _)).
      unfold att_img_has_sort. apply dst_type_ok_iff. exact Hd.
    - intros (en & ty & H1 & H2 & H3).
      rewrite (maps_to_lookup Att1_eq_dec _ _ _ H1).
      rewrite (maps_to_lookup En1_eq_dec _ _ _ H2).
      destruct (En2_eq_dec (ai_en i) (ai_en i)) as [_|n]; [|exfalso; apply n; reflexivity].
      assert (Hdecl := has_sort_declared _ _ _ _ _ _ _ _ _ _ obj_test _ _ _ _ _ H3).
      assert (Hin : In ty (sig_sorts (ts_sig (sch_ts (map_dst M))))) by exact Hdecl.
      assert (Hm : mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts (map_dst M)))) = true)
        by (apply mem_dec_in; exact Hin).
      rewrite Hm.
      assert (Hd : dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                  Fk2_eq_dec Att2_eq_dec M [(ai_var i, ai_en i)] (ai_term i)
                  = type_ok (s_ty ty)).
      { apply dst_type_ok_iff. exact H3. }
      rewrite Hd.
      rewrite (sort_eqb_refl Ty En2 Ty_eq_dec En2_eq_dec). reflexivity.
  Qed.

  Lemma cat_err (a : Att1) (i : att_image V Ty En2 Sym Fk2 Att2 Obj) err :
    In (a, i) (map_atts M) ->
    check_att_entry java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M (a, i) = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_att_entry, map_en_img in H. cbv beta iota zeta in H.
    destruct (assoc_lookup Att1_eq_dec a (sch_atts (map_src M))) as [[en ty]|] eqn:Ha.
    2: { injection H as H. subst err. cbn.
         split; [exists i; exact Hin | exact (lk_none _ _ _ Ha)]. }
    destruct (assoc_lookup En1_eq_dec en (map_ens M)) as [e2|] eqn:Hs.
    2: { injection H as H. subst err. cbn.
         refine (conj _ (conj _ _)).
         - exists i. exact Hin.
         - exists ty. exact (lk_some _ _ _ _ Ha).
         - exact (lk_none _ _ _ Hs). }
    destruct (En2_eq_dec (ai_en i) e2) as [Heq|Hne].
    2: { injection H as H. subst err. cbn.
         refine (conj _ (conj _ _)).
         - exists i. split; [exact Hin | reflexivity].
         - exists en, ty. exact (conj (lk_some _ _ _ _ Ha) (lk_some _ _ _ _ Hs)).
         - exact Hne. }
    subst e2.
    destruct (mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts (map_dst M))))) eqn:Hm.
    2: { injection H as H. subst err. cbn.
         refine (conj _ (conj _ _)).
         - exists i. exact Hin.
         - exists en. exact (lk_some _ _ _ _ Ha).
         - exact (mem_false _ _ _ _ Hm). }
    destruct (dst_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec M [(ai_var i, ai_en i)] (ai_term i))
      as [s|w r] eqn:Hd.
    - destruct (sort_eqb Ty_eq_dec En2_eq_dec s (s_ty ty)) eqn:Hse; [discriminate|].
      injection H as H. subst err. cbn.
      refine (conj _ (conj _ _)).
      + exists i. split; [exact Hin|].
        unfold att_img_has_sort. apply dst_type_ok_iff. exact Hd.
      + exists en. exact (lk_some _ _ _ _ Ha).
      + intro E. rewrite E in Hse. rewrite sort_eqb_refl in Hse. discriminate.
    - injection H as H. subst err. cbn.
      exists i. split; [exact Hin|].
      apply dst_type_bad_iff. exact Hd.
  Qed.

  (* ---------------- step 5: images present ---------------- *)
  Lemma chei_none (e : En1) :
    check_en_has_image (Cls:=Cls) En1_eq_dec M e = None <-> has_key (map_ens M) e.
  Proof.
    unfold check_en_has_image, map_en_img.
    destruct (assoc_lookup En1_eq_dec e (map_ens M)) as [v|] eqn:E; split; intro H.
    - exact (maps_to_has_key _ _ _ (lk_some _ _ _ _ E)).
    - reflexivity.
    - discriminate.
    - destruct (has_key_lookup En1_eq_dec _ _ H) as [v Hv]. rewrite E in Hv. discriminate.
  Qed.

  Lemma chei_err (e : En1) err :
    In e (sch_ens (map_src M)) ->
    check_en_has_image (Cls:=Cls) En1_eq_dec M e = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_en_has_image, map_en_img in H.
    destruct (assoc_lookup En1_eq_dec e (map_ens M)) as [v|] eqn:E; [discriminate|].
    injection H as H. subst err. cbn. split; [exact Hin | exact (lk_none _ _ _ E)].
  Qed.

  Lemma chai_none (a : Att1) (x : En1 * Ty) :
    check_att_has_image (Cls:=Cls) Att1_eq_dec M (a, x) = None <-> has_key (map_atts M) a.
  Proof.
    unfold check_att_has_image, map_att_img. cbn [fst].
    destruct (assoc_lookup Att1_eq_dec a (map_atts M)) as [v|] eqn:E; split; intro H.
    - exact (maps_to_has_key _ _ _ (lk_some _ _ _ _ E)).
    - reflexivity.
    - discriminate.
    - destruct (has_key_lookup Att1_eq_dec _ _ H) as [v Hv]. rewrite E in Hv. discriminate.
  Qed.

  Lemma chai_err (a : Att1) (x : En1 * Ty) err :
    In (a, x) (sch_atts (map_src M)) ->
    check_att_has_image (Cls:=Cls) Att1_eq_dec M (a, x) = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_att_has_image, map_att_img in H. cbn [fst] in H.
    destruct (assoc_lookup Att1_eq_dec a (map_atts M)) as [v|] eqn:E; [discriminate|].
    injection H as H. subst err. cbn.
    split; [exists x; exact Hin | exact (lk_none _ _ _ E)].
  Qed.

  Lemma chfi_none (k : Fk1) (x : En1 * En1) :
    check_fk_has_image (Cls:=Cls) Fk1_eq_dec M (k, x) = None <-> has_key (map_fks M) k.
  Proof.
    unfold check_fk_has_image, map_fk_img. cbn [fst].
    destruct (assoc_lookup Fk1_eq_dec k (map_fks M)) as [v|] eqn:E; split; intro H.
    - exact (maps_to_has_key _ _ _ (lk_some _ _ _ _ E)).
    - reflexivity.
    - discriminate.
    - destruct (has_key_lookup Fk1_eq_dec _ _ H) as [v Hv]. rewrite E in Hv. discriminate.
  Qed.

  Lemma chfi_err (k : Fk1) (x : En1 * En1) err :
    In (k, x) (sch_fks (map_src M)) ->
    check_fk_has_image (Cls:=Cls) Fk1_eq_dec M (k, x) = Some err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intros Hin H. unfold check_fk_has_image, map_fk_img in H. cbn [fst] in H.
    destruct (assoc_lookup Fk1_eq_dec k (map_fks M)) as [v|] eqn:E; [discriminate|].
    injection H as H. subst err. cbn.
    split; [exists x; exact Hin | exact (lk_none _ _ _ E)].
  Qed.

  (* ---------------- step 1: key scans ---------------- *)
  Lemma ken : first_key_conflict En1_eq_dec (en_img_eqb En2_eq_dec) [] (map_ens M) = None
    <-> keys_agree (map_ens M).
  Proof.
    apply fkc_none_iff; [intros a b; apply en_img_eqb_iff | apply en_img_eqb_refl].
  Qed.

  Lemma kfk : first_key_conflict Fk1_eq_dec (fk_img_eqb En2_eq_dec Fk2_eq_dec) [] (map_fks M) = None
    <-> keys_agree (map_fks M).
  Proof.
    apply fkc_none_iff; [intros a b; apply fk_img_eqb_iff | apply fk_img_eqb_refl].
  Qed.

  Lemma kat : first_key_conflict Att1_eq_dec
      (att_img_eqb V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec)
      [] (map_atts M) = None
    <-> keys_agree (map_atts M).
  Proof.
    apply fkc_none_iff; [intros a b; apply att_img_eqb_iff | apply att_img_eqb_refl].
  Qed.

  Lemma map_check_correct_sec :
    map_check java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M = map_ok
    <-> map_wf java_tys obj_test fk_var M.
  Proof.
    split.
    - intro H. unfold map_check in H.
      destruct (first_key_conflict En1_eq_dec (en_img_eqb En2_eq_dec) [] (map_ens M))
        as [[[e w] n]|] eqn:E1; [discriminate|].
      destruct (first_key_conflict Fk1_eq_dec (fk_img_eqb En2_eq_dec Fk2_eq_dec) [] (map_fks M))
        as [[[k w] n]|] eqn:E2; [discriminate|].
      destruct (first_key_conflict Att1_eq_dec
        (att_img_eqb V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec)
        [] (map_atts M)) as [[[a w] n]|] eqn:E3; [discriminate|].
      destruct (first_err_in (check_en_entry (Cls:=Cls) En1_eq_dec En2_eq_dec M) (map_ens M))
        as [err|] eqn:E4; [discriminate|].
      destruct (first_err_in (check_fk_entry java_tys obj_test fk_var V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_fks M))
        as [err|] eqn:E5; [discriminate|].
      destruct (first_err_in (check_att_entry java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_atts M))
        as [err|] eqn:E6; [discriminate|].
      destruct (first_err_in (check_en_has_image (Cls:=Cls) En1_eq_dec M) (sch_ens (map_src M)))
        as [err|] eqn:E7; [discriminate|].
      destruct (first_err_in (check_att_has_image (Cls:=Cls) Att1_eq_dec M) (sch_atts (map_src M)))
        as [err|] eqn:E8; [discriminate|].
      destruct (first_err_in (check_fk_has_image (Cls:=Cls) Fk1_eq_dec M) (sch_fks (map_src M)))
        as [err|] eqn:E9; [discriminate|].
      refine (conj (proj1 ken E1) (conj (proj1 kfk E2) (conj (proj1 kat E3) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      + intros e e2 Hin. apply (cen_none e e2).
        exact (proj1 (first_err_in_none _ _) E4 (e, e2) Hin).
      + intros k st path Hin. apply cfk_none.
        exact (proj1 (first_err_in_none _ _) E5 (k, (st, path)) Hin).
      + intros a i Hin. apply cat_none.
        exact (proj1 (first_err_in_none _ _) E6 (a, i) Hin).
      + intros e Hin. apply chei_none.
        exact (proj1 (first_err_in_none _ _) E7 e Hin).
      + intros a [x Hx]. apply (chai_none a x).
        exact (proj1 (first_err_in_none _ _) E8 (a, x) Hx).
      + intros k [x Hx]. apply (chfi_none k x).
        exact (proj1 (first_err_in_none _ _) E9 (k, x) Hx).
    - intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      unfold map_check.
      rewrite (proj2 ken H1), (proj2 kfk H2), (proj2 kat H3).
      assert (E4 : first_err_in (check_en_entry (Cls:=Cls) En1_eq_dec En2_eq_dec M) (map_ens M) = None).
      { apply first_err_in_none. intros [e e2] Hin. apply cen_none. exact (H4 e e2 Hin). }
      assert (E5 : first_err_in (check_fk_entry java_tys obj_test fk_var V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_fks M) = None).
      { apply first_err_in_none. intros [k [st path]] Hin. apply cfk_none. exact (H5 k st path Hin). }
      assert (E6 : first_err_in (check_att_entry java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_atts M) = None).
      { apply first_err_in_none. intros [a i] Hin. apply cat_none. exact (H6 a i Hin). }
      assert (E7 : first_err_in (check_en_has_image (Cls:=Cls) En1_eq_dec M) (sch_ens (map_src M)) = None).
      { apply first_err_in_none. intros e Hin. apply chei_none. exact (H7 e Hin). }
      assert (E8 : first_err_in (check_att_has_image (Cls:=Cls) Att1_eq_dec M) (sch_atts (map_src M)) = None).
      { apply first_err_in_none. intros [a x] Hin. apply chai_none.
        apply H8. exists x. exact Hin. }
      assert (E9 : first_err_in (check_fk_has_image (Cls:=Cls) Fk1_eq_dec M) (sch_fks (map_src M)) = None).
      { apply first_err_in_none. intros [k x] Hin. apply chfi_none.
        apply H9. exists x. exact Hin. }
      rewrite E4, E5, E6, E7, E8, E9. reflexivity.
  Qed.

  Lemma map_check_error_true_sec (err : map_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls) :
    map_check java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M = map_bad err ->
    map_error_holds java_tys obj_test fk_var M err.
  Proof.
    intro H. unfold map_check in H.
    destruct (first_key_conflict En1_eq_dec (en_img_eqb En2_eq_dec) [] (map_ens M))
      as [[[e w] n]|] eqn:E1.
    { injection H as H. subst err. cbn.
      exact (sch_fkc_sound _ _ En1_eq_dec _ en_img_eqb_refl (map_ens M) e w n [] (map_ens M)
               (fun p H => match H with end) (fun p H => H) E1). }
    destruct (first_key_conflict Fk1_eq_dec (fk_img_eqb En2_eq_dec Fk2_eq_dec) [] (map_fks M))
      as [[[k w] n]|] eqn:E2.
    { injection H as H. subst err. cbn.
      exact (sch_fkc_sound _ _ Fk1_eq_dec _ fk_img_eqb_refl (map_fks M) k w n [] (map_fks M)
               (fun p H => match H with end) (fun p H => H) E2). }
    destruct (first_key_conflict Att1_eq_dec
      (att_img_eqb V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec)
      [] (map_atts M)) as [[[a w] n]|] eqn:E3.
    { injection H as H. subst err. cbn.
      exact (sch_fkc_sound _ _ Att1_eq_dec _ att_img_eqb_refl (map_atts M) a w n [] (map_atts M)
               (fun p H => match H with end) (fun p H => H) E3). }
    destruct (first_err_in (check_en_entry (Cls:=Cls) En1_eq_dec En2_eq_dec M) (map_ens M))
      as [err0|] eqn:E4.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E4) as ([e e2] & Hin & Hf).
      exact (cen_err e e2 err Hin Hf). }
    destruct (first_err_in (check_fk_entry java_tys obj_test fk_var V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_fks M))
      as [err0|] eqn:E5.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E5) as ([k [st path]] & Hin & Hf).
      exact (cfk_err k st path err Hin Hf). }
    destruct (first_err_in (check_att_entry java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M) (map_atts M))
      as [err0|] eqn:E6.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E6) as ([a i] & Hin & Hf).
      exact (cat_err a i err Hin Hf). }
    destruct (first_err_in (check_en_has_image (Cls:=Cls) En1_eq_dec M) (sch_ens (map_src M)))
      as [err0|] eqn:E7.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E7) as (e & Hin & Hf).
      exact (chei_err e err Hin Hf). }
    destruct (first_err_in (check_att_has_image (Cls:=Cls) Att1_eq_dec M) (sch_atts (map_src M)))
      as [err0|] eqn:E8.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E8) as ([a x] & Hin & Hf).
      exact (chai_err a x err Hin Hf). }
    destruct (first_err_in (check_fk_has_image (Cls:=Cls) Fk1_eq_dec M) (sch_fks (map_src M)))
      as [err0|] eqn:E9.
    { injection H as H. subst err0.
      destruct (first_err_in_some _ _ _ E9) as ([k x] & Hin & Hf).
      exact (chfi_err k x err Hin Hf). }
    discriminate.
  Qed.

End Main.

Lemma map_check_correct_proof : map_check_correct.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test fk_var
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec M.
  exact (map_check_correct_sec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys
    obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M).
Qed.

Lemma map_check_error_true_proof : map_check_error_true.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test fk_var
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec M err.
  exact (map_check_error_true_sec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys
    obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M err).
Qed.
