(* Proofs for piece base-map-include. Statements: Spec/base_map_include.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Helper lemmas are above the theorems. No axioms.
   The proved term-typing result of Proofs.base_term_type is used qualified,
   so its helper names stay out of scope. *)

From Stdlib Require Import List Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check Spec.base_mapping Spec.base_mapping_check
  Spec.base_map_id Spec.base_map_include.
From CqlCoq Require Proofs.base_term_type.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

(* ------------------------------------------------------------------ *)
(* Generic facts about lists and association lists.                    *)
(* ------------------------------------------------------------------ *)

Lemma first_err_in_none {X E : Type} (f : X -> option E) (l : list X) :
  first_err_in f l = None <-> forall x, In x l -> f x = None.
Proof.
  induction l as [|x l IH].
  - split; [intros _ y H; contradiction | reflexivity].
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

Lemma lk_iff {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (v : X) :
  assoc_lookup dec k l = Some v <-> maps_to l k v.
Proof.
  exact (Proofs.base_term_type.assoc_lookup_correct_proof K X dec l k v).
Qed.

Lemma assoc_in_fst {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (v : X) :
  assoc_lookup dec k l = Some v -> In k (map fst l).
Proof.
  induction l as [|[k' x] l IH]; intro H.
  - simpl in H. discriminate.
  - revert H. simpl. destruct (dec k k') as [E|N]; intro H.
    + left. congruence.
    + right. apply IH. exact H.
Qed.

Lemma in_fst_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) :
  In k (map fst l) -> exists v, assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' x] l IH]; intro H.
  - simpl in H. contradiction.
  - simpl in H. simpl. destruct (dec k k') as [E|N].
    + exists x. reflexivity.
    + destruct H as [H|H].
      * exfalso. apply N. congruence.
      * simpl. apply IH. exact H.
Qed.

Lemma assoc_diag_in_ {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (l : list X) (e : X) :
  In e l -> assoc_lookup dec e (map (fun x => (x, x)) l) = Some e.
Proof.
  induction l as [|x l IH]; intro H; simpl.
  - contradiction.
  - destruct (dec e x) as [Hx|Hn]; simpl.
    + congruence.
    + destruct H as [H|H]; [exfalso; apply Hn; congruence | exact (IH H)].
Qed.

Lemma assoc_diag_notin_ {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (l : list X) (e : X) :
  ~ In e l -> assoc_lookup dec e (map (fun x => (x, x)) l) = None.
Proof.
  induction l as [|x l IH]; intro H; simpl.
  - reflexivity.
  - destruct (dec e x) as [Hx|Hn]; simpl.
    + exfalso. apply H. left. congruence.
    + apply IH. intro Hin. apply H. right. exact Hin.
Qed.

Lemma assoc_map_pair_ {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (g : K -> X -> Y) (k : K) (l : list (K * X)) :
  assoc_lookup dec k (map (fun p => (fst p, g (fst p) (snd p))) l)
  = option_map (g k) (assoc_lookup dec k l).
Proof.
  induction l as [|[k' x] l IH]; simpl.
  - reflexivity.
  - destruct (dec k k') as [Hk|Hk]; simpl.
    + subst. reflexivity.
    + exact IH.
Qed.

Lemma maps_single {K X : Type} (k : K) (x y : X) :
  maps_to [(k, x)] k y -> y = x.
Proof.
  intros [l1 [l2 [E _]]].
  destruct l1 as [|p l1].
  - simpl in E. inversion E. reflexivity.
  - exfalso. assert (Hl := f_equal (@length (K * X)) E).
    simpl in Hl. rewrite length_app in Hl. simpl in Hl. lia.
Qed.

Lemma fst_diag {X : Type} (l : list X) : map fst (map (fun x => (x, x)) l) = l.
Proof.
  induction l as [|x l IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma fst_map_pair {A B C : Type} (g : A -> B * C) (h : A -> B) (l : list A) :
  (forall x, fst (g x) = h x) -> map fst (map g l) = map h l.
Proof.
  intro H. induction l as [|x l IH]; cbn; [reflexivity | rewrite H; f_equal; exact IH].
Qed.

Lemma mem_iff {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (dec x y) as [Hx|Hn]; simpl.
    + split; [intros _; left; congruence | intros _; reflexivity].
    + rewrite IH. split.
      * intro H. right. exact H.
      * intros [H|H]; [exfalso; exact (Hn (eq_sym H)) | exact H].
Qed.

Lemma mem_no {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec dec x l = false <-> ~ In x l.
Proof.
  destruct (mem_dec dec x l) eqn:E.
  - split; [discriminate | intro H; exfalso; apply H; exact (proj1 (mem_iff dec x l) E)].
  - split.
    + intros _ H. apply (proj2 (mem_iff dec x l)) in H. congruence.
    + intros _. reflexivity.
Qed.

Lemma sort_eqb_iff {Ty En : Type}
  (dT : forall x y : Ty, {x = y} + {x <> y})
  (dE : forall x y : En, {x = y} + {x <> y}) (s1 s2 : sort Ty En) :
  sort_eqb dT dE s1 s2 = true <-> s1 = s2.
Proof.
  destruct s1 as [a|a]; destruct s2 as [b|b]; simpl.
  - destruct (dT a b) as [E|N].
    + subst. split; intros; reflexivity.
    + split; [discriminate | intro H; injection H as H; contradiction (N H)].
  - split; [discriminate | discriminate].
  - split; [discriminate | discriminate].
  - destruct (dE a b) as [E|N].
    + subst. split; intros; reflexivity.
    + split; [discriminate | intro H; injection H as H; contradiction (N H)].
Qed.

(* ------------------------------------------------------------------ *)
(* The inclusion, section variables as in the spec.                    *)
(* ------------------------------------------------------------------ *)

Section Inc.

  Variables V Ty En Sym Fk Att Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  (* The spec's functions, with all their explicit arguments. *)
  Local Notation VSEN := (vs_en V Ty Sym En Fk Att En Fk Att Obj Cls
                          En_eq_dec En_eq_dec).
  Local Notation VSD := (vs_dst_type V Ty Sym En Fk Att En Fk Att Obj Cls
                         java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                         En_eq_dec Fk_eq_dec Att_eq_dec).
  Local Notation VSATT := (vs_att V Ty Sym En Fk Att En Fk Att Obj Cls
                           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                           En_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec).
  Local Notation VSFK fv := (vs_fk V Ty Sym En Fk Att En Fk Att Obj Cls
                             java_tys obj_test fv V_eq_dec Ty_eq_dec Sym_eq_dec
                             En_eq_dec Fk_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec).
  Local Notation VEXTEN := (vs_en_extra V Ty Sym En Fk Att En Fk Att Obj Cls
                            En_eq_dec).
  Local Notation VEXTATT := (vs_att_extra V Ty Sym En Fk Att En Fk Att Obj Cls
                             Att_eq_dec).
  Local Notation VEXTFK := (vs_fk_extra V Ty Sym En Fk Att En Fk Att Obj Cls
                            Fk_eq_dec).

  (* ---- Images of the inclusion, and its projections. ---- *)

  Lemma map_src_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    map_src (map_include v S T) = S.
  Proof. reflexivity. Qed.

  Lemma map_dst_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    map_dst (map_include v S T) = T.
  Proof. reflexivity. Qed.

  Lemma map_en_img_in (v : V) (S T : schema V Ty En Sym Fk Att Obj) (e : En) :
    In e (sch_ens S) -> map_en_img En_eq_dec (map_include v S T) e = Some e.
  Proof. intro H. exact (assoc_diag_in_ En_eq_dec (sch_ens S) e H). Qed.

  Lemma map_en_img_notin (v : V) (S T : schema V Ty En Sym Fk Att Obj) (e : En) :
    ~ In e (sch_ens S) -> map_en_img En_eq_dec (map_include v S T) e = None.
  Proof. intro H. exact (assoc_diag_notin_ En_eq_dec (sch_ens S) e H). Qed.

  Lemma map_att_img_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) (a : Att) :
    map_att_img Att_eq_dec (map_include v S T) a
    = option_map (fun d => map_id_att_image v a (fst d))
        (assoc_lookup Att_eq_dec a (sch_atts S)).
  Proof.
    exact (assoc_map_pair_ Att_eq_dec (fun k d => map_id_att_image v k (fst d)) a (sch_atts S)).
  Qed.

  Lemma map_fk_img_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) (k : Fk) :
    map_fk_img Fk_eq_dec (map_include v S T) k
    = option_map (fun d => (fst d, [k])) (assoc_lookup Fk_eq_dec k (sch_fks S)).
  Proof.
    exact (assoc_map_pair_ Fk_eq_dec (fun k' d => (fst d, [k'])) k (sch_fks S)).
  Qed.

  Lemma fst_ens_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    map fst (map_ens (map_include v S T)) = sch_ens S.
  Proof. unfold map_include, map_id. cbn [map_ens]. apply fst_diag. Qed.

  Lemma fst_atts_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    map fst (map_atts (map_include v S T)) = map fst (sch_atts S).
  Proof.
    unfold map_include, map_id. cbn [map_atts]. apply (fst_map_pair _ fst). intro x. reflexivity.
  Qed.

  Lemma fst_fks_inc (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    map fst (map_fks (map_include v S T)) = map fst (sch_fks S).
  Proof.
    unfold map_include, map_id. cbn [map_fks]. apply (fst_map_pair _ fst). intro x. reflexivity.
  Qed.

  (* ---- Typing over the target, and the has_sort rules. ---- *)

  Lemma tt_ok (T : schema V Ty En Sym Fk Att Obj) (ctxe : list (V * En))
    (t : sch_term V Ty Sym Fk Att Obj) (s : sort Ty En) :
    term_type obj_test (sch_decls java_tys T) [] ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Spec.base_typeside_check.empty_eq_dec Spec.base_typeside_check.empty_eq_dec t
    = type_ok s
    <-> has_sort obj_test (sch_decls java_tys T) [] ctxe t s.
  Proof.
    exact (Proofs.base_term_type.term_type_correct_proof V Ty En Sym Fk Att
             Empty_set Empty_set Obj Cls obj_test
             (sch_decls java_tys T) [] ctxe
             V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Spec.base_typeside_check.empty_eq_dec Spec.base_typeside_check.empty_eq_dec t s).
  Qed.

  (* A variable of an entity, in the one-variable context [(v, en1)]. *)
  Lemma var_iff (T : schema V Ty En Sym Fk Att Obj) (v : V) (en1 en : En) :
    has_sort obj_test (sch_decls java_tys T) [] [(v, en1)] (t_var v) (s_en en)
    <-> en = en1 /\ In en (sch_ens T).
  Proof.
    split.
    - intro H. inversion H; subst.
      split.
      + eapply maps_single. eassumption.
      + assumption.
    - intros [E Hin]. subst en.
      apply hs_var_en.
      + exists [], []. split; [reflexivity | intros w H; contradiction].
      + intros w H; contradiction.
      + exact Hin.
  Qed.

  Lemma hs_att_iff (T : schema V Ty En Sym Fk Att Obj) (v : V) (a : Att) (en1 : En) (ty : Ty) :
    has_sort obj_test (sch_decls java_tys T) [] [(v, en1)] (t_att a (t_var v)) (s_ty ty)
    <-> maps_to (sch_atts T) a (en1, ty) /\ In en1 (sch_ens T)
        /\ sig_has_sort (ts_sig (sch_ts T)) ty.
  Proof.
    split.
    - intro H. inversion H; subst.
      match goal with H2 : has_sort _ _ _ _ (t_var _) (s_en _) |- _ =>
        destruct (proj1 (var_iff T v en1 _) H2) as [E Hin] end.
      subst.
      repeat split.
      + assumption.
      + exact Hin.
      + assumption.
    - intros [M [Hin Sg]].
      eapply hs_att.
      + exact M.
      + exact (proj2 (var_iff T v en1 en1) (conj eq_refl Hin)).
      + exact Sg.
  Qed.

  Lemma hs_fk_iff (T : schema V Ty En Sym Fk Att Obj) (v : V) (k : Fk) (s1 t1 : En) :
    has_sort obj_test (sch_decls java_tys T) [] [(v, s1)] (t_fk k (t_var v)) (s_en t1)
    <-> maps_to (sch_fks T) k (s1, t1) /\ In s1 (sch_ens T) /\ In t1 (sch_ens T).
  Proof.
    split.
    - intro H. inversion H; subst.
      match goal with H2 : has_sort _ _ _ _ (t_var _) (s_en _) |- _ =>
        destruct (proj1 (var_iff T v s1 _) H2) as [E Hin] end.
      subst.
      repeat split.
      + assumption.
      + exact Hin.
      + assumption.
    - intros [M [Hs Ht]].
      eapply hs_fk.
      + exact M.
      + exact (proj2 (var_iff T v s1 s1) (conj eq_refl Hs)).
      + exact Ht.
  Qed.

  (* The sort of a term over the target, as the check computes it. *)
  Lemma term_att_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V)
    (a : Att) (en1 : En) (ty : Ty) :
    VSD (map_include v S T) [(v, en1)] (t_att a (t_var v)) = type_ok (s_ty ty)
    <-> maps_to (sch_atts T) a (en1, ty) /\ In en1 (sch_ens T)
        /\ sig_has_sort (ts_sig (sch_ts T)) ty.
  Proof.
    exact (iff_trans (tt_ok T [(v, en1)] (t_att a (t_var v)) (s_ty ty))
             (hs_att_iff T v a en1 ty)).
  Qed.

  Lemma term_fk_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V)
    (k : Fk) (s1 t1 : En) :
    VSD (map_include v S T) [(v, s1)] (t_fk k (t_var v)) = type_ok (s_en t1)
    <-> maps_to (sch_fks T) k (s1, t1) /\ In s1 (sch_ens T) /\ In t1 (sch_ens T).
  Proof.
    exact (iff_trans (tt_ok T [(v, s1)] (t_fk k (t_var v)) (s_en t1))
             (hs_fk_iff T v k s1 t1)).
  Qed.

  (* ---- One source key's complaint, under: every entity of S is one of T. ---- *)

  Lemma en_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V) (e : En) :
    In e (sch_ens S) -> VSEN (map_include v S T) e = None <-> In e (sch_ens T).
  Proof.
    intro He. unfold vs_en.
    rewrite (map_en_img_in v S T e He).
    rewrite (map_dst_inc v S T).
    destruct (mem_dec En_eq_dec e (sch_ens T)) eqn:Hm.
    - split; [intros _; exact (proj1 (mem_iff En_eq_dec e (sch_ens T)) Hm) | intros _; reflexivity].
    - split.
      + intro h. discriminate h.
      + intro h. exfalso. exact (proj1 (mem_no En_eq_dec e (sch_ens T)) Hm h).
  Qed.

  Lemma opt_self (e : En) : opt_en2_is En En_eq_dec (Some e) e = true.
  Proof.
    unfold opt_en2_is. destruct (En_eq_dec e e) as [_|N].
    - reflexivity.
    - exfalso. apply N. reflexivity.
  Qed.

  Lemma ai_var_eq (v : V) (a : Att) (en : En) :
    @ai_var V Ty En Sym Fk Att Obj (map_id_att_image v a en) = v.
  Proof. reflexivity. Qed.

  Lemma ai_en_eq (v : V) (a : Att) (en : En) :
    @ai_en V Ty En Sym Fk Att Obj (map_id_att_image v a en) = en.
  Proof. reflexivity. Qed.

  Lemma ai_term_eq (v : V) (a : Att) (en : En) :
    @ai_term V Ty En Sym Fk Att Obj (map_id_att_image v a en)
    = t_att (Gen := Empty_set) (Sk := Empty_set) a (t_var v).
  Proof. reflexivity. Qed.

  Lemma att_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V)
    (X : forall e, In e (sch_ens S) -> In e (sch_ens T))
    (a : Att) (en1 : En) (ty1 : Ty)
    (Ha : assoc_lookup Att_eq_dec a (sch_atts S) = Some (en1, ty1)) :
    VSATT (map_include v S T) a = None
    <-> In en1 (sch_ens S) /\ maps_to (sch_atts T) a (en1, ty1)
        /\ sig_has_sort (ts_sig (sch_ts T)) ty1.
  Proof.
    unfold vs_att.
    rewrite (map_att_img_inc v S T a), Ha.
    rewrite (map_src_inc v S T), Ha.
    cbn [option_map fst snd].
    rewrite (ai_var_eq v a en1), (ai_en_eq v a en1).
    destruct (in_dec En_eq_dec en1 (sch_ens S)) as [Hin|Hin].
    - rewrite (map_en_img_in v S T en1 Hin), (opt_self en1).
      rewrite (ai_term_eq v a en1).
      destruct (VSD (map_include v S T) [(v, en1)]
                  (t_att (Gen := Empty_set) (Sk := Empty_set) a (t_var v)))
        as [s|w r] eqn:Ht.
      + cbn iota.
        destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_ty ty1)) eqn:Hs.
        * cbn iota.
          apply (sort_eqb_iff Ty_eq_dec En_eq_dec) in Hs. subst s.
          destruct (proj1 (term_att_iff S T v a en1 ty1) Ht) as [M1 [_ Sg]].
          split.
          -- intros _. exact (conj Hin (conj M1 Sg)).
          -- intros _. reflexivity.
        * cbn iota.
          split.
          -- intro h. discriminate h.
          -- intros [_ [M1 Sg]].
             pose proof (proj2 (term_att_iff S T v a en1 ty1)
                           (conj M1 (conj (X en1 Hin) Sg))) as H'.
             rewrite Ht in H'. injection H' as E. subst s.
             rewrite (proj2 (sort_eqb_iff Ty_eq_dec En_eq_dec
                               (s_ty ty1) (s_ty ty1)) eq_refl) in Hs.
             discriminate Hs.
      + cbn iota.
        split.
        * intro h. discriminate h.
        * intros [_ [M1 Sg]].
          pose proof (proj2 (term_att_iff S T v a en1 ty1)
                        (conj M1 (conj (X en1 Hin) Sg))) as H'.
          rewrite Ht in H'. discriminate H'.
    - rewrite (map_en_img_notin v S T en1 Hin).
      unfold opt_en2_is. cbn iota.
      split.
      + intro h. discriminate h.
      + intros [H' _]. contradiction.
  Qed.

  Lemma fk_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V)
    (X : forall e, In e (sch_ens S) -> In e (sch_ens T))
    (k : Fk) (s1 t1 : En)
    (Hk : assoc_lookup Fk_eq_dec k (sch_fks S) = Some (s1, t1)) :
    VSFK v (map_include v S T) k = None
    <-> In s1 (sch_ens S) /\ In t1 (sch_ens S) /\ maps_to (sch_fks T) k (s1, t1).
  Proof.
    unfold vs_fk.
    rewrite (map_fk_img_inc v S T k), Hk.
    rewrite (map_src_inc v S T), Hk.
    cbn [option_map fst snd fk_path_term].
    destruct (in_dec En_eq_dec s1 (sch_ens S)) as [H1|H1].
    - rewrite (map_en_img_in v S T s1 H1), (opt_self s1).
      destruct (VSD (map_include v S T) [(v, s1)] (t_fk k (t_var v)))
        as [s|w r] eqn:Ht.
      + cbn iota.
        destruct (in_dec En_eq_dec t1 (sch_ens S)) as [H2|H2].
        * rewrite (map_en_img_in v S T t1 H2).
          cbn iota.
          destruct (sort_eqb Ty_eq_dec En_eq_dec s (s_en t1)) eqn:Hs.
          -- cbn iota.
             apply (sort_eqb_iff Ty_eq_dec En_eq_dec) in Hs. subst s.
             destruct (proj1 (term_fk_iff S T v k s1 t1) Ht) as [M1 _].
             split.
             ++ intros _. exact (conj H1 (conj H2 M1)).
             ++ intros _. reflexivity.
          -- cbn iota.
             split.
             ++ intro h. discriminate h.
             ++ intros [_ [_ M1]].
                pose proof (proj2 (term_fk_iff S T v k s1 t1)
                              (conj M1 (conj (X s1 H1) (X t1 H2)))) as H'.
                rewrite Ht in H'. injection H' as E. subst s.
                rewrite (proj2 (sort_eqb_iff Ty_eq_dec En_eq_dec
                                  (s_en t1) (s_en t1)) eq_refl) in Hs.
                discriminate Hs.
        * rewrite (map_en_img_notin v S T t1 H2).
          cbn iota.
          split.
          -- intro h. discriminate h.
          -- intros [_ [H2' _]]. contradiction.
      + cbn iota.
        split.
        * intro h. discriminate h.
        * intros [_ [H2' M1]].
          pose proof (proj2 (term_fk_iff S T v k s1 t1)
                        (conj M1 (conj (X s1 H1) (X t1 H2')))) as H'.
          rewrite Ht in H'. discriminate H'.
    - rewrite (map_en_img_notin v S T s1 H1).
      unfold opt_en2_is. cbn iota.
      split.
      + intro h. discriminate h.
      + intros [H' _]. contradiction.
  Qed.

  (* ---- Extra keys: never a complaint when the key is in S. ---- *)

  Lemma en_extra_none (v : V) (S T : schema V Ty En Sym Fk Att Obj) (e : En) :
    In e (sch_ens S) -> VEXTEN (map_include v S T) e = None.
  Proof.
    intro He. unfold vs_en_extra. rewrite (map_src_inc v S T).
    rewrite (proj2 (mem_iff En_eq_dec e (sch_ens S)) He). reflexivity.
  Qed.

  Lemma att_extra_none (v : V) (S T : schema V Ty En Sym Fk Att Obj) (a : Att) :
    In a (map fst (sch_atts S)) -> VEXTATT (map_include v S T) a = None.
  Proof.
    intro Ha. destruct (in_fst_assoc Att_eq_dec (sch_atts S) a Ha) as [y Hy].
    unfold vs_att_extra. rewrite (map_src_inc v S T). rewrite Hy. reflexivity.
  Qed.

  Lemma fk_extra_none (v : V) (S T : schema V Ty En Sym Fk Att Obj) (k : Fk) :
    In k (map fst (sch_fks S)) -> VEXTFK (map_include v S T) k = None.
  Proof.
    intro Hk. destruct (in_fst_assoc Fk_eq_dec (sch_fks S) k Hk) as [y Hy].
    unfold vs_fk_extra. rewrite (map_src_inc v S T). rewrite Hy. reflexivity.
  Qed.

  (* ---- validate_shape, loop by loop. ---- *)

  Lemma mi_val (o : option (validate_error V Ty Sym En Fk Att En Fk Att Obj Cls))
    (K : validate_result V Ty Sym En Fk Att En Fk Att Obj Cls) :
    (match o with Some err => val_bad err | None => K end) = val_ok
    <-> o = None /\ K = val_ok.
  Proof.
    destruct o as [e|].
    - split; [intro h; discriminate h | intros [h _]; discriminate h].
    - split; [intro h; split; [reflexivity | exact h] | intros [_ h]; exact h].
  Qed.

  Lemma check_iff (v : V) (S T : schema V Ty En Sym Fk Att Obj) :
    validate_shape java_tys obj_test v V_eq_dec Ty_eq_dec Sym_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      (map_include v S T) = val_ok
    <-> (forall e, In e (sch_ens S) -> VSEN (map_include v S T) e = None)
        /\ (forall a, In a (map fst (sch_atts S)) -> VSATT (map_include v S T) a = None)
        /\ (forall k, In k (map fst (sch_fks S)) -> VSFK v (map_include v S T) k = None).
  Proof.
    unfold validate_shape.
    repeat rewrite mi_val.
    repeat rewrite first_err_in_none.
    rewrite (map_src_inc v S T).
    rewrite (fst_ens_inc v S T), (fst_atts_inc v S T), (fst_fks_inc v S T).
    split.
    - intros [h1 [h2 [h3 _]]]. exact (conj h1 (conj h2 h3)).
    - intros [h1 [h2 h3]].
      refine (conj h1 (conj h2 (conj h3 (conj _ (conj _ (conj _ eq_refl)))))).
      + intros e He. exact (en_extra_none v S T e He).
      + intros a Ha. exact (att_extra_none v S T a Ha).
      + intros k Hk. exact (fk_extra_none v S T k Hk).
  Qed.

  (* ---- The whole check. ---- *)

  Lemma include_check_iff (S T : schema V Ty En Sym Fk Att Obj) (v : V) :
    include_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec v S T = val_ok
    <-> include_ok S T.
  Proof.
    unfold include_check. rewrite check_iff. unfold include_ok.
    split.
    - intros [A1 [A2 A3]].
      assert (X : forall e, In e (sch_ens S) -> In e (sch_ens T)).
      { intros e He. exact (proj1 (en_iff S T v e He) (A1 e He)). }
      split; [exact X | split].
      + intros a en ty Hm.
        pose proof (proj2 (lk_iff Att_eq_dec (sch_atts S) a (en, ty)) Hm) as Ha.
        exact (proj1 (att_iff S T v X a en ty Ha) (A2 a (assoc_in_fst Att_eq_dec _ _ _ Ha))).
      + intros k s1 t1 Hm.
        pose proof (proj2 (lk_iff Fk_eq_dec (sch_fks S) k (s1, t1)) Hm) as Hk.
        exact (proj1 (fk_iff S T v X k s1 t1 Hk) (A3 k (assoc_in_fst Fk_eq_dec _ _ _ Hk))).
    - intros [X [B2 B3]].
      split.
      + intros e He. exact (proj2 (en_iff S T v e He) (X e He)).
      + split.
        * intros a Ha.
          destruct (in_fst_assoc Att_eq_dec (sch_atts S) a Ha) as [[en1 ty1] Hy].
          exact (proj2 (att_iff S T v X a en1 ty1 Hy)
                   (B2 a en1 ty1 (proj1 (lk_iff Att_eq_dec (sch_atts S) a (en1, ty1)) Hy))).
        * intros k Hk.
          destruct (in_fst_assoc Fk_eq_dec (sch_fks S) k Hk) as [[s1 t1] Hy].
          exact (proj2 (fk_iff S T v X k s1 t1 Hy)
                   (B3 k s1 t1 (proj1 (lk_iff Fk_eq_dec (sch_fks S) k (s1, t1)) Hy))).
  Qed.

End Inc.

(* ------------------------------------------------------------------ *)
(* The two theorems.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma include_check_correct_proof : include_check_correct.
Proof.
  intros V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec v S T.
  apply include_check_iff.
Qed.

Lemma include_self_is_id_proof : include_self_is_id.
Proof.
  intros V Ty En Sym Fk Att Obj v S.
  reflexivity.
Qed.
