(* Proofs for piece base-typeside-check. Statements: Spec/base_typeside_check.v
  . For each proposition <thm>, a term <thm>_proof: <thm>.

   Plan. The check is three tests in order: first_dup_eq (no equation names a
   variable twice), base_sig_check (base_sig.v, proved), first_bad_eq (each
   equation: declared context types, term_type on both sides, equal sorts).
   Each test is tied to its declarative reading with the lemmas of
   base_term_type.v (term_type_correct, term_type_first_fault, has_sort_unique)
   and base_sig.v (base_sig_check_correct, base_sig_check_error_true). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_typeside_check.
From CqlCoq Require Import Proofs.base_sig Proofs.base_term_type.

(* ------------------------------------------------------------------ *)
(* Generic facts about membership and the two first-fault scans.       *)
(* ------------------------------------------------------------------ *)

Lemma mem_dec_in (X : Type) (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|a l IH]; simpl.
  - split; [intro H; discriminate H | intro H; contradiction].
  - destruct (dec x a) as [E|N].
    + subst a. split; [intros _; left; reflexivity | intros _; reflexivity].
    + rewrite IH. split.
      * intros H. right. exact H.
      * intros [E|H]; [exfalso; apply N; symmetry; exact E | exact H].
Qed.

Lemma mem_dec_notin (X : Type) (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec dec x l = false <-> ~ In x l.
Proof.
  split.
  - intros H Hin.
    apply (proj2 (mem_dec_in X dec x l)) in Hin.
    rewrite H in Hin. discriminate Hin.
  - intro Hn. destruct (mem_dec dec x l) eqn:E.
    + exfalso. apply Hn. apply (proj1 (mem_dec_in X dec x l)). exact E.
    + reflexivity.
Qed.

(* No duplicate names, with the names of seen counted as already used. *)
Lemma fdv_none (V Ty : Type) (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (ctx : list (V * Ty)) :
  forall seen, first_dup_var V Ty V_eq_dec seen ctx = None ->
    NoDup (map fst ctx) /\ (forall x, In x seen -> ~ In x (map fst ctx)).
Proof.
  induction ctx as [|[y t] ctx IH]; intros seen H.
  - split; [constructor | intros x _ Hx; simpl in Hx; contradiction].
  - simpl in H.
    destruct (mem_dec V_eq_dec y seen) eqn:M.
    + simpl in H. discriminate H.
    + simpl in H.
      destruct (IH (y :: seen) H) as [ND Disj].
      split.
      * simpl. constructor.
        -- intro Hin. apply (Disj y); [left; reflexivity | exact Hin].
        -- exact ND.
      * intros x Hx Hin. simpl in Hin. destruct Hin as [Hxy | Hin].
        -- subst x. apply (proj1 (mem_dec_notin V V_eq_dec y seen) M). exact Hx.
        -- apply (Disj x); [right; exact Hx | exact Hin].
Qed.

(* A name with no duplicate: the scan returns None. *)
Lemma fdv_intro (V Ty : Type) (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (ctx : list (V * Ty)) :
  forall seen, NoDup (map fst ctx) -> (forall x, In x seen -> ~ In x (map fst ctx)) ->
    first_dup_var V Ty V_eq_dec seen ctx = None.
Proof.
  induction ctx as [|[y t] ctx IH]; intros seen HN Hd.
  - reflexivity.
  - simpl in HN. inversion HN as [|? ? Hni HN']; subst.
    simpl.
    destruct (mem_dec V_eq_dec y seen) eqn:M.
    + simpl. exfalso. apply (Hd y).
      * apply (proj1 (mem_dec_in V V_eq_dec y seen)). exact M.
      * simpl. left. reflexivity.
    + simpl. apply IH.
      * exact HN'.
      * intros x [Hxy | Hx] Hin.
        -- subst x. apply Hni. exact Hin.
        -- apply (Hd x Hx). simpl. right. exact Hin.
Qed.

Lemma fdv_nodup_nil (V Ty : Type) (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (ctx : list (V * Ty)) :
  NoDup (map fst ctx) -> first_dup_var V Ty V_eq_dec [] ctx = None.
Proof.
  intro HN. apply fdv_intro.
  - exact HN.
  - intros x Hx. simpl in Hx. contradiction.
Qed.

(* A complaint of the scan is a name already used, found in the context. *)
Lemma fdv_some (V Ty : Type) (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (ctx : list (V * Ty)) :
  forall seen x, first_dup_var V Ty V_eq_dec seen ctx = Some x ->
    (In x seen /\ In x (map fst ctx)) \/
    exists l1 ty1 l2 ty2 l3, ctx = l1 ++ (x, ty1) :: l2 ++ (x, ty2) :: l3.
Proof.
  induction ctx as [|[y t] ctx IH]; intros seen x H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (mem_dec V_eq_dec y seen) eqn:M.
    + simpl in H. injection H as Hyx. subst x.
      left. split.
      * apply (proj1 (mem_dec_in V V_eq_dec y seen)). exact M.
      * simpl. left. reflexivity.
    + simpl in H.
      destruct (IH (y :: seen) x H) as [[Hs Hc] | (l1 & ty1 & l2 & ty2 & l3 & Hd)].
      * simpl in Hs. destruct Hs as [Hxy | Hs].
        -- subst x. right.
           apply in_map_iff in Hc. destruct Hc as [[y' ty2] [Hf Hin]].
           simpl in Hf. subst y'.
           apply in_split in Hin. destruct Hin as [l2 [l3 Hsp]].
           exists [], t, l2, ty2, l3. simpl. rewrite Hsp. try reflexivity.
        -- left. split.
           ++ exact Hs.
           ++ simpl. right. exact Hc.
      * right. exists ((y, t) :: l1), ty1, l2, ty2, l3. simpl. rewrite Hd. try reflexivity.
Qed.

(* The first context entry whose type is not declared. *)
Lemma fcu_none (V Ty : Type) (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (ts : list Ty) (ctx : list (V * Ty)) :
  first_ctx_undeclared V Ty Ty_eq_dec ts ctx = None ->
  forall x ty, In (x, ty) ctx -> In ty ts.
Proof.
  induction ctx as [|[y t] ctx IH]; intros H x ty Hin.
  - simpl in Hin. contradiction.
  - simpl in H. simpl in Hin.
    destruct (mem_dec Ty_eq_dec t ts) eqn:M.
    + simpl in H.
      destruct Hin as [E|Hin].
      * injection E as Hx Ht. subst ty.
        apply (proj1 (mem_dec_in Ty Ty_eq_dec t ts)). exact M.
      * exact (IH H x ty Hin).
    + simpl in H. discriminate H.
Qed.

Lemma fcu_intro (V Ty : Type) (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (ts : list Ty) (ctx : list (V * Ty)) :
  (forall x ty, In (x, ty) ctx -> In ty ts) ->
  first_ctx_undeclared V Ty Ty_eq_dec ts ctx = None.
Proof.
  induction ctx as [|[y t] ctx IH]; intro H.
  - reflexivity.
  - simpl.
    destruct (mem_dec Ty_eq_dec t ts) eqn:M.
    + simpl. apply IH. intros x ty Hin. exact (H x ty (or_intror Hin)).
    + exfalso. apply (proj1 (mem_dec_notin Ty Ty_eq_dec t ts) M).
      exact (H y t (or_introl eq_refl)).
Qed.

Lemma fcu_some (V Ty : Type) (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (ts : list Ty) (ctx : list (V * Ty)) :
  forall x ty, first_ctx_undeclared V Ty Ty_eq_dec ts ctx = Some (x, ty) ->
    In (x, ty) ctx /\ ~ In ty ts.
Proof.
  induction ctx as [|[y t] ctx IH]; intros x ty H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (mem_dec Ty_eq_dec t ts) eqn:M.
    + simpl in H.
      destruct (IH x ty H) as [Hin Hn].
      split; [simpl; right; exact Hin | exact Hn].
    + simpl in H.
      inversion H; subst.
      split.
      * simpl. left. reflexivity.
      * exact (proj1 (mem_dec_notin Ty Ty_eq_dec _ ts) M).
Qed.

(* ------------------------------------------------------------------ *)
(* The check, section by section. The section variables are the types *)
(* and the decisions the check is run with.                            *)
(* ------------------------------------------------------------------ *)

Section Check.

  Variables V Ty Sym Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.

  Local Notation CE := (check_eq V Ty Sym Obj Cls java_tys obj_test
                          V_eq_dec Ty_eq_dec Sym_eq_dec).
  Local Notation TS := (ts_type java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec).
  Local Notation FB := (first_bad_eq V Ty Sym Obj Cls java_tys obj_test
                          V_eq_dec Ty_eq_dec Sym_eq_dec).
  Local Notation FD := (first_dup_eq V Ty Sym Obj Cls V_eq_dec).

  (* The sort check of a typeside term is the term_type of base_term_type.v. *)
  Lemma ts_type_ok_iff (S : base_sig Ty Sym) (ctx : list (V * Ty))
    (t : ts_term V Ty Sym Obj) (s : sort Ty Empty_set) :
    TS S ctx t = type_ok s
    <-> has_sort obj_test (ts_decls java_tys S) ctx no_en_ctx t s.
  Proof.
    unfold ts_type.
    exact (term_type_correct_proof V Ty Empty_set Sym Empty_set Empty_set Empty_set
             Empty_set Obj Cls obj_test (ts_decls java_tys S) ctx no_en_ctx
             V_eq_dec Ty_eq_dec empty_eq_dec Sym_eq_dec empty_eq_dec empty_eq_dec
             empty_eq_dec empty_eq_dec t s).
  Qed.

  Lemma ts_type_bad_ff (S : base_sig Ty Sym) (ctx : list (V * Ty))
    (t w : ts_term V Ty Sym Obj)
    (r : type_reason V Ty Empty_set Sym Empty_set Empty_set Empty_set Empty_set Obj Cls) :
    TS S ctx t = type_bad w r ->
    first_fault obj_test (ts_decls java_tys S) ctx no_en_ctx t w r.
  Proof.
    unfold ts_type. intro H.
    exact (proj1 (term_type_first_fault_proof V Ty Empty_set Sym Empty_set Empty_set
             Empty_set Empty_set Obj Cls obj_test (ts_decls java_tys S) ctx no_en_ctx
             V_eq_dec Ty_eq_dec empty_eq_dec Sym_eq_dec empty_eq_dec empty_eq_dec
             empty_eq_dec empty_eq_dec t w r) H).
  Qed.

  Lemma ts_type_ok_has (S : base_sig Ty Sym) (ctx : list (V * Ty))
    (t : ts_term V Ty Sym Obj) (s : sort Ty Empty_set) :
    TS S ctx t = type_ok s ->
    ts_has_type java_tys obj_test S ctx t (sort_ty s).
  Proof.
    intro H. apply ts_type_ok_iff in H. unfold ts_has_type.
    destruct s as [ty|en]; [exact H | destruct en].
  Qed.

  (* A check that passes on an equation gives its sorts. *)
  Lemma check_eq_none_inv (S : base_sig Ty Sym) (e : ts_eq V Ty Sym Obj) :
    CE S e = None ->
    first_ctx_undeclared V Ty Ty_eq_dec (sig_sorts S) (ts_eq_ctx e) = None /\
    exists ty, ts_has_type java_tys obj_test S (ts_eq_ctx e) (ts_eq_lhs e) ty /\
               ts_has_type java_tys obj_test S (ts_eq_ctx e) (ts_eq_rhs e) ty.
  Proof.
    unfold check_eq. intro H.
    destruct (first_ctx_undeclared V Ty Ty_eq_dec (sig_sorts S) (ts_eq_ctx e))
      as [[x ty]|] eqn:F.
    - simpl in H. discriminate H.
    - simpl in H. split; [reflexivity|].
      destruct (TS S (ts_eq_ctx e) (ts_eq_lhs e)) as [sl|w r] eqn:L; simpl in H.
      + destruct (TS S (ts_eq_ctx e) (ts_eq_rhs e)) as [sr|w r] eqn:R; simpl in H.
        * destruct (Ty_eq_dec (sort_ty sl) (sort_ty sr)) as [E|N] eqn:Q;
            simpl in H.
          -- exists (sort_ty sl). split.
             ++ exact (ts_type_ok_has S (ts_eq_ctx e) (ts_eq_lhs e) sl L).
             ++ rewrite E. exact (ts_type_ok_has S (ts_eq_ctx e) (ts_eq_rhs e) sr R).
          -- discriminate H.
        * discriminate H.
      + discriminate H.
  Qed.

  (* The converse, for the sorts the check must pass. *)
  Lemma check_eq_none_of_wf (S : base_sig Ty Sym) (e : ts_eq V Ty Sym Obj) :
    (forall x ty, In (x, ty) (ts_eq_ctx e) -> sig_has_sort S ty) ->
    (exists ty, ts_has_type java_tys obj_test S (ts_eq_ctx e) (ts_eq_lhs e) ty /\
                ts_has_type java_tys obj_test S (ts_eq_ctx e) (ts_eq_rhs e) ty) ->
    CE S e = None.
  Proof.
    intros Hs [ty [Hl Hr]].
    unfold check_eq.
    rewrite (fcu_intro V Ty Ty_eq_dec (sig_sorts S) (ts_eq_ctx e) Hs).
    rewrite (proj2 (ts_type_ok_iff S (ts_eq_ctx e) (ts_eq_lhs e) (s_ty ty)) Hl).
    rewrite (proj2 (ts_type_ok_iff S (ts_eq_ctx e) (ts_eq_rhs e) (s_ty ty)) Hr).
    cbn [sort_ty].
    destruct (Ty_eq_dec ty ty) as [_|N].
    - reflexivity.
    - exfalso. apply N. reflexivity.
  Qed.

  (* A complaint of check_eq is true of the typeside. *)
  Lemma check_eq_error_holds (Ts : typeside V Ty Sym Obj) (e : ts_eq V Ty Sym Obj)
    (err : ts_error V Ty Sym Obj Cls) :
    CE (ts_sig Ts) e = Some err -> In e (ts_eqs Ts) -> ts_error_holds java_tys obj_test Ts err.
  Proof.
    unfold check_eq. intro H. intro He.
    destruct (first_ctx_undeclared V Ty Ty_eq_dec (sig_sorts (ts_sig Ts)) (ts_eq_ctx e))
      as [[x ty]|] eqn:F.
    - simpl in H. injection H as <-.
      destruct (fcu_some V Ty Ty_eq_dec (sig_sorts (ts_sig Ts)) (ts_eq_ctx e) x ty F)
        as [Hin Hn].
      unfold ts_error_holds. simpl. split; [exact He | split; [exact Hin | exact Hn]].
    - simpl in H.
      destruct (TS (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e)) as [sl|w r] eqn:L;
        simpl in H.
      + destruct (TS (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e)) as [sr|w r] eqn:R;
          simpl in H.
        * destruct (Ty_eq_dec (sort_ty sl) (sort_ty sr)) as [E|N] eqn:Q;
            simpl in H.
          -- discriminate H.
          -- injection H as <-. unfold ts_error_holds. simpl.
             split; [exact He | split; [exact (ts_type_ok_has (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) sl L)
                        | split; [exact (ts_type_ok_has (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) sr R)
                        | exact N]]].
        * injection H as <-. unfold ts_error_holds. simpl.
          split; [exact He | exact (ts_type_bad_ff (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) w r R)].
      + injection H as <-. unfold ts_error_holds. simpl.
        split; [exact He | exact (ts_type_bad_ff (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) w r L)].
  Qed.

  (* first_bad_eq: none exactly when every equation passes. *)
  Lemma first_bad_eq_none (S : base_sig Ty Sym) (es : list (ts_eq V Ty Sym Obj)) :
    FB S es = None -> forall e, In e es -> CE S e = None.
  Proof.
    induction es as [|e0 es IH]; intros H e Hin.
    - simpl in Hin. contradiction.
    - simpl in H.
      destruct (CE S e0) as [err|] eqn:C; simpl in H.
      + discriminate H.
      + destruct Hin as [Hin0|Hin].
        * subst e. exact C.
        * exact (IH H e Hin).
  Qed.

  Lemma first_bad_eq_intro (S : base_sig Ty Sym) (es : list (ts_eq V Ty Sym Obj)) :
    (forall e, In e es -> CE S e = None) -> FB S es = None.
  Proof.
    induction es as [|e0 es IH]; intro H.
    - reflexivity.
    - assert (C0 : CE S e0 = None) by (apply H; simpl; left; reflexivity).
      simpl. rewrite C0. simpl. apply IH.
      intros e He. apply H. simpl. right. exact He.
  Qed.

  Lemma first_bad_eq_some (S : base_sig Ty Sym) (es : list (ts_eq V Ty Sym Obj))
    (err : ts_error V Ty Sym Obj Cls) :
    FB S es = Some err -> exists e, In e es /\ CE S e = Some err.
  Proof.
    induction es as [|e0 es IH]; intro H.
    - simpl in H. discriminate H.
    - simpl in H.
      destruct (CE S e0) as [err0|] eqn:C; simpl in H.
      + injection H as <-. exists e0. split; [left; reflexivity | exact C].
      + destruct (IH H) as [e [Hin Hc]]. exists e. split; [right; exact Hin | exact Hc].
  Qed.

  (* first_dup_eq. *)
  Lemma first_dup_eq_none (es : list (ts_eq V Ty Sym Obj)) :
    FD es = None -> forall e, In e es -> first_dup_var V Ty V_eq_dec [] (ts_eq_ctx e) = None.
  Proof.
    induction es as [|e0 es IH]; intros H e Hin.
    - simpl in Hin. contradiction.
    - simpl in H.
      destruct (first_dup_var V Ty V_eq_dec [] (ts_eq_ctx e0)) as [x|] eqn:D;
        simpl in H.
      + discriminate H.
      + destruct Hin as [Hin0|Hin].
        * subst e. exact D.
        * exact (IH H e Hin).
  Qed.

  Lemma first_dup_eq_some (es : list (ts_eq V Ty Sym Obj)) (err : ts_error V Ty Sym Obj Cls) :
    FD es = Some err ->
    exists e x, In e es /\ first_dup_var V Ty V_eq_dec [] (ts_eq_ctx e) = Some x /\
                err = tse_dup_var e x.
  Proof.
    induction es as [|e0 es IH]; intro H.
    - simpl in H. discriminate H.
    - simpl in H.
      destruct (first_dup_var V Ty V_eq_dec [] (ts_eq_ctx e0)) as [x|] eqn:D;
        simpl in H.
      + injection H as <-. exists e0, x. split; [left; reflexivity |].
        split; [exact D | reflexivity].
      + destruct (IH H) as [e [x [He [Hf Hx]]]].
        exists e, x. split; [right; exact He | split; [exact Hf | exact Hx]].
  Qed.

  Lemma first_dup_eq_intro (es : list (ts_eq V Ty Sym Obj)) :
    (forall e, In e es -> NoDup (map fst (ts_eq_ctx e))) -> FD es = None.
  Proof.
    induction es as [|e0 es IH]; intro H.
    - reflexivity.
    - assert (D0 : first_dup_var V Ty V_eq_dec [] (ts_eq_ctx e0) = None)
        by (apply fdv_nodup_nil; apply H; simpl; left; reflexivity).
      simpl. rewrite D0. simpl. apply IH.
      intros e He. apply H. simpl. right. exact He.
  Qed.

  (* The whole check: the wf statement, in both directions. *)
  Lemma bts_wf_of_ok (Ts : typeside V Ty Sym Obj) :
    ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts = ts_ok ->
    ts_wf java_tys obj_test Ts.
  Proof.
    intro H. unfold ts_check in H.
    destruct (FD (ts_eqs Ts)) as [d|] eqn:D; simpl in H.
    - discriminate H.
    - destruct (base_sig_check Ty_eq_dec Sym_eq_dec (ts_sig Ts)) as [|b] eqn:B;
        simpl in H.
      + destruct (FB (ts_sig Ts) (ts_eqs Ts)) as [d|] eqn:F; simpl in H.
        * discriminate H.
        * unfold ts_wf. split.
          -- exact (proj1 (base_sig_check_correct_proof Ty Sym Ty_eq_dec Sym_eq_dec
                          (ts_sig Ts)) B).
          -- intros e He. unfold ts_eq_wf.
             pose proof (fdv_none V Ty V_eq_dec (ts_eq_ctx e) []
                           (first_dup_eq_none (ts_eqs Ts) D e He)) as [ND _].
             destruct (check_eq_none_inv (ts_sig Ts) e
                         (first_bad_eq_none (ts_sig Ts) (ts_eqs Ts) F e He))
               as [Hf Hex].
             split; [exact ND | split].
             ++ intros x ty Hin. exact (fcu_none V Ty Ty_eq_dec (sig_sorts (ts_sig Ts))
                                          (ts_eq_ctx e) Hf x ty Hin).
             ++ exact Hex.
      + discriminate H.
  Qed.

  Lemma bts_ok_of_wf (Ts : typeside V Ty Sym Obj) :
    ts_wf java_tys obj_test Ts ->
    ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts = ts_ok.
  Proof.
    intro Hwf. unfold ts_wf in Hwf. destruct Hwf as [Hsig Heqs].
    unfold ts_eq_wf in Heqs.
    unfold ts_check.
    rewrite (first_dup_eq_intro (ts_eqs Ts) (fun e He => proj1 (Heqs e He))).
    simpl.
    rewrite (proj2 (base_sig_check_correct_proof Ty Sym Ty_eq_dec Sym_eq_dec (ts_sig Ts)) Hsig).
    simpl.
    rewrite (first_bad_eq_intro (ts_sig Ts) (ts_eqs Ts)
               (fun e He => check_eq_none_of_wf (ts_sig Ts) e
                              (proj1 (proj2 (Heqs e He))) (proj2 (proj2 (Heqs e He))))).
    reflexivity.
  Qed.

  (* A complaint from the check is true of the typeside. *)
  Lemma bts_err_holds (Ts : typeside V Ty Sym Obj) (err : ts_error V Ty Sym Obj Cls) :
    ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts = ts_bad err ->
    ts_error_holds java_tys obj_test Ts err.
  Proof.
    intro H. unfold ts_check in H.
    destruct (FD (ts_eqs Ts)) as [d|] eqn:D; simpl in H.
    - injection H as E. rewrite <- E.
      destruct (first_dup_eq_some (ts_eqs Ts) d D) as [e [x [He [Hf Hd]]]].
      rewrite Hd. unfold ts_error_holds. simpl. split; [exact He |].
      destruct (fdv_some V Ty V_eq_dec (ts_eq_ctx e) [] x Hf) as [[Hx _] | Hd2].
      + simpl in Hx. contradiction.
      + exact Hd2.
    - destruct (base_sig_check Ty_eq_dec Sym_eq_dec (ts_sig Ts)) as [|b] eqn:B;
        simpl in H.
      + destruct (FB (ts_sig Ts) (ts_eqs Ts)) as [d|] eqn:F; simpl in H.
        * injection H as E. rewrite <- E.
          destruct (first_bad_eq_some (ts_sig Ts) (ts_eqs Ts) d F) as [e [He Hc]].
          exact (check_eq_error_holds Ts e d Hc He).
        * discriminate H.
      + injection H as E. rewrite <- E.
        exact (base_sig_check_error_true_proof Ty Sym Ty_eq_dec Sym_eq_dec (ts_sig Ts) b B).
  Qed.

  (* In a well-formed typeside, the two sides of an equation have one sort. *)
  Lemma bts_sort_unique (Ts : typeside V Ty Sym Obj) (e : ts_eq V Ty Sym Obj) :
    ts_wf java_tys obj_test Ts -> In e (ts_eqs Ts) ->
    exists ty,
      ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) ty /\
      ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) ty /\
      forall ty',
        ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) ty' \/
        ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) ty' ->
        ty' = ty.
  Proof.
    intros Hwf He. unfold ts_wf in Hwf. destruct Hwf as [_ Heqs].
    specialize (Heqs e He). unfold ts_eq_wf in Heqs.
    destruct Heqs as [_ [_ [ty0 [Hl Hr]]]].
    exists ty0. split; [exact Hl | split; [exact Hr | intros ty' [Hl' | Hr']]].
    - unfold ts_has_type in Hl, Hl'.
      pose proof (has_sort_unique_proof V Ty Empty_set Sym Empty_set Empty_set Empty_set
                    Empty_set Obj Cls obj_test (ts_decls java_tys (ts_sig Ts))
                    (ts_eq_ctx e) no_en_ctx (ts_eq_lhs e) (s_ty ty') (s_ty ty0) Hl' Hl) as Hu.
      injection Hu as Hu. exact Hu.
    - unfold ts_has_type in Hr, Hr'.
      pose proof (has_sort_unique_proof V Ty Empty_set Sym Empty_set Empty_set Empty_set
                    Empty_set Obj Cls obj_test (ts_decls java_tys (ts_sig Ts))
                    (ts_eq_ctx e) no_en_ctx (ts_eq_rhs e) (s_ty ty') (s_ty ty0) Hr' Hr) as Hu.
      injection Hu as Hu. exact Hu.
  Qed.

End Check.

(* ------------------------------------------------------------------ *)
(* The three propositions of the spec.                                 *)
(* ------------------------------------------------------------------ *)

Lemma ts_check_correct_proof : ts_check_correct.
Proof.
  intros V Ty Sym Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts.
  split.
  - intro H. exact (bts_wf_of_ok V Ty Sym Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts H).
  - intro H. exact (bts_ok_of_wf V Ty Sym Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts H).
Qed.

Lemma ts_check_error_true_proof : ts_check_error_true.
Proof.
  intros V Ty Sym Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts err H.
  exact (bts_err_holds V Ty Sym Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts err H).
Qed.

Lemma ts_wf_eq_sort_unique_proof : ts_wf_eq_sort_unique.
Proof.
  intros V Ty Sym Obj Cls java_tys obj_test Ts e Hwf He.
  exact (bts_sort_unique V Ty Sym Obj Cls java_tys obj_test Ts e Hwf He).
Qed.

Print Assumptions ts_check_correct_proof.
Print Assumptions ts_check_error_true_proof.
Print Assumptions ts_wf_eq_sort_unique_proof.
