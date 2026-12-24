(* Proofs for piece base-schema-check. Statements: Spec/base_schema_check.v
  . For each proposition <thm>, a term <thm>_proof: <thm>.

   Plan. sch_check runs six tests in order: the typeside check (ts_check,
   proved in base_typeside_check.v), the foreign-key key conflicts, the
   attribute key conflicts, the attribute targets and sources, the foreign-key
   targets and sources, and the equations (entity, two sides by term_type,
   equal sorts). Each test is tied to its declarative reading:
   term_type with base_term_type.v (term_type_correct, term_type_first_fault,
   has_sort_unique), ts_check with base_typeside_check.v.

   Status: see the note at the end of this file. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_typeside_check.

(* ------------------------------------------------------------------ *)
(* Well-formedness: the sort of each equation is unique.               *)
(* ------------------------------------------------------------------ *)

Lemma sch_wf_eq_sort_unique_proof : sch_wf_eq_sort_unique.
Proof.
  intros V Ty En Sym Fk Att Obj Cls java_tys obj_test S e Hwf He.
  unfold sch_wf in Hwf.
  destruct Hwf as [_ [_ [_ [_ [_ Heqs]]]]].
  pose proof (Heqs e He) as Hew.
  unfold sch_eq_wf in Hew.
  destruct Hew as [_ [s [Hl Hr]]].
  exists s. split; [exact Hl | split; [exact Hr |]].
  intros s' [H | H].
  - unfold sch_has_sort in *.
    eapply has_sort_unique_proof; [exact H | exact Hl].
  - unfold sch_has_sort in *.
    eapply has_sort_unique_proof; [exact H | exact Hr].
Qed.

Print Assumptions sch_wf_eq_sort_unique_proof.

(* ------------------------------------------------------------------ *)
(* Key conflicts (the scan first_key_conflict of base_schema_check.v). *)
(* ------------------------------------------------------------------ *)

(* A value found by assoc_lookup is an entry of the list. *)
Lemma sch_assoc_in (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
  (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - discriminate.
  - destruct (Kd k k') as [E|N]; intro H.
    + injection H as Hv. subst v. subst k'. left. reflexivity.
    + right. exact (IH H).
Qed.

(* A complaint of the key scan is two different values for one key, both
   entries of the list. *)
Lemma sch_fkc_sound (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
  (Xe : X -> X -> bool) (Xr : forall a, Xe a a = true)
  (L : list (K * X)) (k : K) (a b : X) :
  forall (seen es : list (K * X)),
    (forall p, In p seen -> In p L) ->
    (forall p, In p es -> In p L) ->
    first_key_conflict Kd Xe seen es = Some (k, a, b) ->
    In (k, a) L /\ In (k, b) L /\ a <> b.
Proof.
  intros seen es. revert seen.
  induction es as [|[k' v'] es IH]; intros seen Hs He; cbn.
  - intro H. discriminate.
  - destruct (assoc_lookup Kd k' seen) as [v0|] eqn:Hl; cbn.
    + destruct (Xe v0 v') eqn:Hx; cbn.
      * intro H.
        eapply IH; [exact Hs | intros p Hp; apply He; right; exact Hp | exact H].
      * intro H.
        injection H as Hk Ha Hb.
        subst k a b.
        split; [| split].
        -- apply Hs. exact (sch_assoc_in K X Kd k' v0 seen Hl).
        -- apply He. left. reflexivity.
        -- intro Heq. subst v0.
           rewrite (Xr v') in Hx. discriminate.
    + intro H.
      eapply IH; [| intros p Hp; apply He; right; exact Hp | exact H].
      intros p [E | Hp].
      * subst p. apply He. left. reflexivity.
      * apply Hs. exact Hp.
Qed.

(* ------------------------------------------------------------------ *)
(* The key scan: no complaint means the keys agree.                    *)
(* ------------------------------------------------------------------ *)

Lemma sch_keys_agree_equiv (K X : Type) (l1 l2 : list (K * X)) :
  keys_agree l1 -> (forall p, In p l1 <-> In p l2) -> keys_agree l2.
Proof.
  intros H E k v1 v2 H1 H2.
  apply (H k v1 v2); apply E; assumption.
Qed.

Lemma sch_fkc_none (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
  (Xe : X -> X -> bool) (Xr : forall a b, Xe a b = true -> a = b)
  (es : list (K * X)) :
  forall seen : list (K * X),
    first_key_conflict Kd Xe seen es = None ->
    keys_agree seen -> keys_agree (seen ++ es).
Proof.
  induction es as [|[k' v'] es IH]; intros seen H Hk; cbn in H.
  - rewrite app_nil_r. exact Hk.
  - destruct (assoc_lookup Kd k' seen) as [v0|] eqn:Hl.
    + destruct (Xe v0 v') eqn:Hx; [|discriminate].
      pose proof (Xr _ _ Hx) as E. subst v0.
      pose proof (IH seen H Hk) as Hs.
      pose proof (sch_assoc_in K X Kd k' v' seen Hl) as Hin.
      assert (Hin' : In (k', v') (seen ++ es)) by (apply in_or_app; left; exact Hin).
      eapply sch_keys_agree_equiv; [exact Hs|].
      intro p. rewrite !in_app_iff. simpl. split.
      * intro Hp. tauto.
      * intros [Hp|[Hp|Hp]]; [tauto| | tauto].
        subst p.
        destruct (in_app_iff seen es (k', v')) as [Hf _].
        destruct (Hf Hin') as [H1|H1]; tauto.
    + pose proof (lk_none Kd seen k' Hl) as Hn.
      assert (Hk' : keys_agree ((k', v') :: seen)).
      { intros k a b Ha Hb.
        destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
        - inversion Ha; inversion Hb; subst; reflexivity.
        - inversion Ha; subst. exfalso. exact (Hn _ Hb).
        - inversion Hb; subst. exfalso. exact (Hn _ Ha).
        - exact (Hk _ _ _ Ha Hb). }
      pose proof (IH _ H Hk') as Hr.
      eapply sch_keys_agree_equiv; [exact Hr|].
      intro p. simpl. rewrite !in_app_iff. simpl. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Pair comparison.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma sch_en_en_eqb (En : Type) (Ed : forall x y : En, {x = y} + {x <> y})
  (p q : En * En) : en_en_eqb En Ed p q = true -> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold en_en_eqb. simpl.
  destruct (Ed a c) as [E1|N1]; [|discriminate].
  destruct (Ed b d) as [E2|N2]; [|discriminate].
  intros _. subst. reflexivity.
Qed.

Lemma sch_en_ty_eqb (Ty En : Type) (Td : forall x y : Ty, {x = y} + {x <> y})
  (Ed : forall x y : En, {x = y} + {x <> y})
  (p q : En * Ty) : en_ty_eqb Ty En Td Ed p q = true -> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold en_ty_eqb. simpl.
  destruct (Ed a c) as [E1|N1]; [|discriminate].
  destruct (Td b d) as [E2|N2]; [|discriminate].
  intros _. subst. reflexivity.
Qed.

Lemma sch_en_en_refl (En : Type) (Ed : forall x y : En, {x = y} + {x <> y})
  (p : En * En) : en_en_eqb En Ed p p = true.
Proof.
  destruct p as [a b]. unfold en_en_eqb. simpl.
  destruct (Ed a a) as [_|n]; [|exfalso; apply n; reflexivity].
  destruct (Ed b b) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
Qed.

Lemma sch_en_ty_refl (Ty En : Type) (Td : forall x y : Ty, {x = y} + {x <> y})
  (Ed : forall x y : En, {x = y} + {x <> y})
  (p : En * Ty) : en_ty_eqb Ty En Td Ed p p = true.
Proof.
  destruct p as [a b]. unfold en_ty_eqb. simpl.
  destruct (Ed a a) as [_|n]; [|exfalso; apply n; reflexivity].
  destruct (Td b b) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* The attribute scan and the foreign-key scan.                        *)
(* ------------------------------------------------------------------ *)

Arguments check_sch_eq {V Ty En Sym Fk Att Obj Cls} java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e.
Section Scans.
  Variables V Ty En Sym Fk Att Obj Cls : Type.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Arguments first_bad_att {V Ty En Sym Fk Att Obj Cls} Ty_eq_dec En_eq_dec tys ens atts.
  Arguments first_bad_fk {V Ty En Sym Fk Att Obj Cls} En_eq_dec ens fks.

  Lemma fba_none (tys : list Ty) (ens : list En) (atts : list (Att * (En * Ty))) :
    first_bad_att (V:=V) (Sym:=Sym) (Fk:=Fk) (Obj:=Obj) (Cls:=Cls)
      Ty_eq_dec En_eq_dec tys ens atts = None ->
    forall a en ty, In (a, (en, ty)) atts -> In ty tys /\ In en ens.
  Proof.
    induction atts as [|[a [en ty]] atts IH]; simpl; intros H a0 en0 ty0 Hin.
    - contradiction.
    - destruct (mem_dec Ty_eq_dec ty tys) eqn:M1; [|discriminate].
      destruct (mem_dec En_eq_dec en ens) eqn:M2; [|discriminate].
      destruct Hin as [E|Hin].
      + inversion E; subst. split; [exact (mem_true _ _ _ _ M1) | exact (mem_true _ _ _ _ M2)].
      + exact (IH H _ _ _ Hin).
  Qed.

  Lemma fba_intro (tys : list Ty) (ens : list En) (atts : list (Att * (En * Ty))) :
    (forall a en ty, In (a, (en, ty)) atts -> In ty tys /\ In en ens) ->
    first_bad_att (V:=V) (Sym:=Sym) (Fk:=Fk) (Obj:=Obj) (Cls:=Cls)
      Ty_eq_dec En_eq_dec tys ens atts = None.
  Proof.
    induction atts as [|[a [en ty]] atts IH]; simpl; intro H.
    - reflexivity.
    - destruct (H a en ty (or_introl eq_refl)) as [H1 H2].
      rewrite (proj2 (mem_dec_in _ Ty_eq_dec _ _) H1).
      rewrite (proj2 (mem_dec_in _ En_eq_dec _ _) H2).
      apply IH. intros a0 en0 ty0 Hin. exact (H a0 en0 ty0 (or_intror Hin)).
  Qed.

  Lemma fbf_none (ens : list En) (fks : list (Fk * (En * En))) :
    first_bad_fk (V:=V) (Ty:=Ty) (Sym:=Sym) (Att:=Att) (Obj:=Obj) (Cls:=Cls)
      En_eq_dec ens fks = None ->
    forall k en1 en2, In (k, (en1, en2)) fks -> In en2 ens /\ In en1 ens.
  Proof.
    induction fks as [|[k [en1 en2]] fks IH]; simpl; intros H k0 e1 e2 Hin.
    - contradiction.
    - destruct (mem_dec En_eq_dec en2 ens) eqn:M1; [|discriminate].
      destruct (mem_dec En_eq_dec en1 ens) eqn:M2; [|discriminate].
      destruct Hin as [E|Hin].
      + inversion E; subst. split; [exact (mem_true _ _ _ _ M1) | exact (mem_true _ _ _ _ M2)].
      + exact (IH H _ _ _ Hin).
  Qed.

  Lemma fbf_intro (ens : list En) (fks : list (Fk * (En * En))) :
    (forall k en1 en2, In (k, (en1, en2)) fks -> In en2 ens /\ In en1 ens) ->
    first_bad_fk (V:=V) (Ty:=Ty) (Sym:=Sym) (Att:=Att) (Obj:=Obj) (Cls:=Cls)
      En_eq_dec ens fks = None.
  Proof.
    induction fks as [|[k [en1 en2]] fks IH]; simpl; intro H.
    - reflexivity.
    - destruct (H k en1 en2 (or_introl eq_refl)) as [H1 H2].
      rewrite (proj2 (mem_dec_in _ En_eq_dec _ _) H1).
      rewrite (proj2 (mem_dec_in _ En_eq_dec _ _) H2).
      apply IH. intros a0 en0 ty0 Hin. exact (H a0 en0 ty0 (or_intror Hin)).
  Qed.
End Scans.

(* ------------------------------------------------------------------ *)
(* The whole check.                                                    *)
(* ------------------------------------------------------------------ *)

Section Main.
  Variables V Ty En Sym Fk Att Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable S : schema V Ty En Sym Fk Att Obj.

  Local Notation CK := (check_sch_eq java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S).
  Local Notation STY := (sch_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec S).
  Local Notation HAS := (sch_has_sort java_tys obj_test S).
  Local Notation HOLDS := (sch_error_holds java_tys obj_test S).

  Lemma sty_ok (e : sch_eq V Ty En Sym Fk Att Obj) t s :
    STY e t = type_ok s <-> HAS e t s.
  Proof.
    unfold sch_type, sch_has_sort.
    exact (term_type_correct_proof V Ty En Sym Fk Att Empty_set Empty_set Obj Cls
      obj_test _ _ _ V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      empty_eq_dec empty_eq_dec t s).
  Qed.

  Lemma sty_bad (e : sch_eq V Ty En Sym Fk Att Obj) t w r :
    STY e t = type_bad w r ->
    first_fault obj_test (sch_decls java_tys S) (eq_ctxt e) (eq_ctxe e) t w r.
  Proof.
    unfold sch_type.
    exact (proj1 (term_type_first_fault_proof V Ty En Sym Fk Att Empty_set Empty_set Obj Cls
      obj_test _ _ _ V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      empty_eq_dec empty_eq_dec t w r)).
  Qed.

  Lemma cse_none (e : sch_eq V Ty En Sym Fk Att Obj) :
    CK e = None -> sch_eq_wf java_tys obj_test S e.
  Proof.
    unfold check_sch_eq.
    destruct (mem_dec En_eq_dec (sch_eq_en e) (sch_ens S)) eqn:M; [|discriminate].
    destruct (STY e (sch_eq_lhs e)) as [sl|w r] eqn:Hl; [|discriminate].
    destruct (STY e (sch_eq_rhs e)) as [sr|w r] eqn:Hr; [|discriminate].
    destruct (sort_eqb Ty_eq_dec En_eq_dec sl sr) eqn:Hs; [|discriminate].
    intros _. split; [exact (mem_true _ _ _ _ M) |].
    apply sort_eqb_true in Hs. subst sr. exists sl.
    split; [apply (proj1 (sty_ok _ _ _)) | apply (proj1 (sty_ok _ _ _))]; assumption.
  Qed.

  Lemma cse_intro (e : sch_eq V Ty En Sym Fk Att Obj) :
    sch_eq_wf java_tys obj_test S e -> CK e = None.
  Proof.
    intros [Hen [s [Hl Hr]]]. unfold check_sch_eq.
    rewrite (proj2 (mem_dec_in _ En_eq_dec _ _) Hen).
    rewrite (proj2 (sty_ok _ _ _) Hl), (proj2 (sty_ok _ _ _) Hr).
    rewrite sort_eqb_refl. reflexivity.
  Qed.

  Lemma cse_some (e : sch_eq V Ty En Sym Fk Att Obj) err :
    CK e = Some err -> In e (sch_eqs S) -> HOLDS err.
  Proof.
    unfold check_sch_eq. intros H He.
    destruct (mem_dec En_eq_dec (sch_eq_en e) (sch_ens S)) eqn:M.
    2: { injection H as <-. simpl. split; [exact He | exact (mem_false _ _ _ _ M)]. }
    destruct (STY e (sch_eq_lhs e)) as [sl|w r] eqn:Hl.
    2: { injection H as <-. simpl. split; [exact He | exact (sty_bad _ _ _ _ Hl)]. }
    destruct (STY e (sch_eq_rhs e)) as [sr|w r] eqn:Hr.
    2: { injection H as <-. simpl. split; [exact He | exact (sty_bad _ _ _ _ Hr)]. }
    destruct (sort_eqb Ty_eq_dec En_eq_dec sl sr) eqn:Hs; [discriminate|].
    injection H as <-. simpl. split; [exact He|].
    split; [exact (proj1 (sty_ok _ _ _) Hl) |].
    split; [exact (proj1 (sty_ok _ _ _) Hr) |].
    intro E. subst sr. rewrite sort_eqb_refl in Hs. discriminate.
  Qed.

  Local Notation FBS := (first_bad_sch_eq V Ty En Sym Fk Att Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S).

  Lemma fbs_none (es : list (sch_eq V Ty En Sym Fk Att Obj)) :
    FBS es = None -> forall e, In e es -> sch_eq_wf java_tys obj_test S e.
  Proof.
    induction es as [|e0 es IH]; simpl; intros H e Hin.
    - contradiction.
    - destruct (CK e0) eqn:C; [discriminate|].
      destruct Hin as [<-|Hin]; [exact (cse_none _ C) | exact (IH H _ Hin)].
  Qed.

  Lemma fbs_intro (es : list (sch_eq V Ty En Sym Fk Att Obj)) :
    (forall e, In e es -> sch_eq_wf java_tys obj_test S e) -> FBS es = None.
  Proof.
    induction es as [|e0 es IH]; simpl; intro H.
    - reflexivity.
    - rewrite (cse_intro e0 (H e0 (or_introl eq_refl))).
      apply IH. intros e Hin. exact (H e (or_intror Hin)).
  Qed.

  Lemma fbs_some err (es : list (sch_eq V Ty En Sym Fk Att Obj)) :
    FBS es = Some err -> (forall e, In e es -> In e (sch_eqs S)) -> HOLDS err.
  Proof.
    induction es as [|e0 es IH]; simpl; intros H Hs.
    - discriminate.
    - destruct (CK e0) as [err0|] eqn:C.
      + injection H as <-. exact (cse_some _ _ C (Hs e0 (or_introl eq_refl))).
      + apply IH; [exact H|]. intros e Hin. exact (Hs e (or_intror Hin)).
  Qed.

  Lemma fba_some err
    (L : list (Att * (En * Ty))) :
    first_bad_att V Ty En Sym Fk Att Obj Cls Ty_eq_dec En_eq_dec
      (sig_sorts (ts_sig (sch_ts S))) (sch_ens S) L = Some err ->
    (forall p, In p L -> In p (sch_atts S)) -> HOLDS err.
  Proof.
    induction L as [|[a [en ty]] L IH]; simpl; intros H Hs.
    - discriminate.
    - destruct (mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts S)))) eqn:M1.
      + destruct (mem_dec En_eq_dec en (sch_ens S)) eqn:M2.
        * apply IH; [exact H|]. intros p Hp. exact (Hs p (or_intror Hp)).
        * injection H as <-. simpl. split;
            [exists ty; exact (Hs _ (or_introl eq_refl)) | exact (mem_false _ _ _ _ M2)].
      + injection H as <-. simpl. split;
          [exists en; exact (Hs _ (or_introl eq_refl)) | exact (mem_false _ _ _ _ M1)].
  Qed.

  Lemma fbf_some err
    (L : list (Fk * (En * En))) :
    first_bad_fk V Ty En Sym Fk Att Obj Cls En_eq_dec (sch_ens S) L = Some err ->
    (forall p, In p L -> In p (sch_fks S)) -> HOLDS err.
  Proof.
    induction L as [|[k [en1 en2]] L IH]; simpl; intros H Hs.
    - discriminate.
    - destruct (mem_dec En_eq_dec en2 (sch_ens S)) eqn:M1.
      + destruct (mem_dec En_eq_dec en1 (sch_ens S)) eqn:M2.
        * apply IH; [exact H|]. intros p Hp. exact (Hs p (or_intror Hp)).
        * injection H as <-. simpl. split;
            [exists en2; exact (Hs _ (or_introl eq_refl)) | exact (mem_false _ _ _ _ M2)].
      + injection H as <-. simpl. split;
          [exists en1; exact (Hs _ (or_introl eq_refl)) | exact (mem_false _ _ _ _ M1)].
  Qed.

  Lemma sch_check_err_holds err :
    sch_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S = sch_bad err -> HOLDS err.
  Proof.
    unfold sch_check.
    destruct (ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S))
      as [|e] eqn:Hts.
    2: { intro H. injection H as <-. exact (ts_check_error_true_proof V Ty Sym Obj Cls
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S) e Hts). }
    destruct (first_key_conflict Fk_eq_dec (en_en_eqb En En_eq_dec) [] (sch_fks S))
      as [[[k was] now]|] eqn:Hfk.
    { intro H. injection H as <-. simpl.
      exact (sch_fkc_sound _ _ Fk_eq_dec _ (sch_en_en_refl En En_eq_dec) (sch_fks S) k was now [] (sch_fks S)
        (fun p Hp => match Hp with end) (fun p Hp => Hp) Hfk). }
    destruct (first_key_conflict Att_eq_dec (en_ty_eqb Ty En Ty_eq_dec En_eq_dec) [] (sch_atts S))
      as [[[a was] now]|] eqn:Hat.
    { intro H. injection H as <-. simpl.
      exact (sch_fkc_sound _ _ Att_eq_dec _ (sch_en_ty_refl Ty En Ty_eq_dec En_eq_dec) (sch_atts S) a was now [] (sch_atts S)
        (fun p Hp => match Hp with end) (fun p Hp => Hp) Hat). }
    destruct (first_bad_att V Ty En Sym Fk Att Obj Cls Ty_eq_dec En_eq_dec
      (sig_sorts (ts_sig (sch_ts S))) (sch_ens S) (sch_atts S)) as [e|] eqn:Hba.
    { intro H. injection H as <-. exact (fba_some _ _ Hba (fun p Hp => Hp)). }
    destruct (first_bad_fk V Ty En Sym Fk Att Obj Cls En_eq_dec (sch_ens S) (sch_fks S))
      as [e|] eqn:Hbf.
    { intro H. injection H as <-. exact (fbf_some _ _ Hbf (fun p Hp => Hp)). }
    destruct (FBS (sch_eqs S)) as [e|] eqn:Hbe.
    { intro H. injection H as <-. exact (fbs_some _ _ Hbe (fun p Hp => Hp)). }
    intro H. discriminate.
  Qed.

End Main.

Lemma sch_check_error_true_proof : sch_check_error_true.
Proof.
  intros V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec S err H.
  exact (sch_check_err_holds V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S err H).
Qed.

Lemma sch_fkc_wf (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
  (Xe : X -> X -> bool) (Xr : forall a, Xe a a = true)
  (L : list (K * X)) :
  keys_agree L -> first_key_conflict Kd Xe [] L = None.
Proof.
  intro H. destruct (first_key_conflict Kd Xe [] L) as [[[k a] b]|] eqn:E;
    [|reflexivity].
  exfalso.
  destruct (sch_fkc_sound K X Kd Xe Xr L k a b [] L
    (fun p Hp => match Hp with end) (fun p Hp => Hp) E) as [H1 [H2 H3]].
  exact (H3 (H _ _ _ H1 H2)).
Qed.

Lemma sch_check_correct_proof : sch_check_correct.
Proof.
  intros V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec S.
  split.
  - unfold sch_check.
    destruct (ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S))
      as [|e] eqn:Hts; [|discriminate].
    destruct (first_key_conflict Fk_eq_dec (en_en_eqb En En_eq_dec) [] (sch_fks S))
      as [[[k was] now]|] eqn:Hfk; [discriminate|].
    destruct (first_key_conflict Att_eq_dec (en_ty_eqb Ty En Ty_eq_dec En_eq_dec) [] (sch_atts S))
      as [[[a was] now]|] eqn:Hat; [discriminate|].
    destruct (first_bad_att V Ty En Sym Fk Att Obj Cls Ty_eq_dec En_eq_dec
      (sig_sorts (ts_sig (sch_ts S))) (sch_ens S) (sch_atts S)) as [e|] eqn:Hba;
      [discriminate|].
    destruct (first_bad_fk V Ty En Sym Fk Att Obj Cls En_eq_dec (sch_ens S) (sch_fks S))
      as [e|] eqn:Hbf; [discriminate|].
    destruct (first_bad_sch_eq V Ty En Sym Fk Att Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S (sch_eqs S))
      as [e|] eqn:Hbe; [discriminate|].
    intros _. unfold sch_wf.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    + exact (proj1 (ts_check_correct_proof V Ty Sym Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S)) Hts).
    + pose proof (sch_fkc_none _ _ Fk_eq_dec _ (sch_en_en_eqb En En_eq_dec) (sch_fks S) [] Hfk
        (fun k a b Ha _ => match Ha with end)) as H. exact H.
    + pose proof (sch_fkc_none _ _ Att_eq_dec _ (sch_en_ty_eqb Ty En Ty_eq_dec En_eq_dec) (sch_atts S) [] Hat
        (fun k a b Ha _ => match Ha with end)) as H. exact H.
    + intros a en ty Hin. exact (fba_none V Ty En Sym Fk Att Obj Cls Ty_eq_dec En_eq_dec _ _ _ Hba a en ty Hin).
    + intros k en1 en2 Hin. exact (fbf_none V Ty En Sym Fk Att Obj Cls En_eq_dec _ _ Hbf k en1 en2 Hin).
    + exact (fbs_none V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
        En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S _ Hbe).
  - intros (Hts & Hfk & Hat & Hatt & Hfks & Heqs).
    unfold sch_check.
    rewrite (proj2 (ts_check_correct_proof V Ty Sym Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S)) Hts).
    rewrite (sch_fkc_wf _ _ Fk_eq_dec _ (sch_en_en_refl En En_eq_dec) _ Hfk).
    rewrite (sch_fkc_wf _ _ Att_eq_dec _ (sch_en_ty_refl Ty En Ty_eq_dec En_eq_dec) _ Hat).
    rewrite (fba_intro V Ty En Sym Fk Att Obj Cls Ty_eq_dec En_eq_dec _ _ _ Hatt).
    rewrite (fbf_intro V Ty En Sym Fk Att Obj Cls En_eq_dec _ _ Hfks).
    rewrite (fbs_intro V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
        En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S _ Heqs).
    reflexivity.
Qed.

Print Assumptions sch_check_correct_proof.
Print Assumptions sch_check_error_true_proof.
