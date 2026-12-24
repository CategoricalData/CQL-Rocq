(* Proofs for piece base-instance-check. Statements: Spec/base_instance_check.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>.

   Plan. The check runs three loops in order (first_bad_gen, first_bad_sk,
   first_bad_inst_eq), each tied to its declarative reading:
   - the generator and labelled-null loops are key scans, as in
     base_schema_check.v: keys_agree is kept as the invariant, and the
     membership test mem_dec is tied to In (ic_mem_dec_in);
   - the equation loop (check_inst_eq) is tied to term_type through
     term_type_correct, term_type_first_fault and has_sort_unique of
     Proofs/base_term_type.v, and sort_eqb through sort_eqb_true and
     sort_eqb_refl of the same file;
   - ic_has_sort_ground: induction on the term with term_induction_proof
     of Proofs/base_term.v; a sort in the empty contexts gives no variable.
   Helper lemmas come first, grouped by the loop they serve. No axioms. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type.

(* An equality test on X, written out once. *)
Local Notation IcEq X := (forall x y : X, {x = y} + {x <> y}).

(* ------------------------------------------------------------------ *)
(* Generic facts about membership, lookup and key scans.               *)
(* ------------------------------------------------------------------ *)

Lemma ic_mem_dec_in {X : Type} (dec : IcEq X) (x : X) (l : list X) :
  mem_dec dec x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intro H; simpl in H; contradiction].
  - destruct (dec x y) as [E|N]; simpl.
    + split; [intros _; left; symmetry; exact E | intros _; reflexivity].
    + rewrite IH. split.
      * intro H. right. exact H.
      * intros [E|H]; [exfalso; apply N; symmetry; exact E | exact H].
Qed.

Lemma ic_assoc_in {K X : Type} (dec : IcEq K) (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - discriminate.
  - destruct (dec k k') as [E|N]; intro H.
    + injection H as Hv. subst v. subst k'. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma ic_assoc_none {K X : Type} (dec : IcEq K) (k : K) (l : list (K * X)) :
  assoc_lookup dec k l = None -> forall v, ~ In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl.
  - intros _ v H. simpl in H. contradiction.
  - destruct (dec k k') as [E|N]; intro H; simpl in H.
    + discriminate H.
    + intros v [Hx|Hx].
      * injection Hx as Hk _. exact (N (eq_sym Hk)).
      * exact (IH H v Hx).
Qed.

Lemma ic_ka_nil {K X : Type} : keys_agree (@nil (K * X)).
Proof.
  unfold keys_agree. intros k v1 v2 H _. simpl in H. contradiction.
Qed.

Lemma ic_ka_iff {K X : Type} {l1 l2 : list (K * X)} :
  (forall p, In p l1 <-> In p l2) -> keys_agree l1 -> keys_agree l2.
Proof.
  unfold keys_agree. intros E H k v1 v2 H1 H2.
  exact (H k v1 v2 (proj2 (E (k, v1)) H1) (proj2 (E (k, v2)) H2)).
Qed.

Lemma ic_ka_sub {K X : Type} {l1 l2 : list (K * X)} :
  (forall p, In p l1 -> In p l2) -> keys_agree l2 -> keys_agree l1.
Proof.
  unfold keys_agree. intros Hs H k v1 v2 H1 H2.
  exact (H k v1 v2 (Hs _ H1) (Hs _ H2)).
Qed.

Lemma ic_ka_cons {K X : Type} (dec : IcEq K) (k : K) (v : X) (seen : list (K * X)) :
  keys_agree seen -> assoc_lookup dec k seen = None -> keys_agree ((k, v) :: seen).
Proof.
  unfold keys_agree. intros H Hn a b c [Ha|Ha] [Hb|Hb].
  - inversion Ha; subst. inversion Hb; subst. reflexivity.
  - inversion Ha; subst. exfalso. exact (ic_assoc_none dec _ seen Hn c Hb).
  - inversion Hb; subst. exfalso. exact (ic_assoc_none dec _ seen Hn b Ha).
  - exact (H a b c Ha Hb).
Qed.

Lemma ic_sub_nil {X : Type} (l : list X) : forall p, In p [] -> In p l.
Proof.
  intros p H. simpl in H. contradiction.
Qed.

Lemma ic_maps_nil {K X : Type} (k : K) (v : X) :
  maps_to ([] : list (K * X)) k v -> False.
Proof.
  unfold maps_to. intros [l1 [l2 [E _]]].
  destruct l1; simpl in E; discriminate E.
Qed.

(* ------------------------------------------------------------------ *)
(* Generators: first_bad_gen.                                          *)
(* ------------------------------------------------------------------ *)

(* No complaint: the generators' entities are declared and the
   generators keep one entity each. *)
Lemma ic_fbg_none {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (Ed : IcEq En) (Gd : IcEq Gen) (ens : list En) :
  forall gs seen,
    @first_bad_gen V Ty En Sym Fk Att Gen Sk Obj Cls Ed Gd ens seen gs = None ->
    keys_agree seen ->
    (forall g en, In (g, en) gs -> In en ens) /\ keys_agree (seen ++ gs).
Proof.
  induction gs as [|[g en] gs IH]; intro seen.
  - simpl. intros _ Hs. split.
    + intros g0 e0 H0. simpl in H0. contradiction.
    + rewrite app_nil_r. exact Hs.
  - simpl. destruct (mem_dec Ed en ens) eqn:Hm.
    + destruct (assoc_lookup Gd g seen) as [en0|] eqn:Ha.
      * destruct (Ed en0 en) as [E|N]; simpl.
        -- intros H Hs.
           destruct (IH seen H Hs) as [Hd Hk].
           assert (Hin : In en ens) by exact (proj1 (ic_mem_dec_in Ed en ens) Hm).
           assert (Hseen : In (g, en) seen)
             by (rewrite <- E; exact (ic_assoc_in Gd g en0 seen Ha)).
           assert (Hiff : forall p, In p (seen ++ gs) <-> In p (seen ++ (g, en) :: gs)).
           { intro p. rewrite !in_app_iff. simpl. split.
             - intros [Hp|Hp]; [left; exact Hp | right; right; exact Hp].
             - intros [Hp|[Hp|Hp]];
                 [left; exact Hp | subst p; left; exact Hseen | right; exact Hp]. }
           split.
           ++ intros g0 e0 [Hx|Hx].
              ** injection Hx as _ He. rewrite <- He. exact Hin.
              ** exact (Hd g0 e0 Hx).
           ++ exact (ic_ka_iff Hiff Hk).
        -- intro H. discriminate H.
      * simpl. intros H Hs.
        assert (Hs' : keys_agree ((g, en) :: seen)) by exact (ic_ka_cons Gd g en seen Hs Ha).
        destruct (IH ((g, en) :: seen) H Hs') as [Hd Hk].
        assert (Hin : In en ens) by exact (proj1 (ic_mem_dec_in Ed en ens) Hm).
        assert (Hiff : forall p, In p (((g, en) :: seen) ++ gs) <-> In p (seen ++ (g, en) :: gs)).
        { intro p. rewrite !in_app_iff. simpl. tauto. }
        split.
        -- intros g0 e0 [Hx|Hx].
           ++ injection Hx as _ He. rewrite <- He. exact Hin.
           ++ exact (Hd g0 e0 Hx).
        -- exact (ic_ka_iff Hiff Hk).
    + simpl. intro H. discriminate H.
Qed.

(* Converse: declared entities and a key scan that agrees give no complaint. *)
Lemma ic_fbg_ok {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (Ed : IcEq En) (Gd : IcEq Gen) (ens : list En) :
  forall gs seen,
    keys_agree (seen ++ gs) ->
    (forall g en, In (g, en) gs -> In en ens) ->
    @first_bad_gen V Ty En Sym Fk Att Gen Sk Obj Cls Ed Gd ens seen gs = None.
Proof.
  induction gs as [|[g en] gs IH]; intros seen Hk Hd.
  - reflexivity.
  - simpl.
    assert (Hin : In en ens) by exact (Hd g en (or_introl eq_refl)).
    assert (Hm : mem_dec Ed en ens = true)
      by exact (proj2 (ic_mem_dec_in Ed en ens) Hin).
    rewrite Hm. simpl.
    destruct (assoc_lookup Gd g seen) as [en0|] eqn:Ha.
    + assert (H1 : In (g, en0) (seen ++ (g, en) :: gs))
        by (apply in_or_app; left; exact (ic_assoc_in Gd g en0 seen Ha)).
      assert (H2 : In (g, en) (seen ++ (g, en) :: gs))
        by (apply in_or_app; right; left; reflexivity).
      assert (Heq : en0 = en) by exact (Hk g en0 en H1 H2).
      destruct (Ed en0 en) as [E|N]; simpl.
      * apply IH.
        -- refine (ic_ka_sub _ Hk). intros p Hp.
           apply in_app_iff. apply in_app_iff in Hp. simpl. tauto.
        -- intros g' en' H'. exact (Hd g' en' (or_intror H')).
      * exfalso. exact (N Heq).
    + apply (IH ((g, en) :: seen)).
      * refine (ic_ka_iff _ Hk). intro p.
        rewrite !in_app_iff. simpl. tauto.
      * intros g' en' H'. exact (Hd g' en' (or_intror H')).
Qed.

(* A complaint of the generator loop is true of the presentation. *)
Lemma ic_fbg_err {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Ed : IcEq En) (Gd : IcEq Gen) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (e : inst_error V Ty En Sym Fk Att Gen Sk Obj Cls) :
  forall gs seen,
    (forall p, In p seen -> In p (inst_gens I)) ->
    (forall g en, In (g, en) gs -> In (g, en) (inst_gens I)) ->
    first_bad_gen Ed Gd (sch_ens (inst_sch I)) seen gs = Some e ->
    inst_error_holds java_tys obj_test I e.
Proof.
  induction gs as [|[g en] gs IH]; intros seen Hs Ho.
  - simpl. intro H. discriminate H.
  - simpl. destruct (mem_dec Ed en (sch_ens (inst_sch I))) eqn:Hm.
    + destruct (assoc_lookup Gd g seen) as [en0|] eqn:Ha.
      * destruct (Ed en0 en) as [E|N]; simpl.
        -- intro H. apply (IH seen Hs).
           ++ intros g' en' Hin'. apply Ho. right. exact Hin'.
           ++ exact H.
        -- intro H. injection H as Heq. rewrite <- Heq.
           unfold inst_error_holds; simpl. repeat split.
           ++ apply Hs. exact (ic_assoc_in Gd g en0 seen Ha).
           ++ apply Ho. left. reflexivity.
           ++ exact N.
      * simpl. intro H. apply (IH ((g, en) :: seen)).
        -- intros p [Hp|Hp].
           ++ subst p. apply Ho. left. reflexivity.
           ++ apply Hs. exact Hp.
        -- intros g' en' Hin'. apply Ho. right. exact Hin'.
        -- exact H.
    + simpl. intro H. injection H as Heq. rewrite <- Heq.
      unfold inst_error_holds; simpl. split.
      * apply Ho. left. reflexivity.
      * intro Hmem.
        pose proof (proj2 (ic_mem_dec_in Ed en (sch_ens (inst_sch I))) Hmem) as H3.
        rewrite Hm in H3. discriminate H3.
Qed.

(* ------------------------------------------------------------------ *)
(* Labelled nulls: first_bad_sk.                                       *)
(* ------------------------------------------------------------------ *)

Lemma ic_fbs_none {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (Td : IcEq Ty) (Kd : IcEq Sk) (tys : list Ty) :
  forall ks seen,
    @first_bad_sk V Ty En Sym Fk Att Gen Sk Obj Cls Td Kd tys seen ks = None ->
    keys_agree seen ->
    (forall k ty, In (k, ty) ks -> In ty tys) /\ keys_agree (seen ++ ks).
Proof.
  induction ks as [|[k ty] ks IH]; intro seen.
  - simpl. intros _ Hs. split.
    + intros k0 t0 H0. simpl in H0. contradiction.
    + rewrite app_nil_r. exact Hs.
  - simpl. destruct (mem_dec Td ty tys) eqn:Hm.
    + destruct (assoc_lookup Kd k seen) as [ty0|] eqn:Ha.
      * destruct (Td ty0 ty) as [E|N]; simpl.
        -- intros H Hs.
           destruct (IH seen H Hs) as [Hd Hk].
           assert (Hin : In ty tys) by exact (proj1 (ic_mem_dec_in Td ty tys) Hm).
           assert (Hseen : In (k, ty) seen)
             by (rewrite <- E; exact (ic_assoc_in Kd k ty0 seen Ha)).
           assert (Hiff : forall p, In p (seen ++ ks) <-> In p (seen ++ (k, ty) :: ks)).
           { intro p. rewrite !in_app_iff. simpl. split.
             - intros [Hp|Hp]; [left; exact Hp | right; right; exact Hp].
             - intros [Hp|[Hp|Hp]];
                 [left; exact Hp | subst p; left; exact Hseen | right; exact Hp]. }
           split.
           ++ intros k0 t0 [Hx|Hx].
              ** injection Hx as _ He. rewrite <- He. exact Hin.
              ** exact (Hd k0 t0 Hx).
           ++ exact (ic_ka_iff Hiff Hk).
        -- intro H. discriminate H.
      * simpl. intros H Hs.
        assert (Hs' : keys_agree ((k, ty) :: seen)) by exact (ic_ka_cons Kd k ty seen Hs Ha).
        destruct (IH ((k, ty) :: seen) H Hs') as [Hd Hk].
        assert (Hin : In ty tys) by exact (proj1 (ic_mem_dec_in Td ty tys) Hm).
        assert (Hiff : forall p, In p (((k, ty) :: seen) ++ ks) <-> In p (seen ++ (k, ty) :: ks)).
        { intro p. rewrite !in_app_iff. simpl. tauto. }
        split.
        -- intros k0 t0 [Hx|Hx].
           ++ injection Hx as _ He. rewrite <- He. exact Hin.
           ++ exact (Hd k0 t0 Hx).
        -- exact (ic_ka_iff Hiff Hk).
    + simpl. intro H. discriminate H.
Qed.

Lemma ic_fbs_ok {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (Td : IcEq Ty) (Kd : IcEq Sk) (tys : list Ty) :
  forall ks seen,
    keys_agree (seen ++ ks) ->
    (forall k ty, In (k, ty) ks -> In ty tys) ->
    @first_bad_sk V Ty En Sym Fk Att Gen Sk Obj Cls Td Kd tys seen ks = None.
Proof.
  induction ks as [|[k ty] ks IH]; intros seen Hk Hd.
  - reflexivity.
  - simpl.
    assert (Hin : In ty tys) by exact (Hd k ty (or_introl eq_refl)).
    assert (Hm : mem_dec Td ty tys = true)
      by exact (proj2 (ic_mem_dec_in Td ty tys) Hin).
    rewrite Hm. simpl.
    destruct (assoc_lookup Kd k seen) as [ty0|] eqn:Ha.
    + assert (H1 : In (k, ty0) (seen ++ (k, ty) :: ks))
        by (apply in_or_app; left; exact (ic_assoc_in Kd k ty0 seen Ha)).
      assert (H2 : In (k, ty) (seen ++ (k, ty) :: ks))
        by (apply in_or_app; right; left; reflexivity).
      assert (Heq : ty0 = ty) by exact (Hk k ty0 ty H1 H2).
      destruct (Td ty0 ty) as [E|N]; simpl.
      * apply IH.
        -- refine (ic_ka_sub _ Hk). intros p Hp.
           apply in_app_iff. apply in_app_iff in Hp. simpl. tauto.
        -- intros k' t' H'. exact (Hd k' t' (or_intror H')).
      * exfalso. exact (N Heq).
    + apply (IH ((k, ty) :: seen)).
      * refine (ic_ka_iff _ Hk). intro p.
        rewrite !in_app_iff. simpl. tauto.
      * intros k' t' H'. exact (Hd k' t' (or_intror H')).
Qed.

Lemma ic_fbs_err {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Td : IcEq Ty) (Kd : IcEq Sk) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (e : inst_error V Ty En Sym Fk Att Gen Sk Obj Cls) :
  forall ks seen,
    (forall p, In p seen -> In p (inst_sks I)) ->
    (forall k ty, In (k, ty) ks -> In (k, ty) (inst_sks I)) ->
    first_bad_sk Td Kd (sig_sorts (ts_sig (sch_ts (inst_sch I)))) seen ks = Some e ->
    inst_error_holds java_tys obj_test I e.
Proof.
  induction ks as [|[k ty] ks IH]; intros seen Hs Ho.
  - simpl. intro H. discriminate H.
  - simpl. destruct (mem_dec Td ty (sig_sorts (ts_sig (sch_ts (inst_sch I))))) eqn:Hm.
    + destruct (assoc_lookup Kd k seen) as [ty0|] eqn:Ha.
      * destruct (Td ty0 ty) as [E|N]; simpl.
        -- intro H. apply (IH seen Hs).
           ++ intros k' t' Hin'. apply Ho. right. exact Hin'.
           ++ exact H.
        -- intro H. injection H as Heq. rewrite <- Heq.
           unfold inst_error_holds; simpl. repeat split.
           ++ apply Hs. exact (ic_assoc_in Kd k ty0 seen Ha).
           ++ apply Ho. left. reflexivity.
           ++ exact N.
      * simpl. intro H. apply (IH ((k, ty) :: seen)).
        -- intros p [Hp|Hp].
           ++ subst p. apply Ho. left. reflexivity.
           ++ apply Hs. exact Hp.
        -- intros k' t' Hin'. apply Ho. right. exact Hin'.
        -- exact H.
    + simpl. intro H. injection H as Heq. rewrite <- Heq.
      unfold inst_error_holds; simpl. split.
      * apply Ho. left. reflexivity.
      * intro Hmem.
        pose proof (proj2 (ic_mem_dec_in Td ty (sig_sorts (ts_sig (sch_ts (inst_sch I))))) Hmem) as H3.
        rewrite Hm in H3. discriminate H3.
Qed.

(* ------------------------------------------------------------------ *)
(* Equations: check_inst_eq and first_bad_inst_eq.                     *)
(* ------------------------------------------------------------------ *)

(* No complaint on one equation: both sides have a sort and the sorts
   are the same; then the equation is well formed. *)
Lemma ic_cie_none_wf {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (e : inst_eq V Ty Sym Fk Att Gen Sk Obj) :
  check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e = None ->
  ic_eq_wf java_tys obj_test I e.
Proof.
  unfold check_inst_eq, ic_eq_wf.
  destruct (ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_lhs e))
    as [sl|wl rl] eqn:Hl.
  - destruct (ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_rhs e))
      as [sr|wr rr] eqn:Hr.
    + destruct (sort_eqb Td Ed sl sr) eqn:Hs.
      * intro H. pose proof (sort_eqb_true _ _ Td Ed sl sr Hs) as Esr.
        subst sr. exists sl. split.
        -- exact (proj1 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
             (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_lhs e) sl) Hl).
        -- exact (proj1 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
             (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_rhs e) sl) Hr).
      * intro H. simpl in H. discriminate H.
    + intro H. simpl in H. discriminate H.
  - intro H. simpl in H. discriminate H.
Qed.

(* The converse: a well-formed equation gives no complaint. *)
Lemma ic_cie_wf_none {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (e : inst_eq V Ty Sym Fk Att Gen Sk Obj) :
  ic_eq_wf java_tys obj_test I e ->
  check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e = None.
Proof.
  unfold ic_eq_wf. intros [s [Hl Hr]].
  assert (Tl : ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_lhs e) = type_ok s)
    by exact (proj2 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
      (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_lhs e) s) Hl).
  assert (Tr : ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_rhs e) = type_ok s)
    by exact (proj2 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
      (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_rhs e) s) Hr).
  unfold check_inst_eq. rewrite Tl. rewrite Tr.
  rewrite (sort_eqb_refl _ _ Td Ed). reflexivity.
Qed.

(* A complaint on one equation is true of the presentation. *)
Lemma ic_cie_err {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (e : inst_eq V Ty Sym Fk Att Gen Sk Obj)
  (err : inst_error V Ty En Sym Fk Att Gen Sk Obj Cls) :
  In e (inst_eqs I) ->
  check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e = Some err ->
  inst_error_holds java_tys obj_test I err.
Proof.
  intro Hin. unfold check_inst_eq.
  destruct (ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_lhs e))
    as [sl|wl rl] eqn:Hl.
  - destruct (ic_type java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (ieq_rhs e))
      as [sr|wr rr] eqn:Hr.
    + destruct (sort_eqb Td Ed sl sr) eqn:Hs.
      * intro H. simpl in H. discriminate H.
      * intro H. simpl in H. injection H as Heq. rewrite <- Heq.
        unfold inst_error_holds; simpl. split; [exact Hin | ].
        split; [exact (proj1 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
          (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_lhs e) sl) Hl) | ].
        split; [exact (proj1 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ obj_test
          (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_rhs e) sr) Hr) | ].
        intro Heq2. subst sr. rewrite (sort_eqb_refl _ _ Td Ed) in Hs.
        discriminate Hs.
    + intro H. simpl in H. injection H as Heq. rewrite <- Heq.
      unfold inst_error_holds; simpl. split; [exact Hin | ].
      exact (proj1 (term_type_first_fault_proof _ _ _ _ _ _ _ _ _ _ obj_test
        (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_rhs e) wr rr) Hr).
  - intro H. simpl in H. injection H as Heq. rewrite <- Heq.
    unfold inst_error_holds; simpl. split; [exact Hin | ].
    exact (proj1 (term_type_first_fault_proof _ _ _ _ _ _ _ _ _ _ obj_test
      (ic_decls java_tys I) [] [] Vd Td Ed Sd Fd Ad Gd Kd (ieq_lhs e) wl rl) Hl).
Qed.

(* first_bad_inst_eq: no complaint means every equation passes. *)
Lemma ic_fbie_none {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
  forall es,
    first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I es = None ->
    forall e, In e es -> check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e = None.
Proof.
  induction es as [|e0 es IH]; intros H e He.
  - simpl in He. contradiction.
  - simpl in H.
    destruct (check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e0) as [err|] eqn:Hc.
    + simpl in H. discriminate H.
    + destruct He as [<-|He].
      * exact Hc.
      * exact (IH H e He).
Qed.

Lemma ic_fbie_ok {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
  forall es,
    (forall e, In e es -> check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e = None) ->
    first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I es = None.
Proof.
  induction es as [|e0 es IH]; intro Hall.
  - reflexivity.
  - simpl. rewrite (Hall e0 (or_introl eq_refl)).
    exact (IH (fun e He => Hall e (or_intror He))).
Qed.

(* A complaint of the equation loop is true of the presentation. *)
Lemma ic_fbie_err {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : IcEq V) (Td : IcEq Ty) (Ed : IcEq En) (Sd : IcEq Sym) (Fd : IcEq Fk)
  (Ad : IcEq Att) (Gd : IcEq Gen) (Kd : IcEq Sk)
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
  forall es (err : inst_error V Ty En Sym Fk Att Gen Sk Obj Cls),
    (forall e, In e es -> In e (inst_eqs I)) ->
    first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I es = Some err ->
    inst_error_holds java_tys obj_test I err.
Proof.
  induction es as [|e0 es IH]; intros err Hsub H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (check_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e0) as [e1|] eqn:Hc.
    + simpl in H. injection H as Heq. rewrite <- Heq.
      exact (ic_cie_err java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e0 e1
        (Hsub e0 (or_introl eq_refl)) Hc).
    + exact (IH err (fun e He => Hsub e (or_intror He)) H).
Qed.

(* ------------------------------------------------------------------ *)
(* Ground terms: a term with a sort in the empty contexts has no       *)
(* variable.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma ic_existsb_false {A : Type} (f : A -> bool) (l : list A) :
  Forall (fun u => f u = false) l -> existsb (fun b => b) (map f l) = false.
Proof.
  intro H. induction H as [|x l Hx Hl IH]; simpl.
  - reflexivity.
  - rewrite Hx. simpl. exact IH.
Qed.

Lemma ic_args_ground {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (obj_test : Cls -> Obj -> obj_verdict) (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
  (args : list (term V Ty Sym Fk Att Gen Sk Obj)) (dom : list Ty) :
  Forall2 (fun u d => has_sort obj_test D [] [] u (s_ty d)) args dom ->
  Forall (fun u => forall s, has_sort obj_test D [] [] u s -> term_has_var u = false) args ->
  Forall (fun u => term_has_var u = false) args.
Proof.
  intro H2. induction H2 as [|u d args' dom' Hu H2 IH]; intro HF.
  - constructor.
  - inversion HF as [|x l Hp HF']; subst. constructor.
    + exact (Hp (s_ty d) Hu).
    + exact (IH HF').
Qed.

Lemma ic_ground_gen {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (obj_test : Cls -> Obj -> obj_verdict) (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
  (t : term V Ty Sym Fk Att Gen Sk Obj) :
  forall s, has_sort obj_test D [] [] t s -> term_has_var t = false.
Proof.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    (fun t => forall s, has_sort obj_test D [] [] t s -> term_has_var t = false)
    _ _ _ _ _ _ _ t).
  - (* variable: no sort in the empty contexts *)
    intros x s H. exfalso. inversion H; subst; eapply ic_maps_nil; eassumption.
  - (* typeside symbol: the arguments are ground by induction *)
    intros f args IH s H. inversion H; subst.
    change (existsb (fun b => b) (map term_has_var args) = false).
    apply ic_existsb_false.
    match goal with
    | Hf : Forall2 _ args _ |- _ => exact (ic_args_ground obj_test D args _ Hf IH)
    end.
  - (* attribute *)
    intros a arg IH s H. inversion H; subst.
    change (term_has_var arg = false).
    match goal with
    | Hh : has_sort _ _ [] [] arg _ |- _ => exact (IH _ Hh)
    end.
  - (* foreign key *)
    intros k arg IH s H. inversion H; subst.
    change (term_has_var arg = false).
    match goal with
    | Hh : has_sort _ _ [] [] arg _ |- _ => exact (IH _ Hh)
    end.
  - (* generator *)
    intros g s _. reflexivity.
  - (* labelled null *)
    intros k s _. reflexivity.
  - (* external value *)
    intros o ty s _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed presentations. *)
Lemma inst_check_correct_proof : inst_check_correct.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I.
  split.
  - intro H. unfold inst_check in H.
    destruct (@first_bad_gen V Ty En Sym Fk Att Gen Sk Obj Cls Ed Gd
                (sch_ens (inst_sch I)) [] (inst_gens I)) as [e1|] eqn:Eg.
    + try simpl in H. discriminate H.
    + destruct (@first_bad_sk V Ty En Sym Fk Att Gen Sk Obj Cls Td Kd
                  (sig_sorts (ts_sig (sch_ts (inst_sch I)))) [] (inst_sks I)) as [e2|] eqn:Es.
      * try simpl in H. discriminate H.
      * destruct (first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I))
          as [e3|] eqn:Ei.
        -- try simpl in H. discriminate H.
        -- destruct (ic_fbg_none Ed Gd (sch_ens (inst_sch I)) (inst_gens I) [] Eg ic_ka_nil)
             as [Hd Hk].
           destruct (ic_fbs_none Td Kd (sig_sorts (ts_sig (sch_ts (inst_sch I)))) (inst_sks I) []
                       Es ic_ka_nil) as [Hs Hks].
           unfold inst_wf.
           refine (conj Hk (conj Hks (conj Hd (conj Hs _)))).
           intros e He. exact (ic_cie_none_wf java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e
             (ic_fbie_none java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I) Ei e He)).
  - intro H. unfold inst_wf in H.
    destruct H as [Hg [Hk [Hd [Hs Hq]]]].
    assert (Eg : @first_bad_gen V Ty En Sym Fk Att Gen Sk Obj Cls Ed Gd
                   (sch_ens (inst_sch I)) [] (inst_gens I) = None)
      by exact (ic_fbg_ok Ed Gd (sch_ens (inst_sch I)) (inst_gens I) [] Hg Hd).
    assert (Es : @first_bad_sk V Ty En Sym Fk Att Gen Sk Obj Cls Td Kd
                   (sig_sorts (ts_sig (sch_ts (inst_sch I)))) [] (inst_sks I) = None)
      by exact (ic_fbs_ok Td Kd (sig_sorts (ts_sig (sch_ts (inst_sch I)))) (inst_sks I) []
                  Hk Hs).
    assert (Ei : first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I)
                   = None)
      by exact (ic_fbie_ok java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I)
                  (fun e He => ic_cie_wf_none java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I e
                                (Hq e He))).
    unfold inst_check. rewrite Eg. rewrite Es. rewrite Ei. reflexivity.
Qed.

(* A complaint from the check is true of the presentation. *)
Lemma inst_check_error_true_proof : inst_check_error_true.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I err H.
  unfold inst_check in H.
  destruct (@first_bad_gen V Ty En Sym Fk Att Gen Sk Obj Cls Ed Gd
              (sch_ens (inst_sch I)) [] (inst_gens I)) as [e1|] eqn:Eg.
  - try simpl in H. injection H as Heq. rewrite <- Heq.
    exact (ic_fbg_err java_tys obj_test Ed Gd I e1 (inst_gens I) []
      (ic_sub_nil (inst_gens I)) (fun g en Hp => Hp) Eg).
  - destruct (@first_bad_sk V Ty En Sym Fk Att Gen Sk Obj Cls Td Kd
                (sig_sorts (ts_sig (sch_ts (inst_sch I)))) [] (inst_sks I)) as [e2|] eqn:Es.
    + try simpl in H. injection H as Heq. rewrite <- Heq.
      exact (ic_fbs_err java_tys obj_test Td Kd I e2 (inst_sks I) []
        (ic_sub_nil (inst_sks I)) (fun k ty Hp => Hp) Es).
    + destruct (first_bad_inst_eq java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I))
        as [e3|] eqn:Ei.
      * try simpl in H. injection H as Heq. rewrite <- Heq.
        exact (ic_fbie_err java_tys obj_test Vd Td Ed Sd Fd Ad Gd Kd I (inst_eqs I) e3
          (fun e He => He) Ei).
      * try simpl in H. discriminate H.
Qed.

(* In a well-formed presentation the two sides of each equation have one
   sort, and only one. *)
Lemma inst_wf_eq_sort_unique_proof : inst_wf_eq_sort_unique.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test I e Hwf He.
  unfold inst_wf in Hwf. destruct Hwf as [_ [_ [_ [_ Hq]]]].
  pose proof (Hq e He) as Hew. unfold ic_eq_wf in Hew.
  destruct Hew as [s [Hl Hr]].
  exists s. split; [exact Hl | split; [exact Hr |]].
  intros s' [H | H]; unfold ic_has_sort in *.
  - exact (has_sort_unique_proof _ _ _ _ _ _ _ _ _ _ obj_test _ _ _ _ _ _ H Hl).
  - exact (has_sort_unique_proof _ _ _ _ _ _ _ _ _ _ obj_test _ _ _ _ _ _ H Hr).
Qed.

(* A term with a sort in the empty contexts holds no variable. *)
Lemma ic_has_sort_ground_proof : ic_has_sort_ground.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test I t s H.
  unfold ic_has_sort in H.
  exact (ic_ground_gen obj_test (ic_decls java_tys I) t s H).
Qed.

Print Assumptions inst_check_correct_proof.
Print Assumptions inst_check_error_true_proof.
Print Assumptions inst_wf_eq_sort_unique_proof.
Print Assumptions ic_has_sort_ground_proof.
