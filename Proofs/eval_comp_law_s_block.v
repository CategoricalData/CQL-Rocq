(* Step ecl_s_block of eval_comp_law (block layer).
   A finished ev_block keeps exactly the full tuples whose WHERE holds. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Import Proofs.eval_comp_law_loop Proofs.eval_comp_law_iface.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Lemma blk_map_fst_combine {A B : Type} (l : list A) :
  forall (l' : list B), length l = length l' -> map fst (combine l l') = l.
Proof.
  induction l as [|a l IH]; intros [|b l'] H; try (cbn in H; discriminate H).
  - reflexivity.
  - cbn in H |- *. injection H as H. rewrite (IH l' H). reflexivity.
Qed.

Section Blk.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec  : forall x y : V,   {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}).
  Context (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation qtm := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation ok := E.ev_ok.
  Local Abbreviation TR :=
    (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T).
  Local Abbreviation WH :=
    (E.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q).
  Local Abbreviation CELL :=
    (E.ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation CELLROW :=
    (E.ev_cell_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).

  Lemma blk_mem_iff (x : V) (l : list V) :
    E.ev_mem V V_eq_dec x l = true <-> In x l.
  Proof.
    unfold E.ev_mem. rewrite existsb_exists. split.
    - intros (y & Hy & H). destruct (V_eq_dec x y) as [->|]; [exact Hy | discriminate].
    - intro H. exists x. split; [exact H|]. destruct (V_eq_dec x x); [reflexivity | contradiction].
  Qed.

  Lemma blk_t1_mono (r r' : row) (done done' : list V)
    (Hm : forall x, In x done -> In x done' /\
            assoc_lookup V_eq_dec x (er_cells r') = assoc_lookup V_eq_dec x (er_cells r)) :
    forall (t : qtm) u, TR r' done' t = ok (Some u) ->
      TR r done t = ok (Some u) \/ TR r done t = ok None.
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 V V Obj _ _ _ _ _ _ _ _).
    - intros x u H; cbn [E.ev_trans1] in H; discriminate H.
    - intros f args IH u H. cbn [E.ev_trans1] in H |- *.
      apply ecl_bind_inv in H as [os [Hgo Hk]].
      destruct os as [os|]; [|discriminate Hk].
      match goal with |- E.ev_bind ?G _ = _ \/ _ =>
        assert (Hg : G = ok (Some os) \/ G = ok None) end.
      { clear Hk. revert os Hgo. induction IH as [|a us Ha Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [left; exact Hgo|].
        apply ecl_bind_inv in Hgo as [oa [Ha1 Hrest]].
        destruct oa as [ua|]; [|discriminate Hrest].
        apply ecl_bind_inv in Hrest as [o' [Hgo2 Hk2]].
        destruct o' as [us'|]; [|discriminate Hk2].
        destruct (Ha _ Ha1) as [Hpa|Hpa]; rewrite Hpa; cbn [E.ev_bind];
          [|right; reflexivity].
        destruct (IHus _ Hgo2) as [Hq|Hq]; rewrite Hq; cbn [E.ev_bind];
          [left; exact Hk2 | right; reflexivity]. }
      destruct Hg as [Hg|Hg]; rewrite Hg; cbn [E.ev_bind];
        [left; exact Hk | right; reflexivity].
    - intros a arg IH u H. cbn [E.ev_trans1] in H |- *.
      apply ecl_bind_inv in H as [ou [Hu Hk]].
      destruct ou as [u0|]; [|discriminate Hk].
      destruct (IH _ Hu) as [Hp|Hp]; rewrite Hp; cbn [E.ev_bind];
        [left; exact Hk | right; reflexivity].
    - intros k arg IH u H. cbn [E.ev_trans1] in H |- *.
      apply ecl_bind_inv in H as [ou [Hu Hk]].
      destruct ou as [u0|]; [|discriminate Hk].
      destruct (IH _ Hu) as [Hp|Hp]; rewrite Hp; cbn [E.ev_bind];
        [left; exact Hk | right; reflexivity].
    - intros x u H. cbn [E.ev_trans1] in H |- *.
      destruct (E.ev_mem V V_eq_dec x done') eqn:Hd'; [|discriminate H].
      destruct (E.ev_mem V V_eq_dec x done) eqn:Hd; [|right; reflexivity].
      apply blk_mem_iff in Hd. destruct (Hm x Hd) as [_ Hl].
      assert (Hcr : CELLROW r' x = CELLROW r x).
      { unfold E.ev_cell_row, E.ev_cell. rewrite Hl. reflexivity. }
      rewrite Hcr in H. left. exact H.
    - intros x u H. cbn [E.ev_trans1] in H |- *.
      destruct (E.ev_mem V V_eq_dec x done') eqn:Hd'; [|discriminate H].
      destruct (E.ev_mem V V_eq_dec x done) eqn:Hd; [|right; reflexivity].
      apply blk_mem_iff in Hd. destruct (Hm x Hd) as [_ Hl].
      assert (Hc : CELL r' x = CELL r x).
      { unfold E.ev_cell. rewrite Hl. reflexivity. }
      rewrite Hc in H. left. exact H.
    - intros o ty u H. cbn [E.ev_trans1] in H |- *. left. exact H.
  Qed.

  (* ev_where answering "true": every equation whose two sides read
     answers "equal". *)
  Lemma blk_where_true (r : row) (done : list V) (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj)) :
    WH r done eqs = ok true ->
    (forall eq, In eq eqs -> exists l r',
       TR r done (ieq_lhs eq) = ok (Some l) /\ TR r done (ieq_rhs eq) = ok (Some r')) ->
    forall eq l r', In eq eqs ->
      TR r done (ieq_lhs eq) = ok (Some l) -> TR r done (ieq_rhs eq) = ok (Some r') ->
      q [] l r' = d_equal.
  Proof.
    induction eqs as [|e0 es IH]; intros Hw Hall eq l r' Hin Hl Hr.
    - contradiction.
    - destruct (Hall e0 (or_introl eq_refl)) as (l0 & r0 & Hl0 & Hr0).
      cbn [E.ev_where] in Hw. rewrite Hl0 in Hw. cbn [E.ev_bind] in Hw.
      rewrite Hr0 in Hw. cbn [E.ev_bind] in Hw.
      destruct (q [] l0 r0) eqn:Hq; try discriminate Hw.
      destruct Hin as [<-|Hin].
      + rewrite Hl0 in Hl. rewrite Hr0 in Hr.
        injection Hl as <-. injection Hr as <-. exact Hq.
      + exact (IH Hw (fun e1 H1 => Hall e1 (or_intror H1)) eq l r' Hin Hl Hr).
  Qed.

  (* ev_where answering "false": some equation reads on both sides and
     the question says "not equal". *)
  Lemma blk_where_false (r : row) (done : list V) (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj)) :
    WH r done eqs = ok false ->
    exists eq l r', In eq eqs /\
      TR r done (ieq_lhs eq) = ok (Some l) /\ TR r done (ieq_rhs eq) = ok (Some r')
      /\ q [] l r' = d_not_equal.
  Proof.
    induction eqs as [|e0 es IH]; intro Hw.
    - cbn in Hw. discriminate Hw.
    - cbn [E.ev_where] in Hw.
      apply ecl_bind_inv in Hw as [ol [Hl Hw]].
      apply ecl_bind_inv in Hw as [orr [Hr Hw]].
      destruct ol as [l|]; [|discriminate Hw].
      destruct orr as [r'|]; [|discriminate Hw].
      destruct (q [] l r') eqn:Hq; try discriminate Hw.
      + destruct (IH Hw) as (eq & l1 & r1 & Hin & H1 & H2 & H3).
        exists eq, l1, r1. split; [right; exact Hin | auto].
      + exists e0, l, r'. repeat split; [left; reflexivity | exact Hl | exact Hr | exact Hq].
  Qed.

  (* A partial row never answers "false" when the full reading of every
     equation exists and is not "not equal". *)
  Lemma blk_partial_not_false (r r' : row) (done done' : list V)
    (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj))
    (Hm : forall x, In x done -> In x done' /\
            assoc_lookup V_eq_dec x (er_cells r') = assoc_lookup V_eq_dec x (er_cells r))
    (Hfull : forall eq, In eq eqs -> exists a1 a2,
       TR r' done' (ieq_lhs eq) = ok (Some a1) /\ TR r' done' (ieq_rhs eq) = ok (Some a2)
       /\ q [] a1 a2 <> d_not_equal) :
    WH r done eqs <> ok false.
  Proof.
    intro Hw. destruct (blk_where_false _ _ _ Hw) as (eq & l & r1 & Hin & H1 & H2 & H3).
    destruct (Hfull eq Hin) as (l0 & r0 & F1 & F2 & F3).
    destruct (blk_t1_mono r r' done done' Hm _ _ F1) as [P1|P1];
      rewrite H1 in P1; [|discriminate P1].
    destruct (blk_t1_mono r r' done done' Hm _ _ F2) as [P2|P2];
      rewrite H2 in P2; [|discriminate P2].
    injection P1 as <-. injection P2 as <-. exact (F3 H3).
  Qed.


  Local Abbreviation WHB :=
    (@ecl_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q b).
  Local Abbreviation PASS :=
    (@ecl_passes V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec T q b).
  Local Abbreviation INL :=
    (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)).

  Lemma blk_extend_tot (done : list V) (v : V) (en : En1) (tuples ts : list row) :
    E.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (v :: done) v en tuples = ok ts ->
    forall t x, In t tuples -> In x (sat_en En1_eq_dec T en) ->
      exists keep, WHB (ecl_push t v x) (v :: done) = ok keep.
  Proof.
    intros H t x Ht Hx. unfold E.ev_extend in H.
    apply ecl_bind_inv in H as [ls [Hls _]]. cbn beta in Hls.
    destruct (ecl_map_all _ _ _ Hls t Ht) as [l [Hf _]]. cbn beta in Hf.
    apply ecl_bind_inv in Hf as [ls2 [Hls2 _]].
    destruct (ecl_map_all _ _ _ Hls2 x Hx) as [l2 [Hf2 _]]. cbn beta in Hf2.
    apply ecl_bind_inv in Hf2 as [keep [Hw _]].
    exists keep. exact Hw.
  Qed.

  (* A row built on a row made of cells c. *)
  Lemma blk_ext_mk (e : En2) (vs : list V) :
    forall (xs : list nat) (c : list (V * eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)),
    length vs = length xs ->
    ecl_ext (mk_eval_row e c) vs xs
    = mk_eval_row e (rev (combine vs (map INL xs)) ++ c).
  Proof.
    induction vs as [|v vs IH]; intros xs c Hl; destruct xs as [|x xs];
      try (cbn in Hl; discriminate Hl).
    - reflexivity.
    - cbn [ecl_ext length] in *. injection Hl as Hl.
      unfold ecl_push at 1. cbn [er_en er_cells].
      rewrite (IH xs _ Hl). cbn [map combine rev].
      rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma blk_ext_cells (t : row) (vs : list V) (xs : list nat) :
    length vs = length xs ->
    er_cells (ecl_ext t vs xs) = rev (combine vs (map INL xs)) ++ er_cells t.
  Proof.
    intro Hl. destruct t as [e0 c0]. rewrite (blk_ext_mk e0 vs xs c0 Hl). reflexivity.
  Qed.

  Lemma blk_lookup_app {X : Type} (c d : list (V * X)) (x : V) :
    ~ In x (map fst c) ->
    assoc_lookup V_eq_dec x (c ++ d) = assoc_lookup V_eq_dec x d.
  Proof.
    induction c as [|[k y] c IH]; intro H; [reflexivity|].
    cbn in H |- *. destruct (V_eq_dec x k) as [->|Hne].
    - exfalso. apply H. left. reflexivity.
    - apply IH. intro H'. apply H. right. exact H'.
  Qed.

  (* Stage monotonicity: cells of the stage row survive in the full row. *)
  Lemma blk_stage_mono (t : row) (done vs : list V) (xs : list nat) :
    length vs = length xs ->
    (forall y, In y done -> In y (map fst (er_cells t))) ->
    (forall v, In v vs -> ~ In v (map fst (er_cells t))) ->
    forall y, In y done -> In y (rev vs ++ done) /\
      assoc_lookup V_eq_dec y (er_cells (ecl_ext t vs xs))
      = assoc_lookup V_eq_dec y (er_cells t).
  Proof.
    intros Hl H1 H2 y Hy. split; [apply in_or_app; right; exact Hy|].
    rewrite (blk_ext_cells t vs xs Hl). apply blk_lookup_app.
    rewrite map_rev, blk_map_fst_combine by (rewrite length_map; exact Hl).
    intro Hin. apply in_rev in Hin. exact (H2 y Hin (H1 y Hy)).
  Qed.

  Lemma blk_passes_fit (plan : list (V * En1)) :
    forall t xs done,
    PASS t plan xs done ->
    Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) plan xs.
  Proof.
    induction plan as [|[v en] plan IH]; intros t xs done H;
      destruct xs as [|x xs]; try (cbn in H; contradiction).
    - constructor.
    - cbn in H. destruct H as (Hx & _ & Hp). constructor; [exact Hx | exact (IH _ _ _ Hp)].
  Qed.

  Lemma blk_passes_final0 (plan : list (V * En1)) :
    forall t xs done,
    PASS t plan xs done ->
    WHB t done = ok true ->
    WHB (ecl_ext t (map fst plan) xs)
      (rev (map fst plan) ++ done) = ok true.
  Proof.
    induction plan as [|[v en] plan IH]; intros t xs done H Hw;
      destruct xs as [|x xs]; try (cbn in H; contradiction).
    - exact Hw.
    - cbn in H. destruct H as (Hx & Hw' & Hp).
      cbn [map fst rev ecl_ext]. rewrite <- app_assoc. cbn [app].
      exact (IH _ _ _ Hp Hw').
  Qed.

  Lemma blk_passes_final (plan : list (V * En1)) (t : row) (xs : list nat) (done : list V) :
    plan <> [] ->
    PASS t plan xs done ->
    WHB (ecl_ext t (map fst plan) xs)
      (rev (map fst plan) ++ done) = ok true.
  Proof.
    intros Hne H. destruct plan as [|[v en] plan]; [contradiction|].
    destruct xs as [|x xs]; [cbn in H; contradiction|].
    cbn in H. destruct H as (Hx & Hw & Hp).
    pose proof (blk_passes_final0 plan _ _ _ Hp Hw) as F.
    cbn [map fst rev ecl_ext]. rewrite <- app_assoc. cbn [app]. exact F.
  Qed.

  Lemma blk_back (plan : list (V * En1)) :
    forall (done : list V) (tuples rows : list row) (t : row) (xs : list nat)
           (R : row) (D : list V),
    E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (ecl_ent_plan plan) done tuples = ok rows ->
    In t tuples ->
    Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) plan xs ->
    (forall y, In y done -> In y (map fst (er_cells t))) ->
    NoDup (map fst plan) ->
    (forall v, In v (map fst plan) -> ~ In v (map fst (er_cells t))) ->
    R = ecl_ext t (map fst plan) xs ->
    D = rev (map fst plan) ++ done ->
    (forall eq, In eq (qb_where b) -> exists a1 a2,
       TR R D (ieq_lhs eq) = ok (Some a1) /\ TR R D (ieq_rhs eq) = ok (Some a2)
       /\ q [] a1 a2 <> d_not_equal) ->
    PASS t plan xs done.
  Proof.
    induction plan as [|[v en] plan IH];
      intros done tuples rows t xs R D Hloop Ht Hf Hi1 Hnd Hdis HR HD Hfull.
    - inversion Hf. exact I.
    - destruct xs as [|x xs']; [inversion Hf|].
      inversion Hf as [|p0 x0 l0 xs0 Hx Hf2].
      cbn [ecl_ent_plan map E.ev_loop fst snd] in Hloop.
      apply ecl_bind_inv in Hloop as [ts [Hts Hloop]]. cbn beta in Hloop.
      cbn [snd] in Hx.
      destruct (blk_extend_tot _ _ _ _ _ Hts t x Ht Hx) as [keep Hk].
      inversion Hnd as [|v0 l1 Hnotin Hnd2].
      assert (Hlen : length (map fst plan) = length xs')
        by (rewrite length_map; exact (Forall2_length Hf2)).
      assert (Hkeep : keep = true).
      { destruct keep; [reflexivity|]. exfalso.
        refine (blk_partial_not_false (ecl_push t v x) R (v :: done) D
                  (qb_where b) _ Hfull Hk).
        subst R D. cbn [map fst rev ecl_ext] in *.
        intros y Hy.
        assert (Hh : forall y0, In y0 (v :: done) ->
                  In y0 (rev (map fst plan) ++ v :: done) /\
                  assoc_lookup V_eq_dec y0
                    (er_cells (ecl_ext (ecl_push t v x) (map fst plan) xs'))
                  = assoc_lookup V_eq_dec y0 (er_cells (ecl_push t v x))).
        { refine (blk_stage_mono _ _ _ _ Hlen _ _).
          - intros y0 [<-|Hy0]; cbn [ecl_push er_cells map fst].
            + left. reflexivity.
            + right. exact (Hi1 y0 Hy0).
          - intros v1 Hv1. cbn [ecl_push er_cells map fst].
            intros [<-|Hin]; [exact (Hnotin Hv1)|].
            exact (Hdis v1 (or_intror Hv1) Hin). }
        destruct (Hh y Hy) as [Ha Hb]. split; [|exact Hb].
        rewrite <- app_assoc. cbn [app]. exact Ha. }
      subst keep.
      cbn [ecl_passes]. split; [exact Hx|]. split; [exact Hk|].
      refine (IH (v :: done) ts rows (ecl_push t v x) xs' R D Hloop _ Hf2 _ Hnd2 _ _ _ Hfull).
      + apply (proj2 (extend_char V_eq_dec En1_eq_dec T q b _ _ _ _ _ Hts (ecl_push t v x))).
        exists t, x. exact (conj Ht (conj Hx (conj Hk eq_refl))).
      + intros y [<-|Hy]; cbn [ecl_push er_cells map fst].
        * left. reflexivity.
        * right. exact (Hi1 y Hy).
      + intros v1 Hv1. cbn [ecl_push er_cells map fst].
        intros [<-|Hin]; [exact (Hnotin Hv1)|].
        exact (Hdis v1 (or_intror Hv1) Hin).
      + subst R. reflexivity.
      + subst D. cbn [map fst rev]. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma blk_ent_fst (plan : list (V * En1)) :
    map fst (ecl_ent_plan plan : list (V * (En1 + Ty))) = map fst plan.
  Proof. unfold ecl_ent_plan. rewrite map_map. reflexivity. Qed.

  Lemma blk_F2 (plan : list (V * En1)) :
    forall xs : list nat,
    Forall2 (fun (p : V * (En1 + Ty)) (x : nat) =>
               exists en, snd p = inl en /\ In x (sat_en En1_eq_dec T en))
            (ecl_ent_plan plan) xs
    <-> Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) plan xs.
  Proof.
    induction plan as [|[v en] plan IH]; intros xs; destruct xs as [|x xs];
      split; intro H; try (inversion H; fail).
    - constructor.
    - constructor.
    - inversion H as [|a0 b0 c0 d0 Hx Hr]. constructor.
      + destruct Hx as (en0 & E1 & Hin). cbn in E1. injection E1 as <-. exact Hin.
      + exact (proj1 (IH xs) Hr).
    - inversion H as [|a0 b0 c0 d0 Hx Hr]. constructor.
      + exists en. split; [reflexivity | exact Hx].
      + exact (proj2 (IH xs) Hr).
  Qed.

  Lemma blk_fits_iff (e : En2) (plan : list (V * En1)) (r : row) :
    ecl_fits En1_eq_dec T (ecl_ent_plan plan : list (V * (En1 + Ty))) e r <->
    exists xs, Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) plan xs
      /\ r = ecl_ext (mk_eval_row e []) (map fst plan) xs.
  Proof.
    unfold ecl_fits. split.
    - intros (xs & HF & Hr). exists xs.
      rewrite blk_F2 in HF. split; [exact HF|].
      assert (Hl : length (map fst plan) = length xs)
        by (rewrite length_map; exact (Forall2_length HF)).
      rewrite (blk_ext_mk e (map fst plan) xs [] Hl), app_nil_r.
      rewrite blk_ent_fst in Hr. exact Hr.
    - intros (xs & HF & Hr). exists xs.
      rewrite blk_F2. split; [exact HF|].
      assert (Hl : length (map fst plan) = length xs)
        by (rewrite length_map; exact (Forall2_length HF)).
      rewrite (blk_ext_mk e (map fst plan) xs [] Hl), app_nil_r in Hr.
      rewrite blk_ent_fst. exact Hr.
  Qed.

End Blk.

Lemma blk_plan_of {V Ty En1 : Type} (l : list (V * (En1 + Ty))) :
  qb_sks_of l = [] -> exists plan : list (V * En1), l = ecl_ent_plan plan.
Proof.
  induction l as [|[v [en|ty]] l IH]; intro H.
  - exists []. reflexivity.
  - cbn in H. destruct (IH H) as [plan ->]. exists ((v, en) :: plan). reflexivity.
  - cbn in H. discriminate H.
Qed.

Theorem ecl_s_block_proof : ecl_s_block.
Proof.
  unfold ecl_s_block.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec T q e b
    vs rs P Hblk Hnd H r.
  unfold E.ev_block, E.ev_first_type_var in Hblk.
  destruct (qb_sks_of (qb_from b)) as [|[x ty] l] eqn:Hsk; [|cbn in Hblk; discriminate Hblk].
  destruct (blk_plan_of _ Hsk) as [plan Hpl].
  apply ecl_bind_inv in Hblk as [rs0 [Hloop Hrs]]. cbn beta in Hrs.
  injection Hrs as Hvs Hrs0. subst rs0.
  rewrite Hpl in Hloop, H, Hnd |- *.
  rewrite blk_ent_fst in Hnd.
  pose proof (loop_char V_eq_dec En1_eq_dec T q b plan [] [mk_eval_row e []] rs Hloop r) as LC.
  destruct plan as [|p plan'].
  - (* empty FROM *)
    split.
    + intro Hin. apply (proj1 LC) in Hin as (t & xs & Ht & Hp & Hr).
      destruct xs; [|contradiction]. destruct Ht as [<-|[]].
      split; [|left; reflexivity].
      apply (proj2 (blk_fits_iff En1_eq_dec T e [] r)).
      exists []. split; [constructor | exact Hr].
    + intros [Hfit _]. apply (proj1 (blk_fits_iff En1_eq_dec T e [] r)) in Hfit
        as (xs & HF & Hr).
      inversion HF. subst xs. apply (proj2 LC).
      exists (mk_eval_row e []), []. split; [left; reflexivity|]. split; [exact I | exact Hr].
  - (* nonempty FROM *)
    assert (Hne : (ecl_ent_plan (p :: plan') : list (V * (En1 + Ty))) <> []) by discriminate.
    pose proof (H Hne) as H'. clear H.
    split.
    + intro Hin. apply (proj1 LC) in Hin as (t & xs & Ht & Hp & Hr).
      destruct Ht as [<-|[]].
      assert (Hfit : ecl_fits En1_eq_dec T (ecl_ent_plan (p :: plan') : list (V * (En1 + Ty))) e r).
      { apply (proj2 (blk_fits_iff En1_eq_dec T e (p :: plan') r)).
        exists xs. split; [exact (blk_passes_fit V_eq_dec En1_eq_dec T q b _ _ _ _ Hp) | exact Hr]. }
      split; [exact Hfit|]. right.
      pose proof (H' r Hfit) as HP'.
      pose proof (blk_passes_final V_eq_dec En1_eq_dec T q b (p :: plan') _ xs [] ltac:(discriminate) Hp) as Hfin.
      rewrite <- Hr, app_nil_r in Hfin.
      unfold ecl_eqs_hold in HP' |- *. rewrite blk_ent_fst in HP' |- *.
      assert (Hall : forall eq, In eq (qb_where b) -> exists l r',
        E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
          (rev (map fst (p :: plan'))) (ieq_lhs eq) = E.ev_ok (Some l) /\
        E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
          (rev (map fst (p :: plan'))) (ieq_rhs eq) = E.ev_ok (Some r')).
      { intros eq Hin. destruct (HP' eq Hin) as (l & r' & h1 & h2 & _).
        exists l, r'. split; assumption. }
      intros eq Hin. destruct (HP' eq Hin) as (l & r' & h1 & h2 & hP1 & hP2).
      exists l, r'. split; [exact h1|]. split; [exact h2|].
      apply hP1. exact (blk_where_true V_eq_dec T q r _ (qb_where b) Hfin Hall eq l r' Hin h1 h2).
    + intros [Hfit Hor]. destruct Hor as [Hc|Hh]; [discriminate Hc|].
      pose proof (H' r Hfit) as HP'.
      apply (proj1 (blk_fits_iff En1_eq_dec T e (p :: plan') r)) in Hfit
        as (xs & HF & Hr).
      apply (proj2 LC). exists (mk_eval_row e []), xs.
      split; [left; reflexivity|]. split; [|exact Hr].
      unfold ecl_eqs_hold in HP', Hh. rewrite blk_ent_fst in HP'. rewrite blk_ent_fst in Hh.
      assert (Hfull : forall eq, In eq (qb_where b) -> exists a1 a2,
        E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
          (rev (map fst (p :: plan'))) (ieq_lhs eq) = E.ev_ok (Some a1) /\
        E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
          (rev (map fst (p :: plan'))) (ieq_rhs eq) = E.ev_ok (Some a2) /\
        q [] a1 a2 <> d_not_equal).
      { intros eq Hin.
        destruct (Hh eq Hin) as (l & r' & h1 & h2 & hP).
        destruct (HP' eq Hin) as (l0 & r0 & h1' & h2' & _ & hnn).
        rewrite h1 in h1'. injection h1' as <-. rewrite h2 in h2'. injection h2' as <-.
        exists l, r'. split; [exact h1|]. split; [exact h2|]. exact (hnn hP). }
      refine (blk_back V_eq_dec En1_eq_dec T q b (p :: plan') [] [mk_eval_row e []] rs
                (mk_eval_row e []) xs r (rev (map fst (p :: plan')) ++ []) Hloop
                (or_introl eq_refl) HF _ Hnd _ Hr eq_refl _).
      * intros y Hy. contradiction.
      * intros v Hv Hin. exact Hin.
      * rewrite app_nil_r. exact Hfull.
Qed.

Print Assumptions ecl_s_block_proof.
