(* Proofs for piece base-diverge-guard. Statements: Spec/base_diverge_guard.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas (section DagP: the search and the path facts; section Ct:
   the check) sit above the proofs. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_diverge_guard.

(* ------------------------------------------------------------------ *)
(* Paths and the search in CQL's DAG.                                  *)
(* ------------------------------------------------------------------ *)

Section DagP.

  Context {En : Type}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.

  Lemma dg_en_mem_iff (x : En) (l : list En) :
    en_mem En_eq_dec x l = true <-> In x l.
  Proof.
    induction l as [|y l IH]; simpl.
    - split; [discriminate | contradiction].
    - destruct (En_eq_dec x y) as [e|n]; simpl.
      + split; [intros _; left; symmetry; exact e | intros _; reflexivity].
      + rewrite IH. split.
        * intros H. right. exact H.
        * intros [H|H]; [exfalso; apply n; symmetry; exact H | exact H].
  Qed.

  Lemma dg_dag_succs_iff (g : dag En) (x y : En) :
    In y (dag_succs En_eq_dec g x) <-> In (x, y) g.
  Proof.
    unfold dag_succs. rewrite in_map_iff. split.
    - intros [[a b] [Hb Hin]]. rewrite filter_In in Hin.
      destruct Hin as [Hin Hf]. simpl in Hb, Hf.
      destruct (En_eq_dec a x) as [Ea|Ena]; [|discriminate].
      rewrite <- Hb, <- Ea. exact Hin.
    - intros H. exists (x, y). split; [reflexivity|].
      rewrite filter_In. split; [exact H|].
      simpl. destruct (En_eq_dec x x) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
  Qed.

  Lemma dg_nv_in (l : list En) : forall seen z,
    In z (new_vertices En_eq_dec seen l) -> In z l /\ ~ In z seen.
  Proof.
    induction l as [|x l IH]; intros seen z H; simpl in H.
    - contradiction.
    - destruct (en_mem En_eq_dec x seen) eqn:E.
      + apply IH in H as [H1 H2]. split; [right; exact H1 | exact H2].
      + destruct H as [H|H].
        * subst z. split; [left; reflexivity |].
          intro Hs. apply dg_en_mem_iff in Hs. congruence.
        * apply IH in H as [H1 H2]. split; [right; exact H1 |].
          intro Hs. apply H2. right. exact Hs.
  Qed.

  Lemma dg_nv_nodup (l : list En) : forall seen,
    NoDup (new_vertices En_eq_dec seen l).
  Proof.
    induction l as [|x l IH]; intros seen; simpl.
    - constructor.
    - destruct (en_mem En_eq_dec x seen) eqn:E.
      + apply IH.
      + constructor.
        * intro H. apply dg_nv_in in H as [_ H2]. apply H2. left. reflexivity.
        * apply IH.
  Qed.

  Lemma dg_nv_cover (l : list En) : forall seen z,
    In z l -> In z seen \/ In z (new_vertices En_eq_dec seen l).
  Proof.
    induction l as [|x l IH]; intros seen z Hz; simpl.
    - contradiction.
    - destruct (en_mem En_eq_dec x seen) eqn:E.
      + destruct Hz as [Hz|Hz].
        * subst z. left. apply dg_en_mem_iff. exact E.
        * apply IH. exact Hz.
      + destruct Hz as [Hz|Hz].
        * subst z. right. left. reflexivity.
        * destruct (IH (x :: seen) z Hz) as [[H|H]|H].
          -- subst z. right. left. reflexivity.
          -- left. exact H.
          -- right. right. exact H.
  Qed.

  (* Paths. *)

  Lemma dg_snoc (g : dag En) (a x : En) :
    dag_path g a x -> forall y, In (x, y) g -> dag_path g a y.
  Proof.
    intros H. induction H as [a | a b c Hab Hbc IH]; intros y Hy.
    - exact (dp_step a y y Hy (dp_refl y)).
    - exact (dp_step a b y Hab (IH y Hy)).
  Qed.

  Lemma dg_trans (g : dag En) (a b d : En) :
    dag_path g a b -> dag_path g b d -> dag_path g a d.
  Proof.
    intros H. induction H as [a | a x b Hax Hxb IH]; intros H2.
    - exact H2.
    - exact (dp_step a x d Hax (IH H2)).
  Qed.

  Lemma dg_mono (g1 g2 : dag En) :
    (forall e, In e g1 -> In e g2) ->
    forall a b, dag_path g1 a b -> dag_path g2 a b.
  Proof.
    intros Hm a b H. induction H as [a | a x b Hax Hxb IH].
    - apply dp_refl.
    - exact (dp_step a x b (Hm _ Hax) IH).
  Qed.

  Lemma dg_swap (E : list (En * En)) (a b : En) :
    dag_path E a b -> dag_path (map (fun e => (snd e, fst e)) E) b a.
  Proof.
    intros H. induction H as [a | a x b Hax Hxb IH].
    - apply dp_refl.
    - exact (dg_snoc (map (fun e => (snd e, fst e)) E) b x IH a
               (in_map (fun e => (snd e, fst e)) E (a, x) Hax)).
  Qed.

  Lemma dg_swap_swap (E : list (En * En)) :
    map (fun e => (snd e, fst e)) (map (fun e => (snd e, fst e)) E) = E.
  Proof.
    induction E as [|[a b] E IH]; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  Qed.

  Lemma dg_unswap (E : list (En * En)) (a b : En) :
    dag_path (map (fun e => (snd e, fst e)) E) a b -> dag_path E b a.
  Proof.
    intro H. pose proof (dg_swap _ _ _ H) as H'.
    rewrite dg_swap_swap in H'. exact H'.
  Qed.

  Lemma dg_path_new_edge (g : dag En) (t s x y : En) :
    dag_path ((t, s) :: g) x y ->
    dag_path g x y \/ (dag_path g x t /\ dag_path g s y).
  Proof.
    intros H. induction H as [a | a c d Hac Hcd IH].
    - left. apply dp_refl.
    - destruct Hac as [Heq|Hin].
      + injection Heq as Ha Hc. subst a c.
        right. split; [apply dp_refl |].
        destruct IH as [I|[_ I]]; exact I.
      + destruct IH as [I|[I1 I2]].
        * left. exact (dp_step a c d Hin I).
        * right. split; [exact (dp_step a c t Hin I1) | exact I2].
  Qed.

  (* The DAG: acyclic graphs. *)

  Definition dg_acyc (G : dag En) : Prop :=
    forall x y, In (x, y) G -> ~ dag_path G y x.

  Lemma dg_acyc_nil : dg_acyc [].
  Proof.
    intros x y H. contradiction.
  Qed.

  Lemma dg_acyc_ext (G1 G2 : dag En) :
    (forall e, In e G1 <-> In e G2) -> dg_acyc G1 -> dg_acyc G2.
  Proof.
    intros Hiff Hac x y Hxy P.
    exact (Hac x y (proj2 (Hiff (x, y)) Hxy)
             (dg_mono G2 G1 (fun e He => proj2 (Hiff e) He) y x P)).
  Qed.

  Lemma dg_acyc_new (g : dag En) (t s : En) :
    dg_acyc g -> ~ dag_path g s t -> dg_acyc ((t, s) :: g).
  Proof.
    intros Hac Hn x y Hxy.
    simpl in Hxy. destruct Hxy as [Heq|Hin].
    - injection Heq as Hx Hy. subst x y.
      intro P. apply dg_path_new_edge in P.
      destruct P as [P|[P1 _]]; [exact (Hn P) | exact (Hn P1)].
    - intro P. apply dg_path_new_edge in P.
      destruct P as [P|[P1 P2]].
      + exact (Hac x y Hin P).
      + apply Hn. exact (dg_trans g s x t P2 (dg_trans g x y t
                    (dp_step x y y Hin (dp_refl y)) P1)).
  Qed.

  (* Reachability search. *)

  Lemma dg_reach_incl (n : nat) (g : dag En) : forall seen F x,
    In x seen -> In x (dag_reach En_eq_dec n g seen F).
  Proof.
    induction n as [|n IH]; intros seen F x Hx; simpl.
    - exact Hx.
    - destruct (new_vertices En_eq_dec seen (flat_map (dag_succs En_eq_dec g) F))
        as [|x0 l0].
      + exact Hx.
      + apply IH. apply in_or_app. left. exact Hx.
  Qed.

  Lemma dg_reach_sound (n : nat) (g : dag En) (a : En) : forall seen F,
    (forall x, In x seen -> dag_path g a x) ->
    (forall x, In x F -> In x seen) ->
    forall y, In y (dag_reach En_eq_dec n g seen F) -> dag_path g a y.
  Proof.
    induction n as [|n IH]; intros seen F Hs HF y; simpl.
    - intro Hy. apply Hs. exact Hy.
    - destruct (new_vertices En_eq_dec seen (flat_map (dag_succs En_eq_dec g) F))
        as [|x0 l0] eqn:Hn.
      + intro Hy. apply Hs. exact Hy.
      + intro Hy.
        assert (Hs' : forall x, In x (seen ++ x0 :: l0) -> dag_path g a x).
        { intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx].
          - apply Hs. exact Hx.
          - assert (Hnx : In x (new_vertices En_eq_dec seen
                                  (flat_map (dag_succs En_eq_dec g) F))).
            { rewrite Hn. exact Hx. }
            apply dg_nv_in in Hnx as [Hf _].
            apply in_flat_map in Hf as [f [HfF Hfx]].
            apply dg_dag_succs_iff in Hfx.
            exact (dg_snoc g a f (Hs f (HF f HfF)) x Hfx). }
        assert (HF' : forall x, In x (x0 :: l0) -> In x (seen ++ x0 :: l0)).
        { intros x Hx. apply in_or_app. right. exact Hx. }
        exact (IH (seen ++ x0 :: l0) (x0 :: l0) Hs' HF' y Hy).
  Qed.

  Lemma dg_reach_closed (g : dag En) (V : list En)
    (HV : forall x y, In (x, y) g -> In y V) (n : nat) : forall seen F,
    NoDup seen ->
    (forall z, In z F -> In z seen) ->
    (forall z, In z seen -> In z V) ->
    (forall x y, In x seen -> ~ In x F -> In (x, y) g -> In y seen) ->
    length V <= length seen + n ->
    forall x y, In x (dag_reach En_eq_dec n g seen F) -> In (x, y) g ->
      In y (dag_reach En_eq_dec n g seen F).
  Proof.
    induction n as [|n IH]; intros seen F Hnd HF HsV Hexp Hlen; simpl.
    - intros x y Hx Hxy.
      destruct (in_dec En_eq_dec y seen) as [H|H]; [exact H|].
      exfalso.
      assert (Hy : In y V) by (exact (HV x y Hxy)).
      assert (Hincl : incl (y :: seen) V).
      { intros z [Hz|Hz]; [subst z; exact Hy | exact (HsV z Hz)]. }
      pose proof (NoDup_incl_length (NoDup_cons y H Hnd) Hincl) as Hl.
      simpl in Hl. lia.
    - destruct (new_vertices En_eq_dec seen (flat_map (dag_succs En_eq_dec g) F))
        as [|x0 l0] eqn:Hn.
      + intros x y Hx Hxy.
        destruct (in_dec En_eq_dec x F) as [HxF|HxF].
        * assert (Hf : In y (flat_map (dag_succs En_eq_dec g) F)).
          { apply in_flat_map. exists x. split; [exact HxF |].
            apply dg_dag_succs_iff. exact Hxy. }
          destruct (dg_nv_cover _ seen y Hf) as [H|H]; [exact H |].
          rewrite Hn in H. contradiction.
        * exact (Hexp x y Hx HxF Hxy).
      + assert (Hnx : forall z, In z (x0 :: l0) ->
                  In z (new_vertices En_eq_dec seen
                          (flat_map (dag_succs En_eq_dec g) F))).
        { intros z Hz. rewrite Hn. exact Hz. }
        assert (Hnx' : forall z, In z (x0 :: l0) ->
                  (exists f, In f F /\ In (f, z) g) /\ ~ In z seen).
        { intros z Hz. destruct (dg_nv_in _ _ _ (Hnx z Hz)) as [Hf Hs].
          apply in_flat_map in Hf as [f [Hf Hfz]].
          apply dg_dag_succs_iff in Hfz.
          split; [exists f; split; [exact Hf | exact Hfz] | exact Hs]. }
        apply (IH (seen ++ x0 :: l0) (x0 :: l0)).
        * apply NoDup_app.
          -- exact Hnd.
          -- pose proof (dg_nv_nodup (flat_map (dag_succs En_eq_dec g) F) seen) as Hnl.
             rewrite Hn in Hnl. exact Hnl.
          -- intros z Hz Hz'. destruct (Hnx' z Hz') as [_ Hs]. exact (Hs Hz).
        * intros z Hz. apply in_or_app. right. exact Hz.
        * intros z Hz. apply in_app_or in Hz as [Hz|Hz].
          -- exact (HsV z Hz).
          -- destruct (Hnx' z Hz) as [[f [_ Hfz]] _]. exact (HV f z Hfz).
        * intros u w Hu Hnu Huw.
          apply in_app_or in Hu as [Hu|Hu]; [| exfalso; apply Hnu; exact Hu].
          destruct (in_dec En_eq_dec u F) as [HuF|HuF].
          -- assert (Hf : In w (flat_map (dag_succs En_eq_dec g) F)).
             { apply in_flat_map. exists u. split; [exact HuF |].
               apply dg_dag_succs_iff. exact Huw. }
             destruct (dg_nv_cover _ seen w Hf) as [H|H].
             ++ apply in_or_app. left. exact H.
             ++ apply in_or_app. right. rewrite Hn in H. exact H.
          -- apply in_or_app. left. exact (Hexp u w Hu HuF Huw).
        * simpl in Hlen. rewrite length_app. simpl. lia.
  Qed.

  Lemma dg_has_path_iff (g : dag En) (a b : En) :
    dag_has_path En_eq_dec g a b = true <-> dag_path g a b.
  Proof.
    unfold dag_has_path. rewrite dg_en_mem_iff. split.
    - intro H.
      apply (dg_reach_sound (length g) g a [a] [a]).
      + intros x Hx. simpl in Hx. destruct Hx as [Hx|[]]. subst x. apply dp_refl.
      + intros x Hx. exact Hx.
      + exact H.
    - intro H.
      set (R := dag_reach En_eq_dec (length g) g [a] [a]).
      assert (Hnd : NoDup [a]).
      { constructor; [intro H0; contradiction | constructor]. }
      assert (HV : forall x y, In (x, y) g -> In y (a :: map snd g)).
      { intros x y Hxy. right. exact (in_map snd g (x, y) Hxy). }
      assert (HsV : forall z, In z [a] -> In z (a :: map snd g)).
      { intros z [Hz|[]]. subst z. left. reflexivity. }
      assert (Hexp : forall x y, In x [a] -> ~ In x [a] -> In (x, y) g -> In y [a]).
      { intros x y H1 H2 _. contradiction. }
      assert (Hlen : length (a :: map snd g) <= length [a] + length g).
      { simpl. rewrite length_map. lia. }
      assert (Hcl : forall x y, In x R -> In (x, y) g -> In y R).
      { exact (dg_reach_closed g (a :: map snd g) HV (length g) [a] [a]
                 Hnd (fun z Hz => Hz) HsV Hexp Hlen). }
      assert (Ha : In a R).
      { exact (dg_reach_incl (length g) g [a] [a] a (or_introl eq_refl)). }
      assert (Hp : forall c d, dag_path g c d -> In c R -> In d R).
      { intros c d Hp. induction Hp as [c | c e d Hce Hed IH]; intro HcR.
        - exact HcR.
        - apply IH. exact (Hcl c e HcR Hce). }
      exact (Hp a b H Ha).
  Qed.

  Lemma dg_add_some (g : dag En) (o t : En) (g' : dag En) :
    dag_add_edge En_eq_dec g o t = Some g' ->
    g' = (o, t) :: g /\ ~ dag_path g t o.
  Proof.
    unfold dag_add_edge. destruct (dag_has_path En_eq_dec g t o) eqn:H.
    - intro Hc. discriminate.
    - intro Hc. injection Hc as <-. split; [reflexivity |].
      intro P. pose proof (proj2 (dg_has_path_iff g t o) P) as Hq.
      rewrite H in Hq. discriminate.
  Qed.

  Lemma dg_add_none (g : dag En) (o t : En) :
    dag_add_edge En_eq_dec g o t = None -> dag_path g t o.
  Proof.
    unfold dag_add_edge. destruct (dag_has_path En_eq_dec g t o) eqn:H.
    - intros _. exact (proj1 (dg_has_path_iff g t o) H).
    - intro Hc. discriminate.
  Qed.

End DagP.

(* ------------------------------------------------------------------ *)
(* The foreign-key loop of checkTermination.                           *)
(* ------------------------------------------------------------------ *)

Section FkLoop.

  Context {En Fk : Type}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.

  (* A refusal: a path back in the DAG of the edges added so far and of
     the ones to come, from src to tgt for the foreign key that failed. *)
  Lemma dg_add_fail (L : list (Fk * (En * En))) : forall (g : dag En) (fk : Fk),
    add_fk_edges En_eq_dec g L = dv_may_diverge fk ->
    exists s t, In (fk, (s, t)) L /\
      dag_path (g ++ map (fun e => (snd e, fst e)) (map snd L)) s t.
  Proof.
    induction L as [|[fk0 [s0 t0]] L IH]; intros g fk H.
    - cbn [add_fk_edges] in H. discriminate.
    - change (match dag_add_edge En_eq_dec g t0 s0 with
              | None => dv_may_diverge fk0
              | Some g' => add_fk_edges En_eq_dec g' L
              end = dv_may_diverge fk) in H.
      destruct (dag_add_edge En_eq_dec g t0 s0) as [g'|] eqn:Hadd.
      + destruct (dg_add_some En_eq_dec g t0 s0 g' Hadd) as [Hg' _]. subst g'.
        destruct (IH _ fk H) as [s [t [Hin Hp]]].
        exists s, t. split; [right; exact Hin |].
        assert (Hm : forall e, In e (((t0, s0) :: g) ++ map (fun e => (snd e, fst e)) (map snd L)) ->
                  In e (g ++ map (fun e => (snd e, fst e)) (map snd ((fk0, (s0, t0)) :: L)))).
        { intros e He. simpl. apply in_app_or in He as [He|He]; apply in_or_app.
          - simpl in He. destruct He as [He|He].
            + subst e. right. left. reflexivity.
            + left. exact He.
          - right. right. exact He. }
        exact (dg_mono _ _ Hm s t Hp).
      + change (dv_may_diverge fk0 = dv_may_diverge fk) in H.
        injection H as <-.
        exists s0, t0. split; [left; reflexivity |].
        assert (Hm : forall e, In e g -> In e (g ++ map (fun e => (snd e, fst e)) (map snd ((fk0, (s0, t0)) :: L)))).
        { intros e He. apply in_or_app. left. exact He. }
        exact (dg_mono _ _ Hm s0 t0 (dg_add_none En_eq_dec g t0 s0 Hadd)).
  Qed.

End FkLoop.


(* A refusal by checkTermination comes from the final loop over all the
   foreign keys: the shortcut tests all fell through. *)
Lemma ct_may {En Fk V Ty Sym Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (c : schema V Ty En Sym Fk Att Obj)
  (gen_size eq_size : nat) (check : bool) (limit : Z) (fk : Fk) :
  check_termination En_eq_dec Fk_eq_dec c gen_size eq_size check limit
    = dv_may_diverge fk ->
  add_fk_edges En_eq_dec [] (sch_fk_map Fk_eq_dec c) = dv_may_diverge fk.
Proof.
  unfold check_termination.
  repeat match goal with
    | |- context [if ?b then _ else _] => destruct b eqn:?E
    end;
  intro H; first [discriminate H | exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* Proofs of the statements.                                    *)
(* ------------------------------------------------------------------ *)

Lemma dag_has_path_correct_proof : dag_has_path_correct.
Proof.
  intros En En_eq_dec g a b. exact (dg_has_path_iff En_eq_dec g a b).
Qed.

Lemma saturate_guarded_passes_proof : saturate_guarded_passes.
Proof.
  unfold saturate_guarded_passes.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel sc C H.
  unfold saturate_guarded.
  rewrite H. reflexivity.
Qed.

Lemma check_termination_fk_on_cycle_proof : check_termination_fk_on_cycle.
Proof.
  unfold check_termination_fk_on_cycle.
  intros V Ty En Sym Fk Att Obj En_eq_dec Fk_eq_dec c gen_size eq_size check limit fk H.
  destruct (dg_add_fail En_eq_dec (sch_fk_map Fk_eq_dec c) [] fk
              (ct_may En_eq_dec Fk_eq_dec c gen_size eq_size check limit fk H))
    as [s [t [Hin Hp]]].
  exists s, t. split; [exact Hin |].
  unfold fk_edges. rewrite app_nil_l in Hp.
  exact (dg_unswap _ _ _ Hp).
Qed.

(* ------------------------------------------------------------------ *)
(* Acyclicity invariant of the loop, and the iff.                      *)
(* ------------------------------------------------------------------ *)

Lemma dg_add_ok {En Fk : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (L : list (Fk * (En * En))) : forall (g : dag En),
  dg_acyc g -> add_fk_edges En_eq_dec g L = dv_ok ->
  exists G, dg_acyc G /\
    forall e, In e G <-> In e (g ++ map (fun e => (snd e, fst e)) (map snd L)).
Proof.
  induction L as [|[fk0 [s0 t0]] L IH]; intros g Hac H.
  - exists g. split; [exact Hac |]. intro e. simpl. rewrite app_nil_r. tauto.
  - change (match dag_add_edge En_eq_dec g t0 s0 with
            | None => dv_may_diverge fk0
            | Some g' => add_fk_edges En_eq_dec g' L
            end = dv_ok) in H.
    destruct (dag_add_edge En_eq_dec g t0 s0) as [g'|] eqn:Hadd; [|discriminate].
    destruct (dg_add_some En_eq_dec g t0 s0 g' Hadd) as [Hg' Hn]. subst g'.
    destruct (IH _ (dg_acyc_new g t0 s0 Hac Hn) H) as [G [HG Hiff]].
    exists G. split; [exact HG |]. intro e. rewrite Hiff.
    simpl. rewrite !in_app_iff. simpl. tauto.
Qed.

Lemma check_termination_correct_proof : check_termination_correct.
Proof.
  unfold check_termination_correct, diverge_refuses.
  intros V Ty En Sym Fk Att Obj En_eq_dec Fk_eq_dec c gen_size eq_size check limit.
  split.
  - intros [fk H].
    pose proof (check_termination_fk_on_cycle_proof V Ty En Sym Fk Att Obj
                  En_eq_dec Fk_eq_dec c gen_size eq_size check limit fk H) as Hcyc.
    destruct Hcyc as [src [tgt [Hin Hp]]].
    unfold check_termination in H.
    destruct check; simpl in H; [|discriminate].
    destruct (Z.gtb (Z.of_nat (length (sch_fk_map Fk_eq_dec c))) limit) eqn:E1;
      [discriminate|].
    destruct (Nat.eqb gen_size 0) eqn:E2; [discriminate|].
    destruct (sch_has_eqs c) eqn:E3; [discriminate|].
    destruct (Nat.ltb 0 eq_size) eqn:E4; [discriminate|].
    refine (conj eq_refl (conj _ (conj _ (conj _ (conj _ _))))).
    + rewrite Z.gtb_ltb in E1. apply Z.ltb_ge in E1. exact E1.
    + apply Nat.eqb_neq in E2. exact E2.
    + unfold sch_has_eqs in E3. destruct (sch_eqs c); [reflexivity | discriminate].
    + apply Nat.ltb_ge in E4. lia.
    + exists fk, src, tgt. split; assumption.
  - intros (Hc & Hl & Hg & He & Hq & fk & src & tgt & Hin & Hp).
    subst check.
    assert (Hhe : sch_has_eqs c = false) by (unfold sch_has_eqs; rewrite He; reflexivity).
    assert (Hct : check_termination En_eq_dec Fk_eq_dec c gen_size eq_size true limit
                  = add_fk_edges En_eq_dec [] (sch_fk_map Fk_eq_dec c)).
    { unfold check_termination. simpl.
      replace (Z.gtb (Z.of_nat (length (sch_fk_map Fk_eq_dec c))) limit) with false.
      2:{ symmetry. rewrite Z.gtb_ltb. apply Z.ltb_ge. exact Hl. }
      replace (Nat.eqb gen_size 0) with false.
      2:{ symmetry. apply Nat.eqb_neq. exact Hg. }
      rewrite Hhe. subst eq_size. reflexivity. }
    rewrite Hct.
    destruct (add_fk_edges En_eq_dec [] (sch_fk_map Fk_eq_dec c)) as [|fk'] eqn:Hr.
    + exfalso.
      destruct (dg_add_ok En_eq_dec _ [] (dg_acyc_nil) Hr) as [G [HG Hiff]].
      unfold fk_edges in Hp.
      pose proof (dg_swap _ _ _ Hp) as Hs.
      assert (Hm : forall e, In e (map (fun e => (snd e, fst e)) (map snd (sch_fk_map Fk_eq_dec c))) -> In e G).
      { intros e He'. apply Hiff. rewrite app_nil_l. exact He'. }
      assert (Hedge : In (tgt, src) G).
      { apply Hm. apply (in_map (fun e => (snd e, fst e))
                   (map snd (sch_fk_map Fk_eq_dec c)) (src, tgt)).
        exact (in_map snd _ _ Hin). }
      exact (HG tgt src Hedge (dg_mono _ _ Hm _ _ Hs)).
    + exists fk'. reflexivity.
Qed.
