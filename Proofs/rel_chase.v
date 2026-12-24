(* Proofs for piece rel-chase. Statements: Spec/rel_chase.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas are above the theorems. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.rel_colimit Spec.rel_query
  Spec.eval_query_redundancy Spec.eval_inst Spec.rel_sigma_eds Spec.rel_chase.
Set Warnings "-register-all".
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* Case-split the first match in the goal (the scrutinee becomes E, E0,...). *)
Ltac dmatch_goal :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      let E := fresh "E" in destruct x eqn:E
  end.

(* Like dmatch_goal, but abstracts the scrutinee with remember, so that
   hypotheses (e.g. induction hypotheses) mentioning it are not rewritten. *)
Ltac dmatch_nh :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      let Y := fresh "Y" in let E := fresh "E" in
      remember x as Y eqn:E; destruct Y
  end.

(* ------------------------------------------------------------------ *)
(* Helpers on the chase's outcome.                                      *)
(* ------------------------------------------------------------------ *)

(* An outcome of the loop is never a refusal. *)
Section ChaseHelp.
Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (G_eq_dec : forall x y : G, {x = y} + {x <> y})
  (S_eq_dec : forall x y : S, {x = y} + {x <> y}).
Context (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V).
Context (rr : option bool) (rfuel : nat) (o : diverge_opts).
Context (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
                  (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj)).
Context (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
                  (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)).
Context (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj).

Lemma chp_loop_not_ref : forall n r J t i v,
  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t
  = cho_refused_type_var i v -> False.
Proof.
  induction n as [|n IH]; intros r J t i v; cbn [ch_loop];
    repeat dmatch_goal.
  all: intro H; first [discriminate H | (eapply IH; exact H)].
Qed.

Lemma chp_loop_not_sat : forall n r J t J' t',
  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t
  = cho_input_satisfied J' t' -> False.
Proof.
  induction n as [|n IH]; intros r J t J' t'; cbn [ch_loop];
    repeat dmatch_goal.
  all: intro H; first [discriminate H | (eapply IH; exact H)].
Qed.

End ChaseHelp.

(* ------------------------------------------------------------------ *)
(* Helpers outside the section: no colimit constructor on the error    *)
(* paths of the trigger parts, and association lookups over maps.      *)
(* ------------------------------------------------------------------ *)

Definition chp_not_colim {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w : ch_round_stop V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  match w with
  | chx_front _ => False
  | chx_back _ => False
  | chx_pushout _ => False
  | _ => True
  end.

Lemma chp_gen_parts_nc {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) (k : nat)
    (AE : transform V Ty En Sym Fk Att V V V V Obj)
    (cells : list (V * eval_cell V Ty Sym Fk Att G S Obj))
    (gs : list (V * En)) :
  forall w, ch_gen_parts V_eq_dec inj_g inj_s T k AE cells gs = inr w ->
    chp_not_colim w.
Proof.
  induction gs as [|[v e] gs IH]; intros w H; cbn [ch_gen_parts] in H.
  - discriminate H.
  - revert H.
    destruct (tf_gen_img V_eq_dec AE v) as [xx|] eqn:E1.
    + destruct (assoc_lookup V_eq_dec v cells) as [[n|b]|] eqn:E2.
      * destruct (sat_repr T n) as [r|] eqn:E3.
        -- destruct (ch_gen_parts V_eq_dec inj_g inj_s T k AE cells gs)
             as [[xs as'] | c] eqn:Erec.
           ++ intro H. simpl in H. discriminate H.
           ++ intro H. simpl in H. injection H as <-. exact (IH c eq_refl).
        -- intro H. injection H as <-. exact I.
      * intro H. injection H as <-. exact I.
      * intro H. injection H as <-. exact I.
    + intro H. injection H as <-. exact I.
Qed.

Lemma chp_sk_parts_nc {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V) (k : nat)
    (AE : transform V Ty En Sym Fk Att V V V V Obj)
    (cells : list (V * eval_cell V Ty Sym Fk Att G S Obj))
    (ss : list (V * Ty)) :
  forall w, ch_sk_parts V_eq_dec inj_g inj_s k AE cells ss = inr w ->
    chp_not_colim w.
Proof.
  induction ss as [|[v ty] ss IH]; intros w H; cbn [ch_sk_parts] in H.
  - discriminate H.
  - revert H.
    destruct (tf_sk_img V_eq_dec AE v) as [yy|] eqn:E1.
    + destruct (assoc_lookup V_eq_dec v cells) as [[n|t]|] eqn:E2.
      * intro H. injection H as <-. exact I.
      * destruct (ch_sk_parts V_eq_dec inj_g inj_s k AE cells ss)
          as [[ys bs] | c] eqn:Erec.
        -- intro H. simpl in H. discriminate H.
        -- intro H. simpl in H. injection H as <-. exact (IH c eq_refl).
      * intro H. injection H as <-. exact I.
    + intro H. injection H as <-. exact I.
Qed.

Lemma chp_trigger_parts_nc {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) (k : nat)
    (t : ch_trigger V Ty En Sym Fk Att G S Obj) :
  forall w, ch_trigger_parts V_eq_dec inj_g inj_s T k t = inr w ->
    chp_not_colim w.
Proof.
  intros w H. unfold ch_trigger_parts in H.
  destruct (q_fk_transform ch_en_eq_dec ch_fk_eq_dec (chtr_query t) chq_unit)
    as [AE|m] eqn:E1.
  - destruct (ch_gen_parts V_eq_dec inj_g inj_s T k AE (er_cells (chtr_row t))
                (inst_gens (tf_src AE))) as [[xs as'] | c] eqn:E2.
    + destruct (ch_sk_parts V_eq_dec inj_g inj_s k AE (er_cells (chtr_row t))
                  (inst_sks (tf_src AE))) as [[ys bs] | c'] eqn:E3.
      * simpl in H. discriminate H.
      * simpl in H. injection H as <-. eapply chp_sk_parts_nc; exact E3.
    + simpl in H. injection H as <-. eapply chp_gen_parts_nc; exact E2.
  - simpl in H. injection H as <-. exact I.
Qed.

Lemma chp_all_parts_nc {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) :
  forall k ts w, ch_all_parts V_eq_dec inj_g inj_s T k ts = inr w ->
    chp_not_colim w.
Proof.
  intros k ts. revert k.
  induction ts as [|t ts IH]; intros k w H; cbn [ch_all_parts] in H.
  - discriminate H.
  - destruct (ch_trigger_parts V_eq_dec inj_g inj_s T k t) as [p|c] eqn:E1.
    + destruct (ch_all_parts V_eq_dec inj_g inj_s T (Datatypes.S k) ts)
        as [ps|c'] eqn:E2.
      * simpl in H. discriminate H.
      * simpl in H. injection H as <-.
        first [eapply IH; exact E2 | exact (IH _ _ E2)].
    + simpl in H. injection H as <-. eapply chp_trigger_parts_nc; exact E1.
Qed.

Lemma chp_assoc_map {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (F : K -> Y) (g : K) (e : X) :
  In (g, e) l -> assoc_lookup dec g (map (fun p => (fst p, F (fst p))) l)
    = Some (F g).
Proof.
  induction l as [|[a b] l IH]; intros Hin; [contradiction|].
  destruct Hin as [Heq | Hin].
  - injection Heq as Hg Hb. subst a. cbn [map assoc_lookup fst].
    destruct (dec g g) as [_ | Hn]; [reflexivity | contradiction Hn; reflexivity].
  - cbn [map assoc_lookup fst].
    destruct (dec g a) as [Ega | _].
    + subst a. reflexivity.
    + apply IH. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* The ten propositions.                                                *)
(* ------------------------------------------------------------------ *)

Lemma ch_step_none_iff_proof : ch_step_none_iff.
Proof.
  unfold ch_step_none_iff. intros. unfold ch_step.
  destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rr rfuel C I)
    as [[|t ts]|w] eqn:E.
  - cbn beta iota. split; intros; reflexivity.
  - cbn beta iota. split.
    + intro H. revert H. repeat dmatch_goal.
      all: intro H; discriminate H.
    + intro H. injection H as H'. discriminate H'.
  - cbn beta iota. split; intro H; discriminate H.
Qed.

Lemma ch_chase_refuses_type_var_proof : ch_chase_refuses_type_var.
Proof.
  unfold ch_chase_refuses_type_var. intros. unfold ch_chase.
  destruct (ch_first_type_var C) as [[i' v']|] eqn:E; cbn beta iota.
  - split; intro Hq; inversion Hq; subst; reflexivity.
  - split.
    + intro Hq. exfalso. revert Hq.
      repeat dmatch_goal.
      all: intro Hq; first [discriminate Hq | (eapply chp_loop_not_ref; exact Hq)].
    + intro Hq. discriminate Hq.
Qed.

Lemma ch_chase_input_satisfied_iff_proof : ch_chase_input_satisfied_iff.
Proof.
  unfold ch_chase_input_satisfied_iff. intros.
  match goal with Hn : ch_first_type_var _ = None |- _ =>
    unfold ch_chase; rewrite Hn end.
  cbn beta iota.
  dmatch_goal.
  repeat dmatch_goal.
  all: split;
    [ intro Hq; first [discriminate Hq | reflexivity | (exfalso; eapply chp_loop_not_sat; exact Hq)]
    | intro Hq; first [reflexivity | discriminate Hq | inversion Hq] ].
Qed.

Lemma ch_chase_zero_iff_proof : ch_chase_zero_iff.
Proof.
  unfold ch_chase_zero_iff. intros.
  match goal with Hn : ch_first_type_var _ = None |- _ =>
    unfold ch_chase; rewrite Hn end.
  cbn beta iota.
  dmatch_goal.
  cbn beta iota.
  repeat dmatch_goal.
  all: split;
    [ intro Hq; first [discriminate Hq | (eexists; eexists; reflexivity)]
    | intros [? [? Hq]]; first [reflexivity | discriminate Hq | inversion Hq] ].
Qed.

Lemma ch_loop_zero_iff_proof : ch_loop_zero_iff.
Proof.
  unfold ch_loop_zero_iff. intros.
  cbn [ch_loop].
  dmatch_goal.
  cbn beta iota.
  repeat dmatch_goal.
  all: split;
    [ intro Hq; first [discriminate Hq | (eexists; eexists; reflexivity)]
    | intros [? [? Hq]]; first [reflexivity | discriminate Hq | inversion Hq] ].
Qed.

Lemma ch_unmet_exact_proof : ch_unmet_exact.
Proof.
  unfold ch_unmet_exact.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    i Q T A q fronts.
  induction fronts as [|f fs IH]; intros backs es Hu.
  - cbn [ch_unmet] in Hu. injection Hu as <-.
    intro e. split; [intros [] | intros [[] _]].
  - revert Hu. cbn [ch_unmet].
    destruct (ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q f backs)
      as [[|]|w] eqn:Em.
    + (* matched: f is dropped *)
      cbn beta iota. intro Hu. intro e.
      pose proof (IH backs es Hu e) as HI.
      split.
      * intro Hin. destruct (proj1 HI Hin) as [Hfs Hm].
        split; [right; exact Hfs | exact Hm].
      * intros [[Hf | Hfs] Hm].
        -- rewrite <- Hf in Hm. rewrite Em in Hm. discriminate Hm.
        -- apply HI. split; [exact Hfs | exact Hm].
    + (* unmatched: f is kept *)
      cbn beta iota.
      destruct (ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q
                  fs backs) as [r|w] eqn:Eu.
      * intro Hu. injection Hu as <-. intro e.
        pose proof (IH backs r Eu e) as HI.
        split.
        -- intros [Hf | Hr].
           ++ rewrite <- Hf. split; [left; reflexivity | exact Em].
           ++ destruct (proj1 HI Hr) as [Hfs Hm].
              split; [right; exact Hfs | exact Hm].
        -- intros [[Hf | Hfs] Hm].
           ++ rewrite <- Hf. left. reflexivity.
           ++ right. apply HI. split; [exact Hfs | exact Hm].
      * intro Hu. discriminate Hu.
    + intro Hu. discriminate Hu.
Qed.

Lemma ch_round_inclusion_proof : ch_round_inclusion.
Proof.
  unfold ch_round_inclusion. intros.
  unfold ch_round in H. cbv zeta in H. revert H.
  repeat dmatch_goal.
  all: intro Hr; try discriminate Hr.
  injection Hr as HJ Hu. subst.
  cbn [tf_src tf_dst].
  split; [reflexivity | split; [reflexivity | split]].
  - intros g e Hin. unfold tf_gen_img. cbn [tf_gens].
    exact (chp_assoc_map G_eq_dec _ (fun k => t_gen (chn_C, inj_g k)) g e Hin).
  - intros s ty Hin. unfold tf_sk_img. cbn [tf_sks].
    exact (chp_assoc_map S_eq_dec _ (fun k => t_sk (chn_C, inj_s k)) s ty Hin).
Qed.

Lemma ch_round_stop_not_ok_proof : ch_round_stop_not_ok.
Proof.
  unfold ch_round_stop_not_ok. intros. cbv zeta.
  split; [|split].
  - intros r HR x Heq. subst r. revert HR. unfold ch_round. cbv zeta.
    repeat dmatch_goal.
    all: intro HR; first [discriminate HR | (inversion HR; subst;
      match goal with E : ch_all_parts _ _ _ _ _ _ = inr _ |- _ =>
        apply chp_all_parts_nc in E; exact E end)].
  - intros r HR x Heq. subst r. revert HR. unfold ch_round. cbv zeta.
    repeat dmatch_goal.
    all: intro HR; first [discriminate HR | (inversion HR; subst;
      match goal with E : ch_all_parts _ _ _ _ _ _ = inr _ |- _ =>
        apply chp_all_parts_nc in E; exact E end)].
  - intros r HR x Heq. subst r. revert HR. unfold ch_round. cbv zeta.
    repeat dmatch_goal.
    all: intro HR; first [discriminate HR | (inversion HR; subst;
      match goal with E : ch_all_parts _ _ _ _ _ _ = inr _ |- _ =>
        apply chp_all_parts_nc in E; exact E end)].
Qed.

Section ChaseHelp2.
Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (G_eq_dec : forall x y : G, {x = y} + {x <> y})
  (S_eq_dec : forall x y : S, {x = y} + {x <> y}).
Context (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V).
Context (rr : option bool) (rfuel : nat) (o : diverge_opts).
Context (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
                  (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj)).
Context (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
                  (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)).
Context (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj).

Lemma chp_loop_done : forall n r J t r' J' t',
  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t
  = cho_done r' J' t' ->
  ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
    Obj_eq_dec rr rfuel C J' = inl []
  /\ r <= r' /\ r' <= r + n /\ tf_src t' = tf_src t
  /\ (tf_dst t = chi_pres J -> tf_dst t' = chi_pres J').
Proof.
  induction n as [|n IH]; intros r J t r' J' t'; cbn [ch_loop].
  - destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec rr rfuel C J)
      as [[|tr ts]|w] eqn:E; cbn beta iota; intro H; try discriminate H.
    injection H as <- <- <-. repeat split; auto; lia.
  - destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec rr rfuel C J)
      as [[|tr ts]|w] eqn:E; cbn beta iota; intro H; try discriminate H.
    + injection H as <- <- <-. repeat split; auto; lia.
    + destruct (ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
          ch_g_up ch_s_up o d_co d_po fuel C J (tr :: ts))
        as [[J1 u]|w] eqn:E2; cbn beta iota in H; try discriminate H.
      destruct (ch_compose Gen_eq_dec Sk_eq_dec
          (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
          t u) as [t1|e] eqn:E3; cbn beta iota in H; try discriminate H.
      destruct (IH _ _ _ _ _ _ H) as (H1 & H2 & H3 & H4 & H5).
      assert (HI := ch_round_inclusion_proof); unfold ch_round_inclusion in HI.
      edestruct HI as (Hs & Hd & _ & _); [exact E2|].
      unfold ch_compose in E3.
      destruct (tc_gens Gen_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
          (ch_s_eq_dec Sk_eq_dec V_eq_dec) t u (inst_gens (tf_src t))) as [gs|e1];
        try discriminate E3.
      destruct (tc_sks Sk_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
          (ch_s_eq_dec Sk_eq_dec V_eq_dec) t u (inst_sks (tf_src t))) as [ss|e2];
        try discriminate E3.
      injection E3 as <-. cbn [tf_src tf_dst] in *.
      repeat split; try assumption; try lia. intros _. apply H5. exact Hd.
Qed.

End ChaseHelp2.

Section ChaseHelp3.
Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (G_eq_dec : forall x y : G, {x = y} + {x <> y})
  (S_eq_dec : forall x y : S, {x = y} + {x <> y}).
Context (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V).
Context (rr : option bool) (rfuel : nat) (o : diverge_opts).
Context (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
                  (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj)).
Context (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
                  (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)).
Context (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj).

Lemma chp_loop_stable : forall n r J t,
  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t
  <> cho_not_finished ->
  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C (Datatypes.S n) r J t
  = ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t.
Proof.
  induction n as [|n IH]; intros r J t Hne; revert Hne; cbn [ch_loop];
    destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec rr rfuel C J)
      as [[|tr ts]|w]; cbn beta iota; intro Hne;
    try reflexivity; try (exfalso; apply Hne; reflexivity).
  - destruct (ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
          ch_g_up ch_s_up o d_co d_po fuel C J (tr :: ts))
        as [[J1 u]|w]; cbn beta iota; try reflexivity.
    destruct (ch_compose Gen_eq_dec Sk_eq_dec
          (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
          t u) as [t1|e]; cbn beta iota; try reflexivity.
    apply IH. exact Hne.
Qed.

End ChaseHelp3.

Lemma ch_chase_done_satisfied_proof : ch_chase_done_satisfied.
Proof.
  unfold ch_chase_done_satisfied. intros. unfold ch_chase in H.
  destruct (ch_first_type_var C) as [[i' v']|]; [discriminate H|].
  destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I)
    as [[|tr ts]|w]; cbn beta iota in H; try discriminate H.
  destruct n as [|n]; [discriminate H|].
  destruct (ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec
      (@chg_in Gen V) (@chk_in Sk V) o d_co d_po fuel C I (tr :: ts))
    as [[J1 u]|w] eqn:E2; cbn beta iota in H; try discriminate H.
  destruct (ch_compose Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec
      (tf_id (chi_pres I)) u) as [t1|e] eqn:E3; cbn beta iota in H;
    try discriminate H.
  destruct (chp_loop_done V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C
      _ _ _ _ _ _ _ H) as (H1 & H2 & H3 & H4 & H5).
  assert (HI := ch_round_inclusion_proof); unfold ch_round_inclusion in HI.
  edestruct HI as (Hs & Hd & _ & _); [exact E2|].
  unfold ch_compose in E3.
  destruct (tc_gens Gen_eq_dec Gen_eq_dec Sk_eq_dec (tf_id (chi_pres I)) u
      (inst_gens (tf_src (tf_id (chi_pres I))))) as [gs|e1]; try discriminate E3.
  destruct (tc_sks Sk_eq_dec Gen_eq_dec Sk_eq_dec (tf_id (chi_pres I)) u
      (inst_sks (tf_src (tf_id (chi_pres I))))) as [ss|e2]; try discriminate E3.
  injection E3 as E3. subst t1. cbn [tf_src tf_dst] in *.
  repeat split; try assumption; try lia.
  apply H5. exact Hd.
Qed.

Lemma ch_chase_bound_stable_proof : ch_chase_bound_stable.
Proof.
  unfold ch_chase_bound_stable. intros V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I Hne.
  revert Hne. unfold ch_chase.
  destruct (ch_first_type_var C) as [[i' v']|]; [intro; reflexivity|].
  destruct (ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I)
    as [[|tr ts]|w]; cbn beta iota; intro Hne; try reflexivity.
  destruct n as [|n]; [exfalso; apply Hne; reflexivity|].
  destruct (ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec
      (@chg_in Gen V) (@chk_in Sk V) o d_co d_po fuel C I (tr :: ts))
    as [[J1 u]|w]; cbn beta iota; try reflexivity.
  destruct (ch_compose Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec
      (tf_id (chi_pres I)) u) as [t1|e]; cbn beta iota; try reflexivity.
  cbn beta iota in Hne.
  apply chp_loop_stable. exact Hne.
Qed.
