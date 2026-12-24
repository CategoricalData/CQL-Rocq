(* Proofs for piece delta-inst-sat. Statements: Spec/delta_inst_sat.v
  . For each proposition <thm>, a proof <thm>_proof.
   Helper lemmas (prefix dsp_) come first, in a Section whose variables
   are the spec's section variables. No axioms. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_mapping_eqs Spec.delta_inst Spec.delta_inst_sat.

Section DSP.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y}).
Context (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}).
Context (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}).
Context (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}).
Context (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}).
Context (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Context (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}).
Context (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Local Notation SL e r :=
  (sat_side V_eq_dec (sch_eq_var e) r (sch_eq_lhs e)).
Local Notation SR e r :=
  (sat_side V_eq_dec (sch_eq_var e) r (sch_eq_rhs e)).
Local Notation ASK M J q e r :=
  (sat_ask V_eq_dec Fk1_eq_dec Att1_eq_dec M J q (SL e r) (SR e r)).
Local Notation DE M J e :=
  (delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     En1_eq_dec En2_eq_dec M J (sch_eq_en e)).
Local Notation DI M J A :=
  (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
     En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A).
Local Notation MAP b dp M :=
  (map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
     Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec b dp M).

(* ------------------------------------------------------------------ *)
(* checkSatisfaction, row by row.                                      *)
(* ------------------------------------------------------------------ *)

Lemma dsp_rows_step (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) (r : delta_row En1) (rs : list (delta_row En1)) :
  sat_check_rows V_eq_dec Fk1_eq_dec Att1_eq_dec M J q e (r :: rs)
  = match ASK M J q e r with
    | d_equal => sat_check_rows V_eq_dec Fk1_eq_dec Att1_eq_dec M J q e rs
    | d_not_equal => Some (se_not_satisfied e r (SL e r) (SR e r))
    | d_undecided why => Some (se_undecided e r (SL e r) (SR e r) why)
    end.
Proof. reflexivity. Qed.

Lemma dsp_rows_none (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) (rs : list (delta_row En1)) :
  sat_check_rows V_eq_dec Fk1_eq_dec Att1_eq_dec M J q e rs = None
  <-> forall r, In r rs -> ASK M J q e r = d_equal.
Proof.
  induction rs as [|r rs IH].
  - cbn. split; [intros _ r [] | intros _; reflexivity].
  - rewrite dsp_rows_step.
    destruct (ASK M J q e r) eqn:Ha.
    + rewrite IH. split.
      * intros H r0 [<-|Hin]; [exact Ha | apply H; exact Hin].
      * intros H r0 Hin. apply H. right. exact Hin.
    + split; [intro H; discriminate H|].
      intro H. specialize (H r (or_introl eq_refl)). rewrite Ha in H.
      discriminate H.
    + split; [intro H; discriminate H|].
      intro H. specialize (H r (or_introl eq_refl)). rewrite Ha in H.
      discriminate H.
Qed.

(* A complaint from the rows names a row where the decider does not
   answer "equal". *)
Lemma dsp_rows_some (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) (rs : list (delta_row En1)) err :
  sat_check_rows V_eq_dec Fk1_eq_dec Att1_eq_dec M J q e rs = Some err ->
  exists r, In r rs /\
    ((err = se_not_satisfied e r (SL e r) (SR e r)
      /\ ASK M J q e r = d_not_equal)
     \/ (exists why, err = se_undecided e r (SL e r) (SR e r) why
                     /\ ASK M J q e r = d_undecided why)).
Proof.
  induction rs as [|r rs IH]; intros H.
  - cbn in H. discriminate H.
  - rewrite dsp_rows_step in H.
    revert H.
    destruct (ASK M J q e r) eqn:Ha; intro H.
    + destruct (IH H) as [r0 [Hin Hr0]].
      exists r0. split; [right; exact Hin | exact Hr0].
    + injection H as <-.
      exists r. split; [left; reflexivity|].
      left. split; [reflexivity | exact Ha].
    + injection H as <-.
      exists r. split; [left; reflexivity|].
      right. exists why. split; [reflexivity | exact Ha].
Qed.

(* One equation, at every row of its entity. *)
Lemma dsp_eq_none (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) :
  sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q e
    = None
  <-> eq_satisfied V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        M J q e.
Proof.
  unfold sat_check_eq, eq_satisfied.
  destruct (DE M J e) as [rs|why] eqn:Hd; cbn.
  - split.
    + intro H. exists rs. split; [reflexivity|].
      apply (proj1 (dsp_rows_none M J q e rs)). exact H.
    + intros (rs' & H & Hall). injection H as <-.
      apply (proj2 (dsp_rows_none M J q e rs)). exact Hall.
  - split.
    + intro H. discriminate H.
    + intros (rs' & H & _). discriminate H.
Qed.

(* A complaint of one equation is a true complaint about that equation. *)
Lemma dsp_eq_some (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) err :
  sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q e
    = Some err ->
  In e (sch_eqs (map_src M)) ->
  sat_error_holds V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q err
  /\ sat_error_eq err = e.
Proof.
  intros H Hin.
  unfold sat_check_eq in H.
  destruct (DE M J e) as [rs|why] eqn:Hd.
  - destruct (dsp_rows_some M J q e rs err H) as [r [Hr [Hcase|Hcase]]].
    + destruct Hcase as [-> Hask].
      split.
      * cbn. split; [exact Hin|].
        split.
        -- exists rs. split; [exact Hd | exact Hr].
        -- split; [reflexivity|]. split; [reflexivity|]. exact Hask.
      * reflexivity.
    + destruct Hcase as [why' [-> Hask]].
      split.
      * cbn. split; [exact Hin|].
        split.
        -- exists rs. split; [exact Hd | exact Hr].
        -- split; [reflexivity|]. split; [reflexivity|]. exact Hask.
      * reflexivity.
  - injection H as <-.
    split.
    + cbn. split; [exact Hin | exact Hd].
    + reflexivity.
Qed.

(* Equations, in order. *)
Lemma dsp_eqs_none (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (es : list (sch_eq V Ty En1 Sym Fk1 Att1 Obj)) :
  sat_check_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q es = None
  <-> forall e, In e es ->
        sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          M J q e = None.
Proof.
  induction es as [|e es IH].
  - cbn. split; [intros _ e [] | intros _; reflexivity].
  - cbn [sat_check_eqs].
    destruct (sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec M J q e) eqn:He.
    + split; [intro H; discriminate H|].
      intro H. specialize (H e (or_introl eq_refl)). rewrite He in H.
      discriminate H.
    + rewrite IH. split.
      * intros H e' [<-|Hin]; [exact He | apply H; exact Hin].
      * intros H e' Hin. apply H. right. exact Hin.
Qed.

(* A complaint of the equations is about one equation, with all the
   equations before it holding. *)
Lemma dsp_eqs_some (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (es : list (sch_eq V Ty En1 Sym Fk1 Att1 Obj)) err :
  sat_check_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q es = Some err ->
  exists before e0 after,
    es = before ++ e0 :: after
    /\ (forall x, In x before ->
          sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            M J q x = None)
    /\ sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         M J q e0 = Some err.
Proof.
  induction es as [|e es IH]; intros H.
  - cbn in H. discriminate H.
  - cbn [sat_check_eqs] in H.
    destruct (sat_check_eq V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec M J q e) eqn:He.
    + injection H as <-.
      exists [], e, es. repeat split.
      * intros x [].
      * exact He.
    + destruct (IH H) as (before & e0 & after & Hs & Hb & He0).
      exists (e :: before), e0, after. repeat split.
      * cbn. f_equal. exact Hs.
      * intros x [<-|Hx]; [exact He | apply Hb; exact Hx].
      * exact He0.
Qed.

(* checkSatisfaction on delta_M(J). *)
Lemma dsp_sat_check_none (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q = None
  <-> delta_satisfies V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        M J q.
Proof.
  unfold delta_sat_check, delta_satisfies.
  rewrite dsp_eqs_none.
  split.
  - intros H e He. apply (proj1 (dsp_eq_none M J q e)). apply H. exact He.
  - intros H e He. apply (proj2 (dsp_eq_none M J q e)). apply H. exact He.
Qed.

(* The mapping's switch on: the check is skipped. *)
Lemma dsp_map_skip (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  MAP true dp M = eqs_skipped.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The gates, as delta_gates computes them.                           *)
(* ------------------------------------------------------------------ *)

(* The mapping check answers "skipped" only when the switch is on. *)
Lemma dsp_skip_true (b : bool) (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  MAP b dp M = eqs_skipped -> b = true.
Proof.
  destruct b; [reflexivity|].
  intro H. exfalso.
  unfold map_eqs_check in H. cbn in H.
  match type of H with
  | context [match ?x with None => _ | Some _ => _ end] => destruct x
  end; discriminate H.
Qed.

(* The gates never answer the mapping's refusal. *)
Lemma dsp_gates_not_map (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out0 : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) err :
  delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q pre post out0 <> dsat_map_refused err.
Proof.
  unfold delta_gates. cbv zeta.
  destruct (delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J)
    as [n|why]; [|intro H; discriminate H].
  destruct (Nat.ltb n delta_sat_limit).
  - destruct (pre out0) as [c|].
    + intro H; discriminate H.
    + destruct (delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec M J q) as [e|].
      * intro H; discriminate H.
      * destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w];
          [|intro H; discriminate H].
        destruct (Nat.ltb k delta_sat_limit).
        -- destruct (post out0); intro H; discriminate H.
        -- intro H; discriminate H.
  - destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w];
      [|intro H; discriminate H].
    destruct (Nat.ltb k delta_sat_limit).
    + destruct (post out0); intro H; discriminate H.
    + intro H; discriminate H.
Qed.

(* Below the cell gate with a failing equation: the result is the
   complaint. *)
Lemma dsp_gates_unsat (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out0 : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) (n : nat) err :
  delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
  n < delta_sat_limit ->
  pre out0 = None ->
  delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q = Some err ->
  delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q pre post out0 = dsat_unsat err.
Proof.
  intros Hc Hlt Hp Hs.
  unfold delta_gates. rewrite Hc.
  rewrite (proj2 (Nat.ltb_lt n delta_sat_limit) Hlt).
  rewrite Hp, Hs. reflexivity.
Qed.

(* At or above the cell gate, the gates do not run checkSatisfaction
   nor pre; the result is the row gate's answer. *)
Lemma dsp_gates_above_shape (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out0 : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) (n : nat) :
  delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
  delta_sat_limit <= n ->
  delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q pre post out0
  = match delta_row_count En1_eq_dec En2_eq_dec M J with
    | dl_stop w => dsat_delta_stop w
    | dl_ok k =>
        if Nat.ltb k delta_sat_limit then
          match post out0 with
          | Some c => dsat_post_refused c
          | None => dsat_ok out0
          end
        else dsat_ok out0
    end.
Proof.
  intros Hc Hge.
  unfold delta_gates. rewrite Hc.
  rewrite (proj2 (Nat.ltb_ge n delta_sat_limit) Hge).
  reflexivity.
Qed.

(* A result of the gates that is ok. *)
Lemma dsp_gates_ok (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out0 : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q pre post out0 = dsat_ok out ->
  out0 = out
  /\ (exists n, delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                  M J = dl_ok n
      /\ (n < delta_sat_limit ->
          pre out0 = None
          /\ delta_satisfies V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec M J q))
  /\ (exists k, delta_row_count En1_eq_dec En2_eq_dec M J = dl_ok k
      /\ (k < delta_sat_limit -> post out0 = None)).
Proof.
  intro H.
  unfold delta_gates in H.
  destruct (delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J)
    as [n|why] eqn:Hc; [|discriminate H].
  destruct (Nat.ltb n delta_sat_limit) eqn:Hn.
  - apply Nat.ltb_lt in Hn.
    destruct (pre out0) as [c|] eqn:Hp; [discriminate H|].
    destruct (delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec M J q) as [err|] eqn:Hs; [discriminate H|].
    destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w]
      eqn:Hk; [|discriminate H].
    destruct (Nat.ltb k delta_sat_limit) eqn:Hkb.
    + destruct (post out0) as [c'|] eqn:Hpo; [discriminate H|].
      injection H as <-.
      split; [reflexivity|].
      split.
      * exists n. split; [reflexivity|].
        intros _. split; [reflexivity|].
        apply (proj1 (dsp_sat_check_none M J q)). exact Hs.
      * exists k. split; [reflexivity|].
        intros _. reflexivity.
    + injection H as <-.
      split; [reflexivity|].
      split.
      * exists n. split; [reflexivity|].
        intros _. split; [reflexivity|].
        apply (proj1 (dsp_sat_check_none M J q)). exact Hs.
      * exists k. split; [reflexivity|].
        intro Hlt. apply Nat.ltb_lt in Hlt. rewrite Hkb in Hlt.
        discriminate Hlt.
  - apply Nat.ltb_ge in Hn.
    destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w]
      eqn:Hk; [|discriminate H].
    destruct (Nat.ltb k delta_sat_limit) eqn:Hkb.
    + destruct (post out0) as [c'|] eqn:Hpo; [discriminate H|].
      injection H as <-.
      split; [reflexivity|].
      split.
      * exists n. split; [reflexivity|].
        intro Hlt. lia.
      * exists k. split; [reflexivity|].
        intros _. reflexivity.
    + injection H as <-.
      split; [reflexivity|].
      split.
      * exists n. split; [reflexivity|].
        intro Hlt. lia.
      * exists k. split; [reflexivity|].
        intro Hlt. apply Nat.ltb_lt in Hlt. rewrite Hkb in Hlt.
        discriminate Hlt.
Qed.

(* ------------------------------------------------------------------ *)
(* The whole `delta F I`, by its three layers.                         *)
(* ------------------------------------------------------------------ *)

Lemma dsp_checked_below (b : bool) (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (A : talg V Ty Sym Sk Att2 Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) (n : nat) err :
  (forall e, MAP b dp M <> eqs_bad e) ->
  DI M J A = dl_ok out ->
  delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
  n < delta_sat_limit ->
  pre out = None ->
  delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    M J q = Some err ->
  delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec b dp M J A q pre post = dsat_unsat err.
Proof.
  intros H0 Hdi Hc Hlt Hp Hs.
  unfold delta_checked.
  destruct (MAP b dp M) as [|e|err'] eqn:Hm.
  - rewrite Hdi. cbn.
    apply (dsp_gates_unsat M J q pre post out n err); assumption.
  - rewrite Hdi. cbn.
    apply (dsp_gates_unsat M J q pre post out n err); assumption.
  - exfalso. exact (H0 err' eq_refl).
Qed.

Lemma dsp_checked_above (b : bool) (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (A : talg V Ty Sym Sk Att2 Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (q' : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (pre' : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (n : nat) :
  delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
  delta_sat_limit <= n ->
  delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec b dp M J A q pre post
  = delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec b dp M J A q' pre' post
  /\ (forall err,
        delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec b dp M J A q pre post <> dsat_unsat err)
  /\ (forall c,
        delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec b dp M J A q pre post <> dsat_pre_refused c).
Proof.
  intros Hc Hge.
  unfold delta_checked.
  destruct (MAP b dp M) as [|e|err'] eqn:Hm.
  - destruct (DI M J A) as [out0|why] eqn:Hd.
    + cbn.
      rewrite (dsp_gates_above_shape M J q pre post out0 n Hc Hge).
      rewrite (dsp_gates_above_shape M J q' pre' post out0 n Hc Hge).
      split; [reflexivity|].
      destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w].
      * destruct (Nat.ltb k delta_sat_limit).
        -- destruct (post out0) as [c|].
           ++ split; intros; intro H; discriminate H.
           ++ split; intros; intro H; discriminate H.
        -- split; intros; intro H; discriminate H.
      * split; intros; intro H; discriminate H.
    + cbn. split; [reflexivity|]. split; intros; intro H; discriminate H.
  - destruct (DI M J A) as [out0|why] eqn:Hd.
    + cbn.
      rewrite (dsp_gates_above_shape M J q pre post out0 n Hc Hge).
      rewrite (dsp_gates_above_shape M J q' pre' post out0 n Hc Hge).
      split; [reflexivity|].
      destruct (delta_row_count En1_eq_dec En2_eq_dec M J) as [k|w].
      * destruct (Nat.ltb k delta_sat_limit).
        -- destruct (post out0) as [c|].
           ++ split; intros; intro H; discriminate H.
           ++ split; intros; intro H; discriminate H.
        -- split; intros; intro H; discriminate H.
      * split; intros; intro H; discriminate H.
    + cbn. split; [reflexivity|]. split; intros; intro H; discriminate H.
  - cbn. split; [reflexivity|]. split; intros; intro H; discriminate H.
Qed.

(* What acceptance guarantees. *)
Lemma dsp_checked_ok (b : bool) (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (A : talg V Ty Sym Sk Att2 Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec b dp M J A q pre post = dsat_ok out ->
  DI M J A = dl_ok out
  /\ (b = false -> MAP false dp M = eqs_ok)
  /\ (exists n, delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                  M J = dl_ok n
      /\ (n < delta_sat_limit ->
          pre out = None
          /\ delta_satisfies V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec M J q))
  /\ (exists k, delta_row_count En1_eq_dec En2_eq_dec M J = dl_ok k
      /\ (k < delta_sat_limit -> post out = None)).
Proof.
  intro H.
  unfold delta_checked in H.
  revert H.
  destruct (MAP b dp M) as [|e|err'] eqn:Hm; intro H.
  - destruct (DI M J A) as [out0|why] eqn:Hd; [|discriminate H].
    cbn in H.
    destruct (dsp_gates_ok _ _ _ _ _ _ _ H) as (Heq & Hn & Hk).
    subst out0.
    split; [reflexivity|].
    split; [intro Hb; subst b; exact Hm|].
    split; [exact Hn|exact Hk].
  - destruct (DI M J A) as [out0|why] eqn:Hd; [|discriminate H].
    cbn in H.
    destruct (dsp_gates_ok _ _ _ _ _ _ _ H) as (Heq & Hn & Hk).
    subst out0.
    split; [reflexivity|].
    split.
    + intro Hb. subst b.
      exfalso. apply dsp_skip_true in Hm. discriminate Hm.
    + split; [exact Hn|exact Hk].
  - discriminate H.
Qed.

(* With the switch on, the map check is skipped: both dp answers agree,
   and no answer is a map refusal. *)
Lemma dsp_switch_on (dp dp' : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (A : talg V Ty Sym Sk Att2 Obj) (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (pre post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E) :
  delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec true dp M J A q pre post
  = delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec true dp' M J A q pre post
  /\ forall err,
       delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec true dp M J A q pre post <> dsat_map_refused err.
Proof.
  unfold delta_checked.
  rewrite (dsp_map_skip dp M).
  rewrite (dsp_map_skip dp' M).
  split; [reflexivity|].
  intros err.
  destruct (DI M J A) as [out|why].
  - cbn. apply dsp_gates_not_map.
  - cbn. intro H. discriminate H.
Qed.

End DSP.

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma delta_sat_check_ok_iff_proof : delta_sat_check_ok_iff.
Proof.
  unfold delta_sat_check_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q.
  apply dsp_sat_check_none.
Qed.

Lemma delta_sat_check_error_true_proof : delta_sat_check_error_true.
Proof.
  unfold delta_sat_check_error_true.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q err H.
  unfold delta_sat_check in H.
  apply dsp_eqs_some in H as (before & e0 & after & Hsplit & Hbef & He0).
  assert (Hin : In e0 (sch_eqs (map_src M))).
  { rewrite Hsplit. apply in_or_app. right. left. reflexivity. }
  apply dsp_eq_some in He0; [|exact Hin].
  destruct He0 as [Hholds Heq].
  split; [exact Hholds|].
  exists before, after.
  rewrite Heq. split; [exact Hsplit|].
  intros x Hx.
  apply dsp_eq_none. apply Hbef. exact Hx.
Qed.

Lemma delta_checked_switch_on_proof : delta_checked_switch_on.
Proof.
  unfold delta_checked_switch_on.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dp dp' M J A q pre post.
  apply dsp_switch_on.
Qed.

Lemma delta_checked_map_first_proof : delta_checked_map_first.
Proof.
  unfold delta_checked_map_first.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dp M J A q pre post err H.
  unfold delta_checked.
  rewrite H.
  reflexivity.
Qed.

Lemma delta_checked_gate_below_proof : delta_checked_gate_below.
Proof.
  unfold delta_checked_gate_below.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    b dp M J A q pre post out n err H0 Hdi Hc Hlt Hp Hs.
  eapply dsp_checked_below; eassumption.
Qed.

Lemma delta_checked_gate_above_proof : delta_checked_gate_above.
Proof.
  unfold delta_checked_gate_above.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    b dp M J A q q' pre pre' post n Hc Hge.
  eapply dsp_checked_above; eassumption.
Qed.

Lemma delta_checked_ok_sound_proof : delta_checked_ok_sound.
Proof.
  unfold delta_checked_ok_sound.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    b dp M J A q pre post out H.
  apply dsp_checked_ok; assumption.
Qed.
