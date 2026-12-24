(* Proofs for piece base-decide-completion-cp.
   Statements: Spec/base_decide_completion_cp.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas (prefix cpp_) are in this file. *)

From Stdlib Require Import List PeanoNat Lia Bool Relations.Relation_Operators.
From Stdlib Require Import Relations.Operators_Properties.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Spec.base_decide_completion_cp.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_completion_unify.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Newman's lemma, for any relation.                                   *)
(* ------------------------------------------------------------------ *)

Lemma cpp_newman (A : Type) (step : A -> A -> Prop) :
  well_founded (fun u v : A => step v u) ->
  (forall t a b : A, step t a -> step t b ->
     exists d : A, clos_refl_trans A step a d /\ clos_refl_trans A step b d) ->
  forall t a b : A,
    clos_refl_trans A step t a -> clos_refl_trans A step t b ->
    exists d : A, clos_refl_trans A step a d /\ clos_refl_trans A step b d.
Proof.
  intros Hwf Hlc.
  refine (well_founded_ind Hwf _ _).
  intros t IH a b Ha Hb.
  apply clos_rt_rt1n in Ha. apply clos_rt_rt1n in Hb.
  destruct Ha as [|a1 a Hta1 Ha1a].
  - exists b. split; [apply clos_rt1n_rt; exact Hb | apply rt_refl].
  - destruct Hb as [|b1 b Htb1 Hb1b].
    + exists a. split; [apply rt_refl |].
      apply rt_trans with a1; [apply rt_step; exact Hta1 | apply clos_rt1n_rt; exact Ha1a].
    + destruct (Hlc t a1 b1 Hta1 Htb1) as [d [Ha1d Hb1d]].
      destruct (IH a1 Hta1 a d (clos_rt1n_rt _ _ _ _ Ha1a) Ha1d) as [e1 [Hae1 Hde1]].
      destruct (IH b1 Htb1 b e1 (clos_rt1n_rt _ _ _ _ Hb1b)
                  (rt_trans _ _ _ _ _ Hb1d Hde1)) as [e2 [Hbe2 He1e2]].
      exists e2. split; [apply rt_trans with e1; assumption | exact Hbe2].
Qed.

Definition cp_newman_proof : cp_newman := cpp_newman.

Scheme cpp_prov_ind := Induction for provable Sort Prop
  with cpp_pargs_ind := Induction for provable_args Sort Prop.

Section CP.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation rule := (cp_rule V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation binds := (un_bindings V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation MA := (cp_match_acc Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation RW := (cp_rewrite1 Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation RR := (cp_rewrite_root Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation NF := (cp_nf Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation sub := (un_subst_of Vd).
  Local Abbreviation lk := (un_lookup Vd).
  Context {Ed : forall x y : En, {x = y} + {x <> y}}.
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation KS := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation PA := (provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation SO := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).

  (* ---------------------------------------------------------------- *)
  (* Generic facts on terms.                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_same_iff (u t : tm) :
    cp_same Vd Tyd Symd Fkd Attd Gend Skd Objd u t = true <-> u = t.
  Proof. unfold cp_same. apply term_eqb_correct_proof. Qed.

  Lemma cpp_subst_ext_on (σ τ : V -> tm) (t : tm) :
    (forall z, In z (un_vars t) -> σ z = τ z) -> tm_subst σ t = tm_subst τ t.
  Proof.
    revert σ τ.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind;
      intros σ τ H.
    - apply H. left. reflexivity.
    - rewrite !ucu_subst_sym. f_equal. apply map_ext_in. intros a Ha.
      rewrite Forall_forall in IH. apply IH; [exact Ha|].
      intros z Hz. apply H. rewrite ucu_un_vars_sym. apply in_flat_map.
      exists a. split; assumption.
    - cbn [tm_subst]. f_equal. apply IH. exact H.
    - cbn [tm_subst]. f_equal. apply IH. exact H.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Matching.                                                         *)
  (* ---------------------------------------------------------------- *)

  Definition cpp_mlist :=
    fix go (ps ts : list tm) (acc : binds) {struct ps} : option binds :=
      match ps, ts with
      | [], [] => Some acc
      | p1 :: ps', t1 :: ts' =>
          match MA p1 t1 acc with
          | Some acc' => go ps' ts' acc'
          | None => None
          end
      | _, _ => None
      end.

  Lemma cpp_ma_sym (f g : Sym) (ps ts : list tm) (acc : binds) :
    MA (t_sym f ps) (t_sym g ts) acc =
    if Symd f g then cpp_mlist ps ts acc else None.
  Proof. reflexivity. Qed.

  Definition cpp_ext (a b : binds) : Prop :=
    forall x u, lk x a = Some u -> lk x b = Some u.

  Lemma cpp_ext_refl (a : binds) : cpp_ext a a.
  Proof. intros x u H. exact H. Qed.

  Lemma cpp_ext_trans (a b c : binds) : cpp_ext a b -> cpp_ext b c -> cpp_ext a c.
  Proof. intros H1 H2 x u H. apply H2, H1, H. Qed.

  Definition cpp_mok (p t : tm) (acc acc' : binds) : Prop :=
    cpp_ext acc acc' /\
    forall acc'', cpp_ext acc' acc'' -> tm_subst (sub acc'') p = t.

  Lemma cpp_match_acc_ok (p : tm) :
    forall t acc acc', MA p t acc = Some acc' -> cpp_mok p t acc acc'.
  Proof.
    induction p as [x | f ps IH | a p IH | k p IH | g | s | o ty] using ucu_ind;
      intros t acc acc' H.
    - cbn [cp_match_acc] in H.
      destruct (lk x acc) as [u|] eqn:E.
      + destruct (cp_same Vd Tyd Symd Fkd Attd Gend Skd Objd u t) eqn:Es;
          [|discriminate H].
        apply cpp_same_iff in Es. subst u. injection H as <-.
        split; [apply cpp_ext_refl|].
        intros acc'' Hx. cbn [tm_subst]. unfold un_subst_of.
        rewrite (Hx x t E). reflexivity.
      + injection H as <-. split.
        * intros y u Hy. cbn [un_lookup].
          destruct (Vd y x) as [e|n]; [subst y; rewrite E in Hy; discriminate Hy | exact Hy].
        * intros acc'' Hx. cbn [tm_subst]. unfold un_subst_of.
          rewrite (Hx x t); [reflexivity|].
          cbn [un_lookup]. destruct (Vd x x) as [_|n]; [reflexivity | contradiction n; reflexivity].
    - destruct t as [| g ts | | | | |]; try discriminate H.
      rewrite cpp_ma_sym in H. destruct (Symd f g) as [e|n]; [subst g|discriminate H].
      assert (L : forall ts acc acc', cpp_mlist ps ts acc = Some acc' ->
                  cpp_ext acc acc' /\
                  forall acc'', cpp_ext acc' acc'' -> map (tm_subst (sub acc'')) ps = ts).
      { clear H acc acc' ts.
        induction IH as [|p ps Hp HF IHl]; intros [|t ts] acc acc' H;
          cbn [cpp_mlist] in H; try discriminate H.
        - injection H as <-. split; [apply cpp_ext_refl | reflexivity].
        - change (match MA p t acc with Some acc1 => cpp_mlist ps ts acc1
                  | None => None end = Some acc') in H.
          destruct (MA p t acc) as [acc1|] eqn:E1; [|discriminate H].
          destruct (Hp t acc acc1 E1) as [X1 S1].
          destruct (IHl ts acc1 acc' H) as [X2 S2].
          split; [exact (cpp_ext_trans _ _ _ X1 X2)|].
          intros acc'' H3. cbn [map]. f_equal.
          + apply S1. exact (cpp_ext_trans _ _ _ X2 H3).
          + apply S2. exact H3. }
      destruct (L ts acc acc' H) as [X S]. split; [exact X|].
      intros acc'' H3. rewrite ucu_subst_sym. f_equal. apply S. exact H3.
    - destruct t as [| | b t | | | |]; try discriminate H.
      cbn [cp_match_acc] in H. destruct (Attd a b) as [e|n]; [subst b|discriminate H].
      destruct (IH t acc acc' H) as [X S]. split; [exact X|].
      intros acc'' H3. cbn [tm_subst]. f_equal. apply S. exact H3.
    - destruct t as [| | | k' t | | |]; try discriminate H.
      cbn [cp_match_acc] in H. destruct (Fkd k k') as [e|n]; [subst k'|discriminate H].
      destruct (IH t acc acc' H) as [X S]. split; [exact X|].
      intros acc'' H3. cbn [tm_subst]. f_equal. apply S. exact H3.
    - destruct t; try discriminate H. cbn [cp_match_acc] in H.
      destruct (Gend g g0) as [e|n]; [subst g0|discriminate H]. injection H as <-.
      split; [apply cpp_ext_refl | reflexivity].
    - destruct t; try discriminate H. cbn [cp_match_acc] in H.
      destruct (Skd s s0) as [e|n]; [subst s0|discriminate H]. injection H as <-.
      split; [apply cpp_ext_refl | reflexivity].
    - destruct t; try discriminate H. cbn [cp_match_acc] in H.
      destruct (Tyd ty ty0) as [e|n]; [subst ty0|discriminate H].
      destruct (Objd o o0) as [e|n]; [subst o0|discriminate H]. injection H as <-.
      split; [apply cpp_ext_refl | reflexivity].
  Qed.

  Lemma cpp_match_some (p t : tm) (b : binds) :
    cp_match Vd Tyd Symd Fkd Attd Gend Skd Objd p t = Some b ->
    tm_subst (sub b) p = t.
  Proof.
    intro H. destruct (cpp_match_acc_ok p t [] b H) as [_ S].
    apply S. apply cpp_ext_refl.
  Qed.

  Definition cpp_cons (σ : V -> tm) (acc : binds) : Prop :=
    forall x u, lk x acc = Some u -> σ x = u.

  Lemma cpp_match_acc_complete (p : tm) :
    forall σ acc, cpp_cons σ acc ->
    exists acc', MA p (tm_subst σ p) acc = Some acc' /\ cpp_cons σ acc'.
  Proof.
    induction p as [x | f ps IH | a p IH | k p IH | g | s | o ty] using ucu_ind;
      intros σ acc Hc.
    - cbn [cp_match_acc tm_subst].
      destruct (lk x acc) as [u|] eqn:E.
      + rewrite (Hc x u E).
        rewrite (proj2 (cpp_same_iff u u) eq_refl). exists acc. split; [reflexivity|exact Hc].
      + exists ((x, σ x) :: acc). split; [reflexivity|].
        intros y u Hy. cbn [un_lookup] in Hy.
        destruct (Vd y x) as [e|n]; [subst y; injection Hy as <-; reflexivity | exact (Hc y u Hy)].
    - rewrite ucu_subst_sym, cpp_ma_sym.
      destruct (Symd f f) as [_|n]; [|contradiction n; reflexivity].
      clear f. revert acc Hc.
      induction IH as [|p ps Hp HF IHl]; intros acc Hc.
      + exists acc. split; [reflexivity|exact Hc].
      + cbn [map].
        change (exists acc', match MA p (tm_subst σ p) acc with
                  Some acc1 => cpp_mlist ps (map (tm_subst σ) ps) acc1
                | None => None end = Some acc' /\ cpp_cons σ acc').
        destruct (Hp σ acc Hc) as [acc1 [E1 H1]]. rewrite E1.
        exact (IHl acc1 H1).
    - cbn [cp_match_acc tm_subst]. destruct (Attd a a) as [_|n]; [|contradiction n; reflexivity].
      exact (IH σ acc Hc).
    - cbn [cp_match_acc tm_subst]. destruct (Fkd k k) as [_|n]; [|contradiction n; reflexivity].
      exact (IH σ acc Hc).
    - cbn [cp_match_acc tm_subst]. destruct (Gend g g) as [_|n]; [|contradiction n; reflexivity].
      exists acc. split; [reflexivity|exact Hc].
    - cbn [cp_match_acc tm_subst]. destruct (Skd s s) as [_|n]; [|contradiction n; reflexivity].
      exists acc. split; [reflexivity|exact Hc].
    - cbn [cp_match_acc tm_subst]. destruct (Tyd ty ty) as [_|n]; [|contradiction n; reflexivity].
      destruct (Objd o o) as [_|n]; [|contradiction n; reflexivity].
      exists acc. split; [reflexivity|exact Hc].
  Qed.

  Lemma cpp_match_none (p t : tm) :
    cp_match Vd Tyd Symd Fkd Attd Gend Skd Objd p t = None ->
    forall σ : V -> tm, tm_subst σ p <> t.
  Proof.
    intros H σ E. subst t.
    assert (H0 : cpp_cons σ []) by (intros x u Hx; discriminate Hx).
    destruct (cpp_match_acc_complete p σ [] H0) as [acc' [E _]].
    unfold cp_match in H. rewrite H in E. discriminate E.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Closure of steps.                                                 *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_steps_sym (R : list rule) (f : Sym) (pre post : list tm) (u u' : tm) :
    cp_steps R u u' ->
    cp_steps R (t_sym f (pre ++ u :: post)) (t_sym f (pre ++ u' :: post)).
  Proof.
    induction 1 as [u u' H | u | u v w _ IH1 _ IH2].
    - apply rt_step. apply cs_sym. exact H.
    - apply rt_refl.
    - eapply rt_trans; eassumption.
  Qed.

  Lemma cpp_steps_att (R : list rule) (a : Att) (u u' : tm) :
    cp_steps R u u' -> cp_steps R (t_att a u) (t_att a u').
  Proof.
    induction 1 as [u u' H | u | u v w _ IH1 _ IH2].
    - apply rt_step. apply cs_att. exact H.
    - apply rt_refl.
    - eapply rt_trans; eassumption.
  Qed.

  Lemma cpp_steps_fk (R : list rule) (k : Fk) (u u' : tm) :
    cp_steps R u u' -> cp_steps R (t_fk k u) (t_fk k u').
  Proof.
    induction 1 as [u u' H | u | u v w _ IH1 _ IH2].
    - apply rt_step. apply cs_fk. exact H.
    - apply rt_refl.
    - eapply rt_trans; eassumption.
  Qed.

  Lemma cpp_steps_args (R : list rule) (f : Sym) (ts us : list tm) :
    Forall2 (cp_steps R) ts us ->
    forall pre, cp_steps R (t_sym f (pre ++ ts)) (t_sym f (pre ++ us)).
  Proof.
    induction 1 as [|x y ts us Hxy _ IH]; intro pre.
    - apply rt_refl.
    - apply rt_trans with (t_sym f (pre ++ y :: ts)).
      + apply cpp_steps_sym. exact Hxy.
      + specialize (IH (pre ++ [y])). rewrite <- !app_assoc in IH. exact IH.
  Qed.

  Lemma cpp_steps_args0 (R : list rule) (f : Sym) (ts us : list tm) :
    Forall2 (cp_steps R) ts us -> cp_steps R (t_sym f ts) (t_sym f us).
  Proof. intro H. exact (cpp_steps_args R f ts us H []). Qed.

  Lemma cpp_forall2_map (P : tm -> tm -> Prop) (g h : tm -> tm) (l : list tm) :
    Forall (fun a => P (g a) (h a)) l -> Forall2 P (map g l) (map h l).
  Proof. induction 1; cbn [map]; constructor; assumption. Qed.

  Lemma cpp_step_subst (R : list rule) (σ : V -> tm) (u v : tm) :
    cp_step R u v -> cp_step R (tm_subst σ u) (tm_subst σ v).
  Proof.
    induction 1 as [c l r δ Hin | f pre post u u' _ IH | a u u' _ IH | k u u' _ IH].
    - rewrite !ucu_subst_comp. apply cs_root with c. exact Hin.
    - rewrite !ucu_subst_sym, !map_app. cbn [map]. apply cs_sym. exact IH.
    - cbn [tm_subst]. apply cs_att. exact IH.
    - cbn [tm_subst]. apply cs_fk. exact IH.
  Qed.

  Lemma cpp_steps_subst (R : list rule) (σ : V -> tm) (u v : tm) :
    cp_steps R u v -> cp_steps R (tm_subst σ u) (tm_subst σ v).
  Proof.
    induction 1 as [u v H | u | u v w _ IH1 _ IH2].
    - apply rt_step. apply cpp_step_subst. exact H.
    - apply rt_refl.
    - eapply rt_trans; eassumption.
  Qed.

  Lemma cpp_steps_pointwise (R : list rule) (σ τ : V -> tm) :
    (forall x, cp_steps R (σ x) (τ x)) ->
    forall t, cp_steps R (tm_subst σ t) (tm_subst τ t).
  Proof.
    intros H t.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind.
    - apply H.
    - rewrite !ucu_subst_sym. apply cpp_steps_args0. apply cpp_forall2_map. exact IH.
    - cbn [tm_subst]. apply cpp_steps_att. exact IH.
    - cbn [tm_subst]. apply cpp_steps_fk. exact IH.
    - apply rt_refl.
    - apply rt_refl.
    - apply rt_refl.
  Qed.

  Lemma cpp_normal_steps (R : list rule) (u d : tm) :
    cp_normal R u -> cp_steps R u d -> u = d.
  Proof.
    intros Hn H. apply clos_rt_rt1n in H. destruct H as [|y z Hy _].
    - reflexivity.
    - exfalso. exact (Hn y Hy).
  Qed.

  Lemma cpp_normal_char (R : list rule) (t : tm) :
    (forall c l r σ, In (c, l, r) R -> tm_subst σ l <> t) ->
    (forall f pre post u, t = t_sym f (pre ++ u :: post) -> cp_normal R u) ->
    (forall a u, t = t_att a u -> cp_normal R u) ->
    (forall k u, t = t_fk k u -> cp_normal R u) ->
    cp_normal R t.
  Proof.
    intros H1 H2 H3 H4 t' Hs. revert H1 H2 H3 H4.
    destruct Hs as [c l r σ Hin | f pre post u u' Hu | a u u' Hu | k u u' Hu];
      intros H1 H2 H3 H4.
    - exact (H1 c l r σ Hin eq_refl).
    - exact (H2 f pre post u eq_refl u' Hu).
    - exact (H3 a u eq_refl u' Hu).
    - exact (H4 k u eq_refl u' Hu).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The computed step.                                                *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_rr_step (R0 R : list rule) (t t' : tm) :
    incl R R0 -> RR R t = Some t' -> cp_step R0 t t'.
  Proof.
    induction R as [|[[c l] r] R IH]; intros Hi H; cbn [cp_rewrite_root] in H.
    - discriminate H.
    - destruct (cp_match Vd Tyd Symd Fkd Attd Gend Skd Objd l t) as [b|] eqn:E.
      + injection H as <-. rewrite <- (cpp_match_some l t b E).
        apply cs_root with c. apply Hi. left. reflexivity.
      + apply IH; [| exact H]. intros q Hq. apply Hi. right. exact Hq.
  Qed.

  Lemma cpp_rr_none (R : list rule) (t : tm) :
    RR R t = None -> forall c l r σ, In (c, l, r) R -> tm_subst σ l <> t.
  Proof.
    induction R as [|[[c0 l0] r0] R IH]; intros H c l r σ Hin; [destruct Hin|].
    cbn [cp_rewrite_root] in H.
    destruct (cp_match Vd Tyd Symd Fkd Attd Gend Skd Objd l0 t) as [b|] eqn:E;
      [discriminate H|].
    destruct Hin as [Hq | Hin].
    - injection Hq as <- <- <-. exact (cpp_match_none l0 t E σ).
    - exact (IH H c l r σ Hin).
  Qed.

  Definition cpp_rwl (R : list rule) :=
    fix go (ts : list tm) : option (list tm) :=
      match ts with
      | [] => None
      | u :: ts' =>
          match RW R u with
          | Some u' => Some (u' :: ts')
          | None =>
              match go ts' with
              | Some ts'' => Some (u :: ts'')
              | None => None
              end
          end
      end.

  Lemma cpp_rw_sym (R : list rule) (f : Sym) (args : list tm) :
    RW R (t_sym f args) =
    match cpp_rwl R args with
    | Some args' => Some (t_sym f args')
    | None => RR R (t_sym f args)
    end.
  Proof. reflexivity. Qed.

  Lemma cpp_rwl_some (R : list rule) (args : list tm) :
    Forall (fun u => forall u', RW R u = Some u' -> cp_step R u u') args ->
    forall args', cpp_rwl R args = Some args' ->
    exists pre u u' post, args = pre ++ u :: post /\ args' = pre ++ u' :: post /\
                          cp_step R u u'.
  Proof.
    induction 1 as [|u ts Hu _ IH]; intros args' H; cbn [cpp_rwl] in H.
    - discriminate H.
    - change (match RW R u with
              | Some u' => Some (u' :: ts)
              | None => match cpp_rwl R ts with
                        | Some ts'' => Some (u :: ts'') | None => None end
              end = Some args') in H.
      destruct (RW R u) as [u'|] eqn:E.
      + injection H as <-. exists [], u, u', ts. split; [reflexivity|].
        split; [reflexivity|]. apply Hu. reflexivity.
      + destruct (cpp_rwl R ts) as [ts''|] eqn:E2; [|discriminate H].
        injection H as <-. destruct (IH ts'' eq_refl) as [pre [v [v' [post [A [B C]]]]]].
        exists (u :: pre), v, v', post. subst. split; [reflexivity|].
        split; [reflexivity | exact C].
  Qed.

  Lemma cpp_rwl_none (R : list rule) (args : list tm) :
    cpp_rwl R args = None -> Forall (fun u => RW R u = None) args.
  Proof.
    induction args as [|u ts IH]; intro H; [constructor|].
    change (match RW R u with
            | Some u' => Some (u' :: ts)
            | None => match cpp_rwl R ts with
                      | Some ts'' => Some (u :: ts'') | None => None end
            end = None) in H.
    destruct (RW R u) as [u'|] eqn:E; [discriminate H|].
    destruct (cpp_rwl R ts) as [ts''|] eqn:E2; [discriminate H|].
    constructor; [exact E | apply IH; reflexivity].
  Qed.

  Lemma cpp_rewrite1_step (R : list rule) (t : tm) :
    forall t', RW R t = Some t' -> cp_step R t t'.
  Proof.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind;
      intros t' H;
      try (cbn [cp_rewrite1] in H; exact (cpp_rr_step R R _ t' (incl_refl R) H)).
    - rewrite cpp_rw_sym in H. destruct (cpp_rwl R args) as [args'|] eqn:E.
      + injection H as <-. destruct (cpp_rwl_some R args IH args' E)
          as [pre [v [v' [post [A [B C]]]]]]. subst. apply cs_sym. exact C.
      + exact (cpp_rr_step R R _ t' (incl_refl R) H).
    - cbn [cp_rewrite1] in H. destruct (RW R u) as [u'|] eqn:E.
      + injection H as <-. apply cs_att. apply IH; reflexivity.
      + exact (cpp_rr_step R R _ t' (incl_refl R) H).
    - cbn [cp_rewrite1] in H. destruct (RW R u) as [u'|] eqn:E.
      + injection H as <-. apply cs_fk. apply IH; reflexivity.
      + exact (cpp_rr_step R R _ t' (incl_refl R) H).
  Qed.

  Lemma cpp_rewrite1_normal (R : list rule) (t : tm) :
    RW R t = None -> cp_normal R t.
  Proof.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind;
      intro H.
    - cbn [cp_rewrite1] in H. apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post u E. discriminate E.
      + intros a u E. discriminate E.
      + intros k u E. discriminate E.
    - rewrite cpp_rw_sym in H. destruct (cpp_rwl R args) as [args'|] eqn:E;
        [discriminate H|].
      apply cpp_rwl_none in E. apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f' pre post u Eq. injection Eq as <- Ea.
        assert (Hin : In u args) by (rewrite Ea; apply in_or_app; right; left; reflexivity).
        rewrite Forall_forall in IH, E. apply IH; [exact Hin | apply E; exact Hin].
      + intros a u Eq. discriminate Eq.
      + intros k u Eq. discriminate Eq.
    - cbn [cp_rewrite1] in H. destruct (RW R u) as [u'|] eqn:E; [discriminate H|].
      apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post v Eq. discriminate Eq.
      + intros a' v Eq. injection Eq as <- <-. apply IH; reflexivity.
      + intros k v Eq. discriminate Eq.
    - cbn [cp_rewrite1] in H. destruct (RW R u) as [u'|] eqn:E; [discriminate H|].
      apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post v Eq. discriminate Eq.
      + intros a v Eq. discriminate Eq.
      + intros k' v Eq. injection Eq as <- <-. apply IH; reflexivity.
    - cbn [cp_rewrite1] in H. apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post u E. discriminate E.
      + intros a u E. discriminate E.
      + intros k u E. discriminate E.
    - cbn [cp_rewrite1] in H. apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post u E. discriminate E.
      + intros a u E. discriminate E.
      + intros k u E. discriminate E.
    - cbn [cp_rewrite1] in H. apply cpp_normal_char.
      + exact (cpp_rr_none R _ H).
      + intros f pre post u E. discriminate E.
      + intros a u E. discriminate E.
      + intros k u E. discriminate E.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Normal forms.                                                     *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_nf_eq (fuel : nat) (R : list rule) (t : tm) :
    NF fuel R t =
    match RW R t with
    | None => Some (t, fuel)
    | Some t' => match fuel with O => None | S f => NF f R t' end
    end.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma cpp_nf_correct (fuel : nat) (R : list rule) :
    forall (f : nat) (t u : tm), NF fuel R t = Some (u, f) ->
    cp_steps R t u /\ cp_normal R u /\ f <= fuel.
  Proof.
    induction fuel as [|fuel IH]; intros f t u H; rewrite cpp_nf_eq in H;
      destruct (RW R t) as [t'|] eqn:E.
    - discriminate H.
    - injection H as <- <-. split; [apply rt_refl|].
      split; [apply cpp_rewrite1_normal; exact E | apply Nat.le_refl].
    - destruct (IH f t' u H) as [A [B C]]. split.
      + apply rt_trans with t'; [apply rt_step; apply cpp_rewrite1_step; exact E | exact A].
      + split; [exact B | lia].
    - injection H as <- <-. split; [apply rt_refl|].
      split; [apply cpp_rewrite1_normal; exact E | apply Nat.le_refl].
  Qed.

  Lemma cpp_nf_mono (fuel : nat) (R : list rule) :
    forall (fuel' f : nat) (t u : tm), fuel <= fuel' ->
    NF fuel R t = Some (u, f) -> NF fuel' R t = Some (u, f + (fuel' - fuel)).
  Proof.
    induction fuel as [|fuel IH]; intros fuel' f t u Hle H;
      rewrite cpp_nf_eq in H; rewrite cpp_nf_eq;
      destruct (RW R t) as [t'|] eqn:E.
    - discriminate H.
    - injection H as <- <-. f_equal. f_equal. lia.
    - destruct fuel' as [|fuel']; [lia|].
      rewrite (IH fuel' f t' u ltac:(lia) H). reflexivity.
    - injection H as <- <-. f_equal. f_equal. lia.
  Qed.

  Lemma cpp_nf_terminates (R : list rule) :
    cp_terminating R ->
    forall t, exists (fuel f : nat) (u : tm), NF fuel R t = Some (u, f).
  Proof.
    intros Hwf. refine (well_founded_ind Hwf _ _). intros t IH.
    destruct (RW R t) as [t'|] eqn:E.
    - destruct (IH t' (cpp_rewrite1_step R t t' E)) as [fuel [f [u H]]].
      exists (S fuel), f, u. rewrite cpp_nf_eq, E. exact H.
    - exists 0, 0, t. rewrite cpp_nf_eq, E. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Joining, the checker's fuel.                                      *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_all_join_correct (R : list rule) (cps : list (tm * tm)) :
    forall fuel, cp_all_join Vd Tyd Symd Fkd Attd Gend Skd Objd R fuel cps = Some true ->
    forall a b, In (a, b) cps -> cp_joinable R a b.
  Proof.
    induction cps as [|[u v] cps IH]; intros fuel H a b Hin; [destruct Hin|].
    cbn [cp_all_join] in H.
    destruct (NF fuel R u) as [[u' f1]|] eqn:E1; [|discriminate H].
    destruct (NF f1 R v) as [[v' f2]|] eqn:E2; [|discriminate H].
    destruct (cp_same Vd Tyd Symd Fkd Attd Gend Skd Objd u' v') eqn:Es; [|discriminate H].
    destruct Hin as [Eq | Hin].
    - injection Eq as <- <-. apply cpp_same_iff in Es. subst v'.
      exists u'. split; [exact (proj1 (cpp_nf_correct _ _ _ _ _ E1))
                        | exact (proj1 (cpp_nf_correct _ _ _ _ _ E2))].
    - exact (IH f2 H a b Hin).
  Qed.

  Lemma cpp_all_join_mono (R : list rule) (cps : list (tm * tm)) :
    forall fuel fuel', fuel <= fuel' ->
    cp_all_join Vd Tyd Symd Fkd Attd Gend Skd Objd R fuel cps = Some true ->
    cp_all_join Vd Tyd Symd Fkd Attd Gend Skd Objd R fuel' cps = Some true.
  Proof.
    induction cps as [|[u v] cps IH]; intros fuel fuel' Hle H; [reflexivity|].
    cbn [cp_all_join] in H |- *.
    destruct (NF fuel R u) as [[u' f1]|] eqn:E1; [|discriminate H].
    destruct (NF f1 R v) as [[v' f2]|] eqn:E2; [|discriminate H].
    rewrite (cpp_nf_mono fuel R fuel' f1 u u' Hle E1).
    rewrite (cpp_nf_mono f1 R (f1 + (fuel' - fuel)) f2 v v' ltac:(lia) E2).
    destruct (cp_same Vd Tyd Symd Fkd Attd Gend Skd Objd u' v'); [|discriminate H].
    apply IH with f2; [lia | exact H].
  Qed.

  Lemma cpp_check_mono (gt : tm -> tm -> bool) (ren : V -> V) (fuel fuel' : nat)
      (R : list rule) :
    fuel <= fuel' ->
    cp_check Vd Tyd Symd Fkd Attd Gend Skd Objd gt ren fuel R = cv_accepted ->
    cp_check Vd Tyd Symd Fkd Attd Gend Skd Objd gt ren fuel' R = cv_accepted.
  Proof.
    intros Hle H. unfold cp_check in H |- *.
    destruct (cp_decreasing gt R); [|discriminate H].
    destruct (cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd ren R) as [cps|];
      [|discriminate H].
    destruct (cp_all_join Vd Tyd Symd Fkd Attd Gend Skd Objd R fuel cps) as [[|]|] eqn:E;
      try discriminate H.
    rewrite (cpp_all_join_mono R cps fuel fuel' Hle E). reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A reduction order makes the rules terminate.                      *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_decreasing_terminates (gt : tm -> tm -> bool) (R : list rule) :
    cp_reduction_order gt -> cp_decreasing gt R = true -> cp_terminating R.
  Proof.
    intros [Hwf [Hsub Hctx]] Hdec.
    assert (Hst : forall u v, cp_step R u v -> gt u v = true).
    { induction 1 as [c l r σ Hin | f pre post u u' _ IH | a u u' _ IH | k u u' _ IH].
      - apply Hsub. unfold cp_decreasing in Hdec. rewrite forallb_forall in Hdec.
        exact (Hdec (c, l, r) Hin).
      - exact (proj2 (proj2 (Hctx u u' IH)) f pre post).
      - exact (proj1 (Hctx u u' IH) a).
      - exact (proj1 (proj2 (Hctx u u' IH)) k). }
    intro t. specialize (Hwf t). induction Hwf as [t _ IH].
    constructor. intros y Hy. apply IH. apply Hst. exact Hy.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Soundness: a step is a provable equality.                         *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_f2_in (P Q : tm -> srt -> Prop) (g : tm -> tm) (l : list tm) (ss : list srt) :
    Forall2 P l ss -> Forall2 Q (map g l) ss ->
    forall a, In a l -> exists s, P a s /\ Q (g a) s.
  Proof.
    induction 1 as [|a s l ss Ha _ IH]; intros HQ b Hb; [destruct Hb|].
    cbn [map] in HQ. inversion HQ as [|x y l' ss' Hq Hr]; subst.
    destruct Hb as [<- | Hb].
    - exists s. split; assumption.
    - exact (IH Hr b Hb).
  Qed.

  Lemma cpp_clk_in (x : V) (c : ctx) (s : srt) :
    ctx_lookup V Ty En Vd x c = Some s -> In (x, s) c.
  Proof.
    induction c as [|[y s'] c IH]; intro H; cbn [ctx_lookup] in H; [discriminate H|].
    destruct (Vd x y) as [<-|n].
    - injection H as <-. left. reflexivity.
    - right. apply IH. exact H.
  Qed.

  Lemma cpp_sort_vars (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt)))
      (c0 c : ctx) (σ : V -> tm) (l : tm) :
    forall s0, KS syms c0 l = Some s0 -> KS syms c (tm_subst σ l) = Some s0 ->
    forall x, In x (un_vars l) -> KS syms c (σ x) = ctx_lookup V Ty En Vd x c0.
  Proof.
    induction l as [y | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind;
      intros s0 H0 H1 x Hx.
    - cbn [un_vars] in Hx. destruct Hx as [<- | []]. cbn [tm_subst] in H1.
      rewrite H1. symmetry. exact H0.
    - rewrite ucu_subst_sym in H1.
      apply ucu_sort_sym_iff in H0. apply ucu_sort_sym_iff in H1.
      destruct H0 as [ss [E0 F0]]. destruct H1 as [ss' [E1 F1]].
      rewrite E0 in E1. injection E1 as <-.
      rewrite ucu_un_vars_sym in Hx. apply in_flat_map in Hx. destruct Hx as [a [Ha Hx]].
      destruct (cpp_f2_in _ _ _ _ _ F0 F1 a Ha) as [sa [Sa Sa']].
      rewrite Forall_forall in IH. exact (IH a Ha sa Sa Sa' x Hx).
    - cbn [tm_subst] in H1. apply ucu_sort_att_iff in H0. apply ucu_sort_att_iff in H1.
      destruct H0 as [s1 [E0 F0]]. destruct H1 as [s2 [E1 F1]].
      rewrite E0 in E1. injection E1 as <-.
      exact (IH s1 F0 F1 x Hx).
    - cbn [tm_subst] in H1. apply ucu_sort_fk_iff in H0. apply ucu_sort_fk_iff in H1.
      destruct H0 as [s1 [E0 F0]]. destruct H1 as [s2 [E1 F1]].
      rewrite E0 in E1. injection E1 as <-.
      exact (IH s1 F0 F1 x Hx).
    - destruct Hx.
    - destruct Hx.
    - destruct Hx.
  Qed.

  Lemma cpp_sort_nonvar (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt)))
      (c0 c : ctx) (σ : V -> tm) (l : tm) (s0 s : srt) :
    term_is_var l = false ->
    KS syms c0 l = Some s0 -> KS syms c (tm_subst σ l) = Some s -> s = s0.
  Proof.
    intros Hnv H0 H1.
    destruct l as [y | f args | a u | k u | g | sk | o ty].
    - discriminate Hnv.
    - rewrite ucu_subst_sym in H1.
      apply ucu_sort_sym_iff in H0. apply ucu_sort_sym_iff in H1.
      destruct H0 as [ss [E0 _]]. destruct H1 as [ss' [E1 _]].
      rewrite E0 in E1. injection E1 as _ E. symmetry. exact E.
    - cbn [tm_subst] in H1. apply ucu_sort_att_iff in H0. apply ucu_sort_att_iff in H1.
      destruct H0 as [s1 [E0 _]]. destruct H1 as [s2 [E1 _]].
      rewrite E0 in E1. injection E1 as _ E. symmetry. exact E.
    - cbn [tm_subst] in H1. apply ucu_sort_fk_iff in H0. apply ucu_sort_fk_iff in H1.
      destruct H0 as [s1 [E0 _]]. destruct H1 as [s2 [E1 _]].
      rewrite E0 in E1. injection E1 as _ E. symmetry. exact E.
    - cbn [tm_subst] in H1.
      assert (Eq : KS syms c (t_gen g) = KS syms c0 (t_gen g)) by reflexivity.
      congruence.
    - cbn [tm_subst] in H1.
      assert (Eq : KS syms c (t_sk sk) = KS syms c0 (t_sk sk)) by reflexivity.
      congruence.
    - cbn [tm_subst] in H1.
      assert (Eq : KS syms c (t_obj o ty) = KS syms c0 (t_obj o ty)) by reflexivity.
      congruence.
  Qed.

  Lemma cpp_pargs_refl (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c : ctx)
      (l : list tm) (ss : list srt) :
    ctx_declared th c ->
    Forall2 (fun u s => KS (kb_syms th) c u = Some s) l ss -> PA th c l l.
  Proof.
    intros Hd. induction 1 as [|a s l ss Ha _ IH]; constructor; [|exact IH].
    eapply pv_refl; [exact Hd | exact Ha].
  Qed.

  Lemma cpp_pargs_app (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c : ctx)
      (l1 l2 m1 m2 : list tm) :
    PA th c l1 l2 -> PA th c m1 m2 -> PA th c (l1 ++ m1) (l2 ++ m2).
  Proof.
    induction 1 as [c' | c' t u ts us Htu _ IH]; intro Hm; [exact Hm|].
    cbn [app]. constructor; [exact Htu | apply IH; exact Hm].
  Qed.

  Lemma cpp_step_sound (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (R : list rule) (c : ctx) :
    cp_rules_provable Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th R ->
    cp_rules_fit_contexts R ->
    ctx_declared th c ->
    forall t t', cp_step R t t' ->
    forall s, SO th c t = Some s -> PV th c t t'.
  Proof.
    intros Hprov Hfit Hd t t' Hst.
    induction Hst as [c0 l r σ Hin | f pre post u u' _ IH | a u u' _ IH | k u u' _ IH];
      intros s Hs.
    - destruct (Hfit c0 l r Hin) as [Hnv Hvars].
      pose proof (Hprov c0 l r Hin) as Hp.
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c0 l r Hp)
        as [Hd0 [s0 [Sl Sr]]].
      unfold sort_of in Sl, Hs.
      pose proof (cpp_sort_nonvar _ c0 c σ l s0 s Hnv Sl Hs) as Es. subst s.
      eapply pv_subst; [exact Hp | exact Hd |].
      intros x s' Hx. unfold sort_of in Hx |- *.
      rewrite (cpp_sort_vars _ c0 c σ l s0 Sl Hs x); [exact Hx|].
      apply (Hvars x s'). apply cpp_clk_in. exact Hx.
    - pose proof Hs as Hs0. unfold sort_of in Hs. apply ucu_sort_sym_iff in Hs.
      destruct Hs as [ss [E F]].
      apply Forall2_app_inv_l in F. destruct F as [l1 [l2 [F1 [F2 ->]]]].
      inversion F2 as [|x su y ss2 Hu Hpost]; subst.
      pose proof (IH su Hu) as Pu.
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c u u' Pu)
        as [_ [s1 [S1 S2]]].
      unfold sort_of in S1, S2. rewrite Hu in S1. injection S1 as <-.
      eapply pv_sym; [exact Hd | | exact Hs0 |].
      + apply cpp_pargs_app; [exact (cpp_pargs_refl th c pre l1 Hd F1)|].
        constructor; [exact Pu | exact (cpp_pargs_refl th c post ss2 Hd Hpost)].
      + unfold sort_of. apply ucu_sort_sym_iff. exists (l1 ++ su :: ss2).
        split; [exact E|]. apply Forall2_app; [exact F1|]. constructor; assumption.
    - pose proof Hs as Hs0. unfold sort_of in Hs. apply ucu_sort_att_iff in Hs.
      destruct Hs as [su [E Hu]].
      pose proof (IH su Hu) as Pu.
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c u u' Pu)
        as [_ [s1 [S1 S2]]].
      unfold sort_of in S1, S2. rewrite Hu in S1. injection S1 as <-.
      eapply pv_att; [exact Pu | exact Hs0 |].
      unfold sort_of. apply ucu_sort_att_iff. exists su. split; assumption.
    - pose proof Hs as Hs0. unfold sort_of in Hs. apply ucu_sort_fk_iff in Hs.
      destruct Hs as [su [E Hu]].
      pose proof (IH su Hu) as Pu.
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c u u' Pu)
        as [_ [s1 [S1 S2]]].
      unfold sort_of in S1, S2. rewrite Hu in S1. injection S1 as <-.
      eapply pv_fk; [exact Pu | exact Hs0 |].
      unfold sort_of. apply ucu_sort_fk_iff. exists su. split; assumption.
  Qed.

  Lemma cpp_steps_sound (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (R : list rule) (c : ctx) :
    cp_rules_provable Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th R ->
    cp_rules_fit_contexts R ->
    ctx_declared th c ->
    forall t t', cp_steps R t t' ->
    forall s, SO th c t = Some s -> PV th c t t'.
  Proof.
    intros Hprov Hfit Hd t t' Hst.
    induction Hst as [x y Hxy | x | x y z _ IH1 _ IH2]; intros s Hs.
    - exact (cpp_step_sound th R c Hprov Hfit Hd x y Hxy s Hs).
    - eapply pv_refl; [exact Hd | exact Hs].
    - pose proof (IH1 s Hs) as P1.
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c x y P1)
        as [_ [s1 [S1 S2]]].
      rewrite Hs in S1. injection S1 as <-.
      eapply pv_trans; [exact P1 | exact (IH2 s S2)].
  Qed.

  Lemma cpp_same_nf_provable (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (R : list rule) (c : ctx) (u v w : tm) (f1 f2 g1 g2 : nat) :
    cp_rules_provable Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th R ->
    cp_rules_fit_contexts R ->
    question_ok Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th c u v ->
    NF f1 R u = Some (w, g1) -> NF f2 R v = Some (w, g2) ->
    PV th c u v.
  Proof.
    intros Hprov Hfit [Hd [s [Su Sv]]] H1 H2.
    destruct (cpp_nf_correct f1 R g1 u w H1) as [A _].
    destruct (cpp_nf_correct f2 R g2 v w H2) as [B _].
    eapply pv_trans.
    - exact (cpp_steps_sound th R c Hprov Hfit Hd u w A s Su).
    - apply pv_symm. exact (cpp_steps_sound th R c Hprov Hfit Hd v w B s Sv).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Provable equalities are convertible.                              *)
  (* ---------------------------------------------------------------- *)

  Lemma cpp_conv_sym (R : list rule) (f : Sym) (pre post : list tm) (u u' : tm) :
    cp_conv R u u' ->
    cp_conv R (t_sym f (pre ++ u :: post)) (t_sym f (pre ++ u' :: post)).
  Proof.
    induction 1 as [u u' H | u | u v _ IH | u v w _ IH1 _ IH2].
    - apply rst_step. apply cs_sym. exact H.
    - apply rst_refl.
    - apply rst_sym. exact IH.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma cpp_conv_att (R : list rule) (a : Att) (u u' : tm) :
    cp_conv R u u' -> cp_conv R (t_att a u) (t_att a u').
  Proof.
    induction 1 as [u u' H | u | u v _ IH | u v w _ IH1 _ IH2].
    - apply rst_step. apply cs_att. exact H.
    - apply rst_refl.
    - apply rst_sym. exact IH.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma cpp_conv_fk (R : list rule) (k : Fk) (u u' : tm) :
    cp_conv R u u' -> cp_conv R (t_fk k u) (t_fk k u').
  Proof.
    induction 1 as [u u' H | u | u v _ IH | u v w _ IH1 _ IH2].
    - apply rst_step. apply cs_fk. exact H.
    - apply rst_refl.
    - apply rst_sym. exact IH.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma cpp_conv_subst (R : list rule) (σ : V -> tm) (u v : tm) :
    cp_conv R u v -> cp_conv R (tm_subst σ u) (tm_subst σ v).
  Proof.
    induction 1 as [u v H | u | u v _ IH | u v w _ IH1 _ IH2].
    - apply rst_step. apply cpp_step_subst. exact H.
    - apply rst_refl.
    - apply rst_sym. exact IH.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma cpp_conv_args (R : list rule) (f : Sym) (ts us : list tm) :
    Forall2 (cp_conv R) ts us ->
    forall pre, cp_conv R (t_sym f (pre ++ ts)) (t_sym f (pre ++ us)).
  Proof.
    induction 1 as [|x y ts us Hxy _ IH]; intro pre.
    - apply rst_refl.
    - apply rst_trans with (t_sym f (pre ++ y :: ts)).
      + apply cpp_conv_sym. exact Hxy.
      + specialize (IH (pre ++ [y])). rewrite <- !app_assoc in IH. exact IH.
  Qed.

  Lemma cpp_provable_convertible (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (R : list rule) :
    cp_eqs_convertible th R ->
    forall c u v, PV th c u v -> cp_conv R u v.
  Proof.
    intros Heqs c u v H.
    refine (cpp_prov_ind _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th
              (fun c u v _ => cp_conv R u v)
              (fun c us vs _ => Forall2 (cp_conv R) us vs)
              _ _ _ _ _ _ _ _ _ _ c u v H).
    - intros. apply rst_refl.
    - intros c0 t t' _ IH. apply rst_sym. exact IH.
    - intros c0 t t' t'' _ IH1 _ IH2. eapply rst_trans; eassumption.
    - intros c0 l r s Hin _ _ _. exact (Heqs c0 l r Hin).
    - intros c0 f ts us s _ _ IH _ _. exact (cpp_conv_args R f ts us IH []).
    - intros c0 a u0 u' s _ IH _ _. apply cpp_conv_att. exact IH.
    - intros c0 k u0 u' s _ IH _ _. apply cpp_conv_fk. exact IH.
    - intros gamma theta t t' σ _ IH _ _. apply cpp_conv_subst. exact IH.
    - intros. constructor.
    - intros c0 t u0 ts us _ IH1 _ IH2. constructor; assumption.
  Qed.

  Lemma cpp_steps_conv (R : list rule) (u v : tm) : cp_steps R u v -> cp_conv R u v.
  Proof.
    induction 1 as [u v H | u | u v w _ IH1 _ IH2].
    - apply rst_step. exact H.
    - apply rst_refl.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma cpp_conv_join (R : list rule) :
    cp_confluent R -> forall a b, cp_conv R a b -> cp_joinable R a b.
  Proof.
    intros Hc a b H.
    induction H as [u v H | u | u v _ IH | u v w _ IH1 _ IH2].
    - exists v. split; [apply rt_step; exact H | apply rt_refl].
    - exists u. split; apply rt_refl.
    - destruct IH as [d [A B]]. exists d. split; assumption.
    - destruct IH1 as [d1 [A1 B1]]. destruct IH2 as [d2 [A2 B2]].
      destruct (Hc v d1 d2 B1 A2) as [e [C1 C2]].
      exists e. split; eapply rt_trans; eassumption.
  Qed.

  Lemma cpp_not_provable (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (R : list rule) (c : ctx) (u v u' v' : tm) (f1 f2 g1 g2 : nat) :
    cp_confluent R -> cp_eqs_convertible th R ->
    NF f1 R u = Some (u', g1) -> NF f2 R v = Some (v', g2) -> u' <> v' ->
    ~ PV th c u v.
  Proof.
    intros Hc Heqs H1 H2 Hne Hp.
    destruct (cpp_nf_correct f1 R g1 u u' H1) as [A [An _]].
    destruct (cpp_nf_correct f2 R g2 v v' H2) as [B [Bn _]].
    assert (Hcv : cp_conv R u' v').
    { apply rst_trans with u; [apply rst_sym; apply cpp_steps_conv; exact A|].
      apply rst_trans with v; [exact (cpp_provable_convertible th R Heqs c u v Hp)|].
      apply cpp_steps_conv; exact B. }
    destruct (cpp_conv_join R Hc u' v' Hcv) as [d [D1 D2]].
    apply Hne. rewrite (cpp_normal_steps R u' d An D1).
    symmetry. exact (cpp_normal_steps R v' d Bn D2).
  Qed.

  Lemma cpp_confluent_unique (R : list rule) :
    cp_confluent R -> cp_unique_normal_forms R.
  Proof.
    intros Hc t u v Hu Hv Nu Nv.
    destruct (Hc t u v Hu Hv) as [d [A B]].
    rewrite (cpp_normal_steps R u d Nu A). symmetry. exact (cpp_normal_steps R v d Nv B).
  Qed.

  Lemma cpp_lc_confluent (R : list rule) :
    cp_terminating R -> cp_locally_confluent R -> cp_confluent R.
  Proof.
    intros Ht Hl. exact (cpp_newman tm (cp_step R) Ht Hl).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Contexts with one hole.                                           *)
  (* ---------------------------------------------------------------- *)

  Inductive cpp_ctx : Type :=
  | cx_hole : cpp_ctx
  | cx_sym : Sym -> list tm -> cpp_ctx -> list tm -> cpp_ctx
  | cx_att : Att -> cpp_ctx -> cpp_ctx
  | cx_fk : Fk -> cpp_ctx -> cpp_ctx.

  Fixpoint cpp_fill (C : cpp_ctx) (w : tm) : tm :=
    match C with
    | cx_hole => w
    | cx_sym f pre C' post => t_sym f (pre ++ cpp_fill C' w :: post)
    | cx_att a C' => t_att a (cpp_fill C' w)
    | cx_fk k C' => t_fk k (cpp_fill C' w)
    end.

  Fixpoint cpp_sctx (σ : V -> tm) (C : cpp_ctx) : cpp_ctx :=
    match C with
    | cx_hole => cx_hole
    | cx_sym f pre C' post =>
        cx_sym f (map (tm_subst σ) pre) (cpp_sctx σ C') (map (tm_subst σ) post)
    | cx_att a C' => cx_att a (cpp_sctx σ C')
    | cx_fk k C' => cx_fk k (cpp_sctx σ C')
    end.

  Fixpoint cpp_comp (C C2 : cpp_ctx) : cpp_ctx :=
    match C with
    | cx_hole => C2
    | cx_sym f pre C' post => cx_sym f pre (cpp_comp C' C2) post
    | cx_att a C' => cx_att a (cpp_comp C' C2)
    | cx_fk k C' => cx_fk k (cpp_comp C' C2)
    end.

  Lemma cpp_fill_comp (C C2 : cpp_ctx) (w : tm) :
    cpp_fill (cpp_comp C C2) w = cpp_fill C (cpp_fill C2 w).
  Proof.
    induction C as [| f pre C IH post | a C IH | k C IH]; cbn [cpp_comp cpp_fill];
      [reflexivity | rewrite IH; reflexivity | rewrite IH; reflexivity
      | rewrite IH; reflexivity].
  Qed.

  Lemma cpp_fill_subst (σ : V -> tm) (C : cpp_ctx) (w : tm) :
    tm_subst σ (cpp_fill C w) = cpp_fill (cpp_sctx σ C) (tm_subst σ w).
  Proof.
    induction C as [| f pre C IH post | a C IH | k C IH]; cbn [cpp_sctx cpp_fill].
    - reflexivity.
    - rewrite ucu_subst_sym, map_app. cbn [map]. rewrite IH. reflexivity.
    - cbn [tm_subst]. rewrite IH. reflexivity.
    - cbn [tm_subst]. rewrite IH. reflexivity.
  Qed.

  Lemma cpp_step_fill (R : list rule) (C : cpp_ctx) (u v : tm) :
    cp_step R u v -> cp_step R (cpp_fill C u) (cpp_fill C v).
  Proof.
    intro H. induction C as [| f pre C IH post | a C IH | k C IH]; cbn [cpp_fill].
    - exact H.
    - apply cs_sym. exact IH.
    - apply cs_att. exact IH.
    - apply cs_fk. exact IH.
  Qed.

  Lemma cpp_step_char (R : list rule) (t b : tm) :
    cp_step R t b ->
    exists C c l r σ, In (c, l, r) R /\ t = cpp_fill C (tm_subst σ l) /\
                      b = cpp_fill C (tm_subst σ r).
  Proof.
    induction 1 as [c l r σ Hin | f pre post u u' _ IH | a u u' _ IH | k u u' _ IH].
    - exists cx_hole, c, l, r, σ. split; [exact Hin | split; reflexivity].
    - destruct IH as [C [c [l [r [σ [Hin [E1 E2]]]]]]].
      exists (cx_sym f pre C post), c, l, r, σ. cbn [cpp_fill].
      rewrite E1, E2. split; [exact Hin | split; reflexivity].
    - destruct IH as [C [c [l [r [σ [Hin [E1 E2]]]]]]].
      exists (cx_att a C), c, l, r, σ. cbn [cpp_fill].
      rewrite E1, E2. split; [exact Hin | split; reflexivity].
    - destruct IH as [C [c [l [r [σ [Hin [E1 E2]]]]]]].
      exists (cx_fk k C), c, l, r, σ. cbn [cpp_fill].
      rewrite E1, E2. split; [exact Hin | split; reflexivity].
  Qed.

  Lemma cpp_steps_ctx_pointwise (R : list rule) (σ τ : V -> tm) :
    (forall y, cp_steps R (σ y) (τ y)) ->
    forall C w, cp_steps R (cpp_fill (cpp_sctx σ C) w) (cpp_fill (cpp_sctx τ C) w).
  Proof.
    intros H C w.
    assert (Hl : forall l : list tm, Forall2 (cp_steps R) (map (tm_subst σ) l) (map (tm_subst τ) l)).
    { intro l. apply cpp_forall2_map. apply Forall_forall. intros a _.
      apply cpp_steps_pointwise. exact H. }
    induction C as [| f pre C IH post | a C IH | k C IH]; cbn [cpp_sctx cpp_fill].
    - apply rt_refl.
    - apply cpp_steps_args0. apply Forall2_app; [apply Hl|]. constructor; [exact IH | apply Hl].
    - apply cpp_steps_att. exact IH.
    - apply cpp_steps_fk. exact IH.
  Qed.

  Lemma cpp_vars_fill (D : cpp_ctx) (u : tm) (z : V) :
    In z (un_vars u) -> In z (un_vars (cpp_fill D u)).
  Proof.
    intro H. induction D as [| f pre D IH post | a D IH | k D IH]; cbn [cpp_fill].
    - exact H.
    - rewrite ucu_un_vars_sym. apply in_flat_map. exists (cpp_fill D u).
      split; [apply in_or_app; right; left; reflexivity | exact IH].
    - exact IH.
    - exact IH.
  Qed.

  Lemma cpp_sctx_ext (σ τ : V -> tm) (D : cpp_ctx) (u : tm) :
    (forall z, In z (un_vars (cpp_fill D u)) -> σ z = τ z) ->
    cpp_sctx σ D = cpp_sctx τ D.
  Proof.
    induction D as [| f pre D IH post | a D IH | k D IH]; cbn [cpp_fill cpp_sctx]; intro H.
    - reflexivity.
    - rewrite ucu_un_vars_sym in H.
      assert (Hm : forall a, In a (pre ++ cpp_fill D u :: post) ->
                   tm_subst σ a = tm_subst τ a).
      { intros a Ha. apply cpp_subst_ext_on. intros z Hz. apply H.
        apply in_flat_map. exists a. split; assumption. }
      f_equal.
      + apply map_ext_in. intros a Ha. apply Hm. apply in_or_app. left. exact Ha.
      + apply IH. intros z Hz. apply H. apply in_flat_map. exists (cpp_fill D u).
        split; [apply in_or_app; right; left; reflexivity | exact Hz].
      + apply map_ext_in. intros a Ha. apply Hm. apply in_or_app. right. right. exact Ha.
    - f_equal. apply IH. exact H.
    - f_equal. apply IH. exact H.
  Qed.

  (* Where a step sits in an instance of a left side: inside the left
     side (an overlap), or inside the term put for a variable. *)
  Lemma cpp_split (C : cpp_ctx) :
    forall (l : tm) (σ : V -> tm) (v : tm), tm_subst σ l = cpp_fill C v ->
    (exists D u, l = cpp_fill D u /\ term_is_var u = false /\
                 C = cpp_sctx σ D /\ tm_subst σ u = v) \/
    (exists D x C', l = cpp_fill D (t_var x) /\ σ x = cpp_fill C' v /\
                    C = cpp_comp (cpp_sctx σ D) C').
  Proof.
    induction C as [| f pre C IH post | a C IH | k C IH]; intros l σ v H;
      destruct l as [x | g args | a' u | k' u | g | sk | o ty].
    all: try (right; eexists cx_hole, _, _; split; [reflexivity|];
              split; [exact H | reflexivity]; fail).
    all: try (left; eexists cx_hole, _; split; [reflexivity|]; split; [reflexivity|];
              split; [reflexivity | exact H]; fail).
    all: try (cbn [tm_subst cpp_fill] in H; discriminate H).
    - rewrite ucu_subst_sym in H. cbn [cpp_fill] in H. injection H as Eg H. subst g.
      apply map_eq_app in H. destruct H as [A1 [A2 [-> [E1 E2]]]].
      apply map_eq_cons in E2. destruct E2 as [a [A3 [-> [Ea E3]]]].
      destruct (IH a σ v Ea) as [[D [u [-> [Hnv [-> Eu]]]]] | [D [x [C' [-> [Ex ->]]]]]].
      + left. exists (cx_sym f A1 D A3), u. split; [reflexivity|].
        split; [exact Hnv|]. split; [|exact Eu].
        cbn [cpp_sctx]. rewrite E1, E3. reflexivity.
      + right. exists (cx_sym f A1 D A3), x, C'. split; [reflexivity|].
        split; [exact Ex|]. cbn [cpp_sctx cpp_comp]. rewrite E1, E3. reflexivity.
    - cbn [tm_subst cpp_fill] in H. injection H as Ea H. subst a'.
      destruct (IH u σ v H) as [[D [w [-> [Hnv [-> Eu]]]]] | [D [x [C' [-> [Ex ->]]]]]].
      + left. exists (cx_att a D), w. split; [reflexivity|].
        split; [exact Hnv|]. split; [reflexivity | exact Eu].
      + right. exists (cx_att a D), x, C'. split; [reflexivity|].
        split; [exact Ex | reflexivity].
    - cbn [tm_subst cpp_fill] in H. injection H as Ek H. subst k'.
      destruct (IH u σ v H) as [[D [w [-> [Hnv [-> Eu]]]]] | [D [x [C' [-> [Ex ->]]]]]].
      + left. exists (cx_fk k D), w. split; [reflexivity|].
        split; [exact Hnv|]. split; [reflexivity | exact Eu].
      + right. exists (cx_fk k D), x, C'. split; [reflexivity|].
        split; [exact Ex | reflexivity].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The listed subterms, the overlaps, the critical pairs.            *)
  (* ---------------------------------------------------------------- *)

  Definition cpp_subgo (f : Sym) :=
    fix go (pre ts : list tm) {struct ts} : list (tm * (tm -> tm)) :=
      match ts with
      | [] => []
      | u :: ts' =>
          map (fun p => (fst p, fun w => t_sym f (pre ++ snd p w :: ts')))
              (cp_subterms u)
          ++ go (pre ++ [u]) ts'
      end.

  Lemma cpp_subgo_cons (f : Sym) (pre : list tm) (u : tm) (ts : list tm) :
    cpp_subgo f pre (u :: ts) =
    map (fun p => (fst p, fun w => t_sym f (pre ++ snd p w :: ts))) (cp_subterms u)
    ++ cpp_subgo f (pre ++ [u]) ts.
  Proof. reflexivity. Qed.

  Lemma cpp_subterms_sym (f : Sym) (args : list tm) :
    cp_subterms (t_sym f args) = (t_sym f args, fun w => w) :: cpp_subgo f [] args.
  Proof. reflexivity. Qed.

  Lemma cpp_subterms_att (a : Att) (u : tm) :
    cp_subterms (t_att a u) =
    (t_att a u, fun w => w) :: map (fun p => (fst p, fun w => t_att a (snd p w))) (cp_subterms u).
  Proof. reflexivity. Qed.

  Lemma cpp_subterms_fk (k : Fk) (u : tm) :
    cp_subterms (t_fk k u) =
    (t_fk k u, fun w => w) :: map (fun p => (fst p, fun w => t_fk k (snd p w))) (cp_subterms u).
  Proof. reflexivity. Qed.

  Lemma cpp_subgo_in (f : Sym) (a : tm) (post : list tm) (u : tm) (k0 : tm -> tm) :
    In (u, k0) (cp_subterms a) ->
    forall mid pre0, exists k, In (u, k) (cpp_subgo f pre0 (mid ++ a :: post)) /\
                    forall w, k w = t_sym f (pre0 ++ mid ++ k0 w :: post).
  Proof.
    intros H mid. induction mid as [|m mid IH]; intro pre0.
    - exists (fun w => t_sym f (pre0 ++ k0 w :: post)). cbn [app].
      rewrite cpp_subgo_cons. split; [|reflexivity].
      apply in_or_app. left. apply in_map_iff. exists (u, k0). split; [reflexivity | exact H].
    - destruct (IH (pre0 ++ [m])) as [k [Hk Ek]]. exists k. cbn [app].
      rewrite cpp_subgo_cons. split.
      + apply in_or_app. right. exact Hk.
      + intro w. rewrite Ek, <- app_assoc. reflexivity.
  Qed.

  Lemma cpp_subterms_complete (D : cpp_ctx) (u : tm) :
    term_is_var u = false ->
    exists k, In (u, k) (cp_subterms (cpp_fill D u)) /\ forall w, k w = cpp_fill D w.
  Proof.
    intro Hnv. induction D as [| f pre D IH post | a D IH | k D IH]; cbn [cpp_fill].
    - exists (fun w => w). split; [|reflexivity].
      destruct u as [x | g args | a u | k u | g | sk | o ty].
      + discriminate Hnv.
      + rewrite cpp_subterms_sym. left. reflexivity.
      + rewrite cpp_subterms_att. left. reflexivity.
      + rewrite cpp_subterms_fk. left. reflexivity.
      + left. reflexivity.
      + left. reflexivity.
      + left. reflexivity.
    - destruct IH as [k0 [Hk0 Ek0]].
      destruct (cpp_subgo_in f (cpp_fill D u) post u k0 Hk0 pre []) as [k [Hk Ek]].
      exists k. rewrite cpp_subterms_sym. split; [right; exact Hk|].
      intro w. rewrite Ek, Ek0. reflexivity.
    - destruct IH as [k0 [Hk0 Ek0]].
      exists (fun w => t_att a (k0 w)). rewrite cpp_subterms_att. split.
      + right. apply in_map_iff. exists (u, k0). split; [reflexivity | exact Hk0].
      + intro w. rewrite Ek0. reflexivity.
    - destruct IH as [k0 [Hk0 Ek0]].
      exists (fun w => t_fk k (k0 w)). rewrite cpp_subterms_fk. split.
      + right. apply in_map_iff. exists (u, k0). split; [reflexivity | exact Hk0].
      + intro w. rewrite Ek0. reflexivity.
  Qed.

  Lemma cpp_collect_in (xs : list (option (list (tm * tm)))) :
    forall cps, cp_collect xs = Some cps ->
    forall o, In o xs -> exists ps, o = Some ps /\ incl ps cps.
  Proof.
    induction xs as [|x xs IH]; intros cps H o Hin; [destruct Hin|].
    destruct x as [ps|]; cbn [cp_collect] in H; [|discriminate H].
    destruct (cp_collect xs) as [qs|] eqn:E; [|discriminate H].
    injection H as <-. destruct Hin as [<- | Hin].
    - exists ps. split; [reflexivity | apply incl_appl; apply incl_refl].
    - destruct (IH qs eq_refl o Hin) as [ps' [Eo Hi]].
      exists ps'. split; [exact Eo | apply incl_appr; exact Hi].
  Qed.

  Lemma cpp_overlaps_in (r1 l2 r2 : tm) (ss : list (tm * (tm -> tm))) :
    forall ps, cp_overlaps_at Vd Tyd Symd Fkd Attd Gend Skd Objd r1 l2 r2 ss = Some ps ->
    forall s k, In (s, k) ss ->
    forall b, unify Vd Tyd Symd Fkd Attd Gend Skd Objd s l2 = ur_mgu b ->
    In (un_apply Vd b r1, un_apply Vd b (k r2)) ps.
  Proof.
    induction ss as [|[s0 k0] ss IH]; intros ps H s k Hin b Hb; [destruct Hin|].
    cbn [cp_overlaps_at] in H.
    destruct (unify Vd Tyd Symd Fkd Attd Gend Skd Objd s0 l2) as [b0| |] eqn:Eu.
    - destruct (cp_overlaps_at Vd Tyd Symd Fkd Attd Gend Skd Objd r1 l2 r2 ss) as [qs|] eqn:E2;
        [|discriminate H].
      injection H as <-. destruct Hin as [Eq | Hin].
      + injection Eq as -> ->. rewrite Eu in Hb. injection Hb as ->. left. reflexivity.
      + right. exact (IH qs eq_refl s k Hin b Hb).
    - destruct Hin as [Eq | Hin].
      + injection Eq as -> ->. rewrite Eu in Hb. discriminate Hb.
      + exact (IH ps H s k Hin b Hb).
    - discriminate H.
  Qed.

  Definition cpp_theta (ren : V -> V) (L M : list V) (σ1 σ2 : V -> tm) (y : V) : tm :=
    if in_dec Vd y L then σ1 y
    else match find (fun z => if Vd (ren z) y then true else false) M with
         | Some z => σ2 z
         | None => t_var y
         end.

  Lemma cpp_theta_1 (ren : V -> V) (L M : list V) (σ1 σ2 : V -> tm) (y : V) :
    In y L -> cpp_theta ren L M σ1 σ2 y = σ1 y.
  Proof.
    intro H. unfold cpp_theta. destruct (in_dec Vd y L) as [_|n]; [reflexivity | contradiction].
  Qed.

  Lemma cpp_theta_2 (ren : V -> V) (L M : list V) (σ1 σ2 : V -> tm) (z : V) :
    (forall x y, ren x = ren y -> x = y) ->
    ~ In (ren z) L -> In z M -> cpp_theta ren L M σ1 σ2 (ren z) = σ2 z.
  Proof.
    intros Hinj Hn Hz. unfold cpp_theta.
    destruct (in_dec Vd (ren z) L) as [Hl|_]; [contradiction|].
    destruct (find (fun z0 => if Vd (ren z0) (ren z) then true else false) M) as [z'|] eqn:Ef.
    - apply find_some in Ef. destruct Ef as [_ Ef].
      destruct (Vd (ren z') (ren z)) as [e|n]; [|discriminate Ef].
      rewrite (Hinj z' z e). reflexivity.
    - exfalso. pose proof (find_none _ _ Ef z Hz) as Hf. cbv beta in Hf.
      destruct (Vd (ren z) (ren z)) as [_|n]; [discriminate Hf | apply n; reflexivity].
  Qed.

  Lemma cpp_core (ren : V -> V) (R : list rule) (cps : list (tm * tm)) :
    cp_renaming_apart ren R ->
    cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd ren R = Some cps ->
    (forall a b, In (a, b) cps -> cp_joinable R a b) ->
    forall c1 l1 r1 σ1 b, In (c1, l1, r1) R -> cp_step R (tm_subst σ1 l1) b ->
    cp_joinable R (tm_subst σ1 r1) b.
  Proof.
    intros [Hinj Hapart] Hcp Hj c1 l1 r1 σ1 b Hin1 Hst.
    destruct (cpp_step_char R _ _ Hst) as [C [c2 [l2 [r2 [σ2 [Hin2 [E1 ->]]]]]]].
    destruct (cpp_split C l1 σ1 (tm_subst σ2 l2) E1) as
      [[D [u [El1 [Hnv [EC Eu]]]]] | [D [x [C' [El1 [Ex EC]]]]]].
    - (* the step is inside the left side: a critical pair *)
      destruct (cpp_subterms_complete D u Hnv) as [k [Hk Hkf]].
      rewrite <- El1 in Hk.
      assert (Ho : In (cp_overlaps Vd Tyd Symd Fkd Attd Gend Skd Objd ren (c1, l1, r1) (c2, l2, r2))
                     (flat_map (fun p => map (fun q =>
                        cp_overlaps Vd Tyd Symd Fkd Attd Gend Skd Objd ren p q) R) R)).
      { apply in_flat_map. exists (c1, l1, r1). split; [exact Hin1|].
        apply in_map. exact Hin2. }
      unfold cp_critical_pairs in Hcp.
      destruct (cpp_collect_in _ _ Hcp _ Ho) as [ps [Eps Hincl]].
      change (cp_overlaps_at Vd Tyd Symd Fkd Attd Gend Skd Objd r1 (cp_rename ren l2)
                (cp_rename ren r2) (cp_subterms l1) = Some ps) in Eps.
      pose (L := un_vars l1 ++ un_vars r1).
      pose (M := un_vars l2 ++ un_vars r2).
      pose (θ := cpp_theta ren L M σ1 σ2).
      assert (Hren : forall t, (forall z, In z (un_vars t) -> In z M) ->
                     tm_subst θ (cp_rename ren t) = tm_subst σ2 t).
      { intros t Ht. unfold cp_rename. rewrite ucu_subst_comp. apply cpp_subst_ext_on.
        intros z Hz. cbn [tm_subst].
        exact (cpp_theta_2 ren L M σ1 σ2 z Hinj
                 (Hapart c1 c2 l1 r1 l2 r2 z Hin1 Hin2 (Ht z Hz)) (Ht z Hz)). }
      assert (HL2 : tm_subst θ (cp_rename ren l2) = tm_subst σ2 l2).
      { apply Hren. intros z Hz. apply in_or_app. left. exact Hz. }
      assert (HR2 : tm_subst θ (cp_rename ren r2) = tm_subst σ2 r2).
      { apply Hren. intros z Hz. apply in_or_app. right. exact Hz. }
      assert (Hl1 : forall z, In z (un_vars l1) -> θ z = σ1 z).
      { intros z Hz. apply cpp_theta_1. apply in_or_app. left. exact Hz. }
      assert (Hr1 : tm_subst θ r1 = tm_subst σ1 r1).
      { apply cpp_subst_ext_on. intros z Hz. apply cpp_theta_1.
        apply in_or_app. right. exact Hz. }
      assert (Hu : tm_subst θ u = tm_subst σ1 u).
      { apply cpp_subst_ext_on. intros z Hz. apply Hl1. rewrite El1.
        apply cpp_vars_fill. exact Hz. }
      assert (HD : cpp_sctx θ D = cpp_sctx σ1 D).
      { apply (cpp_sctx_ext θ σ1 D u). intros z Hz. apply Hl1. rewrite El1. exact Hz. }
      assert (Hunif : tm_subst θ u = tm_subst θ (cp_rename ren l2)).
      { rewrite Hu, HL2. exact Eu. }
      destruct (unify Vd Tyd Symd Fkd Attd Gend Skd Objd u (cp_rename ren l2)) as [b0| |] eqn:Eun.
      + pose proof (cpp_overlaps_in _ _ _ _ ps Eps u k Hk b0 Eun) as Hpin.
        apply Hincl in Hpin. destruct (Hj _ _ Hpin) as [d [J1 J2]].
        pose proof (unify_most_general_proof _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd
                      u (cp_rename ren l2) b0 θ Eun Hunif) as Hmg.
        assert (Happ : forall t, tm_subst θ (un_apply Vd b0 t) = tm_subst θ t).
        { intro t. unfold un_apply. rewrite ucu_subst_comp. apply ucu_subst_ext.
          intro z. symmetry. apply Hmg. }
        exists (tm_subst θ d). split.
        * rewrite <- Hr1, <- (Happ r1). apply cpp_steps_subst. exact J1.
        * assert (Eb : cpp_fill C (tm_subst σ2 r2) =
                       tm_subst θ (un_apply Vd b0 (k (cp_rename ren r2)))).
          { rewrite Happ, Hkf, cpp_fill_subst, HD, HR2, EC. reflexivity. }
          rewrite Eb. apply cpp_steps_subst. exact J2.
      + exfalso. exact (unify_none_no_unifier_proof _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend
                          Skd Objd u (cp_rename ren l2) Eun θ Hunif).
      + exfalso. exact (unify_steps_enough_proof _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend
                          Skd Objd u (cp_rename ren l2) Eun).
    - (* the step is inside the term put for a variable *)
      pose (w' := cpp_fill C' (tm_subst σ2 r2)).
      pose (σ' := fun y => if Vd y x then w' else σ1 y).
      assert (Hxs : cp_step R (σ1 x) w').
      { rewrite Ex. apply cpp_step_fill. apply cs_root with c2. exact Hin2. }
      assert (Hpw : forall y, cp_steps R (σ1 y) (σ' y)).
      { intro y. unfold σ'. destruct (Vd y x) as [->|n]; [apply rt_step; exact Hxs | apply rt_refl]. }
      exists (tm_subst σ' r1). split.
      + apply cpp_steps_pointwise. exact Hpw.
      + rewrite EC, cpp_fill_comp.
        apply rt_trans with (cpp_fill (cpp_sctx σ' D) w').
        * apply cpp_steps_ctx_pointwise. exact Hpw.
        * apply rt_step.
          assert (Eq : cpp_fill (cpp_sctx σ' D) w' = tm_subst σ' l1).
          { rewrite El1, cpp_fill_subst. cbn [tm_subst]. unfold σ'.
            destruct (Vd x x) as [_|n]; [reflexivity | contradiction n; reflexivity]. }
          rewrite Eq. apply cs_root with c1. exact Hin1.
  Qed.

  Lemma cpp_app_split (pre1 : list tm) :
    forall pre2 post1 post2 x y, pre1 ++ x :: post1 = pre2 ++ y :: post2 ->
    (pre1 = pre2 /\ x = y /\ post1 = post2) \/
    (exists mid, pre2 = pre1 ++ x :: mid /\ post1 = mid ++ y :: post2) \/
    (exists mid, pre1 = pre2 ++ y :: mid /\ post2 = mid ++ x :: post1).
  Proof.
    induction pre1 as [|p pre1 IH]; intros [|q pre2] post1 post2 x y H;
      cbn [app] in H; injection H as H1 H2.
    - left. subst. split; [reflexivity | split; reflexivity].
    - right. left. exists pre2. subst. split; reflexivity.
    - right. right. exists pre1. subst. split; reflexivity.
    - subst q. destruct (IH pre2 post1 post2 x y H2) as [[-> [-> ->]] | [[mid [-> ->]] | [mid [-> ->]]]].
      + left. split; [reflexivity | split; reflexivity].
      + right. left. exists mid. split; reflexivity.
      + right. right. exists mid. split; reflexivity.
  Qed.

  Lemma cpp_step_cases (R : list rule) (t b : tm) :
    cp_step R t b ->
    (exists c l r σ, In (c, l, r) R /\ t = tm_subst σ l /\ b = tm_subst σ r) \/
    (exists f pre post u u', t = t_sym f (pre ++ u :: post) /\
                             b = t_sym f (pre ++ u' :: post) /\ cp_step R u u') \/
    (exists a u u', t = t_att a u /\ b = t_att a u' /\ cp_step R u u') \/
    (exists k u u', t = t_fk k u /\ b = t_fk k u' /\ cp_step R u u').
  Proof.
    destruct 1 as [c l r σ Hin | f pre post u u' H | a u u' H | k u u' H].
    - left. exists c, l, r, σ. split; [exact Hin | split; reflexivity].
    - right. left. exists f, pre, post, u, u'. split; [reflexivity | split; [reflexivity | exact H]].
    - right. right. left. exists a, u, u'. split; [reflexivity | split; [reflexivity | exact H]].
    - right. right. right. exists k, u, u'. split; [reflexivity | split; [reflexivity | exact H]].
  Qed.

  Lemma cpp_join_flip (R : list rule) (a b : tm) : cp_joinable R a b -> cp_joinable R b a.
  Proof. intros [d [A B]]. exists d. split; assumption. Qed.

  Lemma cpp_critical_pair_lemma (ren : V -> V) (R : list rule) (cps : list (tm * tm)) :
    cp_renaming_apart ren R ->
    cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd ren R = Some cps ->
    (forall a b, In (a, b) cps -> cp_joinable R a b) ->
    cp_locally_confluent R.
  Proof.
    intros Hap Hcp Hj t a b H1. revert b.
    induction H1 as [c1 l1 r1 σ1 Hin1 | f pre post u u' H1 IH | a0 u u' H1 IH | k u u' H1 IH];
      intros b H2.
    - exact (cpp_core ren R cps Hap Hcp Hj c1 l1 r1 σ1 b Hin1 H2).
    - destruct (cpp_step_cases R _ _ H2) as
        [[c2 [l2 [r2 [σ2 [Hin2 [E1 ->]]]]]] |
         [[f' [pre' [post' [v [v' [E1 [-> Hv]]]]]]] |
          [[a' [v [v' [E1 [-> Hv]]]]] | [k' [v [v' [E1 [-> Hv]]]]]]]].
      + apply cpp_join_flip. apply (cpp_core ren R cps Hap Hcp Hj c2 l2 r2 σ2 _ Hin2).
        rewrite <- E1. apply cs_sym. exact H1.
      + injection E1 as <- E1.
        destruct (cpp_app_split pre pre' post post' u v E1) as
          [[<- [<- <-]] | [[mid [-> ->]] | [mid [-> ->]]]].
        * destruct (IH v' Hv) as [d [D1 D2]]. exists (t_sym f (pre ++ d :: post)).
          split; apply cpp_steps_sym; assumption.
        * exists (t_sym f (pre ++ u' :: mid ++ v' :: post')). split; apply rt_step.
          -- replace (pre ++ u' :: mid ++ v :: post') with ((pre ++ u' :: mid) ++ v :: post')
               by (rewrite <- app_assoc; reflexivity).
             replace (pre ++ u' :: mid ++ v' :: post') with ((pre ++ u' :: mid) ++ v' :: post')
               by (rewrite <- app_assoc; reflexivity).
             apply cs_sym. exact Hv.
          -- rewrite <- app_assoc. exact (cs_sym f pre (mid ++ v' :: post') u u' H1).
        * exists (t_sym f (pre' ++ v' :: mid ++ u' :: post)). split; apply rt_step.
          -- rewrite <- app_assoc. exact (cs_sym f pre' (mid ++ u' :: post) v v' Hv).
          -- replace (pre' ++ v' :: mid ++ u :: post) with ((pre' ++ v' :: mid) ++ u :: post)
               by (rewrite <- app_assoc; reflexivity).
             replace (pre' ++ v' :: mid ++ u' :: post) with ((pre' ++ v' :: mid) ++ u' :: post)
               by (rewrite <- app_assoc; reflexivity).
             apply cs_sym. exact H1.
      + discriminate E1.
      + discriminate E1.
    - destruct (cpp_step_cases R _ _ H2) as
        [[c2 [l2 [r2 [σ2 [Hin2 [E1 ->]]]]]] |
         [[f' [pre' [post' [v [v' [E1 [-> Hv]]]]]]] |
          [[a' [v [v' [E1 [-> Hv]]]]] | [k' [v [v' [E1 [-> Hv]]]]]]]].
      + apply cpp_join_flip. apply (cpp_core ren R cps Hap Hcp Hj c2 l2 r2 σ2 _ Hin2).
        rewrite <- E1. apply cs_att. exact H1.
      + discriminate E1.
      + injection E1 as <- <-. destruct (IH v' Hv) as [d [D1 D2]].
        exists (t_att a0 d). split; apply cpp_steps_att; assumption.
      + discriminate E1.
    - destruct (cpp_step_cases R _ _ H2) as
        [[c2 [l2 [r2 [σ2 [Hin2 [E1 ->]]]]]] |
         [[f' [pre' [post' [v [v' [E1 [-> Hv]]]]]]] |
          [[a' [v [v' [E1 [-> Hv]]]]] | [k' [v [v' [E1 [-> Hv]]]]]]]].
      + apply cpp_join_flip. apply (cpp_core ren R cps Hap Hcp Hj c2 l2 r2 σ2 _ Hin2).
        rewrite <- E1. apply cs_fk. exact H1.
      + discriminate E1.
      + discriminate E1.
      + injection E1 as <- <-. destruct (IH v' Hv) as [d [D1 D2]].
        exists (t_fk k d). split; apply cpp_steps_fk; assumption.
  Qed.

  Lemma cpp_unique_nf (ren : V -> V) (R : list rule) (cps : list (tm * tm)) :
    cp_terminating R -> cp_renaming_apart ren R ->
    cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd ren R = Some cps ->
    (forall a b, In (a, b) cps -> cp_joinable R a b) ->
    cp_confluent R /\ cp_unique_normal_forms R.
  Proof.
    intros Ht Hap Hcp Hj.
    pose proof (cpp_lc_confluent R Ht (cpp_critical_pair_lemma ren R cps Hap Hcp Hj)) as Hc.
    split; [exact Hc | exact (cpp_confluent_unique R Hc)].
  Qed.

  Lemma cpp_check_accepted (gt : tm -> tm -> bool) (ren : V -> V) (fuel : nat) (R : list rule) :
    cp_reduction_order gt -> cp_renaming_apart ren R ->
    cp_check Vd Tyd Symd Fkd Attd Gend Skd Objd gt ren fuel R = cv_accepted ->
    cp_terminating R /\ cp_confluent R /\ cp_unique_normal_forms R.
  Proof.
    intros Hgt Hap H. unfold cp_check in H.
    destruct (cp_decreasing gt R) eqn:Ed0; [|discriminate H].
    destruct (cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd ren R) as [cps|] eqn:Ec;
      [|discriminate H].
    destruct (cp_all_join Vd Tyd Symd Fkd Attd Gend Skd Objd R fuel cps) as [[|]|] eqn:Ea;
      try discriminate H.
    pose proof (cpp_decreasing_terminates gt R Hgt Ed0) as Ht.
    split; [exact Ht|].
    exact (cpp_unique_nf ren R cps Ht Hap Ec (cpp_all_join_correct R cps fuel Ea)).
  Qed.

End CP.

(* ------------------------------------------------------------------ *)
(* The propositions.                                            *)
(* ------------------------------------------------------------------ *)

Lemma cp_match_some_proof : cp_match_some.
Proof. unfold cp_match_some. intros. eapply cpp_match_some. eassumption. Qed.

Lemma cp_match_none_proof : cp_match_none.
Proof. unfold cp_match_none. intros. eapply cpp_match_none. eassumption. Qed.

Lemma cp_rewrite1_step_proof : cp_rewrite1_step.
Proof. unfold cp_rewrite1_step. intros. eapply cpp_rewrite1_step. eassumption. Qed.

Lemma cp_rewrite1_normal_proof : cp_rewrite1_normal.
Proof. unfold cp_rewrite1_normal. intros. eapply cpp_rewrite1_normal. eassumption. Qed.

Lemma cp_nf_correct_proof : cp_nf_correct.
Proof. unfold cp_nf_correct. intros. eapply cpp_nf_correct. eassumption. Qed.

Lemma cp_nf_fuel_monotone_proof : cp_nf_fuel_monotone.
Proof. unfold cp_nf_fuel_monotone. intros. eapply cpp_nf_mono; eassumption. Qed.

Lemma cp_nf_terminates_proof : cp_nf_terminates.
Proof. unfold cp_nf_terminates. intros. eapply cpp_nf_terminates. eassumption. Qed.

Lemma cp_critical_pair_lemma_proof : cp_critical_pair_lemma.
Proof. unfold cp_critical_pair_lemma. intros. eapply cpp_critical_pair_lemma; eassumption. Qed.

Lemma cp_unique_nf_proof : cp_unique_nf.
Proof. unfold cp_unique_nf. intros. eapply cpp_unique_nf; eassumption. Qed.

Lemma cp_decreasing_terminates_proof : cp_decreasing_terminates.
Proof. unfold cp_decreasing_terminates. intros. eapply cpp_decreasing_terminates; eassumption. Qed.

Lemma cp_all_join_correct_proof : cp_all_join_correct.
Proof. unfold cp_all_join_correct. intros. eapply cpp_all_join_correct; eassumption. Qed.

Lemma cp_check_accepted_unique_nf_proof : cp_check_accepted_unique_nf.
Proof. unfold cp_check_accepted_unique_nf. intros. eapply cpp_check_accepted; eassumption. Qed.

Lemma cp_check_fuel_monotone_proof : cp_check_fuel_monotone.
Proof. unfold cp_check_fuel_monotone. intros. eapply cpp_check_mono; eassumption. Qed.

Lemma cp_step_sound_proof : cp_step_sound.
Proof. unfold cp_step_sound. intros. eapply cpp_step_sound; eassumption. Qed.

Lemma cp_steps_sound_proof : cp_steps_sound.
Proof. unfold cp_steps_sound. intros. eapply cpp_steps_sound; eassumption. Qed.

Lemma cp_same_nf_provable_proof : cp_same_nf_provable.
Proof. unfold cp_same_nf_provable. intros. eapply cpp_same_nf_provable; eassumption. Qed.

Lemma cp_provable_convertible_proof : cp_provable_convertible.
Proof. unfold cp_provable_convertible. intros. eapply cpp_provable_convertible; eassumption. Qed.

Lemma cp_accepted_different_nf_not_provable_proof : cp_accepted_different_nf_not_provable.
Proof.
  unfold cp_accepted_different_nf_not_provable. intros.
  eapply cpp_not_provable; try eassumption.
  eapply cpp_check_accepted; eassumption.
Qed.

Print Assumptions cp_match_some_proof.
Print Assumptions cp_critical_pair_lemma_proof.
Print Assumptions cp_accepted_different_nf_not_provable_proof.
Print Assumptions cp_newman_proof.
