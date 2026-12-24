(* Proofs for piece base-decide-program.
   Statements: Spec/base_decide_program.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas (prefix pgp_) are in this file. *)

From Stdlib Require Import List PeanoNat Lia Bool String Arith.Wf_nat.
From Stdlib Require Import Relations.Relation_Operators Relations.Operators_Properties.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Spec.base_decide_completion_cp.
From CqlCoq Require Import Spec.base_decide_program.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_completion_unify.
From CqlCoq Require Import Proofs.base_decide_completion_cp.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

#[local] Arguments pg_size_gt {V Ty Sym Fk Att Gen Sk Obj} l r.
#[local] Arguments pg_count {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x t.
#[local] Arguments pg_vars_ok {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec l r.
#[local] Arguments pg_orient {V Ty En Sym Fk Att Gen Sk Obj} e.
#[local] Arguments pg_rule_vars_ok {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_nodup {V} V_eq_dec xs.
#[local] Arguments pg_rule_linear {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_rule_fits {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_all_vars {V Ty En Sym Fk Att Gen Sk Obj} R.
#[local] Arguments pg_identical {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec cps.
#[local] Arguments pg_srt_mem {Ty En} Ty_eq_dec En_eq_dec a l.

(* ------------------------------------------------------------------ *)
(* The string renaming.                                                *)
(* ------------------------------------------------------------------ *)

Lemma pgp_str_app_length (s1 s2 : string) :
  String.length (String.append s1 s2) = String.length s1 + String.length s2.
Proof. induction s1 as [|a s1 IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma pgp_underscores_length (n : nat) : String.length (pg_underscores n) = n.
Proof. induction n as [|n IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma pgp_str_app_inj (p x y : string) :
  String.append p x = String.append p y -> x = y.
Proof.
  induction p as [|a p IH]; cbn; intro H; [exact H|].
  injection H as H. apply IH. exact H.
Qed.

Lemma pgp_in_max (a : string) (avoid : list string) :
  In a avoid -> String.length a <= list_max (map String.length avoid).
Proof.
  assert (Hc : forall (n : nat) (l : list nat), list_max (n :: l) = Nat.max n (list_max l))
    by reflexivity.
  induction avoid as [|b avoid IH]; intro H; [destruct H|].
  cbn [map]. rewrite Hc.
  destruct H as [<- | H]; [apply Nat.le_max_l|].
  specialize (IH H). eapply Nat.le_trans; [exact IH | apply Nat.le_max_r].
Qed.

Lemma pg_fresh_string_ok_proof : pg_fresh_string_ok.
Proof.
  unfold pg_fresh_string_ok, pg_fresh_ok. intro avoid. split.
  - intros x y H. unfold pg_fresh_string in H. exact (pgp_str_app_inj _ _ _ H).
  - intros x Hin. pose proof (pgp_in_max _ _ Hin) as H.
    unfold pg_fresh_string in H.
    rewrite pgp_str_app_length, pgp_underscores_length in H. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The order: size and variable counts.                                *)
(* ------------------------------------------------------------------ *)

Section Order.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma pgp_lsum_cons (x : nat) (l : list nat) : list_sum (x :: l) = x + list_sum l.
  Proof. reflexivity. Qed.

  Lemma pgp_subst_size (σ : V -> tm) (t : tm) :
    term_size (tm_subst σ t)
    = term_size t + list_sum (map (fun x => term_size (σ x) - 1) (un_vars t)).
  Proof.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind.
    - cbn [tm_subst un_vars map]. rewrite pgp_lsum_cons. cbn [list_sum fold_right].
      pose proof (ucu_size_pos (σ x)). cbn [term_size]. lia.
    - rewrite ucu_subst_sym, ucu_un_vars_sym. cbn [term_size].
      enough (list_sum (map term_size (map (tm_subst σ) args))
              = list_sum (map term_size args)
                + list_sum (map (fun x => term_size (σ x) - 1) (flat_map un_vars args)))
        by lia.
      induction IH as [|a args Ha Hargs IHl]; [reflexivity|].
      cbn [map flat_map]. rewrite map_app, list_sum_app, !pgp_lsum_cons, Ha, IHl. lia.
    - cbn [tm_subst term_size un_vars]. rewrite IH. lia.
    - cbn [tm_subst term_size un_vars]. rewrite IH. lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma pgp_subst_vars (σ : V -> tm) (t : tm) :
    un_vars (tm_subst σ t) = flat_map (fun x => un_vars (σ x)) (un_vars t).
  Proof.
    induction t as [x | f args IH | a u IH | k u IH | g | s | o ty] using ucu_ind.
    - cbn [tm_subst un_vars flat_map]. rewrite app_nil_r. reflexivity.
    - rewrite ucu_subst_sym, !ucu_un_vars_sym.
      induction IH as [|a args Ha Hargs IHl]; [reflexivity|].
      cbn [map flat_map]. rewrite flat_map_app, Ha, IHl. reflexivity.
    - cbn [tm_subst un_vars]. exact IH.
    - cbn [tm_subst un_vars]. exact IH.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma pgp_count_flat (g : V -> list V) (xs : list V) (x : V) :
    count_occ Vd (flat_map g xs) x = list_sum (map (fun y => count_occ Vd (g y) x) xs).
  Proof.
    induction xs as [|a xs IH]; cbn [flat_map map]; [reflexivity|].
    rewrite count_occ_app, pgp_lsum_cons, IH. reflexivity.
  Qed.

  Lemma pgp_sum_le (h : V -> nat) (r l : list V) :
    (forall x, count_occ Vd r x <= count_occ Vd l x) ->
    list_sum (map h r) <= list_sum (map h l).
  Proof.
    revert l. induction r as [|a r IH]; intros l H.
    - cbn. lia.
    - assert (Hin : In a l).
      { apply (count_occ_In Vd). specialize (H a). revert H. cbn [count_occ].
        destruct (Vd a a); [lia | contradiction]. }
      destruct (in_split _ _ Hin) as [l1 [l2 ->]].
      cbn [map]. rewrite pgp_lsum_cons, map_app, list_sum_app. cbn [map].
      rewrite pgp_lsum_cons.
      enough (list_sum (map h r) <= list_sum (map h (l1 ++ l2))) as E
        by (rewrite map_app, list_sum_app in E; lia).
      apply IH. intros x. specialize (H x). revert H.
      rewrite !count_occ_app. cbn [count_occ]. destruct (Vd a x); lia.
  Qed.

  Lemma pgp_vars_ok_iff (l r : tm) :
    pg_vars_ok Vd l r = true <->
    (forall x, count_occ Vd (un_vars r) x <= count_occ Vd (un_vars l) x).
  Proof.
    unfold pg_vars_ok, pg_count. rewrite forallb_forall. split.
    - intros H x. destruct (in_dec Vd x (un_vars r)) as [Hx | Hx].
      + apply Nat.leb_le. apply H. exact Hx.
      + rewrite (proj1 (count_occ_not_In Vd _ _) Hx). lia.
    - intros H x _. apply Nat.leb_le. apply H.
  Qed.

  Lemma pgp_gt_iff (s t : tm) :
    pg_gt Vd s t = true <->
    term_size t < term_size s /\
    (forall x, count_occ Vd (un_vars t) x <= count_occ Vd (un_vars s) x).
  Proof.
    unfold pg_gt, pg_size_gt. rewrite andb_true_iff, Nat.ltb_lt, pgp_vars_ok_iff.
    reflexivity.
  Qed.

  Lemma pgp_gt_reduction_order :
    cp_reduction_order (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk) (Att := Att)
      (Gen := Gen) (Sk := Sk) (Obj := Obj) (pg_gt Vd).
  Proof.
    unfold cp_reduction_order. split; [|split].
    - apply well_founded_lt_compat with (f := term_size).
      intros u v H. apply pgp_gt_iff in H. destruct H as [H _]. exact H.
    - intros σ s t H. apply pgp_gt_iff in H. destruct H as [Hs Hc].
      apply pgp_gt_iff. split.
      + rewrite !pgp_subst_size.
        pose proof (pgp_sum_le (fun x => term_size (σ x) - 1) _ _ Hc). lia.
      + intros x. rewrite !pgp_subst_vars, !pgp_count_flat. apply pgp_sum_le. exact Hc.
    - intros s t H. apply pgp_gt_iff in H. destruct H as [Hs Hc]. split; [|split].
      + intros a. apply pgp_gt_iff. cbn [term_size un_vars]. split; [lia | exact Hc].
      + intros k. apply pgp_gt_iff. cbn [term_size un_vars]. split; [lia | exact Hc].
      + intros f l1 l2. apply pgp_gt_iff.
        rewrite !ucu_un_vars_sym, !flat_map_app. cbn [term_size flat_map].
        rewrite !map_app, !list_sum_app. cbn [map]. rewrite !pgp_lsum_cons.
        split; [lia|].
        intros x. rewrite !count_occ_app. specialize (Hc x). lia.
  Qed.

End Order.

Lemma pg_gt_reduction_order_proof : pg_gt_reduction_order.
Proof.
  unfold pg_gt_reduction_order. intros V Ty Sym Fk Att Gen Sk Obj Vd.
  exact (pgp_gt_reduction_order Vd).
Qed.

(* ------------------------------------------------------------------ *)
(* The decider.                                                        *)
(* ------------------------------------------------------------------ *)

Section Decider.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable Ed   : forall x y : En,  {x = y} + {x <> y}.
  Variable fresh : list V -> V -> V.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation rule := (cp_rule V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation eqn := (kb_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation NF := (cp_nf Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation SAME := (cp_same Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation CPS := (cp_critical_pairs Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation BUILD := (pg_build Vd Tyd Symd Fkd Attd Gend Skd Objd Ed fresh).
  Local Abbreviation QUESTION := (pg_question Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation DEC := (program_decider Vd Tyd Symd Fkd Attd Gend Skd Objd Ed fresh).
  Local Abbreviation CONG := (cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation QOK := (question_ok Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).
  Local Abbreviation KS := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Ed).

  Lemma pgp_srt_eqb_true (a b : (Ty + En)%type) : srt_eqb Tyd Ed a b = true <-> a = b.
  Proof.
    destruct a as [a|a], b as [b|b]; cbn [srt_eqb];
      [destruct (Tyd a b) | | | destruct (Ed a b)]; split; intro H; congruence.
  Qed.

  Lemma pgp_same_true (u v : tm) : SAME u v = true <-> u = v.
  Proof. apply cpp_same_iff. Qed.

  (* Orientation. *)

  Lemma pgp_orient_oriented (e : eqn) (p : rule) :
    pg_orient e = Some p <-> pg_oriented e p.
  Proof.
    destruct e as [[c l] r]. unfold pg_orient, pg_oriented. cbn beta iota.
    destruct (Nat.ltb (term_size r) (term_size l)) eqn:E1.
    - apply Nat.ltb_lt in E1. split.
      + intro H. injection H as <-. left. split; [exact E1 | reflexivity].
      + intros [[_ ->] | [H _]]; [reflexivity | lia].
    - apply Nat.ltb_ge in E1.
      destruct (Nat.ltb (term_size l) (term_size r)) eqn:E2.
      + apply Nat.ltb_lt in E2. split.
        * intro H. injection H as <-. right. split; [exact E2 | reflexivity].
        * intros [[H _] | [_ ->]]; [lia | reflexivity].
      + apply Nat.ltb_ge in E2. split; [discriminate|].
        intros [[H _] | [H _]]; lia.
  Qed.

  Lemma pgp_orient_all_iff (es : list eqn) (R : list rule) :
    pg_orient_all es = Some R <-> Forall2 pg_oriented es R.
  Proof.
    revert R. induction es as [|e es IH]; intros R; cbn [pg_orient_all].
    - split.
      + intro H. injection H as <-. constructor.
      + intro H. inversion H. reflexivity.
    - split.
      + destruct (pg_orient e) as [p|] eqn:E1; [|discriminate].
        destruct (pg_orient_all es) as [R'|] eqn:E2; [|discriminate].
        intro H. injection H as <-. constructor.
        * apply pgp_orient_oriented. exact E1.
        * apply IH. reflexivity.
      + intro H. inversion H as [|? p ? R' Hep HF]; subst.
        rewrite (proj2 (pgp_orient_oriented e p) Hep).
        rewrite (proj2 (IH R') HF). reflexivity.
  Qed.

  Lemma pgp_oriented_in_r (es : list eqn) (R : list rule) :
    Forall2 pg_oriented es R ->
    forall c l r, In (c, l, r) R ->
      term_size r < term_size l /\ (In (c, l, r) es \/ In (c, r, l) es).
  Proof.
    induction 1 as [|e p es' R' Hep HF IH]; intros c l r Hin; [destruct Hin|].
    destruct Hin as [E0 | Hin].
    - subst p. destruct e as [[c' l'] r']. unfold pg_oriented in Hep. cbn beta iota in Hep.
      destruct Hep as [[Hs E] | [Hs E]]; injection E as -> -> ->.
      + split; [exact Hs | left; left; reflexivity].
      + split; [exact Hs | right; left; reflexivity].
    - destruct (IH c l r Hin) as [Hs [H | H]];
        split; [exact Hs | left; right; exact H | exact Hs | right; right; exact H].
  Qed.

  Lemma pgp_oriented_in_l (es : list eqn) (R : list rule) :
    Forall2 pg_oriented es R ->
    forall c l r, In (c, l, r) es -> In (c, l, r) R \/ In (c, r, l) R.
  Proof.
    induction 1 as [|e p es' R' Hep HF IH]; intros c l r Hin; [destruct Hin|].
    destruct Hin as [E0 | Hin].
    - subst e. destruct p as [[c' l'] r']. unfold pg_oriented in Hep. cbn beta iota in Hep.
      destruct Hep as [[Hs E] | [Hs E]]; injection E as -> -> ->.
      + left; left; reflexivity.
      + right; left; reflexivity.
    - destruct (IH c l r Hin) as [H | H]; [left | right]; right; exact H.
  Qed.

  (* The tests on rules. *)

  Lemma pgp_nodup_iff (xs : list V) : pg_nodup Vd xs = true <-> NoDup xs.
  Proof.
    induction xs as [|x xs IH]; cbn [pg_nodup].
    - split; intros; [constructor | reflexivity].
    - rewrite andb_true_iff, negb_true_iff, IH. split.
      + intros [Hn Hd]. constructor; [|exact Hd]. intro Hin.
        assert (existsb (fun y => if Vd x y then true else false) xs = true) as E.
        { apply existsb_exists. exists x. split; [exact Hin|].
          destruct (Vd x x); congruence. }
        congruence.
      + intro Hnd. inversion Hnd as [|? ? Hnin Hd]; subst. split; [|exact Hd].
        destruct (existsb (fun y => if Vd x y then true else false) xs) eqn:E;
          [|reflexivity].
        apply existsb_exists in E. destruct E as [y [Hy Hxy]].
        destruct (Vd x y) as [<- | _]; [contradiction | discriminate].
  Qed.

  Lemma pgp_fits_iff (c : dp_ctx V Ty En) (l r : tm) :
    pg_rule_fits Vd (c, l, r) = true <->
    (forall (x : V) (s : (Ty + En)%type), In (x, s) c -> In x (un_vars l)).
  Proof.
    unfold pg_rule_fits. cbn beta iota. rewrite forallb_forall. split.
    - intros H x s Hin. specialize (H _ Hin). apply existsb_exists in H.
      destruct H as [y [Hy Hxy]]. cbn [fst] in Hxy.
      destruct (Vd x y) as [-> | _]; [exact Hy | discriminate].
    - intros H [x s] Hin. apply existsb_exists. exists x.
      split; [exact (H x s Hin)|]. cbn [fst]. destruct (Vd x x); congruence.
  Qed.

  Lemma pgp_rules_ok_of (es : list eqn) (R : list rule) :
    Forall2 pg_oriented es R ->
    forallb (pg_rule_vars_ok Vd) R = true ->
    forallb (pg_rule_linear Vd) R = true ->
    forallb (pg_rule_fits Vd) R = true ->
    pg_rules_ok Vd R.
  Proof.
    intros HF H1 H2 H3. rewrite forallb_forall in H1, H2, H3. split.
    - intros c l r Hin. split; [exact (proj1 (pgp_oriented_in_r _ _ HF c l r Hin))|].
      split.
      + apply (proj1 (pgp_vars_ok_iff Vd l r)). exact (H1 _ Hin).
      + apply (proj1 (pgp_nodup_iff (un_vars l))). exact (H2 _ Hin).
    - intros c l r Hin. split.
      + destruct (pgp_oriented_in_r _ _ HF c l r Hin) as [Hs _].
        pose proof (ucu_size_pos r).
        destruct l; cbn [term_is_var]; try reflexivity. cbn [term_size] in Hs. lia.
      + apply (proj1 (pgp_fits_iff c l r)). exact (H3 _ Hin).
  Qed.

  Lemma pgp_tests_of_rules_ok (R : list rule) :
    pg_rules_ok Vd R ->
    forallb (pg_rule_vars_ok Vd) R = true /\
    forallb (pg_rule_linear Vd) R = true /\
    forallb (pg_rule_fits Vd) R = true.
  Proof.
    intros [H1 H2]. split; [|split]; apply forallb_forall; intros [[c l] r] Hin.
    - apply (proj2 (pgp_vars_ok_iff Vd l r)). exact (proj1 (proj2 (H1 c l r Hin))).
    - apply (proj2 (pgp_nodup_iff (un_vars l))). exact (proj2 (proj2 (H1 c l r Hin))).
    - apply (proj2 (pgp_fits_iff c l r)). exact (proj2 (H2 c l r Hin)).
  Qed.

  Lemma pgp_identical_iff (cps : list (tm * tm)) :
    pg_identical Vd Tyd Symd Fkd Attd Gend Skd Objd cps = true <->
    (forall a b : tm, In (a, b) cps -> a = b).
  Proof.
    unfold pg_identical. rewrite forallb_forall. split.
    - intros H a b Hin. apply pgp_same_true. exact (H _ Hin).
    - intros H [a b] Hin. cbn [fst snd]. apply pgp_same_true. exact (H a b Hin).
  Qed.

  (* Building. *)

  Lemma pgp_build_inl (th : theory) (R : list rule) :
    BUILD th = inl R ->
    CONG th = true /\
    Forall2 pg_oriented (kb_eqs th) R /\
    forallb (pg_rule_vars_ok Vd) R = true /\
    forallb (pg_rule_linear Vd) R = true /\
    forallb (pg_rule_fits Vd) R = true /\
    exists cps, CPS (pg_ren fresh R) R = Some cps /\
                (forall a b : tm, In (a, b) cps -> a = b).
  Proof.
    unfold pg_build.
    destruct (CONG th) eqn:Hc; cbn [negb]; [|discriminate].
    destruct (pg_orient_all (kb_eqs th)) as [R0|] eqn:Ho; [|discriminate].
    destruct (forallb (pg_rule_vars_ok Vd) R0) eqn:H1; cbn [negb]; [|discriminate].
    destruct (forallb (pg_rule_linear Vd) R0) eqn:H2; cbn [negb]; [|discriminate].
    destruct (forallb (pg_rule_fits Vd) R0) eqn:H3; cbn [negb]; [|discriminate].
    destruct (CPS (pg_ren fresh R0) R0) as [cps|] eqn:Hcps; [|discriminate].
    destruct (pg_identical Vd Tyd Symd Fkd Attd Gend Skd Objd cps) eqn:Hid;
      [|discriminate].
    intro E. injection E as <-.
    split; [reflexivity|]. split; [apply pgp_orient_all_iff; exact Ho|].
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exists cps. split; [exact Hcps|]. apply pgp_identical_iff. exact Hid.
  Qed.

  Lemma pgp_build_of (th : theory) (R : list rule) (cps : list (tm * tm)) :
    CONG th = true ->
    Forall2 pg_oriented (kb_eqs th) R ->
    pg_rules_ok Vd R ->
    CPS (pg_ren fresh R) R = Some cps ->
    (forall a b : tm, In (a, b) cps -> a = b) ->
    BUILD th = inl R.
  Proof.
    intros Hc HF Hok Hcps Hid.
    destruct (pgp_tests_of_rules_ok R Hok) as [H1 [H2 H3]].
    unfold pg_build. rewrite Hc. cbn [negb].
    rewrite (proj2 (pgp_orient_all_iff _ _) HF).
    rewrite H1, H2, H3. cbn [negb]. rewrite Hcps.
    rewrite (proj2 (pgp_identical_iff cps) Hid). reflexivity.
  Qed.

  (* What a built rule set satisfies. *)

  Lemma pgp_eq_qok (th : theory) (c : dp_ctx V Ty En) (l r : tm) :
    CONG th = true -> In (c, l, r) (kb_eqs th) -> QOK th c l r.
  Proof.
    unfold cong_theory_ok. intros H Hin. apply andb_prop in H. destruct H as [_ H].
    rewrite forallb_forall in H. specialize (H _ Hin).
    unfold eq_ok in H. cbn beta iota in H.
    apply andb_prop in H. destruct H as [Hc Hs]. split.
    - intros x s Hxs. rewrite forallb_forall in Hc. specialize (Hc _ Hxs).
      cbn [snd] in Hc. unfold srt_mem in Hc. apply existsb_exists in Hc.
      destruct Hc as [s' [Hs' E]]. apply pgp_srt_eqb_true in E. subst s'. exact Hs'.
    - unfold sort_of.
      destruct (KS (kb_syms th) c l) as [s1|]; [|discriminate].
      destruct (KS (kb_syms th) c r) as [s2|]; [|discriminate].
      apply pgp_srt_eqb_true in Hs. subst s2. exists s1. split; first [reflexivity | assumption].
  Qed.

  Lemma pgp_rules_provable (th : theory) (R : list rule) :
    CONG th = true -> Forall2 pg_oriented (kb_eqs th) R ->
    cp_rules_provable Vd Tyd Symd Fkd Attd Gend Skd Objd Ed th R.
  Proof.
    intros Hc HF c l r Hin.
    destruct (pgp_oriented_in_r _ _ HF c l r Hin) as [_ [He | He]].
    - destruct (pgp_eq_qok _ _ _ _ Hc He) as [Hd [s [H1 H2]]].
      eapply pv_ax; eassumption.
    - destruct (pgp_eq_qok _ _ _ _ Hc He) as [Hd [s [H1 H2]]].
      apply pv_symm. eapply pv_ax; eassumption.
  Qed.

  Lemma pgp_rule_step (R : list rule) (c : dp_ctx V Ty En) (l r : tm) :
    In (c, l, r) R -> cp_step R l r.
  Proof.
    intro Hin. pose proof (cs_root c l r t_var Hin) as Hs.
    rewrite (ucu_subst_fixes t_var l) in Hs by (intros; reflexivity).
    rewrite (ucu_subst_fixes t_var r) in Hs by (intros; reflexivity).
    exact Hs.
  Qed.

  Lemma pgp_eqs_convertible (th : theory) (R : list rule) :
    Forall2 pg_oriented (kb_eqs th) R -> cp_eqs_convertible th R.
  Proof.
    intros HF c l r Hin. unfold cp_conv.
    destruct (pgp_oriented_in_l _ _ HF c l r Hin) as [H | H].
    - apply rst_step. exact (pgp_rule_step R c l r H).
    - apply rst_sym. apply rst_step. exact (pgp_rule_step R c r l H).
  Qed.

  Lemma pgp_built_confluent (th : theory) (R : list rule) :
    pg_fresh_ok fresh -> BUILD th = inl R ->
    cp_terminating R /\ cp_confluent R /\ cp_unique_normal_forms R.
  Proof.
    intros Hfresh Hb.
    destruct (pgp_build_inl th R Hb) as [Hc [HF [H1 [H2 [H3 [cps [Hcps Hid]]]]]]].
    pose proof (pgp_rules_ok_of _ _ HF H1 H2 H3) as [Hok _].
    assert (Hterm : cp_terminating R).
    { eapply cpp_decreasing_terminates.
      - exact (pgp_gt_reduction_order Vd).
      - unfold cp_decreasing. apply forallb_forall. intros [[c l] r] Hin.
        cbn beta iota. apply pgp_gt_iff.
        destruct (Hok c l r Hin) as [Hs [Hcnt _]]. split; [exact Hs | exact Hcnt]. }
    split; [exact Hterm|].
    eapply (cpp_unique_nf (pg_ren fresh R) R cps); [exact Hterm | | exact Hcps |].
    - split.
      + intros x y E. exact (proj1 (Hfresh (pg_all_vars R)) x y E).
      + intros c1 c2 l1 r1 l2 r2 x Hin1 Hin2 Hx Hin.
        apply (proj2 (Hfresh (pg_all_vars R)) x).
        unfold pg_all_vars. apply in_flat_map. exists (c1, l1, r1).
        split; [exact Hin1 | exact Hin].
    - intros a b Hin. rewrite (Hid a b Hin). exists b. split; apply rt_refl.
  Qed.

  (* The question. *)

  Lemma pgp_question_eq (th : theory) (R : list rule) (fuel : nat)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    QOK th c lhs rhs ->
    QUESTION th R fuel c lhs rhs =
    match NF fuel R lhs with
    | None => d_undecided dr_out_of_steps
    | Some (u, f1) =>
        match NF f1 R rhs with
        | None => d_undecided dr_out_of_steps
        | Some (v, _) => if SAME u v then d_equal else d_not_equal
        end
    end.
  Proof.
    intros [Hc [s [H1 H2]]]. unfold pg_question.
    assert (Hf : forallb (fun p => pg_srt_mem Tyd Ed (snd p) (kb_tys th)) c = true).
    { apply forallb_forall. intros [x s'] Hin. cbn [snd]. unfold pg_srt_mem.
      apply existsb_exists. exists s'. split; [exact (Hc x s' Hin)|].
      apply pgp_srt_eqb_true. reflexivity. }
    rewrite Hf. cbn [negb]. unfold sort_of in H1, H2. rewrite H1, H2.
    rewrite (proj2 (pgp_srt_eqb_true s s) eq_refl). reflexivity.
  Qed.

  Lemma pgp_decide_eq (th : theory) (R : list rule) (fuel : nat)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    BUILD th = inl R ->
    decide DEC fuel th c lhs rhs = QUESTION th R fuel c lhs rhs.
  Proof.
    intro Hb. unfold decide, program_decider. rewrite Hb. reflexivity.
  Qed.

  Lemma pgp_decider_right :
    pg_fresh_ok fresh ->
    decider_right Vd Tyd Symd Fkd Attd Gend Skd Objd Ed DEC.
  Proof.
    intros Hfresh fuel th q Hd c lhs rhs Hq. unfold program_decider in Hd.
    destruct (BUILD th) as [R|why] eqn:Hb; [|discriminate].
    injection Hd as <-.
    destruct (pgp_build_inl th R Hb) as [Hc [HF [H1 [H2 [H3 _]]]]].
    pose proof (pgp_rules_ok_of _ _ HF H1 H2 H3) as [_ Hfit].
    rewrite (pgp_question_eq th R fuel c lhs rhs Hq).
    split.
    - destruct (NF fuel R lhs) as [[u f1]|] eqn:E1; [|discriminate].
      destruct (NF f1 R rhs) as [[v f2]|] eqn:E2; [|discriminate].
      destruct (SAME u v) eqn:E3; [|discriminate].
      intros _. apply pgp_same_true in E3. subst v.
      eapply cpp_same_nf_provable.
      + exact (pgp_rules_provable th R Hc HF).
      + exact Hfit.
      + exact Hq.
      + exact E1.
      + exact E2.
    - destruct (NF fuel R lhs) as [[u f1]|] eqn:E1; [|discriminate].
      destruct (NF f1 R rhs) as [[v f2]|] eqn:E2; [|discriminate].
      destruct (SAME u v) eqn:E3; [discriminate|].
      intros _. eapply cpp_not_provable.
      + exact (proj1 (proj2 (pgp_built_confluent th R Hfresh Hb))).
      + exact (pgp_eqs_convertible th R HF).
      + exact E1.
      + exact E2.
      + intro E. apply pgp_same_true in E. congruence.
  Qed.

  Lemma pgp_built_iff (fuel : nat) (th : theory) :
    (exists q, DEC fuel th = built_ok q) <->
    (CONG th = true /\
     exists R : list rule,
       Forall2 pg_oriented (kb_eqs th) R /\
       pg_rules_ok Vd R /\
       exists cps : list (tm * tm),
         CPS (pg_ren fresh R) R = Some cps /\
         (forall a b : tm, In (a, b) cps -> a = b)).
  Proof.
    split.
    - intros [q Hq]. unfold program_decider in Hq.
      destruct (BUILD th) as [R|why] eqn:Hb; [|discriminate].
      destruct (pgp_build_inl th R Hb) as [Hc [HF [H1 [H2 [H3 Hcps]]]]].
      split; [exact Hc|]. exists R. split; [exact HF|].
      split; [exact (pgp_rules_ok_of _ _ HF H1 H2 H3) | exact Hcps].
    - intros [Hc [R [HF [Hok [cps [Hcps Hid]]]]]].
      exists (QUESTION th R fuel). unfold program_decider.
      rewrite (pgp_build_of th R cps Hc HF Hok Hcps Hid). reflexivity.
  Qed.

  Lemma pgp_refusal_reasons (fuel : nat) (th : theory) (why : decide_reason) :
    DEC fuel th = built_refused why ->
    why = dr_out_of_steps \/
    In why (map dr_cannot
              [cong_ill_sorted_theory_msg;
               program_orient_msg; program_vars_msg; program_linear_msg;
               program_context_msg; program_overlap_msg]).
  Proof.
    unfold program_decider.
    destruct (BUILD th) as [R|why'] eqn:Hb; [discriminate|].
    intro E. injection E as <-. unfold pg_build in Hb.
    destruct (CONG th); cbn [negb] in Hb;
      [| injection Hb as <-; right; cbn [map In]; left; reflexivity].
    destruct (pg_orient_all (kb_eqs th)) as [R|];
      [| injection Hb as <-; right; cbn [map In]; right; left; reflexivity].
    destruct (forallb (pg_rule_vars_ok Vd) R); cbn [negb] in Hb;
      [| injection Hb as <-; right; cbn [map In]; right; right; left; reflexivity].
    destruct (forallb (pg_rule_linear Vd) R); cbn [negb] in Hb;
      [| injection Hb as <-; right; cbn [map In]; do 3 right; left; reflexivity].
    destruct (forallb (pg_rule_fits Vd) R); cbn [negb] in Hb;
      [| injection Hb as <-; right; cbn [map In]; do 4 right; left; reflexivity].
    destruct (CPS (pg_ren fresh R) R) as [cps|];
      [| injection Hb as <-; left; reflexivity].
    destruct (pg_identical Vd Tyd Symd Fkd Attd Gend Skd Objd cps); [discriminate|].
    injection Hb as <-. right; cbn [map In]; do 5 right; left; reflexivity.
  Qed.

  Lemma pgp_equal_iff (fuel : nat) (th : theory) (R : list rule)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    BUILD th = inl R -> QOK th c lhs rhs ->
    (decide DEC fuel th c lhs rhs = d_equal <->
     exists (w : tm) (f1 f2 : nat),
       NF fuel R lhs = Some (w, f1) /\ NF f1 R rhs = Some (w, f2)).
  Proof.
    intros Hb Hq. rewrite (pgp_decide_eq th R fuel c lhs rhs Hb).
    rewrite (pgp_question_eq th R fuel c lhs rhs Hq). split.
    - destruct (NF fuel R lhs) as [[u f1]|] eqn:E1; [|discriminate].
      destruct (NF f1 R rhs) as [[v f2]|] eqn:E2; [|discriminate].
      destruct (SAME u v) eqn:E3; [|discriminate].
      intros _. apply pgp_same_true in E3. subst v. exists u, f1, f2.
      split; first [reflexivity | assumption].
    - intros [w [f1 [f2 [E1 E2]]]]. rewrite E1, E2.
      rewrite (proj2 (pgp_same_true w w) eq_refl). reflexivity.
  Qed.

  Lemma pgp_not_equal_iff (fuel : nat) (th : theory) (R : list rule)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    BUILD th = inl R -> QOK th c lhs rhs ->
    (decide DEC fuel th c lhs rhs = d_not_equal <->
     exists (u v : tm) (f1 f2 : nat),
       NF fuel R lhs = Some (u, f1) /\ NF f1 R rhs = Some (v, f2) /\ u <> v).
  Proof.
    intros Hb Hq. rewrite (pgp_decide_eq th R fuel c lhs rhs Hb).
    rewrite (pgp_question_eq th R fuel c lhs rhs Hq). split.
    - destruct (NF fuel R lhs) as [[u f1]|] eqn:E1; [|discriminate].
      destruct (NF f1 R rhs) as [[v f2]|] eqn:E2; [|discriminate].
      destruct (SAME u v) eqn:E3; [discriminate|].
      intros _. exists u, v, f1, f2. split; [first [reflexivity | assumption]|]. split; [first [reflexivity | assumption]|].
      intro E. apply pgp_same_true in E. congruence.
    - intros [u [v [f1 [f2 [E1 [E2 Hne]]]]]]. rewrite E1, E2.
      destruct (SAME u v) eqn:E3; [|reflexivity].
      apply pgp_same_true in E3. contradiction.
  Qed.

  Lemma pgp_undecided_iff (fuel : nat) (th : theory) (R : list rule)
      (c : dp_ctx V Ty En) (lhs rhs : tm) (why : decide_reason) :
    BUILD th = inl R -> QOK th c lhs rhs ->
    (decide DEC fuel th c lhs rhs = d_undecided why <->
     why = dr_out_of_steps /\
     (NF fuel R lhs = None \/
      exists (u : tm) (f1 : nat), NF fuel R lhs = Some (u, f1) /\ NF f1 R rhs = None)).
  Proof.
    intros Hb Hq. rewrite (pgp_decide_eq th R fuel c lhs rhs Hb).
    rewrite (pgp_question_eq th R fuel c lhs rhs Hq). split.
    - destruct (NF fuel R lhs) as [[u f1]|] eqn:E1.
      + destruct (NF f1 R rhs) as [[v f2]|] eqn:E2.
        * destruct (SAME u v); discriminate.
        * intro E. injection E as <-. split; [reflexivity|].
          right. exists u, f1. split; first [reflexivity | assumption].
      + intro E. injection E as <-. split; [reflexivity|]. left; reflexivity.
    - intros [-> [E1 | [u [f1 [E1 E2]]]]]; rewrite E1; [reflexivity|].
      rewrite E2. reflexivity.
  Qed.

  Lemma pgp_question_not_ok (fuel : nat) (th : theory)
      (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    DEC fuel th = built_ok q -> ~ QOK th c lhs rhs ->
    exists why, q c lhs rhs = d_undecided why.
  Proof.
    intros Hd Hnq. unfold program_decider in Hd.
    destruct (BUILD th) as [R|why] eqn:Hb; [|discriminate].
    injection Hd as <-. unfold pg_question.
    destruct (forallb (fun p => pg_srt_mem Tyd Ed (snd p) (kb_tys th)) c) eqn:Hc;
      cbn [negb]; [|eexists; reflexivity].
    destruct (KS (kb_syms th) c lhs) as [s1|] eqn:E1; [|eexists; reflexivity].
    destruct (KS (kb_syms th) c rhs) as [s2|] eqn:E2; [|eexists; reflexivity].
    destruct (srt_eqb Tyd Ed s1 s2) eqn:E3; [|eexists; reflexivity].
    exfalso. apply Hnq. split.
    - intros x s Hin. rewrite forallb_forall in Hc. specialize (Hc _ Hin).
      cbn [snd] in Hc. unfold pg_srt_mem in Hc. apply existsb_exists in Hc.
      destruct Hc as [s' [Hs' E]]. apply pgp_srt_eqb_true in E. subst s'. exact Hs'.
    - apply pgp_srt_eqb_true in E3. subst s2. exists s1. unfold sort_of.
      split; assumption.
  Qed.

  Lemma pgp_fuel_monotone (fuel fuel' : nat) (th : theory)
      (c : dp_ctx V Ty En) (lhs rhs : tm) :
    fuel <= fuel' ->
    answer_decided (decide DEC fuel th c lhs rhs) = true ->
    decide DEC fuel' th c lhs rhs = decide DEC fuel th c lhs rhs.
  Proof.
    intro Hle. unfold decide, program_decider.
    destruct (BUILD th) as [R|why] eqn:Hb; cbn [ask]; [|intro H; discriminate H].
    unfold pg_question.
    destruct (forallb (fun p => pg_srt_mem Tyd Ed (snd p) (kb_tys th)) c);
      cbn [negb]; [|intro H; discriminate H].
    destruct (KS (kb_syms th) c lhs) as [s1|]; [|intro H; discriminate H].
    destruct (KS (kb_syms th) c rhs) as [s2|]; [|intro H; discriminate H].
    destruct (srt_eqb Tyd Ed s1 s2); [|intro H; discriminate H].
    destruct (NF fuel R lhs) as [[u f1]|] eqn:E1; [|intro H; discriminate H].
    destruct (NF f1 R rhs) as [[v f2]|] eqn:E2; [|intro H; discriminate H].
    intros _.
    rewrite (cpp_nf_mono fuel R fuel' f1 lhs u Hle E1).
    assert (Hle2 : f1 <= f1 + (fuel' - fuel)) by lia.
    rewrite (cpp_nf_mono f1 R (f1 + (fuel' - fuel)) f2 rhs v Hle2 E2).
    reflexivity.
  Qed.

End Decider.

(* ------------------------------------------------------------------ *)
(* The propositions.                                            *)
(* ------------------------------------------------------------------ *)

Lemma program_decider_right_proof : program_decider_right.
Proof.
  unfold program_decider_right. intros. apply pgp_decider_right. assumption.
Qed.

Lemma program_built_iff_proof : program_built_iff.
Proof. unfold program_built_iff. intros. apply pgp_built_iff. Qed.

Lemma program_refusal_reasons_proof : program_refusal_reasons.
Proof. unfold program_refusal_reasons. intros. eapply pgp_refusal_reasons. eassumption. Qed.

Lemma program_built_confluent_proof : program_built_confluent.
Proof. unfold program_built_confluent. intros. eapply pgp_built_confluent; eassumption. Qed.

Lemma program_equal_iff_same_nf_proof : program_equal_iff_same_nf.
Proof. unfold program_equal_iff_same_nf. intros. apply pgp_equal_iff; assumption. Qed.

Lemma program_not_equal_iff_different_nf_proof : program_not_equal_iff_different_nf.
Proof. unfold program_not_equal_iff_different_nf. intros. apply pgp_not_equal_iff; assumption. Qed.

Lemma program_undecided_iff_out_of_steps_proof : program_undecided_iff_out_of_steps.
Proof. unfold program_undecided_iff_out_of_steps. intros. apply pgp_undecided_iff; assumption. Qed.

Lemma program_question_not_ok_undecided_proof : program_question_not_ok_undecided.
Proof. unfold program_question_not_ok_undecided. intros. eapply pgp_question_not_ok; eassumption. Qed.

Lemma program_fuel_monotone_proof : program_fuel_monotone.
Proof. unfold program_fuel_monotone. intros. apply pgp_fuel_monotone; assumption. Qed.
