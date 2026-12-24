(* Proofs for piece base-decide-completion.
   Statements: Spec/base_decide_completion.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas (prefix kcp_) are in this file.

   All 9 are proved, with no open goals. completion_decider_right follows
   from completion_rules_invariants by kcp_decider_right_of_inv.
   How it goes (Section Main):
   - kcp_rok: a good rule (provable in its context, left side not a
     variable, every context variable occurs in the left side, context
     variables are vs 0..|c|-1). kcp_rsok / kcp_eok: all rules good, all
     pending equations provable.
   - kcp_prepare / kcp_insert / kcp_saturate / kcp_process /
     kcp_complete_go / kcp_build carry these, plus "every theory equation
     is convertible by the current rules", through kc_build.
     kcp_build is parametric in kcp_cp_ok (critical pairs are provable).
   - kcp_ren_apart: the final distinctness check over vs 0..2w gives
     cp_renaming_apart; kcp_invariants_of_cp puts the four facts together.
   - kcp_cp_core / kcp_cp_ok_all: a critical pair is provable in
     (c1 ++ ren c2) filtered to the variables the unifier leaves unbound:
     both rules weakened to the joined context, unify_keeps_sorts_proof
     gives a context morphism, kcp_mor_filter moves it to the filtered
     context, then pv_subst, one root step of the renamed second rule
     under a hole (cpp_step_fill) and cpp_steps_sound. *)

From Stdlib Require Import List PeanoNat Lia Bool String.
From Stdlib Require Import Relations.Relation_Operators Relations.Operators_Properties.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Spec.base_decide_completion_lpo.
From CqlCoq Require Import Spec.base_decide_completion_cp.
From CqlCoq Require Import Spec.base_decide_completion.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_completion_unify.
From CqlCoq Require Import Proofs.base_decide_completion_lpo.
From CqlCoq Require Import Proofs.base_decide_completion_cp.

Set Warnings "-register-all".
Local Open Scope bool_scope.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The default precedence lists every head.                           *)
(* ------------------------------------------------------------------ *)

Section Prec.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation HE := (lpo_head_eqb Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                          Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation PI := (lpo_prec_index Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                          Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma kcp_he_refl (h : hd) : HE h h = true.
  Proof.
    destruct h; cbn;
      repeat match goal with
             | |- context [if ?d ?a ?a then _ else _] =>
                 destruct (d a a) as [_|Hn]; [|exfalso; exact (Hn eq_refl)]
             end; reflexivity.
  Qed.

  Lemma kcp_insert_cons (e e' : hd * nat) (l : list (hd * nat)) :
    kc_insert e (e' :: l)
    = if Nat.ltb (kc_rank (snd e)) (kc_rank (snd e')) then e :: e' :: l
      else e' :: kc_insert e l.
  Proof. reflexivity. Qed.

  Lemma kcp_insert_in (e q : hd * nat) (l : list (hd * nat)) :
    In q l -> In q (kc_insert e l).
  Proof.
    induction l as [|e' l IH]; [intros []|].
    rewrite kcp_insert_cons. destruct (Nat.ltb (kc_rank (snd e)) (kc_rank (snd e'))); intros [<-|H].
    - apply in_cons, in_eq.
    - apply in_cons, in_cons, H.
    - apply in_eq.
    - apply in_cons, IH, H.
  Qed.

  Lemma kcp_insert_self (e : hd * nat) (l : list (hd * nat)) :
    In e (kc_insert e l).
  Proof.
    induction l as [|e' l IH]; [left; reflexivity|].
    rewrite kcp_insert_cons. destruct (Nat.ltb (kc_rank (snd e)) (kc_rank (snd e'))); [apply in_eq | apply in_cons, IH].
  Qed.

  Definition kcp_has (acc : list (hd * nat)) (h : hd) : Prop :=
    exists q, In q acc /\ HE h (fst q) = true.

  Local Abbreviation step := (fun (acc : list (hd * nat)) (e : hd * (list (Ty + En) * (Ty + En))) =>
            if existsb (fun q => HE (fst e) (fst q)) acc then acc
            else kc_insert (fst e, List.length (fst (snd e))) acc).

  Lemma kcp_fold_keeps (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    forall acc h, kcp_has acc h -> kcp_has (fold_left step l acc) h.
  Proof.
    induction l as [|e l IH]; intros acc h H; cbn; [exact H|].
    apply IH. destruct (existsb _ acc); [exact H|].
    destruct H as [q [Hq Hh]]. exists q. split; [apply kcp_insert_in; exact Hq | exact Hh].
  Qed.

  Lemma kcp_fold_has (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    forall acc e, In e l -> kcp_has (fold_left step l acc) (fst e).
  Proof.
    induction l as [|e0 l IH]; intros acc e He; cbn; [destruct He|].
    destruct He as [->|He]; [|apply IH; exact He].
    apply kcp_fold_keeps.
    destruct (existsb (fun q => HE (fst e) (fst q)) acc) eqn:Ex.
    - apply existsb_exists in Ex. exact Ex.
    - exists (fst e, List.length (fst (snd e))). split; [apply kcp_insert_self|].
      cbn. apply kcp_he_refl.
  Qed.

  Lemma kcp_index_some (acc : list (hd * nat)) (h : hd) :
    kcp_has acc h -> exists i, PI (map fst acc) h = Some i.
  Proof.
    induction acc as [|q acc IH]; intros [q' [Hq Hh]]; [destruct Hq|].
    cbn. destruct (HE h (fst q)) eqn:E; [eexists; reflexivity|].
    destruct Hq as [<-|Hq]; [rewrite Hh in E; discriminate|].
    destruct IH as [i Hi]; [exists q'; split; assumption|].
    rewrite Hi. eexists; reflexivity.
  Qed.

  Lemma kcp_first_unlisted_none (p : list hd) (hs : list hd) :
    (forall h, In h hs -> exists i, PI p h = Some i) ->
    lpo_first_unlisted Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec p hs = None.
  Proof.
    induction hs as [|h hs IH]; intro H; cbn; [reflexivity|].
    destruct (H h (or_introl eq_refl)) as [i Hi]. rewrite Hi.
    apply IH. intros h' Hh'. apply H. right; exact Hh'.
  Qed.

  Lemma kcp_default_lists_all (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    lpo_first_unlisted Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec
      (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
         Sk_eq_dec Obj_eq_dec th)
      (map fst (kb_syms th)) = None.
  Proof.
    apply kcp_first_unlisted_none. intros h Hh.
    apply in_map_iff in Hh. destruct Hh as [e [<- He]].
    unfold kc_default_prec. apply kcp_index_some.
    apply (kcp_fold_has (kb_syms th) [] e He).
  Qed.

End Prec.

Lemma completion_default_prec_lists_all_proof : completion_default_prec_lists_all.
Proof.
  unfold completion_default_prec_lists_all. intros. apply kcp_default_lists_all.
Qed.

Lemma completion_refuses_ill_sorted_proof : completion_refuses_ill_sorted.
Proof.
  unfold completion_refuses_ill_sorted. intros until th. intro H.
  unfold completion_decider. rewrite H. reflexivity.
Qed.

Lemma completion_refuses_precedence_proof : completion_refuses_precedence.
Proof.
  unfold completion_refuses_precedence. intros until th. intros H Hu.
  unfold completion_decider. rewrite H. cbn [negb].
  unfold kc_prec_choice. rewrite Hu. reflexivity.
Qed.

Lemma completion_refuses_default_unoriented_proof : completion_refuses_default_unoriented.
Proof.
  unfold completion_refuses_default_unoriented. intros until r. intros H Hin Hgt.
  unfold completion_decider. rewrite H. cbn [negb]. unfold kc_prec_choice.
  unfold kc_orients_as_written.
  match goal with |- context [forallb ?g (kb_eqs th)] =>
    destruct (forallb g (kb_eqs th)) eqn:Hf end; [|reflexivity].
  rewrite forallb_forall in Hf. specialize (Hf _ Hin). cbn in Hf.
  rewrite Hgt in Hf. discriminate.
Qed.

Lemma completion_default_as_given_proof : completion_default_as_given.
Proof.
  unfold completion_default_as_given. intros until th. intro Hall.
  unfold completion_decider.
  destruct (cong_theory_ok _ _ _ _ _ _ _ _ _ th); cbn [negb]; [|reflexivity].
  unfold kc_prec_choice. rewrite kcp_default_lists_all.
  assert (Ho : kc_orients_as_written V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec th) th = true).
  { unfold kc_orients_as_written. apply forallb_forall.
    intros [[c l] r] Hin. apply Hall with (c := c). exact Hin. }
  rewrite Ho. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The building steps: refusals and step-limit monotonicity.          *)
(* ------------------------------------------------------------------ *)

Section Main.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation rule := (cp_rule V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation prec := (lpo_prec Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation NF := (cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation RW := (cp_rewrite1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation TE := (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation G := (lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                             Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation PROC := (kc_process V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation PREP := (kc_prepare V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation COMP := (@kc_compose V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation INS := (kc_insert_rule V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SAT := (kc_saturate V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation CGO := (kc_complete_go V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation BUILD := (kc_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation QN := (kc_question V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma kcp_te_false (a b : tm) : a <> b -> TE a b = false.
  Proof.
    intro H. destruct (TE a b) eqn:E; [|reflexivity].
    exfalso. apply H. apply (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec a b) E).
  Qed.

  Lemma kcp_rw_nil (t : tm) : RW ([] : list rule) t = None.
  Proof.
    destruct (RW [] t) as [t'|] eqn:E; [|reflexivity].
    exfalso. pose proof (cp_rewrite1_step_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec ([] : list rule) t t' E) as H.
    clear E. induction H; cbn in *; tauto.
  Qed.

  Lemma kcp_nf_nil (fuel : nat) (t : tm) : NF fuel ([] : list rule) t = Some (t, fuel).
  Proof. destruct fuel; cbn [cp_nf]; rewrite kcp_rw_nil; reflexivity. Qed.

  Lemma kcp_nf_plus (fuel d f : nat) (R : list rule) (t u : tm) :
    NF fuel R t = Some (u, f) -> NF (fuel + d) R t = Some (u, f + d).
  Proof.
    intro H. pose proof (cp_nf_fuel_monotone_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec fuel (fuel + d) f R t u ltac:(lia) H) as H'.
    replace (f + d) with (f + (fuel + d - fuel)) by lia. exact H'.
  Qed.

  (* An unorientable equation stops kc_prepare. *)
  Lemma kcp_prepare_unorientable (inh : list (Ty + En)) (p : prec) (vs : nat -> V)
      (c : ctx) (l r : tm) :
    l <> r -> G p l r = false -> G p r l = false ->
    exists why, PREP inh p vs c l r = ko_stop why.
  Proof.
    intros Hne Hlr Hrl. unfold kc_prepare. rewrite (kcp_te_false l r Hne).
    destruct (kc_trim _ _ _ _ _ _) as [c'|why]; [|eexists; reflexivity].
    unfold kc_orient, lpo_compare.
    destruct (lpo_first_unlisted _ _ _ _ _ _ _ _ _) as [h|]; [eexists; reflexivity|].
    destruct (lpo_first_arity_clash _ _) as [g|]; [eexists; reflexivity|].
    rewrite Hlr, Hrl. eexists; reflexivity.
  Qed.

  Lemma kcp_process_unorientable (inh : list (Ty + En)) (p : prec) (vs : nat -> V)
      (c : ctx) (l r : tm) :
    l <> r -> G p l r = false -> G p r l = false ->
    forall eqs fuel acc, In (c, l, r) eqs ->
    exists why, PROC inh p vs [] fuel eqs acc = ko_stop why.
  Proof.
    intros Hne Hlr Hrl eqs. induction eqs as [|[[c0 a] b] eqs IH];
      intros fuel acc Hin; [destruct Hin|].
    cbn [kc_process]. rewrite !kcp_nf_nil.
    destruct Hin as [E|Hin].
    - injection E as -> -> ->.
      destruct (kcp_prepare_unorientable inh p vs c l r Hne Hlr Hrl) as [why Hw].
      rewrite Hw. exists why; reflexivity.
    - destruct (PREP inh p vs c0 a b) as [[q|]|why]; [apply IH; exact Hin
        | apply IH; exact Hin | exists why; reflexivity].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* More steps: the same result, the extra steps left over.          *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_process_plus (inh : list (Ty + En)) (p : prec) (vs : nat -> V)
      (R : list rule) (d : nat) :
    forall eqs fuel acc acc' f,
    PROC inh p vs R fuel eqs acc = ko_ok (acc', f) ->
    PROC inh p vs R (fuel + d) eqs acc = ko_ok (acc', f + d).
  Proof.
    intro eqs. induction eqs as [|[[c a] b] eqs IH]; intros fuel acc acc' f H;
      cbn [kc_process] in H |- *.
    - injection H as <- <-. reflexivity.
    - destruct (NF fuel R a) as [[a' f1]|] eqn:E1; [|discriminate H].
      rewrite (kcp_nf_plus fuel d f1 R a a' E1).
      destruct (NF f1 R b) as [[b' f2]|] eqn:E2; [|discriminate H].
      rewrite (kcp_nf_plus f1 d f2 R b b' E2).
      destruct (PREP inh p vs c a' b') as [[q|]|why]; [| |discriminate H];
        apply IH; exact H.
  Qed.

  Lemma kcp_compose_plus (d : nat) :
    forall (post : list rule) fuel pre R' f,
    COMP fuel pre post = ko_ok (R', f) ->
    COMP (fuel + d) pre post = ko_ok (R', f + d).
  Proof.
    intro post. induction post as [|[[c l] r] post IH]; intros fuel pre R' f H;
      cbn [kc_compose] in H |- *.
    - injection H as <- <-. reflexivity.
    - destruct (NF fuel (pre ++ post) r) as [[r' f1]|] eqn:E1; [|discriminate H].
      rewrite (kcp_nf_plus fuel d f1 _ r r' E1).
      apply IH; exact H.
  Qed.

  Lemma kcp_insert_plus (d fuel : nat) (R : list rule) (q : rule) R' back f :
    INS fuel R q = ko_ok (R', back, f) ->
    INS (fuel + d) R q = ko_ok (R', back, f + d).
  Proof.
    unfold kc_insert_rule. intro H.
    destruct (COMP fuel [] _) as [[R1 f1]|why] eqn:E; [|discriminate H].
    rewrite (kcp_compose_plus d _ fuel [] R1 f1 E).
    injection H as <- <- <-. reflexivity.
  Qed.

  Lemma kcp_saturate_plus (inh : list (Ty + En)) (p : prec) (vs : nat -> V) (d : nat) :
    forall n fuel R E added R' a' f,
    SAT inh p vs n fuel R E added = ko_ok (R', a', f) ->
    SAT inh p vs (n + d) (fuel + d) R E added = ko_ok (R', a', f + d).
  Proof.
    intro n. induction n as [|n IH]; intros fuel R E added R' a' f H;
      cbn [kc_saturate] in H; [discriminate H|].
    change (S n + d) with (S (n + d)). cbn [kc_saturate].
    destruct E as [|[[c a] b] E].
    - injection H as <- <- <-. reflexivity.
    - destruct fuel as [|f0]; [discriminate H|].
      change (S f0 + d) with (S (f0 + d)).
      destruct (NF f0 R a) as [[a1 f1]|] eqn:E1; [|discriminate H].
      rewrite (kcp_nf_plus f0 d f1 R a a1 E1).
      destruct (NF f1 R b) as [[b1 f2]|] eqn:E2; [|discriminate H].
      rewrite (kcp_nf_plus f1 d f2 R b b1 E2).
      destruct (PREP inh p vs c a1 b1) as [[q|]|why]; [| |discriminate H].
      + destruct (INS f2 R q) as [[[R1 back] f3]|why] eqn:E3; [|discriminate H].
        rewrite (kcp_insert_plus d f2 R q R1 back f3 E3).
        apply IH; exact H.
      + apply IH; exact H.
  Qed.

  Lemma kcp_complete_go_plus (inh : list (Ty + En)) (p : prec) (vs : nat -> V) (d : nat) :
    forall n fuel R R' f,
    CGO inh p vs n fuel R = ko_ok (R', f) ->
    CGO inh p vs (n + d) (fuel + d) R = ko_ok (R', f + d).
  Proof.
    intro n. induction n as [|n IH]; intros fuel R R' f H;
      cbn [kc_complete_go] in H; [discriminate H|].
    destruct fuel as [|f0]; [discriminate H|].
    change (S n + d) with (S (n + d)). change (S f0 + d) with (S (f0 + d)).
    cbn [kc_complete_go].
    destruct (negb _); [discriminate H|].
    destruct (kc_critical_pairs _ _ _ _ _ _ _ _ _ _) as [cps|]; [|discriminate H].
    change (S (f0 + d)) with (S f0 + d).
    destruct (SAT inh p vs (S f0) f0 R cps 0) as [[[R1 [|k]] f1]|why] eqn:E;
      [| |discriminate H].
    - rewrite (kcp_saturate_plus inh p vs d (S f0) f0 R cps 0 R1 0 f1 E).
      injection H as <- <-. reflexivity.
    - rewrite (kcp_saturate_plus inh p vs d (S f0) f0 R cps 0 R1 (S k) f1 E).
      apply IH; exact H.
  Qed.

  Lemma kcp_build_plus (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (p : prec)
      (vs : nat -> V) (d fuel : nat) R f :
    BUILD th p vs fuel = ko_ok (R, f) -> BUILD th p vs (fuel + d) = ko_ok (R, f + d).
  Proof.
    unfold kc_build. intro H.
    destruct (PROC _ p vs [] fuel (kb_eqs th) []) as [[R0 f0]|why] eqn:E0; [|discriminate H].
    rewrite (kcp_process_plus _ p vs [] d (kb_eqs th) fuel [] R0 f0 E0).
    destruct (SAT _ p vs (S f0) f0 [] R0 0) as [[[R1 k] f1]|why] eqn:E1; [|discriminate H].
    change (S (f0 + d)) with (S f0 + d).
    rewrite (kcp_saturate_plus _ p vs d (S f0) f0 [] R0 0 R1 k f1 E1).
    unfold kc_complete in H |- *.
    apply kcp_complete_go_plus; exact H.
  Qed.

  Lemma kcp_question_plus (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (p : prec)
      (vs : nat -> V) (R : list rule) (f d : nat) (c : ctx) (lhs rhs : tm) :
    answer_decided (QN th p vs R f c lhs rhs) = true ->
    QN th p vs R (f + d) c lhs rhs = QN th p vs R f c lhs rhs.
  Proof.
    unfold kc_question. intro H.
    destruct (negb _); [discriminate H|].
    destruct (kb_sort _ _ _ _ _ _ _ _ _ _ _ lhs) as [s1|]; [|discriminate H].
    destruct (kb_sort _ _ _ _ _ _ _ _ _ _ _ rhs) as [s2|]; [|discriminate H].
    destruct (srt_eqb _ _ s1 s2); [|discriminate H].
    destruct (NF f R lhs) as [[u f1]|] eqn:E1; [|discriminate H].
    rewrite (kcp_nf_plus f d f1 R lhs u E1).
    destruct (NF f1 R rhs) as [[w f2]|] eqn:E2; [|discriminate H].
    rewrite (kcp_nf_plus f1 d f2 R rhs w E2).
    destruct (TE u w); [reflexivity|].
    destruct (cp_check _ _ _ _ _ _ _ _ _ _ f2 R) eqn:E3; try discriminate H.
    rewrite (cp_check_fuel_monotone_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec _ _ f2 (f2 + d) R ltac:(lia) E3).
    reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The decider, given the rule invariants.                           *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_red_order (p : prec) : cp_reduction_order (G p).
  Proof.
    split; [|split].
    - exact (lpo_well_founded_proof _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p).
    - intros sigma s t H.
      exact (lpo_closed_under_subst_proof _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p sigma s t H).
    - intros s t H.
      exact (lpo_closed_under_context_proof _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p s t H).
  Qed.

  Lemma kcp_te_true (a b : tm) : TE a b = true -> a = b.
  Proof.
    intro E. exact (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec a b) E).
  Qed.

  Lemma kcp_question_right (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (p : prec)
      (vs : nat -> V) (R : list rule) (f : nat) :
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th R ->
    cp_rules_fit_contexts R ->
    cp_eqs_convertible th R ->
    cp_renaming_apart (kc_ren V_eq_dec vs R) R ->
    answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th (QN th p vs R f).
  Proof.
    intros Hpv Hfit Hconv Hren c lhs rhs Hq.
    pose proof Hq as (Hdecl & s & Hs1 & Hs2).
    unfold kc_question.
    destruct (negb _); [split; intro H; discriminate H|].
    unfold sort_of in Hs1, Hs2. rewrite Hs1, Hs2.
    destruct (srt_eqb _ _ s s); [|split; intro H; discriminate H].
    destruct (NF f R lhs) as [[u f1]|] eqn:E1; [|split; intro H; discriminate H].
    destruct (NF f1 R rhs) as [[w f2]|] eqn:E2; [|split; intro H; discriminate H].
    destruct (TE u w) eqn:Et.
    - apply kcp_te_true in Et. subst w.
      split; intro H; [|discriminate H].
      exact (cp_same_nf_provable_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th R c lhs rhs u
        f f1 f1 f2 Hpv Hfit Hq E1 E2).
    - destruct (cp_check _ _ _ _ _ _ _ _ _ _ f2 R) eqn:Ec;
        split; intro H; try discriminate H.
      intro Hp.
      refine (cp_accepted_different_nf_not_provable_proof _ _ _ _ _ _ _ _ _ V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th (G p) (kc_ren V_eq_dec vs R) f2 f f1 f1 f2 R c lhs rhs u w
        (kcp_red_order p) Hren Ec Hconv E1 E2 _ Hp).
      intro Huw. subst w. rewrite (pf_teq_refl _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec u) in Et. discriminate Et.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Generic helpers: sorts, variables, conversion, LPO, unifier.      *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation CLK := (ctx_lookup V Ty En V_eq_dec).
  Local Abbreviation lk := (un_lookup V_eq_dec).
  Local Abbreviation sub := (un_subst_of V_eq_dec).

  Lemma kcp_subst_id (t : tm) : tm_subst (fun x => t_var x) t = t.
  Proof. apply ucu_subst_fixes. intros z _. reflexivity. Qed.

  Lemma kcp_rule_step (T : list rule) (c : ctx) (l r : tm) :
    In (c, l, r) T -> cp_step T l r.
  Proof.
    intro Hin. pose proof (cs_root c l r (fun x => t_var x) Hin) as H.
    rewrite !kcp_subst_id in H. exact H.
  Qed.

  Lemma kcp_conv_sub (S T : list rule) :
    (forall c l r, In (c, l, r) S -> cp_conv T l r) ->
    forall u v, cp_conv S u v -> cp_conv T u v.
  Proof.
    intros H u v Hc.
    induction Hc as [x y Hs | x | x y _ IH | x y z _ IH1 _ IH2].
    - induction Hs as [c l r σ Hin | f pre post u u' _ IH | a u u' _ IH | k u u' _ IH].
      + apply cpp_conv_subst. exact (H c l r Hin).
      + apply cpp_conv_sym. exact IH.
      + apply cpp_conv_att. exact IH.
      + apply cpp_conv_fk. exact IH.
    - apply rst_refl.
    - apply rst_sym. exact IH.
    - eapply rst_trans; eassumption.
  Qed.

  Lemma kcp_conv_incl (S T : list rule) :
    incl S T -> forall u v, cp_conv S u v -> cp_conv T u v.
  Proof.
    intro H. apply kcp_conv_sub. intros c l r Hin. apply rst_step.
    apply (kcp_rule_step T c l r). apply H. exact Hin.
  Qed.

  Lemma kcp_steps_conv_sub (S T : list rule) :
    (forall c l r, In (c, l, r) S -> cp_conv T l r) ->
    forall u v, cp_steps S u v -> cp_conv T u v.
  Proof.
    intros H u v Hs. apply (kcp_conv_sub S T H). apply cpp_steps_conv. exact Hs.
  Qed.

  (* Sorts of terms under a substitution, between two contexts. *)
  Lemma kcp_sort_subst (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
      (c0 c : ctx) (σ : V -> tm) :
    forall t, (forall z s, In z (un_vars t) -> CLK z c0 = Some s -> KS syms c (σ z) = Some s) ->
    forall r, KS syms c0 t = Some r -> KS syms c (tm_subst σ t) = Some r.
  Proof.
    intro t. induction t as [x | f args IHargs | a u IHt | k u IHt | g | s | o ty]
      using ucu_ind; intros Hsg r H.
    - cbn [tm_subst]. apply Hsg; [left; reflexivity | exact H].
    - rewrite ucu_subst_sym. apply ucu_sort_sym_iff in H.
      destruct H as [ss [E F]]. apply ucu_sort_sym_iff. exists ss. split; [exact E|].
      assert (Hsg' : forall a, In a args -> forall z s', In z (un_vars a) ->
                CLK z c0 = Some s' -> KS syms c (σ z) = Some s').
      { intros a Ha z s' Hz. apply Hsg. rewrite ucu_un_vars_sym. apply in_flat_map.
        exists a. split; assumption. }
      clear E Hsg. induction F as [|a s args' ss' Has F IHF]; [constructor|].
      cbn [map]. constructor.
      + inversion IHargs as [|? ? IHa _]. apply IHa; [|exact Has].
        apply Hsg'. left. reflexivity.
      + inversion IHargs as [|? ? _ IHr]. apply IHF; [exact IHr|].
        intros a' Ha'. apply Hsg'. right. exact Ha'.
    - cbn [tm_subst]. apply ucu_sort_att_iff in H. destruct H as [s [E F]].
      apply ucu_sort_att_iff. exists s. split; [exact E | apply IHt; [exact Hsg | exact F]].
    - cbn [tm_subst]. apply ucu_sort_fk_iff in H. destruct H as [s [E F]].
      apply ucu_sort_fk_iff. exists s. split; [exact E | apply IHt; [exact Hsg | exact F]].
    - exact H.
    - exact H.
    - exact H.
  Qed.

  (* The same term in a context that agrees on its variables. *)
  Lemma kcp_sort_agree (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
      (c0 c : ctx) (t : tm) :
    (forall z s, In z (un_vars t) -> CLK z c0 = Some s -> CLK z c = Some s) ->
    forall r, KS syms c0 t = Some r -> KS syms c t = Some r.
  Proof.
    intros H r Hr. rewrite <- (kcp_subst_id t).
    apply (kcp_sort_subst syms c0 c (fun x => t_var x) t); [|exact Hr].
    intros z s Hz Hs. cbn. exact (H z s Hz Hs).
  Qed.

  Lemma kcp_f2_in_l {A B : Type} (P : A -> B -> Prop) (l : list A) (ss : list B) :
    Forall2 P l ss -> forall a, In a l -> exists s, P a s.
  Proof.
    induction 1 as [|x y l ss Hxy _ IH]; intros a Ha; [destruct Ha|].
    destruct Ha as [<- | Ha]; [exists y; exact Hxy | exact (IH a Ha)].
  Qed.

  (* Every variable of a term with a sort has a sort. *)
  Lemma kcp_sort_dom (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
      (c : ctx) :
    forall t r, KS syms c t = Some r ->
    forall z, In z (un_vars t) -> exists s, CLK z c = Some s.
  Proof.
    intro t. induction t as [x | f args IHargs | a u IHt | k u IHt | g | s | o ty]
      using ucu_ind; intros r H z Hz.
    - destruct Hz as [<- | []]. exists r. exact H.
    - apply ucu_sort_sym_iff in H. destruct H as [ss [_ F]].
      rewrite ucu_un_vars_sym in Hz. apply in_flat_map in Hz. destruct Hz as [a [Ha Hz]].
      rewrite Forall_forall in IHargs.
      destruct (kcp_f2_in_l _ args ss F a Ha) as [sa Sa].
      exact (IHargs a Ha sa Sa z Hz).
    - apply ucu_sort_att_iff in H. destruct H as [s [_ F]]. exact (IHt s F z Hz).
    - apply ucu_sort_fk_iff in H. destruct H as [s [_ F]]. exact (IHt s F z Hz).
    - destruct Hz.
    - destruct Hz.
    - destruct Hz.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Heads, table lookups, inhabited sorts.                            *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))%type.
  Local Abbreviation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KL := (kc_lookup Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HEL := (lpo_head_eqb Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma kcp_hel_eq (h h' : head Ty Sym Fk Att Gen Sk Obj) : HEL h h' = true -> h = h'.
  Proof.
    destruct h, h'; cbn; intro H; try discriminate;
      repeat match goal with
             | H : context [if ?d then _ else _] |- _ => destruct d; subst
             end; try discriminate; reflexivity.
  Qed.

  Lemma kcp_kl_sl (h : head Ty Sym Fk Att Gen Sk Obj) (l : list entry) : KL h l = SL h l.
  Proof.
    induction l as [|[h' e] l IH]; [reflexivity|]. cbn.
    replace (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec h h') with (HEL h h')
      by (destruct h, h'; reflexivity).
    destruct (HEL h h'); [reflexivity | exact IH].
  Qed.

  Lemma kcp_kl_in (h : head Ty Sym Fk Att Gen Sk Obj) (l : list entry) (e : list srt * srt) :
    KL h l = Some e -> In (h, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; intro H; [discriminate|].
    destruct (HEL h h') eqn:E.
    - apply kcp_hel_eq in E. subst. injection H as <-. left. reflexivity.
    - right. apply IH, H.
  Qed.

  Lemma kcp_seqb_true (s s' : srt) : srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s, s'; cbn; try discriminate;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      intro H; try discriminate; subst; reflexivity.
  Qed.

  Lemma kcp_srt_mem_in (s : srt) (l : list srt) :
    kc_srt_mem Ty_eq_dec En_eq_dec s l = true -> In s l.
  Proof.
    unfold kc_srt_mem. rewrite existsb_exists. intros [x [Hx E]].
    apply kcp_seqb_true in E. subst. exact Hx.
  Qed.

  Lemma kcp_shape (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall h ss r, In (h, (ss, r)) (kb_syms th) ->
    match h with
    | h_sym _ => True
    | h_att _ | h_fk _ => List.length ss = 1
    | _ => ss = []
    end.
  Proof.
    unfold cong_theory_ok. intros H h ss r Hin.
    apply andb_prop in H. destruct H as [H _].
    rewrite forallb_forall in H. specialize (H _ Hin).
    unfold sym_entry_ok in H. apply andb_prop in H. destruct H as [_ H].
    unfold shape_ok in H.
    destruct h; try exact I; apply Nat.eqb_eq in H;
      first [exact H | (destruct ss; [reflexivity | discriminate H])].
  Qed.

  Definition kcp_inh (syms : list entry) (s : srt) : Prop :=
    exists t : tm, KS syms [] t = Some s.

  Lemma kcp_closed_sort (syms : list entry) (t : tm) (s : srt) :
    KS syms [] t = Some s -> forall c, KS syms c t = Some s.
  Proof.
    intros H c. apply (kcp_sort_agree syms [] c t); [|exact H].
    intros z s' _ E. discriminate E.
  Qed.

  Lemma kcp_closed_vars (syms : list entry) (t : tm) (s : srt) :
    KS syms [] t = Some s -> un_vars t = [].
  Proof.
    intro H. destruct (un_vars t) as [|z l] eqn:E; [reflexivity|].
    destruct (kcp_sort_dom syms [] t s H z) as [s' Hs'];
      [rewrite E; left; reflexivity | discriminate Hs'].
  Qed.

  Lemma kcp_inh_list (syms : list entry) (ss : list srt) :
    (forall s, In s ss -> kcp_inh syms s) ->
    exists ts, Forall2 (fun u s => KS syms [] u = Some s) ts ss.
  Proof.
    induction ss as [|s ss IH]; intro H; [exists []; constructor|].
    destruct (H s (or_introl eq_refl)) as [t Ht].
    destruct IH as [ts Hts]; [intros s' Hs'; apply H; right; exact Hs'|].
    exists (t :: ts). constructor; assumption.
  Qed.

  Lemma kcp_inh_step (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (l : list entry) (acc : list srt),
    (forall s, In s acc -> kcp_inh (kb_syms th) s) ->
    forall s, In s (fold_left
      (fun acc e =>
         match KL (fst e) (kb_syms th) with
         | Some (ss, r) =>
             if forallb (fun s => kc_srt_mem Ty_eq_dec En_eq_dec s acc) ss
                && negb (kc_srt_mem Ty_eq_dec En_eq_dec r acc)
             then acc ++ [r] else acc
         | None => acc
         end) l acc) -> kcp_inh (kb_syms th) s.
  Proof.
    intros Hok l. induction l as [|e l IH]; intros acc Hacc; cbn [fold_left]; [exact Hacc|].
    apply IH. destruct (KL (fst e) (kb_syms th)) as [[ss r]|] eqn:Ek; [|exact Hacc].
    destruct (forallb _ ss && _) eqn:Ec; [|exact Hacc].
    intros s Hs. apply in_app_iff in Hs. destruct Hs as [Hs | [<- | []]]; [exact (Hacc s Hs)|].
    apply andb_prop in Ec. destruct Ec as [Ec _]. rewrite forallb_forall in Ec.
    assert (Hss : forall s, In s ss -> kcp_inh (kb_syms th) s).
    { intros s Hs. apply Hacc. apply kcp_srt_mem_in. exact (Ec s Hs). }
    pose proof (kcp_kl_in _ _ _ Ek) as Hin.
    pose proof (kcp_shape th Hok _ _ _ Hin) as Hsh.
    rewrite kcp_kl_sl in Ek.
    destruct (fst e) as [f | k | a | g | sk | o ty] eqn:Ef.
    - destruct (kcp_inh_list _ ss Hss) as [ts Hts].
      exists (t_sym f ts). apply ucu_sort_sym_iff. exists ss. split; [exact Ek | exact Hts].
    - destruct ss as [|s0 [|]]; try discriminate Hsh.
      destruct (Hss s0 (or_introl eq_refl)) as [t0 Ht0].
      exists (t_fk k t0). apply ucu_sort_fk_iff. exists s0. split; [exact Ek | exact Ht0].
    - destruct ss as [|s0 [|]]; try discriminate Hsh.
      destruct (Hss s0 (or_introl eq_refl)) as [t0 Ht0].
      exists (t_att a t0). apply ucu_sort_att_iff. exists s0. split; [exact Ek | exact Ht0].
    - subst ss. exists (t_gen g). cbn [kb_sort]. rewrite Ek. reflexivity.
    - subst ss. exists (t_sk sk). cbn [kb_sort]. rewrite Ek. reflexivity.
    - subst ss. exists (t_obj o ty). cbn [kb_sort]. rewrite Ek. reflexivity.
  Qed.

  Lemma kcp_inhabited (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall s, In s (kc_inhabited Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                      Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th)) ->
    kcp_inh (kb_syms th) s.
  Proof.
    intro Hok. unfold kc_inhabited.
    assert (Hit : forall n acc, (forall s, In s acc -> kcp_inh (kb_syms th) s) ->
              forall s, In s (kc_inhabited_iter Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec n (kb_syms th) acc) ->
              kcp_inh (kb_syms th) s).
    { induction n as [|n IH]; intros acc Hacc; cbn [kc_inhabited_iter]; [exact Hacc|].
      apply IH. unfold kc_inhabited_step. apply (kcp_inh_step th Hok). exact Hacc. }
    apply Hit. intros s [].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* LPO: the smaller side has no new variable.                        *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_vars_args (t : tm) (z : V) :
    In z (un_vars t) -> term_is_var t = false ->
    exists w, In w (term_args t) /\ In z (un_vars w).
  Proof.
    intros Hz Hv. destruct t as [x | f args | a u | k u | g | sk | o ty]; cbn [term_args].
    - discriminate Hv.
    - rewrite ucu_un_vars_sym in Hz. apply in_flat_map in Hz. exact Hz.
    - exists u. split; [left; reflexivity | exact Hz].
    - exists u. split; [left; reflexivity | exact Hz].
    - destruct Hz.
    - destruct Hz.
    - destruct Hz.
  Qed.

  Lemma kcp_vars_arg_sub (s w : tm) (z : V) :
    In w (term_args s) -> In z (un_vars w) -> In z (un_vars s).
  Proof.
    intros Hw Hz. destruct s as [x | f args | a u | k u | g | sk | o ty]; cbn [term_args] in Hw.
    - destruct Hw.
    - rewrite ucu_un_vars_sym. apply in_flat_map. exists w. split; assumption.
    - destruct Hw as [<- | []]. exact Hz.
    - destruct Hw as [<- | []]. exact Hz.
    - destruct Hw.
    - destruct Hw.
    - destruct Hw.
  Qed.

  Lemma kcp_G_vars_n (p : prec) (n : nat) :
    forall s t, term_size s + term_size t <= n -> G p s t = true ->
    forall z, In z (un_vars t) -> In z (un_vars s).
  Proof.
    induction n as [|n IH]; intros s t Hn H z Hz.
    - pose proof (pf_size_pos _ _ _ _ _ _ _ _ s). lia.
    - apply pf_G_cases in H. destruct H as [Hs | [Ha Hh]].
      + apply pf_sub_elim in Hs. destruct Hs as [si [Hsi [E | E]]].
        * apply pf_teq_eq in E. subst si. exact (kcp_vars_arg_sub s t z Hsi Hz).
        * apply (kcp_vars_arg_sub s si z Hsi).
          pose proof (pf_sub_lt _ _ _ _ _ _ _ _ s si Hsi).
          exact (IH si t ltac:(lia) E z Hz).
      + apply pf_hb_iff in Hh. destruct Hh as [hs [ht [_ [Et _]]]].
        assert (Hv : term_is_var t = false) by (destruct t; cbn in Et; first [discriminate | reflexivity]).
        destruct (kcp_vars_args t z Hz Hv) as [w [Hw Hzw]].
        assert (Hg : G p s w = true) by (eapply pf_abv_elim; [exact Ha | exact Hw]).
        pose proof (pf_sub_lt _ _ _ _ _ _ _ _ t w Hw).
        exact (IH s w ltac:(lia) Hg z Hzw).
  Qed.

  Lemma kcp_G_vars (p : prec) (s t : tm) :
    G p s t = true -> forall z, In z (un_vars t) -> In z (un_vars s).
  Proof. exact (kcp_G_vars_n p _ s t (Nat.le_refl _)). Qed.

  Lemma kcp_G_nonvar (p : prec) (s t : tm) : G p s t = true -> term_is_var s = false.
  Proof.
    intro H. destruct s; try reflexivity.
    erewrite pf_G_var in H; [discriminate H | reflexivity].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Lists, lookups, contexts.                                         *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_lk_in_nodup (l : list (V * tm)) (x : V) (v : tm) :
    NoDup (map fst l) -> In (x, v) l -> lk x l = Some v.
  Proof.
    induction l as [|[y w] l IH]; intros Hn Hin; [destruct Hin|].
    cbn in Hn |- *. inversion Hn as [|? ? Hy Hn']; subst.
    destruct (V_eq_dec x y) as [<-|Hne].
    - destruct Hin as [E | Hin]; [injection E as <-; reflexivity|].
      exfalso. apply Hy. apply (in_map fst) in Hin. exact Hin.
    - destruct Hin as [E | Hin]; [injection E as -> _; exfalso; apply Hne; reflexivity|].
      exact (IH Hn' Hin).
  Qed.

  Lemma kcp_clk_in_nodup (c : ctx) (x : V) (s : srt) :
    NoDup (map fst c) -> In (x, s) c -> CLK x c = Some s.
  Proof.
    induction c as [|[y w] c IH]; intros Hn Hin; [destruct Hin|].
    cbn in Hn |- *. inversion Hn as [|? ? Hy Hn']; subst.
    destruct (V_eq_dec x y) as [<-|Hne].
    - destruct Hin as [E | Hin]; [injection E as <-; reflexivity|].
      exfalso. apply Hy. apply (in_map fst) in Hin. exact Hin.
    - destruct Hin as [E | Hin]; [injection E as -> _; exfalso; apply Hne; reflexivity|].
      exact (IH Hn' Hin).
  Qed.

  Lemma kcp_clk_filter (P : V * srt -> bool) (c : ctx) (x : V) :
    (forall e, fst e = x -> P e = true) -> CLK x (filter P c) = CLK x c.
  Proof.
    intro HP. induction c as [|[y s] c IH]; [reflexivity|].
    cbn [filter]. destruct (P (y, s)) eqn:Ep; cbn [ctx_lookup].
    - destruct (V_eq_dec x y); [reflexivity | exact IH].
    - destruct (V_eq_dec x y) as [<-|_]; [|exact IH].
      rewrite (HP (x, s) eq_refl) in Ep. discriminate Ep.
  Qed.

  Lemma kcp_vmem_iff (x : V) (l : list V) : kc_vmem V_eq_dec x l = true <-> In x l.
  Proof.
    unfold kc_vmem. rewrite existsb_exists. split.
    - intros [y [Hy E]]. destruct (V_eq_dec x y) as [<-|_]; [exact Hy | discriminate E].
    - intro H. exists x. split; [exact H|]. destruct (V_eq_dec x x); [reflexivity | contradiction].
  Qed.

  Lemma kcp_distinct_nodup (l : list V) : kc_distinct V_eq_dec l = true -> NoDup l.
  Proof.
    induction l as [|x l IH]; cbn; intro H; [constructor|].
    apply andb_prop in H. destruct H as [H1 H2]. constructor; [|exact (IH H2)].
    intro Hin. apply kcp_vmem_iff in Hin. rewrite Hin in H1. discriminate H1.
  Qed.

  Lemma kcp_nodup_filter {A : Type} (P : V * A -> bool) (l : list (V * A)) :
    NoDup (map fst l) -> NoDup (map fst (filter P l)).
  Proof.
    induction l as [|e l IH]; intro Hn; [constructor|].
    cbn in Hn. inversion Hn as [|? ? He Hn']; subst. cbn [filter].
    destruct (P e); [|exact (IH Hn')]. cbn [map]. constructor; [|exact (IH Hn')].
    intro Hin. apply He. apply in_map_iff in Hin. destruct Hin as [e' [E Hin]].
    apply filter_In in Hin. rewrite <- E. apply in_map. exact (proj1 Hin).
  Qed.

  Lemma kcp_dedup_clk (c : ctx) (x : V) : CLK x (kc_dedup V_eq_dec c) = CLK x c.
  Proof.
    induction c as [|[y s] c IH]; [reflexivity|]. cbn [kc_dedup ctx_lookup].
    destruct (V_eq_dec x y) as [_|Hne]; [reflexivity|].
    rewrite kcp_clk_filter; [exact IH|].
    intros e E. destruct (V_eq_dec (fst e) y) as [E'|_]; [|reflexivity].
    exfalso. apply Hne. rewrite <- E, E'. reflexivity.
  Qed.

  Lemma kcp_dedup_in (c : ctx) (e : V * srt) : In e (kc_dedup V_eq_dec c) -> In e c.
  Proof.
    induction c as [|[y s] c IH]; cbn [kc_dedup]; intro H; [exact H|].
    destruct H as [<-|H]; [left; reflexivity|].
    apply filter_In in H. right. apply IH. exact (proj1 H).
  Qed.

  Lemma kcp_dedup_nodup (c : ctx) : NoDup (map fst (kc_dedup V_eq_dec c)).
  Proof.
    induction c as [|[y s] c IH]; cbn [kc_dedup map]; [constructor|].
    constructor; [|apply kcp_nodup_filter; exact IH].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [e [E Hin]].
    apply filter_In in Hin. destruct Hin as [_ Hp].
    destruct (V_eq_dec (fst e) y) as [_|Hne]; [discriminate Hp | exact (Hne E)].
  Qed.

  Lemma kcp_vars_subst (σ : V -> tm) (t : tm) (z y : V) :
    In z (un_vars t) -> In y (un_vars (σ z)) -> In y (un_vars (tm_subst σ t)).
  Proof.
    revert z y. induction t as [x | f args IHargs | a u IHt | k u IHt | g | s | o ty]
      using ucu_ind; intros z y Hz Hy.
    - destruct Hz as [<- | []]. exact Hy.
    - rewrite ucu_subst_sym, ucu_un_vars_sym. rewrite ucu_un_vars_sym in Hz.
      apply in_flat_map in Hz. destruct Hz as [w [Hw Hz]].
      apply in_flat_map. exists (tm_subst σ w). split; [apply in_map; exact Hw|].
      rewrite Forall_forall in IHargs. exact (IHargs w Hw z y Hz Hy).
    - exact (IHt z y Hz Hy).
    - exact (IHt z y Hz Hy).
    - destruct Hz.
    - destruct Hz.
    - destruct Hz.
  Qed.

  Lemma kcp_pv_ws (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c : ctx) (l r : tm) :
    PV th c l r ->
    ctx_declared th c /\ exists s, KS (kb_syms th) c l = Some s /\ KS (kb_syms th) c r = Some s.
  Proof.
    intro H. exact (provable_well_sorted_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c l r H).
  Qed.

  Lemma kcp_pv_vars (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c : ctx) (l r : tm) :
    PV th c l r -> forall z, In z (un_vars l ++ un_vars r) -> exists s, CLK z c = Some s.
  Proof.
    intros H z Hz. destruct (kcp_pv_ws th c l r H) as [_ [s [Hl Hr]]].
    apply in_app_iff in Hz. destruct Hz as [Hz|Hz].
    - exact (kcp_sort_dom _ c l s Hl z Hz).
    - exact (kcp_sort_dom _ c r s Hr z Hz).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* kc_trim.                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_seqb_refl (s : srt) : srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s; cbn;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  Lemma kcp_witness (syms : list entry) (L : list srt) :
    (forall s, In s L -> kcp_inh syms s) ->
    exists wf : srt -> option tm,
      forall s, In s L -> exists t, wf s = Some t /\ KS syms [] t = Some s.
  Proof.
    induction L as [|s0 L IH]; intro H.
    - exists (fun _ => None). intros s [].
    - destruct (H s0 (or_introl eq_refl)) as [t0 Ht0].
      destruct IH as [wf Hwf]; [intros s Hs; apply H; right; exact Hs|].
      exists (fun s => if srt_eqb Ty_eq_dec En_eq_dec s s0 then Some t0 else wf s).
      intros s Hs. destruct (srt_eqb Ty_eq_dec En_eq_dec s s0) eqn:E.
      + apply kcp_seqb_true in E. subst s. exists t0. split; [reflexivity | exact Ht0].
      + destruct Hs as [<- | Hs]; [rewrite kcp_seqb_refl in E; discriminate E|].
        exact (Hwf s Hs).
  Qed.

  Local Abbreviation INH := (kc_inhabited Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                               Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma kcp_trim (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (c c' : ctx) (a b : tm),
    PV th c a b ->
    kc_trim V_eq_dec Ty_eq_dec En_eq_dec (INH (kb_syms th)) c a b = ko_ok c' ->
    PV th c' a b /\ NoDup (map fst c') /\
    (forall x s, In (x, s) c' -> In x (un_vars a ++ un_vars b)).
  Proof.
    intros Hok c c' a b Hp H. unfold kc_trim in H. cbv zeta in H.
    set (d := kc_dedup V_eq_dec c) in H.
    set (occ := un_vars a ++ un_vars b) in H.
    destruct (negb (forallb _ occ)) eqn:E1; [discriminate H|].
    destruct (existsb _ d) eqn:E2; [discriminate H|].
    injection H as <-.
    assert (Hd : forall e, In e d -> kc_vmem V_eq_dec (fst e) occ = false ->
                 In (snd e) (INH (kb_syms th))).
    { intros e He Hv.
      destruct (kc_srt_mem Ty_eq_dec En_eq_dec (snd e) (INH (kb_syms th))) eqn:Em;
        [apply kcp_srt_mem_in; exact Em|].
      exfalso. rewrite <- not_true_iff_false in E2. apply E2.
      apply existsb_exists. exists e. split; [exact He|]. rewrite Hv, Em. reflexivity. }
    destruct (kcp_witness (kb_syms th) (INH (kb_syms th)) (kcp_inhabited th Hok)) as [wf Hwf].
    destruct (kcp_pv_ws th c a b Hp) as [Hdecl _].
    split; [|split].
    - (* first to the deduplicated context *)
      assert (Hpd : PV th d a b).
      { rewrite <- (kcp_subst_id a), <- (kcp_subst_id b).
        apply (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th d c a b (fun x => t_var x) Hp).
        - intros x s Hx. apply Hdecl with x. apply kcp_dedup_in. exact Hx.
        - intros x s Hs. unfold sort_of in *. cbn [kb_sort] in *.
          unfold d. rewrite kcp_dedup_clk. exact Hs. }
      pose (σ := fun x => if kc_vmem V_eq_dec x occ then t_var x
                          else match CLK x d with
                               | Some s => match wf s with Some t => t | None => t_var x end
                               | None => t_var x
                               end).
      assert (Ea : forall t, (forall z, In z (un_vars t) -> In z occ) -> tm_subst σ t = t).
      { intros t Ht. apply ucu_subst_fixes. intros z Hz. unfold σ.
        apply Ht, kcp_vmem_iff in Hz. rewrite Hz. reflexivity. }
      rewrite <- (Ea a), <- (Ea b);
        [| intros z Hz; apply in_or_app; right; exact Hz
         | intros z Hz; apply in_or_app; left; exact Hz].
      apply (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ d a b σ Hpd).
      + intros x s Hx. apply filter_In in Hx. apply Hdecl with x. apply kcp_dedup_in. exact (proj1 Hx).
      + intros x s Hs. unfold sort_of in *. cbn [kb_sort] in Hs. unfold σ.
        destruct (kc_vmem V_eq_dec x occ) eqn:Ev.
        * cbn [kb_sort]. rewrite kcp_clk_filter; [exact Hs|].
          intros e E. rewrite E. exact Ev.
        * rewrite Hs. pose proof (Hd (x, s) (cpp_clk_in x d s Hs) Ev) as Hin. cbn [snd] in Hin.
          destruct (Hwf s Hin) as [t [Et Ht]]. rewrite Et. apply kcp_closed_sort. exact Ht.
    - apply kcp_nodup_filter. apply kcp_dedup_nodup.
    - intros x s Hx. apply filter_In in Hx. apply kcp_vmem_iff. exact (proj2 Hx).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* kc_orient, kc_canon, kc_prepare.                                  *)
  (* ---------------------------------------------------------------- *)

  (* A good rule: provable, fits its context, canonical variables. *)
  Definition kcp_rok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (q : rule) : Prop :=
    PV th (fst (fst q)) (snd (fst q)) (snd q) /\
    term_is_var (snd (fst q)) = false /\
    (forall x s, In (x, s) (fst (fst q)) -> In x (un_vars (snd (fst q)))) /\
    map fst (fst (fst q)) = map vs (seq 0 (List.length (fst (fst q)))).

  Lemma kcp_orient (p : prec) (a b l r : tm) :
    kc_orient V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec p a b = ko_ok (l, r) ->
    G p l r = true /\ ((l = a /\ r = b) \/ (l = b /\ r = a)).
  Proof.
    unfold kc_orient, lpo_compare. intro H.
    destruct (lpo_first_unlisted _ _ _ _ _ _ _ _ _) as [h|]; [discriminate H|].
    destruct (lpo_first_arity_clash _ _) as [f|]; [discriminate H|].
    destruct (G p a b) eqn:E1.
    - injection H as <- <-. split; [exact E1 | left; split; reflexivity].
    - destruct (G p b a) eqn:E2; [|discriminate H].
      injection H as <- <-. split; [exact E2 | right; split; reflexivity].
  Qed.

  Fixpoint kcp_inv (vs : nat -> V) (i : nat) (c : ctx) : list (V * tm) :=
    match c with
    | [] => []
    | (x, s) :: c' => (vs i, t_var x) :: kcp_inv vs (S i) c'
    end.

  Lemma kcp_canon_go (vs : nat -> V) (c : ctx) :
    forall i (b : list (V * tm)) c'', kc_canon_go vs i c = (b, c'') ->
    map fst c'' = map vs (seq i (List.length c)) /\
    map fst b = map fst c /\
    map fst (kcp_inv vs i c) = map fst c'' /\
    (forall x s, In (x, s) c ->
       exists y, In (x, t_var y) b /\ In (y, s) c'' /\ In (y, t_var x) (kcp_inv vs i c)) /\
    (forall y s, In (y, s) c'' -> exists x, In (x, t_var y) b /\ In (x, s) c).
  Proof.
    induction c as [|[x s] c IH]; intros i b c'' H; cbn [kc_canon_go] in H.
    - injection H as <- <-. cbn. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; intros ? ? [].
    - destruct (kc_canon_go vs (S i) c) as [b' c3] eqn:E. injection H as <- <-.
      destruct (IH (S i) b' c3 E) as (H1 & H2 & H3 & H4 & H5).
      cbn [List.length seq map kcp_inv fst].
      split; [f_equal; exact H1|]. split; [f_equal; exact H2|]. split; [f_equal; exact H3|]. split.
      + intros x' s' [E' | Hin].
        * injection E' as <- <-. exists (vs i). split; [left; reflexivity|].
          split; left; reflexivity.
        * destruct (H4 x' s' Hin) as [y (A & B & C)]. exists y.
          split; [right; exact A|]. split; right; assumption.
      + intros y s' [E' | Hin].
        * injection E' as <- <-. exists x. split; left; reflexivity.
        * destruct (H5 y s' Hin) as [x' [A B]]. exists x'. split; right; assumption.
  Qed.

  Lemma kcp_canon (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (c : ctx) (l r : tm) (q : rule) :
    PV th c l r -> NoDup (map fst c) -> term_is_var l = false ->
    (forall x s, In (x, s) c -> In x (un_vars l)) ->
    kc_canon V_eq_dec vs c l r = ko_ok q ->
    kcp_rok th vs q /\ cp_step [q] l r.
  Proof.
    intros Hp Hnd Hnv Hfit H. unfold kc_canon in H.
    destruct (kc_distinct V_eq_dec (map vs (seq 0 (List.length c)))) eqn:Ed; [|discriminate H].
    cbn [negb] in H.
    destruct (kc_canon_go vs 0 c) as [b c''] eqn:Eg. injection H as <-.
    destruct (kcp_canon_go vs c 0 b c'' Eg) as (H1 & H2 & H3 & H4 & H5).
    assert (Nc : NoDup (map fst c'')) by (rewrite H1; apply kcp_distinct_nodup; exact Ed).
    assert (Nb : NoDup (map fst b)) by (rewrite H2; exact Hnd).
    assert (Ni : NoDup (map fst (kcp_inv vs 0 c))) by (rewrite H3; exact Nc).
    assert (Hlen : List.length c'' = List.length c).
    { rewrite <- (length_map fst c''), H1, length_map, length_seq. reflexivity. }
    assert (Hs : forall x s, In (x, s) c -> exists y,
               sub b x = t_var y /\ In (y, s) c'' /\ lk y (kcp_inv vs 0 c) = Some (t_var x)).
    { intros x s Hin. destruct (H4 x s Hin) as [y (A & B & C)]. exists y.
      split; [unfold un_subst_of; rewrite (kcp_lk_in_nodup b x (t_var y) Nb A); reflexivity|].
      split; [exact B | exact (kcp_lk_in_nodup _ y (t_var x) Ni C)]. }
    destruct (kcp_pv_ws th c l r Hp) as [Hdecl _].
    split; [unfold kcp_rok; cbn [fst snd]; split; [|split; [|split]]|].
    - unfold un_apply.
      apply (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th c'' c l r (sub b) Hp).
      + intros y s Hy. destruct (H5 y s Hy) as [x [_ Hx]]. exact (Hdecl x s Hx).
      + intros x s Hx. unfold sort_of in *. cbn [kb_sort] in Hx.
        destruct (Hs x s (cpp_clk_in x c s Hx)) as [y (A & B & _)]. rewrite A.
        cbn [kb_sort]. exact (kcp_clk_in_nodup c'' y s Nc B).
    - destruct l; first [discriminate Hnv | reflexivity].
    - intros y s Hy. destruct (H5 y s Hy) as [x [A B]].
      unfold un_apply. apply (kcp_vars_subst (sub b) l x y (Hfit x s B)).
      unfold un_subst_of. rewrite (kcp_lk_in_nodup b x (t_var y) Nb A). left. reflexivity.
    - rewrite Hlen. exact H1.
    - assert (Hback : forall t, (forall z, In z (un_vars t) -> exists s, CLK z c = Some s) ->
                tm_subst (sub (kcp_inv vs 0 c)) (un_apply V_eq_dec b t) = t).
      { intros t Ht. unfold un_apply. rewrite ucu_subst_comp. apply ucu_subst_fixes.
        intros z Hz. destruct (Ht z Hz) as [s Ez].
        destruct (Hs z s (cpp_clk_in z c s Ez)) as [y (A & _ & C)]. rewrite A.
        cbn [tm_subst]. unfold un_subst_of. rewrite C. reflexivity. }
      assert (Hst : cp_step [(c'', un_apply V_eq_dec b l, un_apply V_eq_dec b r)]
                 (tm_subst (sub (kcp_inv vs 0 c)) (un_apply V_eq_dec b l))
                 (tm_subst (sub (kcp_inv vs 0 c)) (un_apply V_eq_dec b r)))
        by (apply cs_root with c''; left; reflexivity).
      rewrite !Hback in Hst; [exact Hst | |];
        intros z Hz; apply (kcp_pv_vars th c l r Hp); apply in_or_app;
        [right | left]; exact Hz.
  Qed.

  Lemma kcp_prepare (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V) (c : ctx) (a b : tm) (q : rule),
    PV th c a b ->
    PREP (INH (kb_syms th)) p vs c a b = ko_ok (Some q) ->
    kcp_rok th vs q /\ cp_conv [q] a b.
  Proof.
    intros Hok p vs c a b q Hp H. unfold kc_prepare in H.
    destruct (TE a b); [discriminate H|].
    destruct (kc_trim V_eq_dec Ty_eq_dec En_eq_dec _ c a b) as [c'|why] eqn:Et; [|discriminate H].
    destruct (kcp_trim th Hok c c' a b Hp Et) as (Hp' & Hnd & Hocc).
    destruct (kc_orient _ _ _ _ _ _ _ _ p a b) as [[l r]|why] eqn:Eo; [|discriminate H].
    destruct (kcp_orient p a b l r Eo) as [Hg Hlr].
    destruct (kc_canon V_eq_dec vs c' l r) as [q'|why] eqn:Ec; [|discriminate H].
    injection H as <-.
    assert (Hp2 : PV th c' l r).
    { destruct Hlr as [[-> ->]|[-> ->]]; [exact Hp' | apply pv_symm; exact Hp']. }
    assert (Hfit : forall x s, In (x, s) c' -> In x (un_vars l)).
    { intros x s Hx. specialize (Hocc x s Hx). apply in_app_iff in Hocc.
      destruct Hlr as [[-> ->]|[-> ->]]; destruct Hocc as [Hz|Hz];
        first [exact Hz | exact (kcp_G_vars p _ _ Hg x Hz)]. }
    destruct (kcp_canon th vs c' l r q' Hp2 Hnd (kcp_G_nonvar p l r Hg) Hfit Ec) as [Hr Hst].
    split; [exact Hr|].
    destruct Hlr as [[-> ->]|[-> ->]]; [apply rst_step; exact Hst | apply rst_sym, rst_step; exact Hst].
  Qed.


  (* ---------------------------------------------------------------- *)
  (* Bookkeeping: add, compose, insert, saturate, process.             *)
  (* ---------------------------------------------------------------- *)

  Definition kcp_rsok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (R : list rule) : Prop := forall q, In q R -> kcp_rok th vs q.

  Definition kcp_eok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (E : list rule) : Prop := forall c a b, In (c, a, b) E -> PV th c a b.

  Lemma kcp_rules_of_rok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (R : list rule) :
    kcp_rsok th vs R ->
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th R /\ cp_rules_fit_contexts R.
  Proof.
    intro H. split.
    - intros c l r Hin. exact (proj1 (H _ Hin)).
    - intros c l r Hin. destruct (H _ Hin) as (_ & H2 & H3 & _). split; [exact H2 | exact H3].
  Qed.

  Lemma kcp_rsok_eok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (R : list rule) : kcp_rsok th vs R -> kcp_eok th R.
  Proof. intros H c a b Hin. exact (proj1 (H _ Hin)). Qed.

  Lemma kcp_te_eq (a b : tm) : TE a b = true -> a = b.
  Proof. exact (kcp_te_true a b). Qed.

  Lemma kcp_add_in (acc : list rule) (q q' : rule) :
    In q' (kc_add V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec acc q) -> In q' acc \/ q' = q.
  Proof.
    destruct q as [[c l] r]. unfold kc_add.
    match goal with |- context [existsb ?g acc] => destruct (existsb g acc) end;
      intro H; [left; exact H|].
    apply in_app_iff in H. destruct H as [H|[H|[]]]; [left; exact H | right; symmetry; exact H].
  Qed.

  Lemma kcp_add_incl (acc : list rule) (q : rule) :
    incl acc (kc_add V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec acc q).
  Proof.
    destruct q as [[c l] r]. unfold kc_add.
    match goal with |- context [existsb ?g acc] => destruct (existsb g acc) end;
      [apply incl_refl | apply incl_appl, incl_refl].
  Qed.

  Lemma kcp_add_step (acc : list rule) (c : ctx) (l r : tm) :
    cp_step (kc_add V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec acc (c, l, r)) l r.
  Proof.
    unfold kc_add.
    match goal with |- context [existsb ?g acc] => destruct (existsb g acc) eqn:E end.
    - apply existsb_exists in E. destruct E as [[[c' l'] r'] [Hin E]].
      apply andb_prop in E. destruct E as [E E3]. apply andb_prop in E. destruct E as [_ E2].
      apply kcp_te_eq in E2. apply kcp_te_eq in E3. subst.
      exact (kcp_rule_step acc c' l' r' Hin).
    - apply (kcp_rule_step _ c). apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma kcp_add_rsok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (acc : list rule) (q : rule) :
    kcp_rsok th vs acc -> kcp_rok th vs q ->
    kcp_rsok th vs (kc_add V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec acc q).
  Proof.
    intros H Hq q' Hin. destruct (kcp_add_in acc q q' Hin) as [Hin'| ->];
      [exact (H _ Hin') | exact Hq].
  Qed.

  Lemma kcp_ax (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    kcp_eok th (kb_eqs th).
  Proof.
    unfold cong_theory_ok. intros H c a b Hin.
    apply andb_prop in H. destruct H as [_ H].
    rewrite forallb_forall in H. specialize (H _ Hin).
    unfold eq_ok in H. apply andb_prop in H. destruct H as [Hd H].
    destruct (KS (kb_syms th) c a) as [s1|] eqn:E1; [|discriminate H].
    destruct (KS (kb_syms th) c b) as [s2|] eqn:E2; [|discriminate H].
    apply kcp_seqb_true in H. subst s2.
    apply (pv_ax _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th c a b s1 Hin).
    - intros x s Hx. rewrite forallb_forall in Hd. specialize (Hd _ Hx).
      cbn [snd] in Hd. unfold srt_mem in Hd. apply existsb_exists in Hd.
      destruct Hd as [s' [Hs' E]]. apply kcp_seqb_true in E. subst. exact Hs'.
    - exact E1.
    - exact E2.
  Qed.

  (* One normalization keeps a provable equation provable. *)
  Lemma kcp_nf_pv (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (R : list rule) (fuel f : nat) (c : ctx) (a a' b : tm) :
    kcp_rsok th vs R -> PV th c a b -> NF fuel R a = Some (a', f) ->
    PV th c a a' /\ cp_steps R a a'.
  Proof.
    intros HR Hp E.
    destruct (cpp_nf_correct fuel R f a a' E) as [Hst _].
    destruct (kcp_rules_of_rok th vs R HR) as [Hpv Hfit].
    destruct (kcp_pv_ws th c a b Hp) as [Hd [s [Ha _]]].
    split; [|exact Hst].
    exact (cpp_steps_sound th R c Hpv Hfit Hd a a' Hst s Ha).
  Qed.

  Lemma kcp_compose (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V) :
    forall (post : list rule) fuel pre R' f,
    COMP fuel pre post = ko_ok (R', f) ->
    kcp_rsok th vs (pre ++ post) ->
    kcp_rsok th vs R' /\ (forall c l r, In (c, l, r) (pre ++ post) -> cp_conv R' l r).
  Proof.
    intro post. induction post as [|[[c l] r] post IH]; intros fuel pre R' f H Hok;
      cbn [kc_compose] in H.
    - injection H as <- <-. rewrite app_nil_r in Hok |- *. split; [exact Hok|].
      intros c l r Hin. apply rst_step. exact (kcp_rule_step _ c l r Hin).
    - destruct (NF fuel (pre ++ post) r) as [[r' f1]|] eqn:E1; [|discriminate H].
      assert (Hq : kcp_rok th vs (c, l, r)).
      { apply Hok. apply in_or_app. right. left. reflexivity. }
      assert (Hsub : kcp_rsok th vs (pre ++ post)).
      { intros q Hin. apply Hok. apply in_app_iff in Hin. apply in_or_app.
        destruct Hin as [Hin|Hin]; [left; exact Hin | right; right; exact Hin]. }
      destruct Hq as (Hp & Hnv & Hfit & Hmap). cbn [fst snd] in *.
      assert (Hp' : PV th c r r' /\ cp_steps (pre ++ post) r r').
      { apply (kcp_nf_pv th vs (pre ++ post) fuel f1 c r r' l Hsub); [|exact E1].
        apply pv_symm. exact Hp. }
      destruct Hp' as [Hp' Hst].
      assert (Hok' : kcp_rsok th vs ((pre ++ [(c, l, r')]) ++ post)).
      { intros q Hin. rewrite <- app_assoc in Hin. apply in_app_iff in Hin.
        destruct Hin as [Hin|[<-|Hin]].
        - apply Hsub. apply in_or_app. left. exact Hin.
        - split; [|split; [exact Hnv|split; [exact Hfit|exact Hmap]]].
          cbn [fst snd]. eapply pv_trans; [exact Hp | exact Hp'].
        - apply Hsub. apply in_or_app. right. exact Hin. }
      destruct (IH f1 (pre ++ [(c, l, r')]) R' f H Hok') as [HR' Hconv].
      split; [exact HR'|].
      assert (Hpp : forall c0 l0 r0, In (c0, l0, r0) (pre ++ post) -> cp_conv R' l0 r0).
      { intros c0 l0 r0 Hin. apply (Hconv c0). rewrite <- app_assoc.
        apply in_app_iff in Hin. apply in_or_app.
        destruct Hin as [Hin|Hin]; [left; exact Hin | right; right; exact Hin]. }
      intros c0 l0 r0 Hin. apply in_app_iff in Hin. destruct Hin as [Hin|[Heq|Hin]].
      + apply (Hpp c0). apply in_or_app. left. exact Hin.
      + injection Heq as <- <- <-.
        eapply rst_trans.
        * apply (Hconv c l r'). rewrite <- app_assoc. apply in_or_app. right. left. reflexivity.
        * apply rst_sym. exact (kcp_steps_conv_sub _ _ Hpp r r' Hst).
      + apply (Hpp c0). apply in_or_app. right. exact Hin.
  Qed.

  Lemma kcp_insert (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (fuel : nat) (R : list rule) (q : rule) R' back f :
    INS fuel R q = ko_ok (R', back, f) ->
    kcp_rsok th vs R -> kcp_rok th vs q ->
    kcp_rsok th vs R' /\
    (forall c l r, In (c, l, r) R -> In (c, l, r) back \/ cp_conv R' l r) /\
    (forall u v, cp_conv [q] u v -> cp_conv R' u v) /\
    incl back R.
  Proof.
    unfold kc_insert_rule. intros H HR Hq.
    destruct (COMP fuel [] _) as [[R1 f1]|why] eqn:E; [|discriminate H].
    injection H as <- <- <-.
    match type of E with context [filter ?g R] => set (keep := filter g R) in E end.
    assert (Hk : kcp_rsok th vs keep).
    { intros q' Hin. apply filter_In in Hin. apply HR. exact (proj1 Hin). }
    destruct (kcp_compose th vs _ fuel [] R1 f1 E (kcp_add_rsok th vs keep q Hk Hq))
      as [HR1 Hc].
    cbn [app] in Hc.
    assert (Hlift : forall u v, cp_conv (kc_add V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec keep q) u v -> cp_conv R1 u v).
    { apply kcp_conv_sub. exact Hc. }
    split; [exact HR1|]. split; [|split].
    - intros c l r Hin.
      destruct (kc_reduces V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec q l) eqn:Er.
      + left. apply filter_In. split; [exact Hin | exact Er].
      + right. apply Hlift. apply rst_step. apply (kcp_rule_step _ c).
        apply kcp_add_incl. apply filter_In. split; [exact Hin|]. rewrite Er. reflexivity.
    - intros u v Huv. apply Hlift. revert Huv. apply kcp_conv_sub.
      intros c l r [Heq|[]]. subst q. apply rst_step. apply kcp_add_step.
    - intros q' Hin. apply filter_In in Hin. exact (proj1 Hin).
  Qed.

  Lemma kcp_prepare_none (inh : list srt) (p : prec) (vs : nat -> V) (c : ctx) (a b : tm) :
    PREP inh p vs c a b = ko_ok None -> a = b.
  Proof.
    unfold kc_prepare. destruct (TE a b) eqn:E; [intros _; exact (kcp_te_eq a b E)|].
    destruct (kc_trim _ _ _ _ _ _ _); [|discriminate].
    destruct (kc_orient _ _ _ _ _ _ _ _ _ _ _) as [[l r]|]; [|discriminate].
    destruct (kc_canon _ _ _ _ _); discriminate.
  Qed.


  Lemma kcp_saturate (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V) n fuel R E added R' a' f,
    SAT (INH (kb_syms th)) p vs n fuel R E added = ko_ok (R', a', f) ->
    kcp_rsok th vs R -> kcp_eok th E ->
    kcp_rsok th vs R' /\ (forall c l r, In (c, l, r) (R ++ E) -> cp_conv R' l r) /\
    added <= a' /\ (a' = added -> R' = R).
  Proof.
    intros Hok p vs n. induction n as [|n IH]; intros fuel R E added R' a' f H HR HE;
      cbn [kc_saturate] in H; [discriminate H|].
    destruct E as [|[[c a] b] E].
    - injection H as <- <- <-. rewrite app_nil_r. split; [exact HR|].
      split; [intros c l r Hin; apply rst_step; exact (kcp_rule_step _ c l r Hin)|].
      split; [lia | intros _; reflexivity].
    - destruct fuel as [|f0]; [discriminate H|].
      destruct (NF f0 R a) as [[a1 f1]|] eqn:E1; [|discriminate H].
      destruct (NF f1 R b) as [[b1 f2]|] eqn:E2; [|discriminate H].
      assert (Hab : PV th c a b) by (apply HE; left; reflexivity).
      assert (Hba : PV th c b a) by (apply pv_symm; exact Hab).
      destruct (kcp_nf_pv th vs R f0 f1 c a a1 b HR Hab E1) as [Pa Sa].
      destruct (kcp_nf_pv th vs R f1 f2 c b b1 a HR Hba E2) as [Pb Sb].
      assert (HE' : kcp_eok th E) by (intros c0 a0 b0 Hin; apply HE; right; exact Hin).
      destruct (PREP (INH (kb_syms th)) p vs c a1 b1) as [[q|]|why] eqn:E3;
        [| |discriminate H].
      + assert (P1 : PV th c a1 b1).
        { eapply pv_trans; [apply pv_symm; exact Pa|]. eapply pv_trans; [exact Hab | exact Pb]. }
        destruct (kcp_prepare th Hok p vs c a1 b1 q P1 E3) as [Hq Hcq].
        destruct (INS f2 R q) as [[[R1 back] f3]|why] eqn:E4; [|discriminate H].
        destruct (kcp_insert th vs f2 R q R1 back f3 E4 HR Hq) as (HR1 & Hold & Hqc & Hback).
        assert (HE2 : kcp_eok th (back ++ E)).
        { intros c0 a0 b0 Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
          - apply (kcp_rsok_eok th vs R HR). apply Hback. exact Hin.
          - apply HE'. exact Hin. }
        destruct (IH f3 R1 (back ++ E) (S added) R' a' f H HR1 HE2) as (HR' & Hc' & Hle & _).
        split; [exact HR'|]. split; [|split; [lia | intro; lia]].
        assert (HR1c : forall u v, cp_conv R1 u v -> cp_conv R' u v).
        { apply kcp_conv_sub. intros c0 l0 r0 Hin. apply (Hc' c0). apply in_or_app. left. exact Hin. }
        assert (HRc : forall c0 l0 r0, In (c0, l0, r0) R -> cp_conv R' l0 r0).
        { intros c0 l0 r0 Hin. destruct (Hold c0 l0 r0 Hin) as [Hb|Hcv].
          - apply (Hc' c0). apply in_or_app. right. apply in_or_app. left. exact Hb.
          - apply HR1c. exact Hcv. }
        intros c0 l0 r0 Hin. apply in_app_iff in Hin. destruct Hin as [Hin|[Heq|Hin]].
        * exact (HRc c0 l0 r0 Hin).
        * injection Heq as <- <- <-.
          eapply rst_trans; [exact (kcp_steps_conv_sub R R' HRc _ _ Sa)|].
          eapply rst_trans; [apply HR1c; apply Hqc; exact Hcq|].
          apply rst_sym. exact (kcp_steps_conv_sub R R' HRc _ _ Sb).
        * apply (Hc' c0). apply in_or_app. right. apply in_or_app. right. exact Hin.
      + apply kcp_prepare_none in E3. subst b1.
        destruct (IH f2 R E added R' a' f H HR HE') as (HR' & Hc' & Hle & Heq).
        split; [exact HR'|]. split; [|split; [exact Hle | exact Heq]].
        assert (HRc : forall c0 l0 r0, In (c0, l0, r0) R -> cp_conv R' l0 r0).
        { intros c0 l0 r0 Hin. apply (Hc' c0). apply in_or_app. left. exact Hin. }
        intros c0 l0 r0 Hin. apply in_app_iff in Hin. destruct Hin as [Hin|[Heq'|Hin]].
        * exact (HRc c0 l0 r0 Hin).
        * injection Heq' as <- <- <-.
          eapply rst_trans; [exact (kcp_steps_conv_sub R R' HRc _ _ Sa)|].
          apply rst_sym. exact (kcp_steps_conv_sub R R' HRc _ _ Sb).
        * apply (Hc' c0). apply in_or_app. right. exact Hin.
  Qed.

  Lemma kcp_process (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V) eqs fuel acc R0 f0,
    PROC (INH (kb_syms th)) p vs [] fuel eqs acc = ko_ok (R0, f0) ->
    kcp_eok th eqs -> kcp_rsok th vs acc ->
    kcp_rsok th vs R0 /\ (forall c a b, In (c, a, b) eqs -> cp_conv R0 a b) /\ incl acc R0.
  Proof.
    intros Hok p vs eqs. induction eqs as [|[[c a] b] eqs IH]; intros fuel acc R0 f0 H HE Hacc;
      cbn [kc_process] in H.
    - injection H as <- <-. split; [exact Hacc|]. split; [intros ? ? ? []| apply incl_refl].
    - rewrite kcp_nf_nil in H. rewrite kcp_nf_nil in H.
      assert (Hab : PV th c a b) by (apply HE; left; reflexivity).
      assert (HE' : kcp_eok th eqs) by (intros c0 a0 b0 Hin; apply HE; right; exact Hin).
      destruct (PREP (INH (kb_syms th)) p vs c a b) as [[q|]|why] eqn:E3; [| |discriminate H].
      + destruct (kcp_prepare th Hok p vs c a b q Hab E3) as [Hq Hcq].
        destruct (IH fuel _ R0 f0 H HE' (kcp_add_rsok th vs acc q Hacc Hq)) as (HR0 & Hc & Hincl).
        split; [exact HR0|].
        split; [|intros x Hx; apply Hincl; apply kcp_add_incl; exact Hx].
        intros c0 a0 b0 [Heq|Hin]; [|exact (Hc c0 a0 b0 Hin)].
        injection Heq as <- <- <-. revert Hcq. apply kcp_conv_sub.
        intros c1 l1 r1 [Heq|[]]. subst q. apply (kcp_conv_incl _ _ Hincl).
        apply rst_step. apply kcp_add_step.
      + apply kcp_prepare_none in E3. subst b.
        destruct (IH fuel acc R0 f0 H HE' Hacc) as (HR0 & Hc & Hincl).
        split; [exact HR0|]. split; [|exact Hincl].
        intros c0 a0 b0 [Heq|Hin]; [|exact (Hc c0 a0 b0 Hin)].
        injection Heq as <- <- <-. apply rst_refl.
  Qed.

  Definition kcp_cp_ok (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V) : Prop :=
    forall R cps, kcp_rsok th vs R ->
    kc_distinct V_eq_dec (map vs (seq 0 (kc_width R + kc_width R))) = true ->
    kc_critical_pairs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (kc_swap V_eq_dec vs (kc_width R)) R = Some cps ->
    kcp_eok th cps.

  Lemma kcp_complete_go (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V), kcp_cp_ok th vs ->
    forall n fuel R R' f,
    CGO (INH (kb_syms th)) p vs n fuel R = ko_ok (R', f) ->
    kcp_rsok th vs R -> cp_eqs_convertible th R ->
    kcp_rsok th vs R' /\ cp_eqs_convertible th R' /\
    kc_distinct V_eq_dec (map vs (seq 0 (kc_width R' + kc_width R'))) = true.
  Proof.
    intros Hok p vs Hcp n. induction n as [|n IH]; intros fuel R R' f H HR HC;
      cbn [kc_complete_go] in H; [discriminate H|].
    destruct fuel as [|f0]; [discriminate H|].
    match type of H with context [kc_distinct ?d ?l] => destruct (kc_distinct d l) eqn:Ed end;
      cbn [negb] in H; [|discriminate H].
    match type of H with context [kc_critical_pairs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?ren R] =>
      destruct (kc_critical_pairs a1 a2 a3 a4 a5 a6 a7 a8 ren R) as [cps|] eqn:Ec end;
      [|discriminate H].
    pose proof (Hcp R cps HR Ed Ec) as HEc.
    destruct (SAT (INH (kb_syms th)) p vs (S f0) f0 R cps 0) as [[[R1 k] f1]|why] eqn:Es;
      [|discriminate H].
    destruct (kcp_saturate th Hok p vs (S f0) f0 R cps 0 R1 k f1 Es HR HEc)
      as (HR1 & Hc1 & _ & Heq).
    assert (HC1 : cp_eqs_convertible th R1).
    { intros c l r Hin. apply (kcp_conv_sub R R1).
      - intros c0 l0 r0 Hin0. apply (Hc1 c0). apply in_or_app. left. exact Hin0.
      - exact (HC c l r Hin). }
    destruct k as [|k].
    - injection H as <- <-. specialize (Heq eq_refl). subst R1.
      split; [exact HR|]. split; [exact HC | exact Ed].
    - exact (IH f1 R1 R' f H HR1 HC1).
  Qed.

  Lemma kcp_build (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V), kcp_cp_ok th vs ->
    forall fuel R f, BUILD th p vs fuel = ko_ok (R, f) ->
    kcp_rsok th vs R /\ cp_eqs_convertible th R /\
    kc_distinct V_eq_dec (map vs (seq 0 (kc_width R + kc_width R))) = true.
  Proof.
    intros Hok p vs Hcp fuel R f H. unfold kc_build in H.
    destruct (PROC (INH (kb_syms th)) p vs [] fuel (kb_eqs th) []) as [[R0 f0]|why] eqn:E0;
      [|discriminate H].
    destruct (kcp_process th Hok p vs (kb_eqs th) fuel [] R0 f0 E0 (kcp_ax th Hok)
      ltac:(intros ? [])) as (HR0 & Hc0 & _).
    destruct (SAT (INH (kb_syms th)) p vs (S f0) f0 [] R0 0) as [[[R1 k] f1]|why] eqn:E1;
      [|discriminate H].
    destruct (kcp_saturate th Hok p vs (S f0) f0 [] R0 0 R1 k f1 E1 ltac:(intros ? [])
      (kcp_rsok_eok th vs R0 HR0)) as (HR1 & Hc1 & _ & _).
    assert (HC1 : cp_eqs_convertible th R1).
    { intros c l r Hin. apply (kcp_conv_sub R0 R1).
      - intros c0 l0 r0 Hin0. exact (Hc1 c0 l0 r0 Hin0).
      - exact (Hc0 c l r Hin). }
    unfold kc_complete in H.
    exact (kcp_complete_go th Hok p vs Hcp f1 f1 R1 R f H HR1 HC1).
  Qed.


  (* ---------------------------------------------------------------- *)
  (* Renaming apart.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_width_go (R : list rule) :
    forall m, m <= fold_left (fun m q => Nat.max m (List.length (fst (fst q)))) R m /\
    forall q, In q R ->
      List.length (fst (fst q)) <= fold_left (fun m q => Nat.max m (List.length (fst (fst q)))) R m.
  Proof.
    induction R as [|a R IH]; intro m; cbn [fold_left].
    - split; [lia | intros q []].
    - destruct (IH (Nat.max m (List.length (fst (fst a))))) as [H1 H2].
      pose proof (Nat.le_max_l m (List.length (fst (fst a)))).
      pose proof (Nat.le_max_r m (List.length (fst (fst a)))).
      split; [eapply Nat.le_trans; [eassumption | exact H1]|].
      intros q [<-|Hin]; [eapply Nat.le_trans; [eassumption | exact H1] | exact (H2 q Hin)].
  Qed.

  Lemma kcp_width (R : list rule) (q : rule) :
    In q R -> List.length (fst (fst q)) <= kc_width R.
  Proof. exact (proj2 (kcp_width_go R 0) q). Qed.

  Lemma kcp_rule_vars (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (c : ctx) (l r : tm) (x : V) :
    kcp_rok th vs (c, l, r) -> In x (un_vars l ++ un_vars r) ->
    exists i, i < List.length c /\ x = vs i.
  Proof.
    intros (Hp & _ & _ & Hmap) Hx. cbn [fst snd] in *.
    destruct (kcp_pv_vars th c l r Hp x Hx) as [s Hs].
    apply cpp_clk_in in Hs.
    assert (Hm : In x (map fst c)) by (apply (in_map fst) in Hs; exact Hs).
    rewrite Hmap in Hm. apply in_map_iff in Hm. destruct Hm as [i [<- Hi]].
    apply in_seq in Hi. exists i. split; [lia | reflexivity].
  Qed.

  Lemma kcp_seq_inj (vs : nat -> V) :
    forall n a, NoDup (map vs (seq a n)) ->
    forall i j, i < n -> j < n -> vs (a + i) = vs (a + j) -> i = j.
  Proof.
    intro n. induction n as [|n IH]; intros a Hn i j Hi Hj E; [lia|].
    cbn [seq map] in Hn. apply NoDup_cons_iff in Hn. destruct Hn as [Hnot Hn].
    destruct i as [|i], j as [|j].
    - reflexivity.
    - exfalso. apply Hnot. rewrite Nat.add_0_r in E. rewrite E.
      replace (a + S j) with (S a + j) by lia. apply in_map. apply in_seq. lia.
    - exfalso. apply Hnot. rewrite Nat.add_0_r in E. rewrite <- E.
      replace (a + S i) with (S a + i) by lia. apply in_map. apply in_seq. lia.
    - f_equal. apply (IH (S a) Hn i j); [lia | lia |].
      replace (S a + i) with (a + S i) by lia. replace (S a + j) with (a + S j) by lia.
      exact E.
  Qed.

  Lemma kcp_vidx_some (vs : nat -> V) :
    forall n a x i, kc_index V_eq_dec x (map vs (seq a n)) = Some i -> i < n /\ x = vs (a + i).
  Proof.
    intro n. induction n as [|n IH]; intros a x i H; cbn [seq map kc_index] in H;
      [discriminate H|].
    destruct (V_eq_dec x (vs a)) as [->|Hne].
    - injection H as <-. split; [lia | f_equal; lia].
    - destruct (kc_index V_eq_dec x (map vs (seq (S a) n))) as [i'|] eqn:E; [|discriminate H].
      injection H as <-. destruct (IH (S a) x i' E) as [H1 H2].
      split; [lia | rewrite H2; f_equal; lia].
  Qed.

  Lemma kcp_vidx_none (vs : nat -> V) :
    forall n a x, kc_index V_eq_dec x (map vs (seq a n)) = None ->
    forall k, k < n -> x <> vs (a + k).
  Proof.
    intro n. induction n as [|n IH]; intros a x H k Hk; [lia|].
    cbn [seq map kc_index] in H.
    destruct (V_eq_dec x (vs a)) as [->|Hne]; [discriminate H|].
    destruct (kc_index V_eq_dec x (map vs (seq (S a) n))) as [i'|] eqn:E; [discriminate H|].
    destruct k as [|k].
    - rewrite Nat.add_0_r. exact Hne.
    - replace (a + S k) with (S a + k) by lia. apply (IH (S a) x E k). lia.
  Qed.

  Lemma kcp_ren_apart (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V)
      (R : list rule) :
    kcp_rsok th vs R ->
    kc_distinct V_eq_dec (map vs (seq 0 (kc_width R + kc_width R))) = true ->
    cp_renaming_apart (kc_ren V_eq_dec vs R) R.
  Proof.
    intros HR Hd. unfold kc_ren.
    assert (HW : forall q, In q R -> List.length (fst (fst q)) <= kc_width R)
      by exact (kcp_width R).
    set (w := kc_width R) in *.
    apply kcp_distinct_nodup in Hd.
    assert (Hinj : forall i j, i < w + w -> j < w + w -> vs i = vs j -> i = j)
      by (intros i j Hi Hj E; exact (kcp_seq_inj vs (w + w) 0 Hd i j Hi Hj E)).
    split.
    - intros x y E. unfold kc_swap in E.
      destruct (kc_index V_eq_dec x (map vs (seq 0 w))) as [i|] eqn:Ex.
      + destruct (kcp_vidx_some vs w 0 x i Ex) as [Hi ->].
        destruct (kc_index V_eq_dec y (map vs (seq 0 w))) as [j|] eqn:Ey.
        * destruct (kcp_vidx_some vs w 0 y j Ey) as [Hj ->]. f_equal.
          pose proof (Hinj (w + i) (w + j) ltac:(lia) ltac:(lia) E). lia.
        * destruct (kc_index V_eq_dec y (map vs (seq w w))) as [j|] eqn:Ey2.
          -- destruct (kcp_vidx_some vs w w y j Ey2) as [Hj ->]. exfalso.
             pose proof (Hinj (w + i) j ltac:(lia) ltac:(lia) E). lia.
          -- exfalso. apply (kcp_vidx_none vs w w y Ey2 i Hi). symmetry. exact E.
      + destruct (kc_index V_eq_dec x (map vs (seq w w))) as [i|] eqn:Ex2.
        * destruct (kcp_vidx_some vs w w x i Ex2) as [Hi ->].
          destruct (kc_index V_eq_dec y (map vs (seq 0 w))) as [j|] eqn:Ey.
          -- destruct (kcp_vidx_some vs w 0 y j Ey) as [Hj ->]. exfalso.
             pose proof (Hinj i (w + j) ltac:(lia) ltac:(lia) E). lia.
          -- destruct (kc_index V_eq_dec y (map vs (seq w w))) as [j|] eqn:Ey2.
             ++ destruct (kcp_vidx_some vs w w y j Ey2) as [Hj ->]. f_equal.
                pose proof (Hinj i j ltac:(lia) ltac:(lia) E). lia.
             ++ exfalso. apply (kcp_vidx_none vs w 0 y Ey i Hi). rewrite <- E. reflexivity.
        * destruct (kc_index V_eq_dec y (map vs (seq 0 w))) as [j|] eqn:Ey.
          -- destruct (kcp_vidx_some vs w 0 y j Ey) as [Hj ->]. exfalso.
             apply (kcp_vidx_none vs w w x Ex2 j Hj). exact E.
          -- destruct (kc_index V_eq_dec y (map vs (seq w w))) as [j|] eqn:Ey2.
             ++ destruct (kcp_vidx_some vs w w y j Ey2) as [Hj ->]. exfalso.
                apply (kcp_vidx_none vs w 0 x Ex j Hj). exact E.
             ++ exact E.
    - intros c1 c2 l1 r1 l2 r2 x H1 H2 Hx Hin.
      destruct (kcp_rule_vars th vs c2 l2 r2 x (HR _ H2) Hx) as [i [Hi ->]].
      pose proof (HW _ H1) as Hw1. pose proof (HW _ H2) as Hw2. cbn [fst] in Hw1, Hw2.
      unfold kc_swap in Hin.
      destruct (kc_index V_eq_dec (vs i) (map vs (seq 0 w))) as [i'|] eqn:Ex.
      + destruct (kcp_vidx_some vs w 0 _ i' Ex) as [Hi' _].
        destruct (kcp_rule_vars th vs c1 l1 r1 _ (HR _ H1) Hin) as [j [Hj E]].
        pose proof (Hinj (w + i') j ltac:(lia) ltac:(lia) E). lia.
      + exfalso. apply (kcp_vidx_none vs w 0 _ Ex i); [lia | reflexivity].
  Qed.

  Lemma kcp_invariants_of_cp (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    forall (p : prec) (vs : nat -> V), kcp_cp_ok th vs ->
    forall fuel R f, BUILD th p vs fuel = ko_ok (R, f) ->
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th R /\
    cp_rules_fit_contexts R /\ cp_eqs_convertible th R /\
    cp_renaming_apart (kc_ren V_eq_dec vs R) R.
  Proof.
    intros Hok p vs Hcp fuel R f H.
    destruct (kcp_build th Hok p vs Hcp fuel R f H) as (HR & HC & Hd).
    destruct (kcp_rules_of_rok th vs R HR) as [Hp Hf].
    split; [exact Hp|]. split; [exact Hf|]. split; [exact HC|].
    exact (kcp_ren_apart th vs R HR Hd).
  Qed.


  (* ---------------------------------------------------------------- *)
  (* Critical pairs are provable in their contexts.                    *)
  (* ---------------------------------------------------------------- *)

  Lemma kcp_clk_app (x : V) (a b : ctx) :
    CLK x (a ++ b) = match CLK x a with Some s => Some s | None => CLK x b end.
  Proof.
    induction a as [|[y s] a IH]; [reflexivity|]. cbn [app ctx_lookup].
    destruct (V_eq_dec x y); [reflexivity | exact IH].
  Qed.

  Lemma kcp_clk_none (x : V) (c : ctx) : ~ In x (map fst c) -> CLK x c = None.
  Proof.
    induction c as [|[y s] c IH]; intro H; [reflexivity|]. cbn [ctx_lookup].
    destruct (V_eq_dec x y) as [->|_].
    - exfalso. apply H. left. reflexivity.
    - apply IH. intro H'. apply H. right. exact H'.
  Qed.

  Lemma kcp_clk_map (f : V -> V) (c : ctx) (x : V) :
    (forall x y, f x = f y -> x = y) ->
    CLK (f x) (map (fun e => (f (fst e), snd e)) c) = CLK x c.
  Proof.
    intro Hf. induction c as [|[y s] c IH]; [reflexivity|]. cbn [map ctx_lookup fst snd].
    destruct (V_eq_dec (f x) (f y)) as [E|Ne]; destruct (V_eq_dec x y) as [->|Ne'].
    - reflexivity.
    - exfalso. exact (Ne' (Hf _ _ E)).
    - exfalso. exact (Ne eq_refl).
    - exact IH.
  Qed.

  Lemma kcp_weaken (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (C c : ctx) (t t' : tm) :
    ctx_declared th C -> (forall x s, CLK x c = Some s -> CLK x C = Some s) ->
    PV th c t t' -> PV th C t t'.
  Proof.
    intros HdC Hw Hp.
    pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th C c t t'
      (fun x => t_var x) Hp HdC) as H.
    rewrite !kcp_subst_id in H. apply H.
    intros x s Hx. exact (Hw x s Hx).
  Qed.

  Lemma kcp_subgo_sound (f : Sym) :
    forall (ts pre : list tm) (s : tm) (k : tm -> tm),
    Forall (fun a : tm => forall (s : tm) (k : tm -> tm), In (s, k) (cp_subterms a) ->
              exists D, a = cpp_fill D s /\ (forall w, k w = cpp_fill D w) /\
                        term_is_var s = false) ts ->
    In (s, k) (cpp_subgo f pre ts) ->
    exists D, t_sym f (pre ++ ts) = cpp_fill D s /\ (forall w, k w = cpp_fill D w) /\
              term_is_var s = false.
  Proof.
    intro ts. induction ts as [|a ts IH]; intros pre s k HF Hin; [destruct Hin|].
    rewrite cpp_subgo_cons in Hin. inversion HF as [|? ? Ha HF']; subst.
    apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    - apply in_map_iff in Hin. destruct Hin as [[s0 k0] [E Hin]]. cbn [fst snd] in E.
      injection E as <- <-.
      destruct (Ha s0 k0 Hin) as (D & Ea & Ek & Hnv).
      exists (cx_sym f pre D ts). cbn [cpp_fill]. split; [rewrite <- Ea; reflexivity|].
      split; [intro w; rewrite Ek; reflexivity | exact Hnv].
    - destruct (IH (pre ++ [a]) s k HF' Hin) as (D & E & Ek & Hnv).
      exists D. split; [rewrite <- E, <- app_assoc; reflexivity | split; [exact Ek | exact Hnv]].
  Qed.

  Lemma kcp_subterms_sound (t : tm) :
    forall (s : tm) (k : tm -> tm), In (s, k) (cp_subterms t) ->
    exists D, t = cpp_fill D s /\ (forall w, k w = cpp_fill D w) /\ term_is_var s = false.
  Proof.
    induction t as [x | f args IHargs | a u IHt | k0 u IHt | g | sk | o ty]
      using ucu_ind; intros s k Hin.
    - destruct Hin.
    - rewrite cpp_subterms_sym in Hin. destruct Hin as [E|Hin].
      + injection E as <- <-. exists cx_hole. split; [reflexivity | split; [reflexivity|reflexivity]].
      + exact (kcp_subgo_sound f args [] s k IHargs Hin).
    - rewrite cpp_subterms_att in Hin. destruct Hin as [E|Hin].
      + injection E as <- <-. exists cx_hole. split; [reflexivity | split; [reflexivity|reflexivity]].
      + apply in_map_iff in Hin. destruct Hin as [[s0 k1] [E Hin]]. cbn [fst snd] in E.
        injection E as <- <-. destruct (IHt s0 k1 Hin) as (D & Eu & Ek & Hnv).
        exists (cx_att a D). cbn [cpp_fill]. split; [rewrite <- Eu; reflexivity|].
        split; [intro w; rewrite Ek; reflexivity | exact Hnv].
    - rewrite cpp_subterms_fk in Hin. destruct Hin as [E|Hin].
      + injection E as <- <-. exists cx_hole. split; [reflexivity | split; [reflexivity|reflexivity]].
      + apply in_map_iff in Hin. destruct Hin as [[s0 k1] [E Hin]]. cbn [fst snd] in E.
        injection E as <- <-. destruct (IHt s0 k1 Hin) as (D & Eu & Ek & Hnv).
        exists (cx_fk k0 D). cbn [cpp_fill]. split; [rewrite <- Eu; reflexivity|].
        split; [intro w; rewrite Ek; reflexivity | exact Hnv].
    - destruct Hin as [E|[]]. injection E as <- <-. exists cx_hole.
      split; [reflexivity | split; [reflexivity|reflexivity]].
    - destruct Hin as [E|[]]. injection E as <- <-. exists cx_hole.
      split; [reflexivity | split; [reflexivity|reflexivity]].
    - destruct Hin as [E|[]]. injection E as <- <-. exists cx_hole.
      split; [reflexivity | split; [reflexivity|reflexivity]].
  Qed.

  Lemma kcp_sort_fill (syms : list entry) (c : ctx) (D : cpp_ctx) (s : tm) (r : srt) :
    KS syms c (cpp_fill D s) = Some r -> exists r', KS syms c s = Some r'.
  Proof.
    revert r. induction D as [| f pre D IH post | a D IH | k D IH]; intros r H;
      cbn [cpp_fill] in H.
    - exists r. exact H.
    - apply ucu_sort_sym_iff in H. destruct H as [ss [_ F]].
      destruct (kcp_f2_in_l _ _ ss F (cpp_fill D s)) as [r' Hr'].
      + apply in_or_app. right. left. reflexivity.
      + exact (IH r' Hr').
    - apply ucu_sort_att_iff in H. destruct H as [r' [_ F]]. exact (IH r' F).
    - apply ucu_sort_fk_iff in H. destruct H as [r' [_ F]]. exact (IH r' F).
  Qed.

  Lemma kcp_sort_head (syms : list entry) (c : ctx) (σ : V -> tm) (a b : tm) (r1 r2 : srt) :
    term_is_var a = false -> term_is_var b = false ->
    tm_subst σ a = tm_subst σ b ->
    KS syms c a = Some r1 -> KS syms c b = Some r2 -> r1 = r2.
  Proof.
    intros Ha Hb E H1 H2.
    destruct a as [y | f args | a1 u | k u | g | sk | o ty]; try discriminate Ha;
    destruct b as [y' | f' args' | a1' u' | k' u' | g' | sk' | o' ty']; try discriminate Hb;
    cbn [tm_subst] in E; try discriminate E.
    - injection E as Ef _. subst f'.
      apply ucu_sort_sym_iff in H1. apply ucu_sort_sym_iff in H2.
      destruct H1 as [ss [E1 _]]. destruct H2 as [ss' [E2 _]].
      rewrite E1 in E2. injection E2 as _ E3. exact E3.
    - injection E as Ea _. subst a1'.
      apply ucu_sort_att_iff in H1. apply ucu_sort_att_iff in H2.
      destruct H1 as [s1 [E1 _]]. destruct H2 as [s2 [E2 _]].
      rewrite E1 in E2. injection E2 as _ E3. exact E3.
    - injection E as Ek _. subst k'.
      apply ucu_sort_fk_iff in H1. apply ucu_sort_fk_iff in H2.
      destruct H1 as [s1 [E1 _]]. destruct H2 as [s2 [E2 _]].
      rewrite E1 in E2. injection E2 as _ E3. exact E3.
    - injection E as <-. rewrite H1 in H2. injection H2 as E3. exact E3.
    - injection E as <-. rewrite H1 in H2. injection H2 as E3. exact E3.
    - injection E as <- <-. rewrite H1 in H2. injection H2 as E3. exact E3.
  Qed.

  Lemma kcp_solve_unbound (n : nat) :
    forall (E0 eqs : list (tm * tm)) (acc l : list (V * tm)),
      ucu_inv (V_eq_dec := V_eq_dec) E0 eqs acc ->
      un_solve V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec n eqs acc = ur_mgu l ->
      forall z w, lk z l = Some w -> forall y, In y (un_vars w) -> lk y l = None.
  Proof.
    induction n as [|n IH]; intros E0 eqs acc l Hinv Hs.
    - cbn [un_solve] in Hs. discriminate Hs.
    - cbn [un_solve] in Hs.
      pose proof (ucu_decomp_ok (V_eq_dec := V_eq_dec) (Ty_eq_dec := Ty_eq_dec)
        (Sym_eq_dec := Sym_eq_dec) (Fk_eq_dec := Fk_eq_dec) (Att_eq_dec := Att_eq_dec)
        (Gen_eq_dec := Gen_eq_dec) (Sk_eq_dec := Sk_eq_dec) (Obj_eq_dec := Obj_eq_dec)
        (fun _ : tm * tm => True) (fun _ _ _ => I)
        (fun _ _ _ _ _ _ => I) (fun _ _ _ _ => I) (fun _ _ _ _ => I)
        (un_eqs_size eqs + 1) eqs) as Hok.
      destruct (un_decomp V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec (un_eqs_size eqs + 1) eqs) as [| | x u rest |] eqn:Hd;
        cbn [ucu_ok] in Hok.
      + injection Hs as <-. exact (proj1 (proj2 Hinv)).
      + discriminate Hs.
      + destruct (un_occurs V_eq_dec x u) eqn:Ho; [discriminate Hs |].
        destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
        exact (IH E0 _ _ l (ucu_inv_step E0 eqs rest acc x u Hinv H2 H3 H4 H5 Ho) Hs).
      + discriminate Hs.
  Qed.

  Lemma kcp_unify_unbound (s t : tm) (b : list (V * tm)) :
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec s t = ur_mgu b ->
    forall z w, lk z b = Some w -> forall y, In y (un_vars w) -> lk y b = None.
  Proof.
    intro H. unfold unify in H.
    exact (kcp_solve_unbound _ [(s, t)] [(s, t)] [] b (ucu_inv_init _) H).
  Qed.


  Local Abbreviation UNI := (unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                               Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma kcp_collect_out (xs : list (option (list rule))) :
    forall cps, kc_collect xs = Some cps ->
    forall e, In e cps -> exists ps, In (Some ps) xs /\ In e ps.
  Proof.
    induction xs as [|x xs IH]; intros cps H e Hin; cbn [kc_collect] in H.
    - injection H as <-. destruct Hin.
    - destruct x as [ps|]; [|discriminate H].
      destruct (kc_collect xs) as [qs|] eqn:E; [|discriminate H].
      injection H as <-. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
      + exists ps. split; [left; reflexivity | exact Hin].
      + destruct (IH qs eq_refl e Hin) as [ps' [H1 H2]].
        exists ps'. split; [right; exact H1 | exact H2].
  Qed.

  Lemma kcp_overlaps_at_out (C0 : ctx) (r1 l2 r2 : tm) :
    forall (ss : list (tm * (tm -> tm))) ps,
    kc_overlaps_at V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec C0 r1 l2 r2 ss = Some ps ->
    forall c u v, In (c, u, v) ps ->
    exists s k b, In (s, k) ss /\ UNI s l2 = ur_mgu b /\
      c = filter (fun e => match lk (fst e) b with None => true | Some _ => false end) C0 /\
      u = un_apply V_eq_dec b r1 /\ v = un_apply V_eq_dec b (k r2).
  Proof.
    induction ss as [|[s0 k0] ss IH]; intros ps H c u v Hin; cbn [kc_overlaps_at] in H.
    - injection H as <-. destruct Hin.
    - destruct (UNI s0 l2) as [b0| |] eqn:Eu.
      + destruct (kc_overlaps_at V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec C0 r1 l2 r2 ss) as [ps'|] eqn:E;
          [|discriminate H].
        injection H as <-. destruct Hin as [Heq|Hin].
        * injection Heq as <- <- <-. exists s0, k0, b0.
          split; [left; reflexivity|]. split; [exact Eu|].
          split; [reflexivity | split; reflexivity].
        * destruct (IH ps' eq_refl c u v Hin) as (s & k & b & H1 & H2 & H3 & H4 & H5).
          exists s, k, b. split; [right; exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | exact H5]]]].
      + destruct (IH ps H c u v Hin) as (s & k & b & H1 & H2 & H3 & H4 & H5).
        exists s, k, b. split; [right; exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | exact H5]]]].
      + discriminate H.
  Qed.

  Lemma kcp_mor_filter (syms : list entry) (C0 : ctx) (s t : tm) (b : list (V * tm)) :
    UNI s t = ur_mgu b ->
    forall x r, KS syms C0 (sub b x) = Some r ->
    KS syms (filter (fun e => match lk (fst e) b with None => true | Some _ => false end) C0)
       (sub b x) = Some r.
  Proof.
    intros Hu x r H. apply (kcp_sort_agree syms C0 _ (sub b x)); [|exact H].
    intros z s0 Hz Hs. rewrite kcp_clk_filter; [exact Hs|].
    intros e He. rewrite He.
    assert (Hlk : lk z b = None).
    { unfold un_subst_of in Hz. destruct (lk x b) as [w|] eqn:Ex.
      - exact (kcp_unify_unbound s t b Hu x w Ex z Hz).
      - cbn [un_vars In] in Hz. destruct Hz as [<-|[]]. exact Ex. }
    rewrite Hlk. reflexivity.
  Qed.


  Lemma kcp_cp_core (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c1 c2 : ctx)
      (l1 r1 l2 r2 : tm) (ren : V -> V) (s : tm) (k : tm -> tm) (b : list (V * tm)) :
    PV th c1 l1 r1 -> PV th c2 l2 r2 -> term_is_var l2 = false ->
    (forall x s0, In (x, s0) c2 -> In x (un_vars l2)) ->
    (forall x y, ren x = ren y -> x = y) ->
    (forall y, In y (map fst c2) -> ~ In (ren y) (map fst c1)) ->
    In (s, k) (cp_subterms l1) ->
    UNI s (cp_rename ren l2) = ur_mgu b ->
    PV th (filter (fun e => match lk (fst e) b with None => true | Some _ => false end)
             (c1 ++ map (fun e => (ren (fst e), snd e)) c2))
          (un_apply V_eq_dec b r1) (un_apply V_eq_dec b (k (cp_rename ren r2))).
  Proof.
    intros P1 P2 Hnv2 Hfit2 Hinj Hdisj Hs Hu.
    set (c2' := map (fun e => (ren (fst e), snd e)) c2).
    set (C0 := c1 ++ c2').
    set (P := fun e : V * srt => match lk (fst e) b with None => true | Some _ => false end).
    set (C := filter P C0).
    set (l2' := cp_rename ren l2). set (r2' := cp_rename ren r2).
    set (σ := sub b).
    destruct (kcp_pv_ws th c1 l1 r1 P1) as [Hd1 _].
    destruct (kcp_pv_ws th c2 l2 r2 P2) as [Hd2 _].
    assert (Hd2' : ctx_declared th c2').
    { intros x s0 Hx. unfold c2' in Hx. apply in_map_iff in Hx.
      destruct Hx as [[y s1] [E Hy]]. cbn [fst snd] in E. injection E as <- <-.
      exact (Hd2 y s1 Hy). }
    assert (Hd0 : ctx_declared th C0).
    { intros x s0 Hx. unfold C0 in Hx. apply in_app_iff in Hx.
      destruct Hx as [Hx|Hx]; [exact (Hd1 x s0 Hx) | exact (Hd2' x s0 Hx)]. }
    assert (HdC : ctx_declared th C).
    { intros x s0 Hx. unfold C in Hx. apply filter_In in Hx. exact (Hd0 x s0 (proj1 Hx)). }
    assert (P2c : PV th c2' l2' r2').
    { exact (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th c2' c2 l2 r2
               (fun x => t_var (ren x)) P2 Hd2'
               (fun x s0 H => eq_trans (kcp_clk_map ren c2 x Hinj) H)). }
    assert (W1 : forall x s0, CLK x c1 = Some s0 -> CLK x C0 = Some s0).
    { intros x s0 H. unfold C0. rewrite kcp_clk_app, H. reflexivity. }
    assert (W2 : forall x s0, CLK x c2' = Some s0 -> CLK x C0 = Some s0).
    { intros x s0 H. unfold C0. rewrite kcp_clk_app.
      destruct (CLK x c1) as [s1|] eqn:E1; [|exact H].
      exfalso. apply cpp_clk_in in E1. apply cpp_clk_in in H.
      unfold c2' in H. apply in_map_iff in H. destruct H as [[y s2] [E Hy]].
      cbn [fst snd] in E. injection E as Ex _. subst x.
      apply (Hdisj y).
      - apply in_map_iff. exists (y, s2). split; [reflexivity | exact Hy].
      - apply in_map_iff. exists (ren y, s1). split; [reflexivity | exact E1]. }
    pose proof (kcp_weaken th C0 c1 l1 r1 Hd0 W1 P1) as P1w.
    pose proof (kcp_weaken th C0 c2' l2' r2' Hd0 W2 P2c) as P2w.
    destruct (kcp_subterms_sound l1 s k Hs) as (D & El1 & Ek & Hnvs).
    destruct (kcp_pv_ws th C0 l1 r1 P1w) as [_ [r0 [Sl1 _]]].
    destruct (kcp_pv_ws th C0 l2' r2' P2w) as [_ [rl [Sl2 _]]].
    rewrite El1 in Sl1. destruct (kcp_sort_fill _ C0 D s r0 Sl1) as [rs Ss].
    assert (Hnv2' : term_is_var l2' = false).
    { unfold l2', cp_rename. destruct l2; try discriminate Hnv2; reflexivity. }
    pose proof (unify_unifies_proof _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s l2' b Hu) as Huni.
    assert (Ers : rs = rl) by exact (kcp_sort_head _ C0 σ s l2' rs rl Hnvs Hnv2' Huni Ss Sl2).
    subst rl.
    pose proof (unify_keeps_sorts_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                  th C0 s l2' rs b Ss Sl2 Hu) as Hmor0.
    assert (HmorC : ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th C C0 σ).
    { intros x s0 H. exact (kcp_mor_filter _ C0 s l2' b Hu x s0 (Hmor0 x s0 H)). }
    pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th C C0 l1 r1 σ P1w HdC HmorC)
      as Q1.
    set (T := [(c2', l2', r2')]).
    assert (HprT : cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th T).
    { intros c l r [E|[]]. injection E as <- <- <-. exact P2c. }
    assert (HfitT : cp_rules_fit_contexts T).
    { intros c l r [E|[]]. injection E as <- <- <-. split; [exact Hnv2'|].
      intros x s0 Hx. unfold c2' in Hx. apply in_map_iff in Hx.
      destruct Hx as [[y s1] [E Hy]]. cbn [fst snd] in E. injection E as <- _.
      apply (kcp_vars_subst (fun x => t_var (ren x)) l2 y (ren y) (Hfit2 y s1 Hy)).
      cbn. left. reflexivity. }
    assert (Hstep : cp_step T (tm_subst σ l1) (tm_subst σ (k r2'))).
    { rewrite Ek, El1, !cpp_fill_subst. fold σ in Huni. rewrite Huni. apply cpp_step_fill.
      apply (cs_root c2' l2' r2' σ). left. reflexivity. }
    destruct (kcp_pv_ws th C _ _ Q1) as [_ [rq [Sq _]]].
    pose proof (cpp_steps_sound th T C HprT HfitT HdC _ _ (rt_step _ _ _ _ Hstep) rq Sq)
      as Q3.
    unfold un_apply. fold σ. fold l2' r2'.
    eapply pv_trans; [apply pv_symm; exact Q1 | exact Q3].
  Qed.


  Lemma kcp_cp_ok_all (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (vs : nat -> V) :
    kcp_cp_ok th vs.
  Proof.
    intros R cps HR Hd Ecp c u v Hin.
    destruct (kcp_ren_apart th vs R HR Hd) as [Hinj Hdisj].
    change (kc_swap V_eq_dec vs (kc_width R)) with (kc_ren V_eq_dec vs R) in Ecp.
    unfold kc_critical_pairs in Ecp.
    destruct (kcp_collect_out _ cps Ecp _ Hin) as [ps [Hps Hin']].
    apply in_flat_map in Hps. destruct Hps as [p [Hp Hps]].
    apply in_map_iff in Hps. destruct Hps as [q [Eq Hq]].
    destruct p as [[c1 l1] r1]. destruct q as [[c2 l2] r2].
    unfold kc_overlaps in Eq.
    destruct (kcp_overlaps_at_out _ _ _ _ _ ps Eq c u v Hin')
      as (s & k & b & Hs & Hu & -> & -> & ->).
    destruct (HR _ Hp) as [P1 [_ [Hfit1 _]]].
    destruct (HR _ Hq) as [P2 [Hnv2 [Hfit2 _]]].
    cbn [fst snd] in P1, Hfit1, P2, Hnv2, Hfit2.
    apply (kcp_cp_core th c1 c2 l1 r1 l2 r2 (kc_ren V_eq_dec vs R) s k b P1 P2 Hnv2 Hfit2
             Hinj); [|exact Hs | exact Hu].
    intros y Hy Hy1.
    apply in_map_iff in Hy. destruct Hy as [[y' s2] [E Hy]]. cbn [fst] in E. subst y'.
    apply in_map_iff in Hy1. destruct Hy1 as [[z s1] [E Hz]]. cbn [fst] in E. subst z.
    apply (Hdisj c1 c2 l1 r1 l2 r2 y Hp Hq).
    - apply in_or_app. left. exact (Hfit2 y s2 Hy).
    - apply in_or_app. left. exact (Hfit1 _ s1 Hz).
  Qed.

End Main.

Lemma completion_unorientable_refused_proof : completion_unorientable_refused.
Proof.
  unfold completion_unorientable_refused. intros until r. intros Hp Hin Hne Hlr Hrl.
  unfold completion_decider.
  destruct (negb _); [eexists; reflexivity|].
  rewrite Hp.
  destruct op as [q|].
  - unfold kc_build.
    destruct (kcp_process_unorientable _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (kc_inhabited Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec En_eq_dec (kb_syms th)) p vs c l r Hne Hlr Hrl (kb_eqs th) fuel [] Hin)
      as [why Hw].
    rewrite Hw. eexists; reflexivity.
  - assert (Ho : kc_orients_as_written V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                   Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p th = false).
    { unfold kc_orients_as_written.
      match goal with |- forallb ?g ?l = false =>
        destruct (forallb g l) eqn:Hf; [|reflexivity] end.
      rewrite forallb_forall in Hf. specialize (Hf _ Hin). cbn in Hf.
      rewrite Hlr in Hf. discriminate. }
    rewrite Ho. eexists; reflexivity.
Qed.

Lemma completion_fuel_monotone_proof : completion_fuel_monotone.
Proof.
  unfold completion_fuel_monotone. intros until rhs. intros Hle H.
  replace fuel' with (fuel + (fuel' - fuel)) by lia.
  remember (fuel' - fuel) as d eqn:Ed. clear Ed Hle.
  unfold decide, ask, completion_decider in H |- *.
  destruct (negb _); [discriminate H|].
  destruct (kc_prec_choice _ _ _ _ _ _ _ th op) as [p|]; [|discriminate H].
  destruct (match op with None => _ | Some _ => false end); [discriminate H|].
  destruct (kc_build _ _ _ _ _ _ _ _ _ th p vs fuel) as [[R f]|why] eqn:Eb;
    [|discriminate H].
  rewrite (kcp_build_plus _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th p vs d fuel R f Eb).
  destruct (kc_fits _ R); [|discriminate H].
  apply kcp_question_plus. exact H.
Qed.

Lemma kcp_decider_right_of_inv :
  completion_rules_invariants -> completion_decider_right.
Proof.
  intros Hinv. unfold completion_decider_right, decider_right.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op fuel th q Hq.
  unfold completion_decider in Hq.
  destruct (cong_theory_ok _ _ _ _ _ _ _ _ _ th) eqn:Hok; cbn in Hq; [|discriminate Hq].
  destruct (kc_prec_choice _ _ _ _ _ _ _ th op) as [p|]; [|discriminate Hq].
  destruct (match op with None => _ | Some _ => false end); [discriminate Hq|].
  destruct (kc_build _ _ _ _ _ _ _ _ _ th p vs fuel) as [[R f]|why] eqn:Eb;
    [|discriminate Hq].
  destruct (kc_fits _ R); [|discriminate Hq].
  injection Hq as <-.
  destruct (Hinv _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs p fuel f th R Hok Eb)
    as (Hpv & Hfit & Hconv & Hren).
  exact (kcp_question_right _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th p vs R f Hpv Hfit Hconv Hren).
Qed.


Lemma completion_rules_invariants_proof : completion_rules_invariants.
Proof.
  unfold completion_rules_invariants.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs p fuel f th R Hok Eb.
  exact (kcp_invariants_of_cp _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th Hok p vs
    (kcp_cp_ok_all _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th vs) fuel R f Eb).
Qed.

Lemma completion_decider_right_proof : completion_decider_right.
Proof. exact (kcp_decider_right_of_inv completion_rules_invariants_proof). Qed.
