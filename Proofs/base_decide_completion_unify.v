(* Proofs for piece base-decide-completion-unify. Statements: Spec/base_decide_completion_unify.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas (prefix ucu_) are in this file, in one section. *)

From Stdlib Require Import List PeanoNat Lia Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Proofs.base_term.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section UCU.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Context {V_eq_dec   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation step := (un_step V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation eqn := (tm * tm)%type.
  Local Abbreviation decomp := (un_decomp V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation solve := (un_solve V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation same := (un_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Induction on terms, substitution, variables.                      *)
  (* ---------------------------------------------------------------- *)

  Lemma ucu_ind (P : tm -> Prop)
      (H1 : forall x, P (t_var x))
      (H2 : forall f args, Forall P args -> P (t_sym f args))
      (H3 : forall a u, P u -> P (t_att a u))
      (H4 : forall k u, P u -> P (t_fk k u))
      (H5 : forall g, P (t_gen g))
      (H6 : forall s, P (t_sk s))
      (H7 : forall o ty, P (t_obj o ty)) :
      forall t : tm, P t.
  Proof.
    exact (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P H1 H2 H3 H4 H5 H6 H7).
  Qed.

  Lemma ucu_subst_sym (σ : V -> tm) (f : Sym) (args : list tm) :
    tm_subst σ (t_sym f args) = t_sym f (map (tm_subst σ) args).
  Proof. reflexivity. Qed.

  Lemma ucu_map_eq (g h : tm -> tm) (l : list tm) :
    Forall (fun a => g a = h a) l -> map g l = map h l.
  Proof. induction 1; cbn; [reflexivity | congruence]. Qed.

  Lemma ucu_map_id (σ : V -> tm) (l : list tm) :
    Forall (fun a => tm_subst σ a = a) l -> map (tm_subst σ) l = l.
  Proof. induction 1; cbn; [reflexivity | congruence]. Qed.

  Lemma ucu_subst_ext (σ τ : V -> tm) :
    (forall z, σ z = τ z) -> forall u : tm, tm_subst σ u = tm_subst τ u.
  Proof.
    intros H u. induction u using ucu_ind.
    - cbn [tm_subst]. apply H.
    - rewrite !ucu_subst_sym. f_equal. apply ucu_map_eq. assumption.
    - cbn [tm_subst]. f_equal. assumption.
    - cbn [tm_subst]. f_equal. assumption.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma ucu_subst_comp (σ δ : V -> tm) (u : tm) :
    tm_subst σ (tm_subst δ u) = tm_subst (fun z => tm_subst σ (δ z)) u.
  Proof.
    induction u using ucu_ind.
    - reflexivity.
    - rewrite !ucu_subst_sym, map_map. f_equal. apply ucu_map_eq. assumption.
    - cbn [tm_subst]. f_equal. assumption.
    - cbn [tm_subst]. f_equal. assumption.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma ucu_un_vars_sym (f : Sym) (args : list tm) :
    un_vars (t_sym f args) = flat_map un_vars args.
  Proof.
    cbn [un_vars].
    induction args as [|a args IH]; cbn; [reflexivity|].
    rewrite IH. reflexivity.
  Qed.

  Lemma ucu_subst_fixes (σ : V -> tm) (u : tm) :
    (forall z, In z (un_vars u) -> σ z = t_var z) -> tm_subst σ u = u.
  Proof.
    revert σ. induction u as [y | f args IHargs | a t' IHt | k t' IHt | g | sk | o ty]
      using ucu_ind; intros σ Hfix.
    - cbn [tm_subst]. apply Hfix. cbn. left. reflexivity.
    - rewrite ucu_subst_sym. f_equal. apply ucu_map_id.
      rewrite Forall_forall in IHargs. rewrite Forall_forall.
      intros a Ha. apply IHargs; try assumption.
      intros z Hz. apply Hfix. rewrite ucu_un_vars_sym. apply in_flat_map.
      exists a. split; assumption.
    - cbn [tm_subst]. f_equal. apply IHt. exact Hfix.
    - cbn [tm_subst]. f_equal. apply IHt. exact Hfix.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma ucu_occurs_iff (x : V) (u : tm) :
    un_occurs V_eq_dec x u = true <-> In x (un_vars u).
  Proof.
    unfold un_occurs. rewrite existsb_exists. split.
    - intros [y [Hy Hxy]]. destruct (V_eq_dec x y) as [e | n].
      + subst y. exact Hy.
      + discriminate Hxy.
    - intro Hin. exists x. split; [exact Hin|].
      destruct (V_eq_dec x x) as [_ | n]; [reflexivity | contradiction n; reflexivity].
  Qed.

  Lemma ucu_subst_vars (x : V) (u : tm) (t : tm) :
    forall (z : V),
    In z (un_vars (tm_subst (un_single V_eq_dec x u) t)) ->
    (In z (un_vars t) /\ z <> x) \/ In z (un_vars u).
  Proof.
    induction t as [y | f args IHargs | a t' IHt | k t' IHt | g | s | o ty]
      using ucu_ind; intros z H.
    - cbn [tm_subst] in H. unfold un_single in H.
      destruct (V_eq_dec y x) as [_ | n].
      + right. exact H.
      + cbn [un_vars] in H. destruct H as [<- | []].
        left. split; [cbn [un_vars]; left; reflexivity | exact n].
    - rewrite ucu_subst_sym, ucu_un_vars_sym in H.
      apply in_flat_map in H. destruct H as [a' [Ha' Hz]].
      apply in_map_iff in Ha'. destruct Ha' as [a [<- Ha]].
      rewrite Forall_forall in IHargs.
      destruct (IHargs a Ha z Hz) as [[Hin Hne] | Hu].
      + left. split.
        * rewrite ucu_un_vars_sym. apply in_flat_map. exists a. split; assumption.
        * exact Hne.
      + right. exact Hu.
    - cbn [tm_subst un_vars] in H |- *.
      destruct (IHt z H) as [[Hin Hne] | Hu].
      + left. split; assumption.
      + right. exact Hu.
    - cbn [tm_subst un_vars] in H |- *.
      destruct (IHt z H) as [[Hin Hne] | Hu].
      + left. split; assumption.
      + right. exact Hu.
    - cbn [tm_subst un_vars] in H. contradiction.
    - cbn [tm_subst un_vars] in H. contradiction.
    - cbn [tm_subst un_vars] in H. contradiction.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Lists of equations: sizes and variables.                          *)
  (* ---------------------------------------------------------------- *)

  Lemma ucu_size_pos (t : tm) : 1 <= term_size t.
  Proof. destruct t; cbn; lia. Qed.

  Lemma ucu_eqs_size_cons (s t : tm) (rest : list eqn) :
    un_eqs_size ((s, t) :: rest) = term_size s + term_size t + un_eqs_size rest.
  Proof.
    unfold un_eqs_size, list_sum. cbn [map fst snd fold_right].
    lia.
  Qed.

  Lemma ucu_eqs_size_app (l1 l2 : list eqn) :
    un_eqs_size (l1 ++ l2) = un_eqs_size l1 + un_eqs_size l2.
  Proof.
    unfold un_eqs_size. rewrite map_app. apply list_sum_app.
  Qed.

  Lemma ucu_combine_size (ss ts : list tm) :
    length ss = length ts ->
    un_eqs_size (combine ss ts) = list_sum (map term_size ss) + list_sum (map term_size ts).
  Proof.
    revert ts. induction ss as [|a ss IH]; intros [|b ts] H; cbn in H; try discriminate.
    - reflexivity.
    - unfold un_eqs_size in *. cbn [combine map fst snd].
      unfold list_sum in *. cbn [fold_right].
      specialize (IH ts (Nat.succ_inj _ _ H)).
      unfold list_sum in IH. rewrite IH. lia.
  Qed.

  Lemma ucu_vars_cons (s t : tm) (rest : list eqn) (z : V) :
    In z (un_eqs_vars ((s, t) :: rest)) <->
    In z (un_vars s) \/ In z (un_vars t) \/ In z (un_eqs_vars rest).
  Proof.
    unfold un_eqs_vars. cbn [flat_map fst snd].
    rewrite in_app_iff, in_app_iff. tauto.
  Qed.

  Lemma ucu_combine_vars (f : Sym) (ss ts : list tm) (z : V) :
    In z (un_eqs_vars (combine ss ts)) ->
    In z (flat_map un_vars ss) \/ In z (flat_map un_vars ts).
  Proof.
    revert ts. induction ss as [|a ss IH]; intros [|b ts] H; cbn [combine] in H;
      try (unfold un_eqs_vars in H; cbn in H; contradiction).
    rewrite ucu_vars_cons in H. cbn [flat_map].
    rewrite !in_app_iff.
    destruct H as [H | [H | H]].
    - left. left. exact H.
    - right. left. exact H.
    - destruct (IH ts H) as [H1 | H1]; [left; right; exact H1 | right; right; exact H1].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* One round of the inner loop: the size bound.                      *)
  (* ---------------------------------------------------------------- *)

  Lemma ucu_decomp_out (m : nat) :
    forall (eqs : list eqn), un_eqs_size eqs < m -> decomp m eqs = us_out -> False.
  Proof.
    induction m as [|m IH]; intros eqs Hlt Hout.
    - lia.
    - destruct eqs as [|[s t] rest].
      + cbn in Hout. discriminate Hout.
      + rewrite ucu_eqs_size_cons in Hlt.
        pose proof (ucu_size_pos s) as Hs. pose proof (ucu_size_pos t) as Ht.
        cbn [un_decomp] in Hout.
        destruct (same s t) eqn:Hst.
        * exact (IH rest ltac:(lia) Hout).
        * destruct s as [x | f ss | a u | k u | g | sk | o ty];
          destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
          cbn [term_size] in Hlt; cbn [un_decomp] in Hout;
          try discriminate Hout.
          -- destruct (Sym_eq_dec f g') as [e | n]; [| discriminate Hout].
             subst g'.
             destruct (Nat.eqb (length ss) (length ts)) eqn:Hl; [| discriminate Hout].
             apply Nat.eqb_eq in Hl.
             exact (IH (combine ss ts ++ rest) ltac:(rewrite ucu_eqs_size_app, (ucu_combine_size ss ts Hl); lia) Hout).
          -- destruct (Att_eq_dec a b) as [e | n]; [| discriminate Hout].
             subst b.
             exact (IH ((u, w) :: rest) ltac:(rewrite ucu_eqs_size_cons; lia) Hout).
          -- destruct (Fk_eq_dec k l) as [e | n]; [| discriminate Hout].
             subst l.
             exact (IH ((u, w) :: rest) ltac:(rewrite ucu_eqs_size_cons; lia) Hout).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Unifiers of a list of equations, and the decomposition spec.      *)
  (* ---------------------------------------------------------------- *)

  Definition ucu_unif (tau : V -> tm) (eqs : list eqn) : Prop :=
    forall p, In p eqs -> tm_subst tau (fst p) = tm_subst tau (snd p).

  Lemma ucu_unif_nil (tau : V -> tm) : ucu_unif tau [].
  Proof. intros p []. Qed.

  Lemma ucu_unif_cons (tau : V -> tm) (s t : tm) (rest : list eqn) :
    ucu_unif tau ((s, t) :: rest) <->
    tm_subst tau s = tm_subst tau t /\ ucu_unif tau rest.
  Proof.
    unfold ucu_unif. split.
    - intro H. split.
      + exact (H (s, t) (or_introl eq_refl)).
      + intros p Hp. apply H. right. exact Hp.
    - intros [H1 H2] p [<- | Hp]; [exact H1 | apply H2; exact Hp].
  Qed.

  Lemma ucu_unif_app (tau : V -> tm) (l1 l2 : list eqn) :
    ucu_unif tau (l1 ++ l2) <-> ucu_unif tau l1 /\ ucu_unif tau l2.
  Proof.
    unfold ucu_unif. split.
    - intro H. split; intros p Hp; apply H; apply in_or_app; [left | right]; exact Hp.
    - intros [H1 H2] p Hp. apply in_app_or in Hp. destruct Hp as [Hp | Hp];
        [apply H1 | apply H2]; exact Hp.
  Qed.

  Lemma ucu_vars_app (l1 l2 : list eqn) (z : V) :
    In z (un_eqs_vars (l1 ++ l2)) <-> In z (un_eqs_vars l1) \/ In z (un_eqs_vars l2).
  Proof. unfold un_eqs_vars. rewrite flat_map_app, in_app_iff. tauto. Qed.

  Lemma ucu_same_true (s t : tm) : same s t = true <-> s = t.
  Proof.
    exact (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t).
  Qed.

  Lemma ucu_map_eq_combine (g : tm -> tm) (ss ts : list tm) :
    length ss = length ts ->
    (map g ss = map g ts <->
     forall p, In p (combine ss ts) -> g (fst p) = g (snd p)).
  Proof.
    revert ts. induction ss as [|a ss IH]; intros [|b ts] H; cbn in H; try discriminate.
    - cbn. split; [intros _ p []| reflexivity].
    - specialize (IH ts (Nat.succ_inj _ _ H)).
      cbn [map combine]. split.
      + intro E. injection E as E1 E2. intros p [<- | Hp]; [exact E1 |].
        apply (proj1 IH E2). exact Hp.
      + intro E. f_equal.
        * exact (E (a, b) (or_introl eq_refl)).
        * apply IH. intros p Hp. apply E. right. exact Hp.
  Qed.

  Definition ucu_equiv (P : eqn -> Prop) (eqs eqs' : list eqn) : Prop :=
    (forall tau, ucu_unif tau eqs <-> ucu_unif tau eqs') /\
    (forall z, In z (un_eqs_vars eqs') -> In z (un_eqs_vars eqs)) /\
    ((forall p, In p eqs -> P p) -> forall p, In p eqs' -> P p).

  Definition ucu_ok (P : eqn -> Prop) (eqs : list eqn) (r : step) : Prop :=
    match r with
    | us_done => forall tau, ucu_unif tau eqs
    | us_clash => forall tau, ~ ucu_unif tau eqs
    | us_bind x u rest =>
        u <> t_var x /\ In x (un_eqs_vars eqs) /\
        (forall z, In z (un_vars u) -> In z (un_eqs_vars eqs)) /\
        (forall z, In z (un_eqs_vars rest) -> In z (un_eqs_vars eqs)) /\
        (forall tau, ucu_unif tau eqs <->
                     (tau x = tm_subst tau u /\ ucu_unif tau rest)) /\
        ((forall p, In p eqs -> P p) ->
         P (t_var x, u) /\ forall p, In p rest -> P p)
    | us_out => True
    end.

  Lemma ucu_ok_transfer (P : eqn -> Prop) (eqs eqs' : list eqn) (r : step) :
    ucu_equiv P eqs eqs' -> ucu_ok P eqs' r -> ucu_ok P eqs r.
  Proof.
    intros (Hu & Hv & Hp) Hok. destruct r as [| | x u rest |]; cbn [ucu_ok] in *.
    - intro tau. apply Hu. apply Hok.
    - intros tau H. apply (Hok tau). apply Hu. exact H.
    - destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
      refine (conj H1 (conj (Hv _ H2) (conj (fun z Hz => Hv _ (H3 z Hz))
        (conj (fun z Hz => Hv _ (H4 z Hz)) (conj _ _))))).
      + intro tau. rewrite Hu. apply H5.
      + intro HP. apply H6. apply Hp. exact HP.
    - exact I.
  Qed.

  Lemma ucu_equiv_drop (P : eqn -> Prop) (s t : tm) (rest : list eqn) :
    s = t -> ucu_equiv P ((s, t) :: rest) rest.
  Proof.
    intros <-. refine (conj _ (conj _ _)).
    - intro tau. rewrite ucu_unif_cons. split; [intros [_ H]; exact H | intro H; split; [reflexivity | exact H]].
    - intros z Hz. rewrite ucu_vars_cons. tauto.
    - intros HP p Hp. apply HP. right. exact Hp.
  Qed.

  Lemma ucu_equiv_sym (P : eqn -> Prop)
      (Hs : forall f ss ts, P (t_sym f ss, t_sym f ts) ->
                            forall p, In p (combine ss ts) -> P p)
      (f : Sym) (ss ts : list tm) (rest : list eqn) :
    length ss = length ts ->
    ucu_equiv P ((t_sym f ss, t_sym f ts) :: rest) (combine ss ts ++ rest).
  Proof.
    intro Hl. refine (conj _ (conj _ _)).
    - intro tau. rewrite ucu_unif_cons, ucu_unif_app.
      rewrite !ucu_subst_sym.
      assert (E : t_sym f (map (tm_subst tau) ss) = t_sym f (map (tm_subst tau) ts)
                  <-> map (tm_subst tau) ss = map (tm_subst tau) ts).
      { split; [intro H; injection H as H; exact H | intro H; rewrite H; reflexivity]. }
      rewrite E, (ucu_map_eq_combine _ ss ts Hl). unfold ucu_unif.
      tauto.
    - intros z Hz. rewrite ucu_vars_app in Hz. rewrite ucu_vars_cons.
      destruct Hz as [Hz | Hz].
      + destruct (ucu_combine_vars f ss ts z Hz) as [H | H].
        * left. rewrite ucu_un_vars_sym. exact H.
        * right. left. rewrite ucu_un_vars_sym. exact H.
      + right. right. exact Hz.
    - intros HP p Hp. apply in_app_or in Hp. destruct Hp as [Hp | Hp].
      + apply (Hs f ss ts (HP _ (or_introl eq_refl)) p Hp).
      + apply HP. right. exact Hp.
  Qed.

  Lemma ucu_equiv_att (P : eqn -> Prop)
      (Ha : forall a u w, P (t_att a u, t_att a w) -> P (u, w))
      (a : Att) (u w : tm) (rest : list eqn) :
    ucu_equiv P ((t_att a u, t_att a w) :: rest) ((u, w) :: rest).
  Proof.
    refine (conj _ (conj _ _)).
    - intro tau. rewrite !ucu_unif_cons. cbn [tm_subst].
      split; intros [H1 H2]; (split; [| exact H2]);
        [injection H1 as H1; exact H1 | rewrite H1; reflexivity].
    - intros z Hz. rewrite !ucu_vars_cons in *. cbn [un_vars]. exact Hz.
    - intros HP p [<- | Hp].
      + exact (Ha _ u w (HP _ (or_introl eq_refl))).
      + apply HP. right. exact Hp.
  Qed.

  Lemma ucu_equiv_fk (P : eqn -> Prop)
      (Ha : forall k u w, P (t_fk k u, t_fk k w) -> P (u, w))
      (k : Fk) (u w : tm) (rest : list eqn) :
    ucu_equiv P ((t_fk k u, t_fk k w) :: rest) ((u, w) :: rest).
  Proof.
    refine (conj _ (conj _ _)).
    - intro tau. rewrite !ucu_unif_cons. cbn [tm_subst].
      split; intros [H1 H2]; (split; [| exact H2]);
        [injection H1 as H1; exact H1 | rewrite H1; reflexivity].
    - intros z Hz. rewrite !ucu_vars_cons in *. cbn [un_vars]. exact Hz.
    - intros HP p [<- | Hp].
      + exact (Ha _ u w (HP _ (or_introl eq_refl))).
      + apply HP. right. exact Hp.
  Qed.

  Lemma ucu_ok_bind1 (P : eqn -> Prop) (x : V) (t : tm) (rest : list eqn) :
    t <> t_var x -> ucu_ok P ((t_var x, t) :: rest) (us_bind x t rest).
  Proof.
    intro Hne. cbn [ucu_ok]. refine (conj Hne (conj _ (conj _ (conj _ (conj _ _))))).
    - rewrite ucu_vars_cons. left. cbn. left. reflexivity.
    - intros z Hz. rewrite ucu_vars_cons. tauto.
    - intros z Hz. rewrite ucu_vars_cons. tauto.
    - intro tau. rewrite ucu_unif_cons. cbn [tm_subst]. tauto.
    - intro HP. split; [apply HP; left; reflexivity |].
      intros p Hp. apply HP. right. exact Hp.
  Qed.

  Lemma ucu_ok_bind2 (P : eqn -> Prop)
      (Hsymm : forall a b, P (a, b) -> P (b, a))
      (y : V) (s : tm) (rest : list eqn) :
    (forall z, s <> t_var z) -> ucu_ok P ((s, t_var y) :: rest) (us_bind y s rest).
  Proof.
    intro Hne. cbn [ucu_ok]. refine (conj (Hne y) (conj _ (conj _ (conj _ (conj _ _))))).
    - rewrite ucu_vars_cons. right. left. cbn. left. reflexivity.
    - intros z Hz. rewrite ucu_vars_cons. tauto.
    - intros z Hz. rewrite ucu_vars_cons. tauto.
    - intro tau. rewrite ucu_unif_cons. cbn [tm_subst].
      split; intros [H1 H2]; (split; [symmetry; exact H1 | exact H2]).
    - intro HP. split; [apply Hsymm; apply HP; left; reflexivity |].
      intros p Hp. apply HP. right. exact Hp.
  Qed.

  Lemma ucu_same_refl (s : tm) : same s s = true.
  Proof. apply ucu_same_true. reflexivity. Qed.

  Lemma ucu_decomp_ok (P : eqn -> Prop)
      (Hsymm : forall a b, P (a, b) -> P (b, a))
      (Hs : forall f ss ts, P (t_sym f ss, t_sym f ts) ->
                            forall p, In p (combine ss ts) -> P p)
      (Ha : forall a u w, P (t_att a u, t_att a w) -> P (u, w))
      (Hk : forall k u w, P (t_fk k u, t_fk k w) -> P (u, w)) :
    forall (m : nat) (eqs : list eqn), ucu_ok P eqs (decomp m eqs).
  Proof.
    induction m as [|m IH]; intro eqs.
    - cbn [un_decomp]. exact I.
    - destruct eqs as [|[s t] rest].
      + cbn [un_decomp ucu_ok]. intro tau. apply ucu_unif_nil.
      + cbn [un_decomp].
        destruct (same s t) eqn:Hst.
        * apply (ucu_ok_transfer P _ rest).
          -- apply ucu_equiv_drop. apply ucu_same_true. exact Hst.
          -- apply IH.
        * assert (Hne : forall x, t <> t_var x -> s = t_var x ->
                    ucu_ok P ((s, t) :: rest) (us_bind x t rest)).
          { intros x Hx ->. apply ucu_ok_bind1. exact Hx. }
          destruct s as [x | f ss | a u | k u | g | sk | o ty].
          -- apply ucu_ok_bind1. intro Heq. subst t.
             rewrite ucu_same_refl in Hst. discriminate Hst.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
                          destruct (Sym_eq_dec f g') as [e | n].
             ++ subst g'. destruct (Nat.eqb (length ss) (length ts)) eqn:Hl.
                ** apply Nat.eqb_eq in Hl.
                   apply (ucu_ok_transfer P _ _ _ (ucu_equiv_sym P Hs f ss ts rest Hl)).
                   apply IH.
                ** apply Nat.eqb_neq in Hl.
                   intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
                   cbn [fst snd] in H. rewrite !ucu_subst_sym in H.
                   injection H as E2.
                   apply Hl. rewrite <- (length_map (tm_subst tau) ss),
                     <- (length_map (tm_subst tau) ts), E2. reflexivity.
             ++ intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
                cbn [fst snd] in H. rewrite !ucu_subst_sym in H.
                injection H as E1 E2. apply n. exact E1.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
             destruct (Att_eq_dec a b) as [e | n].
             ++ subst b. apply (ucu_ok_transfer P _ _ _ (ucu_equiv_att P Ha a u w rest)).
                apply IH.
             ++ intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
                cbn [fst snd tm_subst] in H. injection H as H. apply n. exact H.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
             destruct (Fk_eq_dec k l) as [e | n].
             ++ subst l. apply (ucu_ok_transfer P _ _ _ (ucu_equiv_fk P Hk k u w rest)).
                apply IH.
             ++ intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
                cbn [fst snd tm_subst] in H. injection H as H. apply n. exact H.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
             intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
             cbn [fst snd tm_subst] in H. injection H as E. subst h.
             rewrite ucu_same_refl in Hst. discriminate Hst.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
             intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
             cbn [fst snd tm_subst] in H. injection H as E. subst sk'.
             rewrite ucu_same_refl in Hst. discriminate Hst.
          -- destruct t as [y | g' ts | b w | l w | h | sk' | o' ty'];
               try (apply (ucu_ok_bind2 P Hsymm); intros z Ez; discriminate Ez);
               cbn [ucu_ok];
               try (intros tau HU; pose proof (HU _ (or_introl eq_refl)) as H;
                    cbn [fst snd tm_subst] in H; discriminate H).
             intros tau HU. pose proof (HU _ (or_introl eq_refl)) as H.
             cbn [fst snd tm_subst] in H. injection H as H1 H2. subst o' ty'.
             rewrite ucu_same_refl in Hst. discriminate Hst.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The invariant of un_solve.                                        *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation lk := (un_lookup V_eq_dec).
  Local Abbreviation theta := (un_subst_of V_eq_dec).
  Local Abbreviation sgl := (un_single V_eq_dec).
  Local Abbreviation seqn := (un_subst_eqn V_eq_dec).

  Definition ucu_acc' (x : V) (u : tm) (acc : list (V * tm)) : list (V * tm) :=
    map (fun b => (fst b, tm_subst (sgl x u) (snd b))) acc ++ [(x, u)].

  Lemma ucu_lookup_acc' (x : V) (u : tm) (acc : list (V * tm)) (z : V) :
    lk z (ucu_acc' x u acc) =
    match lk z acc with
    | Some w => Some (tm_subst (sgl x u) w)
    | None => if V_eq_dec z x then Some u else None
    end.
  Proof.
    unfold ucu_acc'. induction acc as [|[y w] acc IH].
    - cbn [map app un_lookup]. destruct (V_eq_dec z x); reflexivity.
    - cbn [map app un_lookup fst snd]. destruct (V_eq_dec z y); [reflexivity | exact IH].
  Qed.

  Lemma ucu_theta_acc' (x : V) (u : tm) (acc : list (V * tm)) (z : V) :
    theta (ucu_acc' x u acc) z =
    match lk z acc with
    | Some w => tm_subst (sgl x u) w
    | None => if V_eq_dec z x then u else t_var z
    end.
  Proof.
    unfold un_subst_of. rewrite ucu_lookup_acc'.
    destruct (lk z acc); [reflexivity |].
    destruct (V_eq_dec z x); reflexivity.
  Qed.

  Lemma ucu_lookup_in (acc : list (V * tm)) (z : V) (w : tm) :
    lk z acc = Some w -> In (z, w) acc.
  Proof.
    induction acc as [|[y v] acc IH]; cbn [un_lookup]; [discriminate|].
    destruct (V_eq_dec z y) as [e | n]; intro H.
    - injection H as <-. left. rewrite e. reflexivity.
    - right. apply IH. exact H.
  Qed.

  Lemma ucu_single_comp (x : V) (u : tm) (tau : V -> tm) :
    tau x = tm_subst tau u ->
    forall w, tm_subst tau (tm_subst (sgl x u) w) = tm_subst tau w.
  Proof.
    intros H w. rewrite ucu_subst_comp. apply ucu_subst_ext. intro z.
    unfold un_single. destruct (V_eq_dec z x) as [e | n].
    - subst z. symmetry. exact H.
    - reflexivity.
  Qed.

  Lemma ucu_vars_map_subst (x : V) (u : tm) (rest : list eqn) (z : V) :
    In z (un_eqs_vars (map (seqn x u) rest)) ->
    (In z (un_eqs_vars rest) /\ z <> x) \/ In z (un_vars u).
  Proof.
    induction rest as [|[s t] rest IH]; intro H.
    - cbn in H. contradiction.
    - assert (E : map (seqn x u) ((s, t) :: rest) =
                  (tm_subst (sgl x u) s, tm_subst (sgl x u) t) :: map (seqn x u) rest)
        by reflexivity.
      rewrite E in H. rewrite ucu_vars_cons in H.
      destruct H as [H | [H | H]].
      + destruct (ucu_subst_vars x u s z H) as [[H1 H2] | H1].
        * left. split; [rewrite ucu_vars_cons; tauto | exact H2].
        * right. exact H1.
      + destruct (ucu_subst_vars x u t z H) as [[H1 H2] | H1].
        * left. split; [rewrite ucu_vars_cons; tauto | exact H2].
        * right. exact H1.
      + destruct (IH H) as [[H1 H2] | H1].
        * left. split; [rewrite ucu_vars_cons; tauto | exact H2].
        * right. exact H1.
  Qed.

  Lemma ucu_unif_map (x : V) (u : tm) (rest : list eqn) (tau : V -> tm) :
    tau x = tm_subst tau u ->
    (ucu_unif tau (map (seqn x u) rest) <-> ucu_unif tau rest).
  Proof.
    intro Hx. unfold ucu_unif. split; intros H p Hp.
    - specialize (H (seqn x u p) (in_map _ _ _ Hp)).
      unfold un_subst_eqn in H. cbn [fst snd] in H.
      rewrite !(ucu_single_comp x u tau Hx) in H. exact H.
    - apply in_map_iff in Hp. destruct Hp as [q [<- Hq]].
      unfold un_subst_eqn. cbn [fst snd].
      rewrite !(ucu_single_comp x u tau Hx). apply H. exact Hq.
  Qed.

  Definition ucu_inv (E0 eqs : list eqn) (acc : list (V * tm)) : Prop :=
    (forall z w, lk z acc = Some w -> ~ In z (un_eqs_vars eqs)) /\
    (forall z w, lk z acc = Some w ->
                 forall y, In y (un_vars w) -> lk y acc = None) /\
    (forall tau, ucu_unif tau E0 <->
                 ((forall z, tau z = tm_subst tau (theta acc z)) /\
                  ucu_unif tau eqs)) /\
    (forall z, In z (un_eqs_vars eqs) -> In z (un_eqs_vars E0)) /\
    (forall z w, In (z, w) acc ->
                 In z (un_eqs_vars E0) /\
                 forall y, In y (un_vars w) -> In y (un_eqs_vars E0)).

  Lemma ucu_inv_init (E0 : list eqn) : ucu_inv E0 E0 [].
  Proof.
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros z w H. cbn in H. discriminate.
    - intros z w H. cbn in H. discriminate.
    - intro tau. split.
      + intro H. split; [intro z; unfold un_subst_of; cbn; reflexivity | exact H].
      + intros [_ H]. exact H.
    - intros z Hz. exact Hz.
    - intros z w [].
  Qed.

  Lemma ucu_inv_step (E0 eqs rest : list eqn) (acc : list (V * tm)) (x : V) (u : tm) :
    ucu_inv E0 eqs acc ->
    In x (un_eqs_vars eqs) ->
    (forall z, In z (un_vars u) -> In z (un_eqs_vars eqs)) ->
    (forall z, In z (un_eqs_vars rest) -> In z (un_eqs_vars eqs)) ->
    (forall tau, ucu_unif tau eqs <-> (tau x = tm_subst tau u /\ ucu_unif tau rest)) ->
    un_occurs V_eq_dec x u = false ->
    ucu_inv E0 (map (seqn x u) rest) (ucu_acc' x u acc).
  Proof.
    intros (HK & HV & HF & HW1 & HW2) Hx Hu Hr Hbind Hocc.
    assert (Hnx : ~ In x (un_vars u)).
    { intro H. apply ucu_occurs_iff in H. rewrite H in Hocc. discriminate. }
    assert (Hkey : forall z, In z (un_eqs_vars eqs) -> lk z acc = None).
    { intros z Hz. destruct (lk z acc) as [w|] eqn:E; [| reflexivity].
      exfalso. exact (HK z w E Hz). }
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - (* keys are not in the equations *)
      intros z w Hl Hin. rewrite ucu_lookup_acc' in Hl.
      apply ucu_vars_map_subst in Hin.
      destruct (lk z acc) as [w0|] eqn:E.
      + destruct Hin as [[H1 H2] | H1].
        * exact (HK z w0 E (Hr _ H1)).
        * exact (HK z w0 E (Hu _ H1)).
      + destruct (V_eq_dec z x) as [e | n]; [| discriminate Hl].
        subst z. destruct Hin as [[H1 H2] | H1]; [apply H2; reflexivity | exact (Hnx H1)].
    - (* values mention no key *)
      intros z w Hl y Hy. rewrite ucu_lookup_acc'.
      rewrite ucu_lookup_acc' in Hl.
      assert (Hy' : forall y, In y (un_vars u) -> lk y acc = None /\ y <> x).
      { intros y' Hy'. split; [apply Hkey; apply Hu; exact Hy' |].
        intro e. subst y'. exact (Hnx Hy'). }
      destruct (lk z acc) as [w0|] eqn:E.
      + injection Hl as <-.
        destruct (ucu_subst_vars x u w0 y Hy) as [[H1 H2] | H1].
        * rewrite (HV z w0 E y H1). destruct (V_eq_dec y x) as [e | n];
            [contradiction | reflexivity].
        * destruct (Hy' y H1) as [H2 H3]. rewrite H2.
          destruct (V_eq_dec y x) as [e | n]; [contradiction | reflexivity].
      + destruct (V_eq_dec z x) as [e | n]; [| discriminate Hl].
        injection Hl as <-.
        destruct (Hy' y Hy) as [H2 H3]. rewrite H2.
        destruct (V_eq_dec y x) as [e' | n']; [contradiction | reflexivity].
    - (* the unifiers *)
      intro tau. rewrite HF, Hbind. split.
      + intros [Hth [Hx' Hrest]]. split.
        * intro z. rewrite ucu_theta_acc'.
          destruct (lk z acc) as [w0|] eqn:E.
          -- rewrite (ucu_single_comp x u tau Hx'). rewrite Hth.
             unfold un_subst_of. rewrite E. reflexivity.
          -- destruct (V_eq_dec z x) as [e | n].
             ++ subst z. exact Hx'.
             ++ reflexivity.
        * apply (proj2 (ucu_unif_map x u rest tau Hx')). exact Hrest.
      + intros [Hth Hmap].
        assert (Hx' : tau x = tm_subst tau u).
        { rewrite (Hth x), ucu_theta_acc', (Hkey x Hx).
          destruct (V_eq_dec x x) as [e | n]; [reflexivity | contradiction n; reflexivity]. }
        split; [| split; [exact Hx' | apply (proj1 (ucu_unif_map x u rest tau Hx')); exact Hmap]].
        intro z. specialize (Hth z). rewrite ucu_theta_acc' in Hth.
        unfold un_subst_of. destruct (lk z acc) as [w0|] eqn:E.
        * rewrite Hth. apply ucu_single_comp. exact Hx'.
        * reflexivity.
    - (* equations stay within E0 *)
      intros z Hz. apply ucu_vars_map_subst in Hz.
      destruct Hz as [[H1 H2] | H1]; apply HW1; [apply Hr | apply Hu]; assumption.
    - (* bindings stay within E0 *)
      intros z w Hin. unfold ucu_acc' in Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | [Hin | []]].
      + apply in_map_iff in Hin. destruct Hin as [[k w0] [E Hk]].
        cbn [fst snd] in E. injection E as E1 E2. subst k w.
        destruct (HW2 z w0 Hk) as [H1 H2]. split; [exact H1 |].
        intros y Hy. destruct (ucu_subst_vars x u w0 y Hy) as [[H3 H4] | H3];
          [apply H2; exact H3 | apply HW1; apply Hu; exact H3].
      + injection Hin as <- <-. split; [apply HW1; exact Hx |].
        intros y Hy. apply HW1. apply Hu. exact Hy.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Size and occurs check.                                            *)
  (* ---------------------------------------------------------------- *)

  Lemma ucu_sum_le (g : tm -> tm) (l : list tm) :
    Forall (fun a => term_size a <= term_size (g a)) l ->
    list_sum (map term_size l) <= list_sum (map term_size (map g l)).
  Proof.
    induction 1 as [|a l Ha Hl IH]; cbn [map]; unfold list_sum in *; cbn [fold_right]; lia.
  Qed.

  Lemma ucu_size_le (tau : V -> tm) (u : tm) : term_size u <= term_size (tm_subst tau u).
  Proof.
    induction u using ucu_ind.
    - cbn [tm_subst]. pose proof (ucu_size_pos (tau x)). cbn [term_size]. lia.
    - rewrite ucu_subst_sym. cbn [term_size].
      pose proof (ucu_sum_le (tm_subst tau) args H). lia.
    - cbn [tm_subst term_size]. lia.
    - cbn [tm_subst term_size]. lia.
    - cbn. lia.
    - cbn. lia.
    - cbn. lia.
  Qed.

  Lemma ucu_sum_occ (tau : V -> tm) (x : V) (l : list tm) :
    Forall (fun a => In x (un_vars a) ->
              term_size (tau x) + term_size a <= term_size (tm_subst tau a) + 1) l ->
    In x (flat_map un_vars l) ->
    term_size (tau x) + list_sum (map term_size l)
    <= list_sum (map term_size (map (tm_subst tau) l)) + 1.
  Proof.
    induction l as [|a l IH]; intros HF Hin.
    - cbn in Hin. contradiction.
    - inversion HF as [|a' l' Ha Hl]; subst.
      cbn [flat_map map] in *. rewrite in_app_iff in Hin.
      unfold list_sum in *; cbn [fold_right] in *.
      pose proof (ucu_size_le tau a) as Hle.
      pose proof (ucu_sum_le (tm_subst tau) l ltac:(apply Forall_forall; intros; apply ucu_size_le)) as Hle2.
      unfold list_sum in Hle2.
      destruct Hin as [Hin | Hin].
      + pose proof (Ha Hin). lia.
      + pose proof (IH Hl Hin). lia.
  Qed.

  Lemma ucu_size_occ (tau : V -> tm) (x : V) (u : tm) :
    In x (un_vars u) ->
    term_size (tau x) + term_size u <= term_size (tm_subst tau u) + 1.
  Proof.
    induction u using ucu_ind; intro Hin.
    - cbn [un_vars] in Hin. destruct Hin as [<- | []]. cbn [tm_subst term_size]. lia.
    - rewrite ucu_un_vars_sym in Hin. rewrite ucu_subst_sym. cbn [term_size].
      pose proof (ucu_sum_occ tau x args ltac:(exact H) Hin). lia.
    - cbn [un_vars tm_subst term_size] in *. specialize (IHu Hin). lia.
    - cbn [un_vars tm_subst term_size] in *. specialize (IHu Hin). lia.
    - cbn in Hin. contradiction.
    - cbn in Hin. contradiction.
    - cbn in Hin. contradiction.
  Qed.

  Lemma ucu_in_sum (a : tm) (l : list tm) :
    In a l -> term_size a <= list_sum (map term_size l).
  Proof.
    induction l as [|b l IH]; cbn [In map]; intro H; [contradiction|].
    unfold list_sum in *; cbn [fold_right].
    destruct H as [<- | H]; [lia | specialize (IH H); lia].
  Qed.

  Lemma ucu_occurs_no_unifier (tau : V -> tm) (x : V) (u : tm) :
    In x (un_vars u) -> u <> t_var x -> tau x <> tm_subst tau u.
  Proof.
    intros Hin Hne Heq.
    pose proof (ucu_size_occ tau x u Hin) as H. rewrite <- Heq in H.
    assert (2 <= term_size u).
    { destruct u as [y | f args | a u' | k u' | g | s | o ty].
      - cbn [un_vars] in Hin. destruct Hin as [-> | []]. contradiction Hne. reflexivity.
      - rewrite ucu_un_vars_sym in Hin. apply in_flat_map in Hin.
        destruct Hin as [a [Ha _]].
        pose proof (ucu_in_sum a args Ha). pose proof (ucu_size_pos a).
        cbn [term_size]. lia.
      - pose proof (ucu_size_pos u'). cbn [term_size]. lia.
      - pose proof (ucu_size_pos u'). cbn [term_size]. lia.
      - cbn in Hin. contradiction.
      - cbn in Hin. contradiction.
      - cbn in Hin. contradiction. }
    lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The results of un_solve.                                          *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation decomp_ok :=
    (ucu_decomp_ok (fun _ : eqn => True) (fun _ _ _ => I)
       (fun _ _ _ _ _ _ => I) (fun _ _ _ _ => I) (fun _ _ _ _ => I)).

  Definition ucu_res (E0 : list eqn) (l : list (V * tm)) : Prop :=
    ucu_unif (theta l) E0 /\
    (forall tau, ucu_unif tau E0 -> forall z, tau z = tm_subst tau (theta l z)) /\
    (forall z, tm_subst (theta l) (theta l z) = theta l z) /\
    (forall z w, In (z, w) l ->
                 In z (un_eqs_vars E0) /\
                 forall y, In y (un_vars w) -> In y (un_eqs_vars E0)).

  Lemma ucu_solve_mgu (n : nat) :
    forall (E0 eqs : list eqn) (acc l : list (V * tm)),
      ucu_inv E0 eqs acc -> solve n eqs acc = ur_mgu l -> ucu_res E0 l.
  Proof.
    induction n as [|n IH]; intros E0 eqs acc l Hinv Hs.
    - cbn [un_solve] in Hs. discriminate Hs.
    - cbn [un_solve] in Hs.
      pose proof (decomp_ok (un_eqs_size eqs + 1) eqs) as Hok.
      destruct (decomp (un_eqs_size eqs + 1) eqs) as [| | x u rest |] eqn:Hd;
        cbn [ucu_ok] in Hok.
      + (* done *)
        injection Hs as <-.
        destruct Hinv as (HK & HV & HF & HW1 & HW2).
        assert (Hid : forall z, tm_subst (theta acc) (theta acc z) = theta acc z).
        { intro z. destruct (lk z acc) as [w|] eqn:E.
          - assert (Hz : theta acc z = w) by (unfold un_subst_of; rewrite E; reflexivity).
            rewrite Hz. apply ucu_subst_fixes. intros y Hy. unfold un_subst_of.
            rewrite (HV z w E y Hy). reflexivity.
          - assert (Hz : theta acc z = t_var z) by (unfold un_subst_of; rewrite E; reflexivity).
            rewrite Hz. cbn [tm_subst]. exact Hz. }
        refine (conj _ (conj _ (conj Hid _))).
        * apply HF. split; [| apply Hok]. intro z. symmetry. apply Hid.
        * intros tau Htau. apply HF. exact Htau.
        * exact HW2.
      + discriminate Hs.
      + destruct (un_occurs V_eq_dec x u) eqn:Ho; [discriminate Hs |].
        destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
        exact (IH E0 _ _ l (ucu_inv_step E0 eqs rest acc x u Hinv H2 H3 H4 H5 Ho) Hs).
      + discriminate Hs.
  Qed.

  Lemma ucu_solve_none (n : nat) :
    forall (E0 eqs : list eqn) (acc : list (V * tm)),
      ucu_inv E0 eqs acc -> solve n eqs acc = ur_none ->
      forall tau, ~ ucu_unif tau E0.
  Proof.
    induction n as [|n IH]; intros E0 eqs acc Hinv Hs.
    - cbn [un_solve] in Hs. discriminate Hs.
    - cbn [un_solve] in Hs.
      pose proof (decomp_ok (un_eqs_size eqs + 1) eqs) as Hok.
      destruct (decomp (un_eqs_size eqs + 1) eqs) as [| | x u rest |] eqn:Hd;
        cbn [ucu_ok] in Hok.
      + discriminate Hs.
      + intros tau HU. destruct Hinv as (HK & HV & HF & HW1 & HW2).
        apply (Hok tau). apply HF. exact HU.
      + destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
        destruct (un_occurs V_eq_dec x u) eqn:Ho.
        * intros tau HU. destruct Hinv as (HK & HV & HF & HW1 & HW2).
          apply HF in HU. destruct HU as [_ HU]. apply H5 in HU.
          destruct HU as [HU _].
          apply (ucu_occurs_no_unifier tau x u (proj1 (ucu_occurs_iff x u) Ho) H1 HU).
        * exact (IH E0 _ _ (ucu_inv_step E0 eqs rest acc x u Hinv H2 H3 H4 H5 Ho) Hs).
      + discriminate Hs.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The step limit is enough.                                         *)
  (* ---------------------------------------------------------------- *)

  Lemma ucu_nvars_lt (eqs eqs' : list eqn) (x : V) :
    In x (un_eqs_vars eqs) ->
    (forall z, In z (un_eqs_vars eqs') -> In z (un_eqs_vars eqs) /\ z <> x) ->
    un_eqs_nvars V_eq_dec eqs' < un_eqs_nvars V_eq_dec eqs.
  Proof.
    intros Hx H. unfold un_eqs_nvars.
    set (B := nodup V_eq_dec (un_eqs_vars eqs)).
    assert (HxB : In x B) by (apply nodup_In; exact Hx).
    pose proof (remove_length_lt V_eq_dec B x HxB) as Hlt.
    refine (Nat.le_lt_trans _ _ _ _ Hlt).
    apply NoDup_incl_length; [apply NoDup_nodup |].
    intros z Hz. apply nodup_In in Hz. destruct (H z Hz) as [H1 H2].
    apply in_in_remove; [exact H2 |]. apply nodup_In. exact H1.
  Qed.

  Lemma ucu_solve_no_out (n : nat) :
    forall (eqs : list eqn) (acc : list (V * tm)),
      un_eqs_nvars V_eq_dec eqs < n -> solve n eqs acc <> ur_out_of_steps.
  Proof.
    induction n as [|n IH]; intros eqs acc Hlt Hs; [lia|].
    cbn [un_solve] in Hs.
    pose proof (decomp_ok (un_eqs_size eqs + 1) eqs) as Hok.
    destruct (decomp (un_eqs_size eqs + 1) eqs) as [| | x u rest |] eqn:Hd;
      cbn [ucu_ok] in Hok.
    - discriminate Hs.
    - discriminate Hs.
    - destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
      destruct (un_occurs V_eq_dec x u) eqn:Ho; [discriminate Hs |].
      assert (Hnx : ~ In x (un_vars u)).
      { intro H. apply ucu_occurs_iff in H. rewrite H in Ho. discriminate. }
      refine (IH _ _ _ Hs).
      assert (Hl : un_eqs_nvars V_eq_dec (map (seqn x u) rest) < un_eqs_nvars V_eq_dec eqs).
      { apply (ucu_nvars_lt eqs _ x H2). intros z Hz.
        apply ucu_vars_map_subst in Hz. destruct Hz as [[Hz1 Hz2] | Hz].
        - split; [apply H4; exact Hz1 | exact Hz2].
        - split; [apply H3; exact Hz | intro e; subst z; exact (Hnx Hz)]. }
      lia.
    - exfalso. exact (ucu_decomp_out (un_eqs_size eqs + 1) eqs ltac:(lia) Hd).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Sorts.                                                            *)
  (* ---------------------------------------------------------------- *)

  Context {En : Type}.
  Context {En_eq_dec : forall x y : En, {x = y} + {x <> y}}.
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (head Ty Sym Fk Att Gen Sk Obj * (list srt * srt))%type.
  Local Abbreviation ksort :=
    (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation slk :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation hsym := (h_sym Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hatt := (h_att Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hfk := (h_fk Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation seqb := (srt_eqb Ty_eq_dec En_eq_dec).
  Local Abbreviation clk := (ctx_lookup V Ty En V_eq_dec).

  Lemma ucu_seqb_iff (a b : srt) : seqb a b = true <-> a = b.
  Proof.
    destruct a as [a|a], b as [b|b]; cbn [srt_eqb].
    - destruct (Ty_eq_dec a b) as [e|n]; split; intro H;
        [rewrite e; reflexivity | reflexivity | discriminate H
        | injection H as H; contradiction].
    - split; intro H; discriminate H.
    - split; intro H; discriminate H.
    - destruct (En_eq_dec a b) as [e|n]; split; intro H;
        [rewrite e; reflexivity | reflexivity | discriminate H
        | injection H as H; contradiction].
  Qed.

  Definition ucu_args_ok (syms : list entry) (c : dp_ctx V Ty En)
      : list tm -> list srt -> bool :=
    fix args_ok (ts : list tm) (ss : list srt) {struct ts} : bool :=
      match ts, ss with
      | [], [] => true
      | u :: ts', s :: ss' =>
          match ksort syms c u with
          | Some s' => seqb s s' && args_ok ts' ss'
          | None => false
          end
      | _, _ => false
      end.

  Lemma ucu_args_ok_iff (syms : list entry) (c : dp_ctx V Ty En) (ts : list tm) :
    forall ss, ucu_args_ok syms c ts ss = true <->
               Forall2 (fun u s => ksort syms c u = Some s) ts ss.
  Proof.
    induction ts as [|u ts IH]; intros [|s ss]; cbn [ucu_args_ok].
    - split; intros _; [constructor | reflexivity].
    - split; [discriminate | intro H; inversion H].
    - split; [discriminate | intro H; inversion H].
    - destruct (ksort syms c u) as [s'|] eqn:E.
      + split.
        * intro H. apply andb_true_iff in H. destruct H as [H1 H2].
          apply ucu_seqb_iff in H1. subst s'. constructor; [exact E | apply IH; exact H2].
        * intro H. inversion H as [|x y l l' Hh Ht]; subst.
          rewrite E in Hh. injection Hh as <-.
          apply andb_true_intro. split;
            [apply ucu_seqb_iff; reflexivity | apply IH; exact Ht].
      + split; [discriminate | intro H; inversion H as [|x y l l' Hh Ht]; subst;
                rewrite E in Hh; discriminate Hh].
  Qed.

  Lemma ucu_sort_sym (syms : list entry) (c : dp_ctx V Ty En) (f : Sym) (args : list tm) :
    ksort syms c (t_sym f args) =
    match slk (hsym f) syms with
    | Some (ss, r) => if ucu_args_ok syms c args ss then Some r else None
    | None => None
    end.
  Proof. reflexivity. Qed.

  Lemma ucu_sort_sym_iff (syms : list entry) (c : dp_ctx V Ty En) (f : Sym)
      (args : list tm) (r : srt) :
    ksort syms c (t_sym f args) = Some r <->
    exists ss, slk (hsym f) syms = Some (ss, r) /\
               Forall2 (fun u s => ksort syms c u = Some s) args ss.
  Proof.
    rewrite ucu_sort_sym.
    destruct (slk (hsym f) syms) as [[ss r']|] eqn:E.
    - destruct (ucu_args_ok syms c args ss) eqn:Ha.
      + apply ucu_args_ok_iff in Ha. split.
        * intro H. injection H as <-. exists ss. split; [reflexivity | exact Ha].
        * intros [ss' [H1 H2]]. injection H1 as E1 E2. subst. reflexivity.
      + split; [discriminate |].
        intros [ss' [H1 H2]]. injection H1 as E1 E2. subst.
        apply ucu_args_ok_iff in H2. rewrite Ha in H2. discriminate H2.
    - split; [discriminate | intros [ss' [H1 _]]; discriminate H1].
  Qed.

  Lemma ucu_sort_att_iff (syms : list entry) (c : dp_ctx V Ty En) (a : Att)
      (u : tm) (r : srt) :
    ksort syms c (t_att a u) = Some r <->
    exists s, slk (hatt a) syms = Some ([s], r) /\ ksort syms c u = Some s.
  Proof.
    cbn [kb_sort].
    destruct (slk (hatt a) syms) as [[ss r']|] eqn:E;
      [| split; [discriminate | intros [s [H _]]; discriminate H]].
    destruct ss as [|s [|s2 ss]];
      try (split; [discriminate | intros [s' [H _]]; discriminate H]).
    destruct (ksort syms c u) as [s'|] eqn:Eu.
    - destruct (seqb s s') eqn:Hs.
      + apply ucu_seqb_iff in Hs. subst s'. split.
        * intro H. injection H as <-. exists s. split; reflexivity.
        * intros [s0 [H1 H2]]. injection H1 as E1 E2. subst. reflexivity.
      + split; [discriminate |].
        intros [s0 [H1 H2]]. injection H1 as E1 E2. subst.
        injection H2 as H2. subst.
        match goal with Hs : seqb ?a ?a = false |- _ =>
          rewrite (proj2 (ucu_seqb_iff a a) eq_refl) in Hs; discriminate Hs end.
    - split; [discriminate |]. intros [s0 [H1 H2]]. discriminate H2.
  Qed.

  Lemma ucu_sort_fk_iff (syms : list entry) (c : dp_ctx V Ty En) (k : Fk)
      (u : tm) (r : srt) :
    ksort syms c (t_fk k u) = Some r <->
    exists s, slk (hfk k) syms = Some ([s], r) /\ ksort syms c u = Some s.
  Proof.
    cbn [kb_sort].
    destruct (slk (hfk k) syms) as [[ss r']|] eqn:E;
      [| split; [discriminate | intros [s [H _]]; discriminate H]].
    destruct ss as [|s [|s2 ss]];
      try (split; [discriminate | intros [s' [H _]]; discriminate H]).
    destruct (ksort syms c u) as [s'|] eqn:Eu.
    - destruct (seqb s s') eqn:Hs.
      + apply ucu_seqb_iff in Hs. subst s'. split.
        * intro H. injection H as <-. exists s. split; reflexivity.
        * intros [s0 [H1 H2]]. injection H1 as E1 E2. subst. reflexivity.
      + split; [discriminate |].
        intros [s0 [H1 H2]]. injection H1 as E1 E2. subst.
        injection H2 as H2. subst.
        match goal with Hs : seqb ?a ?a = false |- _ =>
          rewrite (proj2 (ucu_seqb_iff a a) eq_refl) in Hs; discriminate Hs end.
    - split; [discriminate |]. intros [s0 [H1 H2]]. discriminate H2.
  Qed.

  Lemma ucu_sort_var (syms : list entry) (c : dp_ctx V Ty En) (x : V) :
    ksort syms c (t_var x) = clk x c.
  Proof. reflexivity. Qed.

  Lemma ucu_forall2_map (Q : tm -> srt -> Prop) (g : tm -> tm) (args : list tm)
      (ss : list srt) :
    Forall2 Q args ss ->
    Forall (fun a => forall s, Q a s -> Q (g a) s) args ->
    Forall2 Q (map g args) ss.
  Proof.
    induction 1 as [|a s args ss Ha Hl IH]; intro HF; cbn [map]; [constructor|].
    inversion HF as [|a' l' Hq Hr]; subst.
    constructor; [apply Hq; exact Ha | apply IH; exact Hr].
  Qed.

  Lemma ucu_sort_subst (syms : list entry) (c : dp_ctx V Ty En) (sg : V -> tm) :
    (forall z s, clk z c = Some s -> ksort syms c (sg z) = Some s) ->
    forall t r, ksort syms c t = Some r -> ksort syms c (tm_subst sg t) = Some r.
  Proof.
    intros Hsg t. induction t as [x | f args IHargs | a u IHt | k u IHt | g | s | o ty]
      using ucu_ind; intros r H.
    - cbn [tm_subst]. exact (Hsg _ _ H).
    - rewrite ucu_subst_sym. apply ucu_sort_sym_iff in H.
      destruct H as [ss [E F]]. apply ucu_sort_sym_iff. exists ss. split; [exact E|].
      exact (ucu_forall2_map (fun u s => ksort syms c u = Some s) (tm_subst sg) args ss F IHargs).
    - cbn [tm_subst]. apply ucu_sort_att_iff in H. destruct H as [s [E F]].
      apply ucu_sort_att_iff. exists s. split; [exact E | apply IHt; exact F].
    - cbn [tm_subst]. apply ucu_sort_fk_iff in H. destruct H as [s [E F]].
      apply ucu_sort_fk_iff. exists s. split; [exact E | apply IHt; exact F].
    - exact H.
    - exact H.
    - exact H.
  Qed.

  Definition ucu_P (syms : list entry) (c : dp_ctx V Ty En) : eqn -> Prop :=
    fun p => exists r, ksort syms c (fst p) = Some r /\ ksort syms c (snd p) = Some r.

  Lemma ucu_P_symm (syms : list entry) (c : dp_ctx V Ty En) (a b : tm) :
    ucu_P syms c (a, b) -> ucu_P syms c (b, a).
  Proof. intros [r [H1 H2]]. exists r. split; assumption. Qed.

  Lemma ucu_f2_comb (Q : tm -> srt -> Prop) (sl : list srt) (ss ts : list tm) :
    Forall2 Q ss sl -> Forall2 Q ts sl ->
    forall p, In p (combine ss ts) -> exists s, Q (fst p) s /\ Q (snd p) s.
  Proof.
    intro H1. revert ts.
    induction H1 as [|a s ss sl Ha Hl IH]; intros ts H2 p Hp.
    - inversion H2; subst. cbn in Hp. contradiction.
    - inversion H2 as [|b s' ts' sl' Hb Hl2]; subst.
      cbn [combine] in Hp. destruct Hp as [<- | Hp].
      + exists s. cbn [fst snd]. split; assumption.
      + exact (IH ts' Hl2 p Hp).
  Qed.

  Lemma ucu_P_sym (syms : list entry) (c : dp_ctx V Ty En) (f : Sym) (ss ts : list tm) :
    ucu_P syms c (t_sym f ss, t_sym f ts) ->
    forall p, In p (combine ss ts) -> ucu_P syms c p.
  Proof.
    intros [r [H1 H2]]. cbn [fst snd] in H1, H2.
    apply ucu_sort_sym_iff in H1. apply ucu_sort_sym_iff in H2.
    destruct H1 as [l1 [E1 F1]]. destruct H2 as [l2 [E2 F2]].
    rewrite E1 in E2. injection E2 as E. subst l2.
    intros p Hp. destruct (ucu_f2_comb _ l1 ss ts F1 F2 p Hp) as [s [S1 S2]].
    exists s. split; assumption.
  Qed.

  Lemma ucu_P_att (syms : list entry) (c : dp_ctx V Ty En) (a : Att) (u w : tm) :
    ucu_P syms c (t_att a u, t_att a w) -> ucu_P syms c (u, w).
  Proof.
    intros [r [H1 H2]]. cbn [fst snd] in H1, H2.
    apply ucu_sort_att_iff in H1. apply ucu_sort_att_iff in H2.
    destruct H1 as [s1 [E1 F1]]. destruct H2 as [s2 [E2 F2]].
    rewrite E1 in E2. injection E2 as E. subst s2.
    exists s1. split; assumption.
  Qed.

  Lemma ucu_P_fk (syms : list entry) (c : dp_ctx V Ty En) (k : Fk) (u w : tm) :
    ucu_P syms c (t_fk k u, t_fk k w) -> ucu_P syms c (u, w).
  Proof.
    intros [r [H1 H2]]. cbn [fst snd] in H1, H2.
    apply ucu_sort_fk_iff in H1. apply ucu_sort_fk_iff in H2.
    destruct H1 as [s1 [E1 F1]]. destruct H2 as [s2 [E2 F2]].
    rewrite E1 in E2. injection E2 as E. subst s2.
    exists s1. split; assumption.
  Qed.

  Definition ucu_sinv (syms : list entry) (c : dp_ctx V Ty En)
      (eqs : list eqn) (acc : list (V * tm)) : Prop :=
    (forall p, In p eqs -> ucu_P syms c p) /\
    (forall z s, clk z c = Some s -> ksort syms c (theta acc z) = Some s).

  Lemma ucu_sinv_step (syms : list entry) (c : dp_ctx V Ty En) (eqs rest : list eqn)
      (acc : list (V * tm)) (x : V) (u : tm) :
    ucu_sinv syms c eqs acc ->
    ucu_P syms c (t_var x, u) ->
    (forall p, In p rest -> ucu_P syms c p) ->
    ucu_sinv syms c (map (seqn x u) rest) (ucu_acc' x u acc).
  Proof.
    intros [HP HM] Hxu Hrest.
    destruct Hxu as [r [Hr1 Hr2]]. cbn [fst snd] in Hr1, Hr2.
    rewrite ucu_sort_var in Hr1.
    assert (Hsg : forall z s, clk z c = Some s -> ksort syms c (sgl x u z) = Some s).
    { intros z s Hz. unfold un_single. destruct (V_eq_dec z x) as [e|n].
      - subst z. rewrite Hr1 in Hz. injection Hz as <-. exact Hr2.
      - rewrite ucu_sort_var. exact Hz. }
    split.
    - intros p Hp. apply in_map_iff in Hp. destruct Hp as [q [<- Hq]].
      destruct (Hrest q Hq) as [r' [H1 H2]]. exists r'.
      unfold un_subst_eqn. cbn [fst snd].
      split; apply (ucu_sort_subst syms c (sgl x u) Hsg); assumption.
    - intros z s Hz. rewrite ucu_theta_acc'.
      destruct (lk z acc) as [w0|] eqn:E.
      + apply (ucu_sort_subst syms c (sgl x u) Hsg).
        specialize (HM z s Hz). unfold un_subst_of in HM. rewrite E in HM. exact HM.
      + destruct (V_eq_dec z x) as [e|n].
        * subst z. rewrite Hr1 in Hz. injection Hz as <-. exact Hr2.
        * rewrite ucu_sort_var. exact Hz.
  Qed.

  Lemma ucu_solve_sorts (n : nat) :
    forall (syms : list entry) (c : dp_ctx V Ty En) (eqs : list eqn)
           (acc l : list (V * tm)),
      ucu_sinv syms c eqs acc -> solve n eqs acc = ur_mgu l ->
      forall z s, clk z c = Some s -> ksort syms c (theta l z) = Some s.
  Proof.
    induction n as [|n IH]; intros syms c eqs acc l Hinv Hs.
    - cbn [un_solve] in Hs. discriminate Hs.
    - cbn [un_solve] in Hs.
      pose proof (ucu_decomp_ok (ucu_P syms c) (ucu_P_symm syms c) (ucu_P_sym syms c)
                    (ucu_P_att syms c) (ucu_P_fk syms c)
                    (un_eqs_size eqs + 1) eqs) as Hok.
      destruct (decomp (un_eqs_size eqs + 1) eqs) as [| | x u rest |] eqn:Hd;
        cbn [ucu_ok] in Hok.
      + injection Hs as <-. exact (proj2 Hinv).
      + discriminate Hs.
      + destruct (un_occurs V_eq_dec x u) eqn:Ho; [discriminate Hs |].
        destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6).
        destruct (H6 (proj1 Hinv)) as [H7 H8].
        exact (IH syms c _ _ l (ucu_sinv_step syms c eqs rest acc x u Hinv H7 H8) Hs).
      + discriminate Hs.
  Qed.

End UCU.

(* ---------------------------------------------------------------- *)
(* Proofs of the propositions of Spec.base_decide_completion_unify.  *)
(* ---------------------------------------------------------------- *)

Lemma un_decomp_steps_enough_proof : un_decomp_steps_enough.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec eqs Hout.
  exact (ucu_decomp_out (un_eqs_size eqs + 1) eqs ltac:(lia) Hout).
Qed.

Lemma ucu_eqs_vars_single {V Ty Sym Fk Att Gen Sk Obj : Type}
    (s t : term V Ty Sym Fk Att Gen Sk Obj) :
  un_eqs_vars [(s, t)] = un_vars s ++ un_vars t.
Proof. unfold un_eqs_vars. cbn [flat_map fst snd]. rewrite app_nil_r. reflexivity. Qed.

Lemma unify_steps_enough_proof : unify_steps_enough.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t.
  unfold unify.
  apply (ucu_solve_no_out (un_eqs_nvars V_eq_dec [(s, t)] + 1) [(s, t)] []). lia.
Qed.

Lemma ucu_unify_res {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (s t : term V Ty Sym Fk Att Gen Sk Obj) (l : list (V * term V Ty Sym Fk Att Gen Sk Obj)) :
  unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
  ucu_res (V_eq_dec := V_eq_dec) [(s, t)] l.
Proof.
  intro H. unfold unify in H.
  exact (ucu_solve_mgu _ [(s, t)] [(s, t)] [] l (ucu_inv_init _) H).
Qed.

Lemma unify_unifies_proof : unify_unifies.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t l H.
  destruct (ucu_unify_res _ _ _ _ _ _ _ _ s t l H) as [H1 _].
  exact (H1 (s, t) (or_introl eq_refl)).
Qed.

Lemma unify_most_general_proof : unify_most_general.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t l tau H Htau x.
  destruct (ucu_unify_res _ _ _ _ _ _ _ _ s t l H) as [_ [H2 _]].
  apply H2. intros p [<- | []]. exact Htau.
Qed.

Lemma unify_idempotent_proof : unify_idempotent.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t l H x.
  destruct (ucu_unify_res _ _ _ _ _ _ _ _ s t l H) as [_ [_ [H3 _]]].
  exact (H3 x).
Qed.

Lemma unify_vars_within_proof : unify_vars_within.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t l H x u Hin.
  destruct (ucu_unify_res _ _ _ _ _ _ _ _ s t l H) as [_ [_ [_ H4]]].
  rewrite ucu_eqs_vars_single in H4. exact (H4 x u Hin).
Qed.

Lemma unify_none_no_unifier_proof : unify_none_no_unifier.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t H tau Heq.
  unfold unify in H.
  refine (ucu_solve_none _ [(s, t)] [(s, t)] [] (ucu_inv_init _) H tau _).
  intros p [<- | []]. exact Heq.
Qed.

Lemma unify_keeps_sorts_proof : unify_keeps_sorts.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c s t r l Hs Ht Hu.
  unfold unify in Hu.
  intros x s0 Hx. unfold sort_of in Hx |- *.
  cbn [kb_sort] in Hx.
  refine (ucu_solve_sorts _ (kb_syms th) c [(s, t)] [] l _ Hu x s0 Hx).
  split.
  - intros p [<- | []]. exists r. split; assumption.
  - intros z s1 Hz. unfold un_subst_of. cbn [un_lookup]. exact Hz.
Qed.
