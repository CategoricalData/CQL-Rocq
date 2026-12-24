(* Proofs for piece base-decide-simplify. Statements: Spec/base_decide_simplify.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>. Helper lemmas live in
   the section Helpers below (generalised over the equality tests when the section closes). *)

From Stdlib Require Import List String ZArith Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_collage Spec.base_decide_simplify.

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

Section Helpers.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Notation ceq := (col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation REPL := (replace_head V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation REWR := (rewrite_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation SHEQ := (s_head_eqb Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TC := (term_contains Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TEQ := (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation DEFN := (defn_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation COLREM := (col_remove Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Notation SIMP2 := (simplify2 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SIMP1IN := (simplify1_in V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SIMP1 := (simplify1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SLOOP := (simplify_loop V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SIMP := (simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation DDE := (dedupe_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation STE := (s_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Heads of a term: every non-variable node, as a head.             *)
  (* ---------------------------------------------------------------- *)

  Fixpoint heads_t (t : tm) : list hd :=
    match t with
    | t_var _ => []
    | t_sym f args =>
        h_sym f :: (fix hl (l : list tm) : list hd :=
                      match l with
                      | [] => []
                      | x :: l' => heads_t x ++ hl l'
                      end) args
    | t_att a arg => h_att a :: heads_t arg
    | t_fk k arg => h_fk k :: heads_t arg
    | t_gen g => [h_gen g]
    | t_sk s => [h_sk s]
    | t_obj o ty => [h_obj o ty]
    end.

  Definition heads_list (l : list tm) : list hd := flat_map heads_t l.

  Lemma heads_list_nil : heads_list [] = [].
  Proof. reflexivity. Qed.

  Lemma heads_list_cons (x : tm) (l : list tm) :
    heads_list (x :: l) = heads_t x ++ heads_list l.
  Proof. reflexivity. Qed.

  Lemma heads_t_sym (f : Sym) (args : list tm) :
    heads_t (t_sym f args) = h_sym f :: heads_list args.
  Proof.
    unfold heads_list. cbn [heads_t]. reflexivity.
  Qed.

  Definition sides_one (e : ceq) : list hd :=
    heads_t (ceq_lhs e) ++ heads_t (ceq_rhs e).
  Definition sides_of (es : list ceq) : list hd := flat_map sides_one es.
  Definition sides (C : col) : list hd := sides_of (col_eqs C).

  (* ---------------------------------------------------------------- *)
  (* Basic facts.                                                      *)
  (* ---------------------------------------------------------------- *)

  Lemma dec_true {A : Type} (d : forall x y : A, {x = y} + {x <> y}) (a : A) :
    (if d a a then true else false) = true.
  Proof.
    destruct (d a a) as [e|N]; [reflexivity | exfalso; apply N; reflexivity].
  Qed.

  Ltac head_fin :=
    cbn; split; intro;
    first [ discriminate | reflexivity | (subst; reflexivity)
          | (match goal with H : _ = _ |- _ => injection H; intros; contradiction end)
          | (match goal with H : _ = _ |- _ => injection H; intros; subst; reflexivity end) ].

  Lemma SHEQ_iff (h g : hd) : SHEQ h g = true <-> h = g.
  Proof.
    destruct h as [f|k|a|x|s|o ty]; destruct g as [f'|k'|a'|x'|s'|o' ty'];
    cbn [s_head_eqb];
    try (split; [intro H; discriminate H | intro H; discriminate H]).
    - destruct (Sym_eq_dec f f') as [E|N]; head_fin.
    - destruct (Fk_eq_dec k k') as [E|N]; head_fin.
    - destruct (Att_eq_dec a a') as [E|N]; head_fin.
    - destruct (Gen_eq_dec x x') as [E|N]; head_fin.
    - destruct (Sk_eq_dec s s') as [E|N]; head_fin.
    - destruct (Obj_eq_dec o o') as [E|N];
        [ destruct (Ty_eq_dec ty ty') as [E2|N2]; head_fin | head_fin ].
  Qed.

  Lemma heads_list_in_some (l : list tm) (g : hd) :
    In g (heads_list l) -> exists a, In a l /\ In g (heads_t a).
  Proof.
    induction l as [|x l IH]; cbn [heads_list]; intro H.
    - contradiction.
    - apply in_app_or in H. destruct H as [H|H].
      + exists x. split; [left; reflexivity | exact H].
      + destruct (IH H) as [a [Ha Hg]]. exists a. split; [right; exact Ha | exact Hg].
  Qed.

  Lemma heads_in_list (l : list tm) (u : tm) (g : hd) :
    In u l -> In g (heads_t u) -> In g (heads_list l).
  Proof.
    induction l as [|x l IH]; cbn [heads_list]; intros Hu Hg.
    - contradiction.
    - apply in_app_iff. destruct Hu as [Hu|Hu].
      + left. subst. exact Hg.
      + right. exact (IH Hu Hg).
  Qed.

  Lemma heads_list_mono (L args : list tm) :
    (forall u, In u L -> In u args) -> forall g, In g (heads_list L) -> In g (heads_list args).
  Proof.
    induction L as [|x L IH]; cbn [heads_list]; intros Hsub g Hg.
    - contradiction.
    - apply in_app_or in Hg. destruct Hg as [Hg|Hg].
      + apply (heads_in_list args x g (Hsub x (or_introl eq_refl)) Hg).
      + apply (IH (fun u Hu => Hsub u (or_intror Hu)) g Hg).
  Qed.

  Lemma heads_list_one (u : tm) : heads_list [u] = heads_t u.
  Proof. cbn [heads_list]. apply app_nil_r. Qed.

  Lemma term_head_in_heads (t : tm) (h : hd) :
    term_head t = Some h -> In h (heads_t t).
  Proof.
    destruct t; cbn [term_head heads_t]; intro H; try discriminate;
    injection H as <-; cbn; left; reflexivity.
  Qed.

  (* Size and heads. *)

  Lemma list_sum_cons_nat (x : nat) (l : list nat) :
    list_sum (x :: l) = x + list_sum l.
  Proof. reflexivity. Qed.

  Lemma sum_in_le (l : list tm) (u : tm) :
    In u l -> term_size u <= list_sum (map term_size l).
  Proof.
    induction l as [|a l IH]; intro H; [contradiction|].
    rewrite (map_cons term_size a l), list_sum_cons_nat.
    destruct H as [H|H].
    - subst. lia.
    - pose proof (IH H). lia.
  Qed.

  Lemma term_arg_lt (t u : tm) :
    In u (term_args t) -> term_size u < term_size t.
  Proof.
    destruct t; cbn [term_args term_size]; intro H.
    - contradiction.
    - pose proof (sum_in_le args u H). lia.
    - destruct H as [H|[]]; subst; lia.
    - destruct H as [H|[]]; subst; lia.
    - contradiction.
    - contradiction.
    - contradiction.
  Qed.

  Lemma term_ind_args (P : tm -> Prop) :
    (forall t, (forall u, In u (term_args t) -> P u) -> P t) -> forall t, P t.
  Proof.
    intro H.
    assert (forall n t, term_size t <= n -> P t) as Hn.
    { induction n as [|n IHn]; intros t Hs.
      - exfalso. destruct t; cbn [term_size] in Hs; lia.
      - apply H. intros u Hu. apply IHn.
        pose proof (term_arg_lt t u Hu). lia. }
    intro t. apply (Hn (term_size t)). lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Term equality is reflexive; contains agrees with heads.          *)
  (* ---------------------------------------------------------------- *)

  Lemma sym_self_gen (f : Sym) (args : list tm) :
    (forall u, In u args -> TEQ u u = true) -> TEQ (t_sym f args) (t_sym f args) = true.
  Proof.
    intro Hu. cbn [term_eqb].
    destruct (Sym_eq_dec f f) as [_|N]; [|exfalso; apply N; reflexivity].
    induction args as [|a l IH]; cbn.
    - reflexivity.
    - rewrite (Hu a (or_introl eq_refl)).
      exact (IH (fun u Hv => Hu u (or_intror Hv))).
  Qed.

  Lemma TEQ_self (t : tm) : TEQ t t = true.
  Proof.
    revert t. apply term_ind_args. intros t IH.
    destruct t as [x|f args|a arg|k arg|g|s|o ty]; cbn [term_args] in IH.
    - cbn [term_eqb]. rewrite (dec_true V_eq_dec). reflexivity.
    - apply sym_self_gen. intros u Hu. exact (IH u Hu).
    - cbn [term_eqb].
      destruct (Att_eq_dec a a) as [_|N]; [|exfalso; apply N; reflexivity].
      exact (IH arg (or_introl eq_refl)).
    - cbn [term_eqb].
      destruct (Fk_eq_dec k k) as [_|N]; [|exfalso; apply N; reflexivity].
      exact (IH arg (or_introl eq_refl)).
    - cbn [term_eqb]. rewrite (dec_true Gen_eq_dec). reflexivity.
    - cbn [term_eqb]. rewrite (dec_true Sk_eq_dec). reflexivity.
    - cbn [term_eqb].
      destruct (Ty_eq_dec ty ty) as [_|N]; [|exfalso; apply N; reflexivity].
      destruct (Obj_eq_dec o o) as [_|N2]; [reflexivity | exfalso; apply N2; reflexivity].
  Qed.

  Lemma STE_self (t : tm) : STE t t = true.
  Proof. unfold s_term_eqb. apply TEQ_self. Qed.

  Lemma existsb_TC_iff (h : hd) (args : list tm) :
    (forall u, In u args -> TC h u = true <-> In h (heads_t u)) ->
    existsb (TC h) args = true <-> In h (heads_list args).
  Proof.
    induction args as [|a l IH]; intro Hu.
    - cbn [existsb]. rewrite heads_list_nil. split; [discriminate | contradiction].
    - cbn [existsb]. rewrite heads_list_cons.
      rewrite Bool.orb_true_iff, in_app_iff.
      rewrite (Hu a (or_introl eq_refl)).
      rewrite (IH (fun u Hv => Hu u (or_intror Hv))).
      tauto.
  Qed.

  Lemma TC_iff (h : hd) (t : tm) : TC h t = true <-> In h (heads_t t).
  Proof.
    revert t. apply term_ind_args. intros t IH.
    destruct t as [x|f args|a arg|k arg|g|s|o ty]; cbn [term_args] in IH;
    cbn [term_contains heads_t].
    - split; [intro H; discriminate H | contradiction].
    - rewrite Bool.orb_true_iff, SHEQ_iff.
      rewrite (existsb_TC_iff h args (fun u Hu => IH u Hu)).
      cbn [In]. tauto.
    - specialize (IH arg (or_introl eq_refl)); simpl in IH.
      rewrite Bool.orb_true_iff, SHEQ_iff, IH. cbn [In]. tauto.
    - specialize (IH arg (or_introl eq_refl)); simpl in IH.
      rewrite Bool.orb_true_iff, SHEQ_iff, IH. cbn [In]. tauto.
    - rewrite SHEQ_iff. cbn [In]. tauto.
    - rewrite SHEQ_iff. cbn [In]. tauto.
    - rewrite SHEQ_iff. cbn [In]. tauto.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Substitution and replacement.                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma subst_lookup_in (x : V) (m : list (V * tm)) (u : tm) :
    subst_lookup V_eq_dec x m = Some u -> In (x, u) m.
  Proof.
    induction m as [|[y v] m IH]; cbn [subst_lookup]; [discriminate|].
    intro H. cbn [subst_lookup] in H. unfold s_var_eqb in H.
    destruct (V_eq_dec x y) as [E|E].
    - cbn in H. injection H as Hvu. subst v. left. rewrite E. reflexivity.
    - cbn in H. right. apply IH. exact H.
  Qed.

  Lemma simp_subst_heads (m : list (V * tm)) (t : tm) (g : hd) :
    In g (heads_t (simp_subst V_eq_dec m t)) ->
    In g (heads_t t) \/ In g (heads_list (map snd m)).
  Proof.
    revert g. revert t.
    apply (term_ind_args (fun t => forall g, In g (heads_t (simp_subst V_eq_dec m t)) ->
            In g (heads_t t) \/ In g (heads_list (map snd m)))).
    intros t IH g Hg.
    destruct t as [x|f args|a arg|k arg|gg|s|o ty]; cbn [simp_subst term_args] in *.
    - destruct (subst_lookup V_eq_dec x m) as [u|] eqn:Hl.
      + right. pose proof (subst_lookup_in x m u Hl) as Hin.
        apply (heads_in_list (map snd m) u g).
        * apply (in_map snd) in Hin. exact Hin.
        * exact Hg.
      + cbn in Hg. contradiction.
    - cbn [heads_t] in Hg |- *.
      destruct Hg as [Hg|Hg].
      + left. left. congruence.
      + assert (Hl : forall l, (forall u, In u l -> forall g', In g' (heads_t (simp_subst V_eq_dec m u)) ->
                       In g' (heads_t u) \/ In g' (heads_list (map snd m))) ->
                     forall g', In g' (heads_list (map (simp_subst V_eq_dec m) l)) ->
                     In g' (heads_list l) \/ In g' (heads_list (map snd m))).
        { induction l as [|x l IHl]; intros Hu g' Hg'; cbn [map heads_list] in *.
          - contradiction.
          - apply in_app_or in Hg'. destruct Hg' as [H1|H1].
            + destruct (Hu x (or_introl eq_refl) g' H1) as [H2|H2].
              * left. apply in_app_iff. left. exact H2.
              * right. exact H2.
            + destruct (IHl (fun u Hv => Hu u (or_intror Hv)) g' H1) as [H2|H2].
              * left. apply in_app_iff. right. exact H2.
              * right. exact H2. }
        destruct (Hl args (fun u Hu => IH u Hu) g Hg) as [H2|H2].
        * left. right. exact H2.
        * right. exact H2.
    - cbn [heads_t] in Hg |- *.
      destruct Hg as [Hg|Hg].
      + left. left. congruence.
      + destruct (IH arg (or_introl eq_refl) g Hg) as [H2|H2].
        * left. right. exact H2.
        * right. exact H2.
    - cbn [heads_t] in Hg |- *.
      destruct Hg as [Hg|Hg].
      + left. left. congruence.
      + destruct (IH arg (or_introl eq_refl) g Hg) as [H2|H2].
        * left. right. exact H2.
        * right. exact H2.
    - left. exact Hg.
    - left. exact Hg.
    - left. exact Hg.
  Qed.

  Lemma bind_vars_args (vars : list V) (args : list tm) (m : list (V * tm)) :
    bind_vars vars args = Some m -> forall u, In u (map snd m) -> In u args.
  Proof.
    revert args m. induction vars as [|x vs IH]; intros args m H u Hu.
    - cbn [bind_vars] in H. injection H as <-. cbn in Hu. contradiction.
    - destruct args as [|a rest]; cbn [bind_vars] in H; [discriminate|].
      destruct (bind_vars vs rest) as [m'|] eqn:Hb; cbn in H; [|discriminate].
      injection H as <-. cbn [map snd] in Hu. destruct Hu as [Hu|Hu].
      + subst. left. reflexivity.
      + right. apply (IH rest m' Hb u Hu).
  Qed.

  Lemma replace_here_spec (vars : list V) (r : tm) (args : list tm) (h : hd) (t' : tm) :
    ~ In h (heads_t r) -> ~ In h (heads_list args) ->
    replace_here V_eq_dec vars r args = Some t' ->
    ~ In h (heads_t t') /\ (forall g, In g (heads_t t') -> In g (heads_t r) \/ In g (heads_list args)).
  Proof.
    intros Hr Ha H. unfold replace_here in H.
    destruct (bind_vars vars args) as [m|] eqn:Hb; cbn [option_map] in H; [|discriminate].
    injection H as <-.
    pose proof (bind_vars_args vars args m Hb) as Hm.
    split.
    - intro Hi. apply simp_subst_heads in Hi. destruct Hi as [Hi|Hi].
      + contradiction.
      + apply Ha. apply (heads_list_mono (map snd m) args). exact (fun u Hu => Hm u Hu). exact Hi.
    - intros g Hg. apply simp_subst_heads in Hg. destruct Hg as [Hg|Hg].
      + left. exact Hg.
      + right. apply (heads_list_mono (map snd m) args). exact (fun u Hu => Hm u Hu). exact Hg.
  Qed.

  (* replace_head: the removed head is gone, and only heads of the term or of r appear. *)

  Lemma leaf_spec (h g0 : hd) (vars : list V) (r t t' : tm)
    (Hr : ~ In h (heads_t r)) (Hl : heads_t t = [g0])
    (H : (if SHEQ g0 h then replace_here V_eq_dec vars r [] else Some t) = Some t') :
    ~ In h (heads_t t') /\ (forall g, In g (heads_t t') -> In g (heads_t t) \/ In g (heads_t r)).
  Proof.
    destruct (SHEQ g0 h) eqn:Hs.
    - apply SHEQ_iff in Hs. subst g0. simpl in H.
      assert (Hn : ~ In h (heads_list [])) by (intro H0; cbn in H0; contradiction).
      destruct (replace_here_spec vars r [] h t' Hr Hn H) as [R1 R2].
      split; [exact R1 |].
      intros g Hg. destruct (R2 g Hg) as [H1|H1].
      + right. exact H1.
      + cbn in H1. contradiction.
    - simpl in H. injection H as <-.
      split.
      + intro Hi. rewrite Hl in Hi. cbn in Hi. destruct Hi as [E|[]].
        assert (SHEQ g0 h = true) by (apply SHEQ_iff; exact E).
        congruence.
      + intros g Hg. left. exact Hg.
  Qed.


  (* ---------------------------------------------------------------- *)
  (* replace_head and the simplifier steps.                            *)
  (* ---------------------------------------------------------------- *)

  Lemma all_some_map_Forall2 {A B : Type} (f : A -> option B) (l : list A) (l' : list B) :
    all_some (map f l) = Some l' -> Forall2 (fun u u' => f u = Some u') l l'.
  Proof.
    revert l'. induction l as [|a l IH]; intros l' H; cbn [map all_some] in H.
    - injection H as <-. constructor.
    - destruct (f a) as [b|] eqn:Hf; [|discriminate].
      destruct (all_some (map f l)) as [l0|] eqn:Hl; cbn in H; [|discriminate].
      injection H as <-. constructor; [exact Hf | apply IH; reflexivity].
  Qed.

  Lemma Forall2_weaken {A B : Type} (R S : A -> B -> Prop) (l : list A) (l' : list B) :
    Forall2 R l l' -> (forall u u', In u l -> R u u' -> S u u') -> Forall2 S l l'.
  Proof.
    intro F. induction F as [|x y l l' Hxy F IH]; intro Hw; constructor.
    - apply Hw; [left; reflexivity | exact Hxy].
    - apply IH. intros u u' Hu Hr. apply Hw; [right; exact Hu | exact Hr].
  Qed.

  Lemma Forall2_in_right {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) (y : B) :
    Forall2 R l l' -> In y l' -> exists x, In x l /\ R x y.
  Proof.
    intro F. induction F as [|x y' l l' Hxy F IH]; intro Hy; [contradiction|].
    destruct Hy as [Hy|Hy].
    - subst. exists x. split; [left; reflexivity | exact Hxy].
    - destruct (IH Hy) as [x0 [H1 H2]]. exists x0. split; [right; exact H1 | exact H2].
  Qed.

  Definition RS (h : hd) (r : tm) (t t' : tm) : Prop :=
    ~ In h (heads_t t') /\ (forall g, In g (heads_t t') -> In g (heads_t t) \/ In g (heads_t r)).

  Lemma RS_list (h : hd) (r : tm) (l l' : list tm) :
    Forall2 (RS h r) l l' ->
    ~ In h (heads_list l') /\
    (forall g, In g (heads_list l') -> In g (heads_list l) \/ In g (heads_t r)).
  Proof.
    intro H. induction H as [|x y l l' Hxy Hl IH].
    - split; [intro H0; cbn in H0; contradiction | intros g Hg; cbn in Hg; contradiction].
    - destruct Hxy as [A B]. destruct IH as [C D].
      split.
      + rewrite heads_list_cons, in_app_iff. tauto.
      + intros g Hg. rewrite heads_list_cons, in_app_iff in Hg.
        rewrite heads_list_cons, in_app_iff.
        destruct Hg as [Hg|Hg]; [destruct (B g Hg) | destruct (D g Hg)]; tauto.
  Qed.

  Lemma node_case (h : hd) (vars : list V) (r : tm) (Hr : ~ In h (heads_t r))
    (hh : hd) (t built t' : tm) (args args' : list tm) :
    heads_t t = hh :: heads_list args ->
    heads_t built = hh :: heads_list args' ->
    Forall2 (RS h r) args args' ->
    (if SHEQ hh h then replace_here V_eq_dec vars r args' else Some built) = Some t' ->
    RS h r t t'.
  Proof.
    intros Ht Hb F H. destruct (RS_list h r _ _ F) as [N1 N2].
    destruct (SHEQ hh h) eqn:Hs.
    - apply SHEQ_iff in Hs. subst hh.
      destruct (replace_here_spec vars r args' h t' Hr N1 H) as [R1 R2].
      split; [exact R1|]. intros g Hg. destruct (R2 g Hg) as [X|X].
      + right. exact X.
      + destruct (N2 g X) as [Y|Y]; [left; rewrite Ht; right; exact Y | right; exact Y].
    - injection H as <-. split.
      + rewrite Hb. intros [E|E].
        * assert (SHEQ hh h = true) by (apply SHEQ_iff; exact E). congruence.
        * exact (N1 E).
      + intros g Hg. rewrite Hb in Hg. destruct Hg as [E|Hg].
        * left. rewrite Ht. left. exact E.
        * destruct (N2 g Hg) as [Y|Y]; [left; rewrite Ht; right; exact Y | right; exact Y].
  Qed.

  Lemma replace_head_spec (h : hd) (vars : list V) (r : tm) (Hr : ~ In h (heads_t r)) (t t' : tm) :
    REPL h vars r t = Some t' -> RS h r t t'.
  Proof.
    revert t t'.
    refine (term_ind_args (fun t => forall t', REPL h vars r t = Some t' -> RS h r t t') _).
    intros t IH t' H.
    destruct t as [x|f args|a arg|k arg|g|s|o ty]; cbn [term_args] in IH; cbn [replace_head] in H.
    - injection H as <-. split; [intro H0; cbn in H0; contradiction | intros g Hg; left; exact Hg].
    - destruct (all_some (map (REPL h vars r) args)) as [args'|] eqn:Ha; [|discriminate].
      pose proof (all_some_map_Forall2 _ _ _ Ha) as F2.
      assert (F2' : Forall2 (RS h r) args args').
      { apply (Forall2_weaken _ _ _ _ F2). intros u u' Hu Hu'. exact (IH u Hu u' Hu'). }
      exact (node_case h vars r Hr (h_sym f) (t_sym f args) (t_sym f args') t' args args'
               (heads_t_sym f args) (heads_t_sym f args') F2' H).
    - destruct (REPL h vars r arg) as [arg'|] eqn:Ha; [|discriminate].
      assert (F2' : Forall2 (RS h r) [arg] [arg']).
      { constructor; [exact (IH arg (or_introl eq_refl) arg' Ha) | constructor]. }
      refine (node_case h vars r Hr (h_att a) _ (t_att a arg') t' [arg] [arg'] _ _ F2' H).
      + cbn [heads_t]. rewrite heads_list_one. reflexivity.
      + cbn [heads_t]. rewrite heads_list_one. reflexivity.
    - destruct (REPL h vars r arg) as [arg'|] eqn:Ha; [|discriminate].
      assert (F2' : Forall2 (RS h r) [arg] [arg']).
      { constructor; [exact (IH arg (or_introl eq_refl) arg' Ha) | constructor]. }
      refine (node_case h vars r Hr (h_fk k) _ (t_fk k arg') t' [arg] [arg'] _ _ F2' H).
      + cbn [heads_t]. rewrite heads_list_one. reflexivity.
      + cbn [heads_t]. rewrite heads_list_one. reflexivity.
    - exact (leaf_spec h (h_gen g) vars r (t_gen g) t' Hr eq_refl H).
    - exact (leaf_spec h (h_sk s) vars r (t_sk s) t' Hr eq_refl H).
    - exact (leaf_spec h (h_obj o ty) vars r (t_obj o ty) t' Hr eq_refl H).
  Qed.

  Lemma rewrite_eq_spec (h : hd) (vars : list V) (r : tm) (Hr : ~ In h (heads_t r)) (e e' : ceq) :
    REWR h vars r e = Some e' ->
    ~ In h (sides_one e') /\
    (forall g, In g (sides_one e') -> In g (sides_one e) \/ In g (heads_t r)).
  Proof.
    unfold rewrite_eq.
    destruct (REPL h vars r (ceq_lhs e)) as [l|] eqn:H1; [|discriminate].
    destruct (REPL h vars r (ceq_rhs e)) as [rr|] eqn:H2; [|discriminate].
    intro H. injection H as <-.
    destruct (replace_head_spec h vars r Hr _ _ H1) as [A1 B1].
    destruct (replace_head_spec h vars r Hr _ _ H2) as [A2 B2].
    unfold sides_one; cbn [ceq_lhs ceq_rhs].
    split.
    - rewrite in_app_iff. tauto.
    - intros g Hg. rewrite in_app_iff in Hg. rewrite !in_app_iff.
      destruct Hg as [Hg|Hg]; [destruct (B1 g Hg) | destruct (B2 g Hg)]; tauto.
  Qed.

  Lemma defn_of_spec (c : dp_ctx V Ty En) (lhs rhs : tm) (h : hd) (vars : list V) :
    DEFN c lhs rhs = Some (h, vars) ->
    term_head lhs = Some h /\ ~ In h (heads_t rhs) /\ (forall o ty, h <> h_obj o ty).
  Proof.
    unfold defn_of.
    destruct (term_head lhs) as [hh|] eqn:Hh; [|discriminate].
    destruct hh as [f|k|a|g|s|o ty]; try (intro H; discriminate H);
    intro H;
    destruct (get_var_args_unique V_eq_dec lhs) as [vs|]; try discriminate H;
    destruct (same_var_set V_eq_dec vs (ctx_keys c)); try discriminate H;
    lazymatch type of H with context [term_contains _ _ _ _ _ _ _ ?x _] =>
      destruct (TC x rhs) eqn:Hc; try discriminate H end;
    injection H as <- <-;
    (split; [reflexivity | split; [intro Hi; apply TC_iff in Hi; congruence | intros o ty E; discriminate E]]).
  Qed.

  Lemma col_remove_ok (h : hd) (C : col) :
    (forall o ty, h <> h_obj o ty) ->
    exists C1, COLREM h C = Some C1 /\ col_eqs C1 = col_eqs C.
  Proof.
    intro Hno. destruct h as [f|k|a|g|s|o ty]; try (eexists; split; reflexivity).
    exfalso. apply (Hno o ty). reflexivity.
  Qed.

  Lemma dedupe_in (e : ceq) (l seen : list ceq) :
    In e (dedupe_from V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec seen l) -> In e l.
  Proof.
    revert seen. induction l as [|e0 l IH]; intros seen H; cbn [dedupe_from] in H; [contradiction|].
    destruct (existsb _ seen) in H.
    - right. exact (IH _ H).
    - destruct H as [H|H]; [left; exact H | right; exact (IH _ H)].
  Qed.

  Lemma sides_of_in (g : hd) (es : list ceq) :
    In g (sides_of es) <-> exists e, In e es /\ In g (sides_one e).
  Proof. unfold sides_of. apply in_flat_map. Qed.

  Definition step_ok (C C' : col) (d : simp_defn V Ty Sym Fk Att Gen Sk Obj) : Prop :=
    In (sd_head d) (sides C) /\ ~ In (sd_head d) (sides C') /\
    (forall g, In g (sides C') -> In g (sides C)).

  Definition step_res (C : col) (r : simp_result (col * simp_defn V Ty Sym Fk Att Gen Sk Obj)) : Prop :=
    r = simp_failed se_missing_arg \/
    exists C' d, r = simp_ok (C', d) /\ step_ok C C' d.

  Lemma simplify2_spec (C : col) (c : dp_ctx V Ty En) (lhs rhs : tm) r :
    (forall g, In g (heads_t lhs) -> In g (sides C)) ->
    (forall g, In g (heads_t rhs) -> In g (sides C)) ->
    SIMP2 C c lhs rhs = Some r -> step_res C r.
  Proof.
    intros Hl Hr. unfold simplify2.
    destruct (DEFN c lhs rhs) as [[h vars]|] eqn:Hd; [|discriminate].
    intro H. injection H as <-.
    destruct (defn_of_spec c lhs rhs h vars Hd) as [Hh [Hn Hno]].
    destruct (col_remove_ok h C Hno) as [C1 [HC1 Heq]].
    rewrite HC1.
    destruct (all_some (map (REWR h vars rhs) (col_eqs C1))) as [es|] eqn:Ha.
    - right. exists (with_eqs C1 (DDE es)), (mk_simp_defn h vars rhs).
      split; [reflexivity|].
      pose proof (all_some_map_Forall2 _ _ _ Ha) as F2.
      assert (Key : forall e, In e (DDE es) ->
                exists e0, In e0 (col_eqs C) /\ REWR h vars rhs e0 = Some e).
      { intros e He. apply dedupe_in in He.
        destruct (Forall2_in_right _ _ _ _ F2 He) as [e0 [H1 H2]].
        exists e0. rewrite Heq in H1. split; assumption. }
      unfold step_ok. cbn [sd_head].
      split; [|split].
      + apply (Hl). apply term_head_in_heads. exact Hh.
      + unfold sides; cbn [col_eqs with_eqs]. unfold sides_of.
        rewrite in_flat_map. intros [e [He Hi]].
        destruct (Key e He) as [e0 [_ Hre]].
        exact (proj1 (rewrite_eq_spec h vars rhs Hn e0 e Hre) Hi).
      + intros g Hg. unfold sides in Hg; cbn [col_eqs with_eqs] in Hg.
        apply sides_of_in in Hg. destruct Hg as [e [He Hi]].
        destruct (Key e He) as [e0 [Hin Hre]].
        destruct (proj2 (rewrite_eq_spec h vars rhs Hn e0 e Hre) g Hi) as [X|X].
        * unfold sides. apply sides_of_in. exists e0. split; assumption.
        * apply Hr. exact X.
    - left. reflexivity.
  Qed.

  Lemma simplify1_in_spec (C : col) (es : list ceq) r :
    (forall e, In e es -> forall g, In g (sides_one e) -> In g (sides C)) ->
    SIMP1IN C es = Some r -> step_res C r.
  Proof.
    induction es as [|e es IH]; intros Hs H; cbn [simplify1_in] in H; [discriminate|].
    assert (HL : forall g, In g (heads_t (ceq_lhs e)) -> In g (sides C)).
    { intros g Hg. apply (Hs e (or_introl eq_refl)). unfold sides_one. apply in_app_iff. left. exact Hg. }
    assert (HR : forall g, In g (heads_t (ceq_rhs e)) -> In g (sides C)).
    { intros g Hg. apply (Hs e (or_introl eq_refl)). unfold sides_one. apply in_app_iff. right. exact Hg. }
    destruct (SIMP2 C (ceq_ctx e) (ceq_lhs e) (ceq_rhs e)) as [r1|] eqn:E1.
    - injection H as <-. exact (simplify2_spec _ _ _ _ _ HL HR E1).
    - destruct (SIMP2 C (ceq_ctx e) (ceq_rhs e) (ceq_lhs e)) as [r2|] eqn:E2.
      + injection H as <-. exact (simplify2_spec _ _ _ _ _ HR HL E2).
      + exact (IH (fun e0 He0 => Hs e0 (or_intror He0)) H).
  Qed.

  Lemma simplify1_spec (C : col) r : SIMP1 C = Some r -> step_res C r.
  Proof.
    unfold simplify1. apply simplify1_in_spec.
    intros e He g Hg. unfold sides. apply sides_of_in. exists e. split; assumption.
  Qed.

  Lemma simplify2_None (C : col) (c : dp_ctx V Ty En) (lhs rhs : tm) :
    SIMP2 C c lhs rhs = None <-> DEFN c lhs rhs = None.
  Proof.
    unfold simplify2. destruct (DEFN c lhs rhs) as [[h vars]|]; split; intro H;
      first [discriminate H | reflexivity].
  Qed.

  Lemma simplify1_in_None_iff (C : col) (es : list ceq) :
    SIMP1IN C es = None <->
    forall e, In e es -> DEFN (ceq_ctx e) (ceq_lhs e) (ceq_rhs e) = None /\
                         DEFN (ceq_ctx e) (ceq_rhs e) (ceq_lhs e) = None.
  Proof.
    induction es as [|e es IH]; cbn [simplify1_in].
    - split; [intros _ e0 [] | intros _; reflexivity].
    - split.
      + intro H.
        destruct (SIMP2 C (ceq_ctx e) (ceq_lhs e) (ceq_rhs e)) as [r|] eqn:E1; [discriminate|].
        destruct (SIMP2 C (ceq_ctx e) (ceq_rhs e) (ceq_lhs e)) as [r2|] eqn:E2; [discriminate|].
        intros e0 [<-|Hin].
        * split; [exact (proj1 (simplify2_None C _ _ _) E1) | exact (proj1 (simplify2_None C _ _ _) E2)].
        * exact (proj1 IH H e0 Hin).
      + intro H. destruct (H e (or_introl eq_refl)) as [D1 D2].
        rewrite (proj2 (simplify2_None C _ _ _) D1), (proj2 (simplify2_None C _ _ _) D2).
        apply IH. intros e0 Hin. apply H. right. exact Hin.
  Qed.

  (* The loop. *)

  Lemma loop_ok (n : nat) : forall (C : col) defs C' defs',
    SLOOP n C defs = simp_ok (C', defs') ->
    SIMP1 C' = None /\
    ((forall d, In d defs -> ~ In (sd_head d) (sides C)) ->
     forall d, In d defs' -> ~ In (sd_head d) (sides C')).
  Proof.
    induction n as [|n IH]; intros C defs C' defs' H; cbn [simplify_loop] in H; [discriminate|].
    destruct (SIMP1 C) as [[[C1 d]|e1]|] eqn:E; [|discriminate|].
    - destruct (IH _ _ _ _ H) as [I1 I2].
      destruct (simplify1_spec C _ E) as [F|[C2 [d2 [Hr Hok]]]]; [discriminate|].
      injection Hr as <- <-. destruct Hok as [_ [Hn Hsub]].
      split; [exact I1|]. intros Hd. apply I2. intros d0 Hd0.
      apply in_app_or in Hd0. destruct Hd0 as [Hd0|[Hd0|[]]].
      + intro Hi. exact (Hd d0 Hd0 (Hsub _ Hi)).
      + subst d0. exact Hn.
    - injection H as <- <-. split; [exact E | intro Hd; exact Hd].
  Qed.

  Lemma loop_fail (n : nat) : forall (C : col) defs e,
    SLOOP n C defs = simp_failed e -> e = se_out_of_steps \/ e = se_missing_arg.
  Proof.
    induction n as [|n IH]; intros C defs e H; cbn [simplify_loop] in H.
    - injection H as <-. left. reflexivity.
    - destruct (SIMP1 C) as [[[C1 d]|e1]|] eqn:E; [|  |discriminate].
      + exact (IH _ _ _ H).
      + injection H as <-. destruct (simplify1_spec C _ E) as [F|[C2 [d2 [Hr _]]]].
        * injection F as ->. right. reflexivity.
        * discriminate.
  Qed.

  Lemma filter_len_le (h : hd) (L : list hd) :
    List.length (filter (fun g => negb (SHEQ g h)) L) <= List.length L.
  Proof.
    induction L as [|a L IH]; cbn [filter List.length]; [lia|].
    destruct (negb (SHEQ a h)); cbn [List.length]; lia.
  Qed.

  Lemma filter_len_lt (h : hd) (L : list hd) :
    In h L -> List.length (filter (fun g => negb (SHEQ g h)) L) < List.length L.
  Proof.
    induction L as [|a L IH]; intro Hi; [contradiction|].
    cbn [filter List.length].
    destruct (SHEQ a h) eqn:Hs; cbn [negb].
    - pose proof (filter_len_le h L). lia.
    - destruct Hi as [E|Hi].
      + apply SHEQ_iff in E. exfalso. congruence.
      + cbn [List.length]. pose proof (IH Hi). lia.
  Qed.

  Lemma loop_fuel (n : nat) : forall (C : col) defs (L : list hd),
    (forall g, In g (sides C) -> In g L) -> List.length L < n ->
    SLOOP n C defs <> simp_failed se_out_of_steps.
  Proof.
    induction n as [|n IH]; intros C defs L Hc Hl; [lia|].
    cbn [simplify_loop].
    destruct (SIMP1 C) as [[[C1 d]|e1]|] eqn:E; [| |discriminate].
    - destruct (simplify1_spec C _ E) as [F|[C2 [d2 [Hr Hok]]]]; [discriminate|].
      injection Hr as <- <-. destruct Hok as [Hin [Hn Hsub]].
      apply (IH C1 (defs ++ [d]) (filter (fun g => negb (SHEQ g (sd_head d))) L)).
      + intros g Hg. apply filter_In. split.
        * apply Hc. apply Hsub. exact Hg.
        * destruct (SHEQ g (sd_head d)) eqn:Hs; [|reflexivity].
          apply SHEQ_iff in Hs. subst. exfalso. exact (Hn Hg).
      + pose proof (filter_len_lt (sd_head d) L (Hc _ Hin)). lia.
    - destruct (simplify1_spec C _ E) as [F|[C2 [d2 [Hr _]]]]; [|discriminate].
      injection F as ->. intro H0. discriminate H0.
  Qed.

  Lemma length_heads_t_le (t : tm) : List.length (heads_t t) <= term_size t.
  Proof.
    revert t. apply term_ind_args. intros t IH.
    destruct t as [x|f args|a arg|k arg|g|s|o ty]; cbn [term_args] in IH; cbn [term_size].
    - cbn. lia.
    - rewrite heads_t_sym. cbn [List.length].
      assert (Hl : forall l : list tm, (forall u, In u l -> List.length (heads_t u) <= term_size u) ->
                List.length (heads_list l) <= list_sum (map term_size l)).
      { induction l as [|x l IHl]; intro Hu.
        - cbn. lia.
        - rewrite heads_list_cons, length_app, map_cons, list_sum_cons_nat.
          pose proof (Hu x (or_introl eq_refl)).
          pose proof (IHl (fun u Hv => Hu u (or_intror Hv))). lia. }
      pose proof (Hl args IH). lia.
    - cbn [heads_t List.length]. pose proof (IH arg (or_introl eq_refl)). lia.
    - cbn [heads_t List.length]. pose proof (IH arg (or_introl eq_refl)). lia.
    - cbn. lia.
    - cbn. lia.
    - cbn. lia.
  Qed.

  Lemma length_sides_of_le (es : list ceq) :
    List.length (sides_of es) <=
    list_sum (map (fun e => term_size (ceq_lhs e) + term_size (ceq_rhs e)) es).
  Proof.
    induction es as [|e es IH].
    - cbn. lia.
    - unfold sides_of in *. cbn [flat_map]. rewrite length_app, map_cons, list_sum_cons_nat.
      assert (Hso : sides_one e = heads_t (ceq_lhs e) ++ heads_t (ceq_rhs e)) by reflexivity.
      rewrite Hso, length_app.
      pose proof (length_heads_t_le (ceq_lhs e)). pose proof (length_heads_t_le (ceq_rhs e)). lia.
  Qed.

  Lemma simplify_ok_form (C : col) (o : simp_out V Ty En Sym Fk Att Gen Sk Obj) :
    SIMP C = simp_ok o ->
    exists C' defs, SLOOP (simplify_fuel C) C [] = simp_ok (C', defs) /\
      o = mk_simp_out
            (with_eqs C' (filter (fun e => negb (STE (ceq_lhs e) (ceq_rhs e))) (col_eqs C')))
            defs.
  Proof.
    unfold simplify.
    destruct (SLOOP (simplify_fuel C) C []) as [[C' defs]|e] eqn:E; [|discriminate].
    intro H. injection H as <-. eexists _, _. split; [reflexivity | reflexivity].
  Qed.

  Lemma simplify_enough_steps_L (C : col) : SIMP C <> simp_failed se_out_of_steps.
  Proof.
    unfold simplify.
    destruct (SLOOP (simplify_fuel C) C []) as [[C' defs]|e] eqn:E.
    - intro H. discriminate H.
    - intro H. injection H as ->.
      refine (loop_fuel (simplify_fuel C) C [] (sides C) (fun g Hg => Hg) _ E).
      unfold simplify_fuel, sides.
      pose proof (length_sides_of_le (col_eqs C)). lia.
  Qed.

  Lemma simplify_never_removes_value_L (C : col) : SIMP C <> simp_failed se_remove_value.
  Proof.
    unfold simplify.
    destruct (SLOOP (simplify_fuel C) C []) as [[C' defs]|e] eqn:E.
    - intro H. discriminate H.
    - intro H. injection H as ->.
      destruct (loop_fail _ _ _ _ E) as [X|X]; discriminate X.
  Qed.

  Lemma simplify_no_eqs_L (C : col) : col_eqs C = [] -> SIMP C = simp_ok (mk_simp_out C []).
  Proof.
    intro H. unfold simplify, simplify_fuel. rewrite H. cbn.
    unfold simplify1. rewrite H. cbn.
    destruct C; cbn in H; subst; reflexivity.
  Qed.

  Lemma simplify_no_trivial_eqs_L (C : col) (o : simp_out V Ty En Sym Fk Att Gen Sk Obj) (e : ceq) :
    SIMP C = simp_ok o -> In e (col_eqs (so_collage o)) -> ceq_lhs e <> ceq_rhs e.
  Proof.
    intros H Hin Heq. destruct (simplify_ok_form C o H) as [C' [defs [_ ->]]].
    cbn [so_collage col_eqs with_eqs] in Hin.
    apply filter_In in Hin. destruct Hin as [_ Hf]. rewrite Heq, STE_self in Hf. discriminate Hf.
  Qed.

  Lemma simplify_done_L (C : col) (o : simp_out V Ty En Sym Fk Att Gen Sk Obj) :
    SIMP C = simp_ok o -> SIMP1 (so_collage o) = None.
  Proof.
    intro H. destruct (simplify_ok_form C o H) as [C' [defs [E ->]]].
    destruct (loop_ok _ _ _ _ _ E) as [I1 _].
    cbn [so_collage]. unfold simplify1 at 1. cbn [col_eqs with_eqs].
    apply simplify1_in_None_iff. intros e He. apply filter_In in He. destruct He as [He _].
    unfold simplify1 in I1. exact (proj1 (simplify1_in_None_iff C' _) I1 e He).
  Qed.

  Lemma simplify_removed_heads_gone_L (C : col) (o : simp_out V Ty En Sym Fk Att Gen Sk Obj)
    (d : simp_defn V Ty Sym Fk Att Gen Sk Obj) (e : ceq) :
    SIMP C = simp_ok o -> In d (so_defs o) -> In e (col_eqs (so_collage o)) ->
    TC (sd_head d) (ceq_lhs e) = false /\ TC (sd_head d) (ceq_rhs e) = false.
  Proof.
    intros H Hd He. destruct (simplify_ok_form C o H) as [C' [defs [E ->]]].
    destruct (loop_ok _ _ _ _ _ E) as [_ I2].
    cbn [so_collage so_defs col_eqs with_eqs] in *.
    apply filter_In in He. destruct He as [He _].
    assert (Hn : ~ In (sd_head d) (sides C')) by exact (I2 (fun d0 H0 => match H0 with end) d Hd).
    assert (Hs : forall g, In g (sides_one e) -> In g (sides C')).
    { intros g Hg. unfold sides. apply sides_of_in. exists e. split; assumption. }
    unfold sides_one in Hs.
    split; (destruct (TC _ _) eqn:Ht; [exfalso; apply TC_iff in Ht; apply Hn, Hs, in_app_iff; tauto | reflexivity]).
  Qed.

End Helpers.

Definition simplify_enough_steps_proof : simplify_enough_steps :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C =>
    simplify_enough_steps_L Vd Td Sd Fd Ad Gd Skd Od Ed C.

Definition simplify_never_removes_value_proof : simplify_never_removes_value :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C =>
    simplify_never_removes_value_L Vd Td Sd Fd Ad Gd Skd Od Ed C.

Definition simplify_no_eqs_proof : simplify_no_eqs :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C =>
    simplify_no_eqs_L Vd Td Sd Fd Ad Gd Skd Od Ed C.

Definition simplify_no_trivial_eqs_proof : simplify_no_trivial_eqs :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C o e =>
    simplify_no_trivial_eqs_L Vd Td Sd Fd Ad Gd Skd Od Ed C o e.

Definition simplify_done_proof : simplify_done :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C o =>
    simplify_done_L Vd Td Sd Fd Ad Gd Skd Od Ed C o.

Definition simplify_removed_heads_gone_proof : simplify_removed_heads_gone :=
  fun V Ty En Sym Fk Att Gen Sk Obj Vd Td Sd Fd Ad Gd Skd Od Ed C o d e =>
    simplify_removed_heads_gone_L Vd Td Sd Fd Ad Gd Skd Od Ed C o d e.
