(* Proofs for piece base-talg-simplify. Statements: Spec/base_talg_simplify.v
  . For each proposition <thm> of the spec, a term <thm>_proof: <thm>.
   Helper lemmas are above the proofs; nothing is assumed.

   Plan.
   - Each round that defines something removes a present generator, so the
     generator list gets shorter; fuel one more than its length is enough.
   - Invariant over the rounds (good): the generators of the input are
     exactly those that remain plus those defined; no defined generator
     remains; no defined generator occurs in any definition. Kept equations
     are rewritten by the definitions, so no defined generator occurs there.
   - Orders: an accepted order is a permutation of 0..n-1 (NoDup and
     pigeonhole), and picking along permuted positions permutes the result. *)

From Stdlib Require Import List Bool PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify.
From CqlCoq Require Import Proofs.base_term.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section TsProofs.

  Variables V Ty Sym Sk Att Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att Obj).
  Local Abbreviation sub := (ts_subst V Ty Sym Sk Att Obj).
  Local Abbreviation geqb := (ts_gen_eqb Att_eq_dec Sk_eq_dec).
  Local Abbreviation occ := (ts_occurs Att_eq_dec Sk_eq_dec).
  Local Abbreviation simp := (ts_simpl Att_eq_dec Sk_eq_dec).
  Local Abbreviation repl := (ts_replace Att_eq_dec Sk_eq_dec).
  Local Abbreviation comp := (ts_compose Att_eq_dec Sk_eq_dec).
  Local Abbreviation rem := (ts_remove Att_eq_dec Sk_eq_dec).
  Local Abbreviation mem := (ts_mem Att_eq_dec Sk_eq_dec).
  Local Abbreviation look := (ts_lookup Att_eq_dec Sk_eq_dec).
  Local Abbreviation def1 := (ts_define Att_eq_dec Sk_eq_dec).
  Local Abbreviation defall := (ts_define_all Att_eq_dec Sk_eq_dec).
  Local Abbreviation rw1 := (ts_rewrite V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation rwall := (ts_rewrite_all V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation add := (ts_add V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation round := (ts_round V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation rounds := (ts_rounds V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).

  (* Induction on talg terms (no attributes, foreign keys or generators). *)
  Lemma tsp_ttm_ind (P : ttm -> Prop) :
    (forall x, P (t_var x)) ->
    (forall f args, Forall P args -> P (t_sym f args)) ->
    (forall y, P (t_sk y)) ->
    (forall o ty, P (t_obj o ty)) ->
    forall t, P t.
  Proof.
    intros Hv Hs Hk Ho.
    apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set tgen Obj P);
      auto; intros [].
  Qed.

  Lemma tsp_geqb_true (x y : tgen) : geqb x y = true <-> x = y.
  Proof.
    unfold ts_gen_eqb.
    destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec x y); split; intro H;
      congruence.
  Qed.

  Lemma tsp_geqb_refl (x : tgen) : geqb x x = true.
  Proof. apply tsp_geqb_true; reflexivity. Qed.

  Lemma tsp_mem_iff (y : tgen) (sks : list (tgen * Ty)) :
    mem y sks = true <-> In y (map fst sks).
  Proof.
    unfold ts_mem. rewrite existsb_exists. split.
    - intros [p [Hp He]]. apply tsp_geqb_true in He. subst y.
      apply in_map. exact Hp.
    - intro Hin. apply in_map_iff in Hin. destruct Hin as [p [Hp Hin]].
      exists p. split; [exact Hin|]. apply tsp_geqb_true. symmetry. exact Hp.
  Qed.

  Lemma tsp_remove_keys (y0 y : tgen) (sks : list (tgen * Ty)) :
    In y (map fst (rem y0 sks)) <-> In y (map fst sks) /\ y <> y0.
  Proof.
    unfold ts_remove. split.
    - intro H. apply in_map_iff in H. destruct H as [p [Hp Hin]].
      apply filter_In in Hin. destruct Hin as [Hin Hf].
      split.
      + subst y. apply in_map. exact Hin.
      + intro Heq. subst. rewrite tsp_geqb_refl in Hf. discriminate.
    - intros [H Hne]. apply in_map_iff in H. destruct H as [p [Hp Hin]].
      apply in_map_iff. exists p. split; [exact Hp|].
      apply filter_In. split; [exact Hin|].
      destruct (geqb y0 (fst p)) eqn:E; [|reflexivity].
      apply tsp_geqb_true in E. subst. exfalso. apply Hne. reflexivity.
  Qed.

  Lemma tsp_filter_len {A : Type} (f : A -> bool) (l : list A) :
    length (filter f l) <= length l.
  Proof.
    induction l as [|a l IH]; cbn [filter length]; [lia|].
    destruct (f a); cbn [length]; lia.
  Qed.

  Lemma tsp_remove_len (y : tgen) (sks : list (tgen * Ty)) :
    In y (map fst sks) -> length (rem y sks) < length sks.
  Proof.
    unfold ts_remove.
    induction sks as [|p sks IH]; cbn [map In]; [intros []|].
    intros Hin. cbn [filter length].
    destruct (geqb y (fst p)) eqn:E; cbn [negb length].
    - pose proof (tsp_filter_len (fun p0 => negb (geqb y (fst p0))) sks). lia.
    - destruct Hin as [Hp|Hin].
      + subst y. rewrite tsp_geqb_refl in E. discriminate.
      + specialize (IH Hin). lia.
  Qed.

  Lemma tsp_lookup_some (s : sub) (y : tgen) (t : ttm) :
    look s y = Some t -> In (y, t) s.
  Proof.
    induction s as [|[z u] s IH]; cbn [ts_lookup]; [discriminate|].
    destruct (geqb y z) eqn:E.
    - intro H. injection H as <-. apply tsp_geqb_true in E. subst. left. reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma tsp_lookup_none (s : sub) (y : tgen) :
    look s y = None -> ~ In y (map fst s).
  Proof.
    induction s as [|[z u] s IH]; cbn [ts_lookup map fst In]; [auto|].
    destruct (geqb y z) eqn:E; [discriminate|].
    intros H [Hz|Hin].
    - subst z. rewrite tsp_geqb_refl in E. discriminate.
    - exact (IH H Hin).
  Qed.

  Lemma tsp_lookup_ne_iff (s : sub) (y : tgen) :
    look s y <> None <-> In y (map fst s).
  Proof.
    split.
    - intro H. destruct (look s y) eqn:E; [|contradiction].
      apply tsp_lookup_some in E. apply (in_map fst) in E. exact E.
    - intros Hin Hn. exact (tsp_lookup_none s y Hn Hin).
  Qed.

  Lemma tsp_compose_keys (s : sub) (y : tgen) (r : ttm) :
    map fst (comp s y r) = map fst s ++ [y].
  Proof.
    unfold ts_compose. rewrite map_app, map_map. reflexivity.
  Qed.

  Lemma tsp_compose_in (s : sub) (y : tgen) (r : ttm) (z : tgen) (u : ttm) :
    In (z, u) (comp s y r) ->
    (exists u0, In (z, u0) s /\ u = repl y r u0) \/ (z = y /\ u = r).
  Proof.
    unfold ts_compose. intro H. apply in_app_or in H.
    destruct H as [H|[H|[]]].
    - left. apply in_map_iff in H. destruct H as [[z0 u0] [Heq Hin]].
      cbn [fst snd] in Heq. injection Heq as Hz Hu. subst. exists u0. split; auto.
    - right. injection H as -> ->. split; reflexivity.
  Qed.

  (* After applying the definitions, no defined generator is left, as long
     as no definition holds a defined generator. *)
  Lemma tsp_simpl_clean (s : sub) (y : tgen) (t : ttm) :
    (forall z u, In (z, u) s -> occ y u = false) ->
    In y (map fst s) ->
    occ y (simp s t) = false.
  Proof.
    intros Hb Hy. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind.
    - reflexivity.
    - cbn [ts_simpl ts_occurs].
      destruct (existsb (occ y) (map (simp s) args)) eqn:E; [|reflexivity].
      apply existsb_exists in E. destruct E as [a [Ha Hoc]].
      apply in_map_iff in Ha. destruct Ha as [a0 [<- Ha0]].
      rewrite Forall_forall in IH. rewrite (IH a0 Ha0) in Hoc. discriminate.
    - cbn [ts_simpl].
      destruct (look s z) eqn:E.
      + apply tsp_lookup_some in E. exact (Hb _ _ E).
      + cbn [ts_occurs]. destruct (geqb z y) eqn:G; [|reflexivity].
        apply tsp_geqb_true in G. subst z.
        apply tsp_lookup_none in E. contradiction.
    - reflexivity.
  Qed.

  Lemma tsp_occurs_replace (y y0 : tgen) (r t : ttm) :
    occ y (repl y0 r t) = true ->
    occ y r = true \/ (occ y t = true /\ y <> y0).
  Proof.
    induction t as [x|f args IH|z|o ty] using tsp_ttm_ind.
    - cbn [ts_replace ts_occurs]. discriminate.
    - cbn [ts_replace ts_occurs]. intro E.
      apply existsb_exists in E. destruct E as [a [Ha Hoc]].
      apply in_map_iff in Ha. destruct Ha as [a0 [<- Ha0]].
      rewrite Forall_forall in IH. destruct (IH a0 Ha0 Hoc) as [H|[H Hne]].
      + left. exact H.
      + right. split; [|exact Hne]. apply existsb_exists. exists a0. split; assumption.
    - cbn [ts_replace].
      destruct (geqb z y0) eqn:G.
      + intro H. left. exact H.
      + cbn [ts_occurs]. intro H. right. split; [exact H|].
        apply tsp_geqb_true in H. subst z. intro Heq. subst y0.
        rewrite tsp_geqb_refl in G. discriminate.
    - cbn [ts_replace ts_occurs]. discriminate.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* One equation.                                                     *)
  (* ---------------------------------------------------------------- *)

  Lemma tsp_define_char (st : list (tgen * Ty) * sub) (e : ttm * ttm) b st' :
    def1 st e = (b, st') ->
    (b = false /\ st' = st) \/
    (b = true /\ exists y r,
        st' = (rem y (fst st), comp (snd st) y r) /\
        In y (map fst (fst st)) /\ occ y r = false /\
        (r = simp (snd st) (fst e) \/ r = simp (snd st) (snd e))).
  Proof.
    intro H. unfold ts_define in H. cbv beta zeta in H.
    revert H.
    generalize (simp (snd st) (fst e)) as l.
    generalize (simp (snd st) (snd e)) as r.
    intros r l H.
    destruct l; destruct r; cbv beta iota in H;
      repeat (match type of H with
              | context [if ?c then _ else _] =>
                  let E := fresh "E" in destruct c eqn:E; cbv beta iota in H
              end);
      repeat match goal with
             | Hb : _ && _ = true |- _ => apply andb_prop in Hb; destruct Hb
             end;
      repeat match goal with
             | Hb : negb _ = true |- _ => apply negb_true_iff in Hb
             end;
      injection H; intros; subst;
      first
        [ left; split; reflexivity
        | right; split; [reflexivity|]; do 2 eexists; split; [reflexivity|];
          split; [apply tsp_mem_iff; assumption|];
          split; [assumption|];
          first [left; reflexivity | right; reflexivity] ].
  Qed.

  Lemma tsp_define_all_len (eqs : list (ttm * ttm)) :
    forall st b st', defall st eqs = (b, st') ->
    length (fst st') <= length (fst st) /\
    (b = true -> length (fst st') < length (fst st)).
  Proof.
    induction eqs as [|e es IH]; intros st b st' H; cbn [ts_define_all] in H.
    - injection H as <- <-. split; [lia|discriminate].
    - destruct (def1 st e) as [b1 st1] eqn:E1.
      destruct (defall st1 es) as [b2 st2] eqn:E2.
      injection H as <- <-.
      destruct (IH _ _ _ E2) as [Hl1 Hl2].
      apply tsp_define_char in E1.
      destruct E1 as [[-> ->] | [-> [y [r [-> [Hin _]]]]]].
      + split; [exact Hl1|]. cbn [orb]. exact Hl2.
      + cbn [fst] in *. pose proof (tsp_remove_len y (fst st) Hin).
        split; [lia|]. intros _. lia.
  Qed.

  (* The invariant: the input generators sks0 are those remaining plus those
     defined; no defined generator remains; definitions hold no defined
     generator. *)
  Definition tsp_good (sks0 : list (tgen * Ty)) (st : list (tgen * Ty) * sub) : Prop :=
    (forall y, In y (map fst sks0) <-> In y (map fst (fst st)) \/ In y (map fst (snd st))) /\
    (forall z, In z (map fst (snd st)) -> ~ In z (map fst (fst st))) /\
    (forall z u y, In (z, u) (snd st) -> In y (map fst (snd st)) -> occ y u = false).

  Lemma tsp_step_good sks0 sks (s : sub) y r :
    tsp_good sks0 (sks, s) ->
    In y (map fst sks) -> occ y r = false ->
    (forall z, In z (map fst s) -> occ z r = false) ->
    tsp_good sks0 (rem y sks, comp s y r).
  Proof.
    intros [Hp [H1 H2]] Hy Hr Hrs. cbn [fst snd] in *.
    unfold tsp_good; cbn [fst snd]. rewrite tsp_compose_keys.
    split; [|split].
    - intro y'. rewrite Hp, tsp_remove_keys, in_app_iff. cbn [In].
      destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y' y) as [->|Hne].
      + split; intros _; auto.
      + assert (Hne' : y <> y') by congruence. intuition.
    - intros z Hz. rewrite tsp_remove_keys. intros [Hz1 Hz2].
      rewrite in_app_iff in Hz. cbn [In] in Hz.
      destruct Hz as [Hz|[Hz|[]]].
      + exact (H1 z Hz Hz1).
      + apply Hz2. symmetry. exact Hz.
    - intros z u y' Hin Hy'. apply tsp_compose_in in Hin.
      rewrite in_app_iff in Hy'. cbn [In] in Hy'.
      destruct (occ y' u) eqn:Ho; [|reflexivity]. exfalso.
      destruct Hin as [[u0 [Hin ->]] | [-> ->]].
      + apply tsp_occurs_replace in Ho. destruct Ho as [Ho | [Ho Hne]].
        * destruct Hy' as [Hy'|[Heq|[]]].
          -- rewrite (Hrs y' Hy') in Ho. discriminate.
          -- subst. congruence.
        * destruct Hy' as [Hy'|[Heq|[]]].
          -- rewrite (H2 z u0 y' Hin Hy') in Ho. discriminate.
          -- apply Hne. symmetry. exact Heq.
      + destruct Hy' as [Hy'|[Heq|[]]].
        * rewrite (Hrs y' Hy') in Ho. discriminate.
        * subst. congruence.
  Qed.

  Lemma tsp_define_good sks0 st e b st' :
    tsp_good sks0 st -> def1 st e = (b, st') -> tsp_good sks0 st'.
  Proof.
    intros Hg H. apply tsp_define_char in H.
    destruct H as [[_ ->] | [_ [y [r [-> [Hy [Hr Hrw]]]]]]]; [exact Hg|].
    destruct st as [sks s]. cbn [fst snd] in *.
    apply tsp_step_good; auto.
    intros z Hz. destruct Hg as [_ [_ H2]]. cbn [fst snd] in H2.
    destruct Hrw as [-> | ->]; apply tsp_simpl_clean; auto;
      intros z' u Hin; exact (H2 z' u z Hin Hz).
  Qed.

  Lemma tsp_define_all_good sks0 (eqs : list (ttm * ttm)) :
    forall st b st', tsp_good sks0 st -> defall st eqs = (b, st') -> tsp_good sks0 st'.
  Proof.
    induction eqs as [|e es IH]; intros st b st' Hg H; cbn [ts_define_all] in H.
    - injection H as _ <-. exact Hg.
    - destruct (def1 st e) as [b1 st1] eqn:E1.
      destruct (defall st1 es) as [b2 st2] eqn:E2.
      injection H as _ <-.
      exact (IH _ _ _ (tsp_define_good _ _ _ _ _ Hg E1) E2).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Rewriting the equations.                                          *)
  (* ---------------------------------------------------------------- *)

  Lemma tsp_rewrite_char (s : sub) (e : ttm * ttm) l r :
    rw1 s e = ts_keep l r \/ rw1 s e = ts_clash l r ->
    l = simp s (fst e) /\ r = simp s (snd e).
  Proof.
    unfold ts_rewrite.
    remember (simp s (fst e)) as l0 eqn:El.
    remember (simp s (snd e)) as r0 eqn:Er.
    clear El Er.
    destruct (ts_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
                Obj_eq_dec l0 r0).
    - intros [H|H]; discriminate.
    - destruct l0; destruct r0; intros [H|H]; cbv beta iota in H;
        try discriminate H; injection H; intros; subst; split; reflexivity.
  Qed.

  Lemma tsp_add_in (e x : ttm * ttm) acc :
    In x (add e acc) -> In x acc \/ x = e.
  Proof.
    unfold ts_add. destruct (existsb _ acc); [auto|].
    intro H. apply in_app_or in H. destruct H as [H|[H|[]]]; auto.
  Qed.

  Lemma tsp_rewrite_all_prop (P : ttm * ttm -> Prop) (s : sub) (eqs : list (ttm * ttm)) :
    forall kept cl kept' cl',
    rwall s eqs kept cl = (kept', cl') ->
    (forall x, In x kept -> P x) ->
    (forall e, In e eqs -> P (simp s (fst e), simp s (snd e))) ->
    forall x, In x kept' -> P x.
  Proof.
    induction eqs as [|e es IH]; intros kept cl kept' cl' H Hk He;
      cbn [ts_rewrite_all] in H.
    - injection H as <- <-. exact Hk.
    - assert (He' : forall e0, In e0 es -> P (simp s (fst e0), simp s (snd e0)))
        by (intros; apply He; right; assumption).
      destruct (rw1 s e) as [|l r|l r] eqn:Er.
      + exact (IH _ _ _ _ H Hk He').
      + refine (IH _ _ _ _ H _ He'). intros x Hx. apply tsp_add_in in Hx.
        destruct Hx as [Hx| ->]; [exact (Hk x Hx)|].
        destruct (tsp_rewrite_char s e l r (or_introl Er)) as [-> ->].
        apply He. left. reflexivity.
      + refine (IH _ _ _ _ H _ He'). intros x Hx. apply tsp_add_in in Hx.
        destruct Hx as [Hx| ->]; [exact (Hk x Hx)|].
        destruct (tsp_rewrite_char s e l r (or_intror Er)) as [-> ->].
        apply He. left. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Rounds.                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma tsp_round_changed (A : ta) (s : sub) A' s' :
    round A s = ts_changed A' s' ->
    defall (talg_sks A, s) (talg_eqs A) = (true, (talg_sks A', s')) /\
    exists cl, rwall s' (talg_eqs A) [] [] = (talg_eqs A', cl).
  Proof.
    unfold ts_round.
    destruct (defall (talg_sks A, s) (talg_eqs A)) as [ch [sks1 s1]] eqn:E.
    destruct ch; cbn [fst snd]; [|discriminate].
    destruct (rwall s1 (talg_eqs A) [] []) as [kept cl] eqn:E2.
    destruct cl; [|discriminate].
    intro H. injection H as <- <-. cbn [talg_sks talg_eqs].
    split; [first [exact E | reflexivity]|]. exists []. first [exact E2 | reflexivity].
  Qed.

  Lemma tsp_round_len (A : ta) (s : sub) A' s' :
    round A s = ts_changed A' s' -> length (talg_sks A') < length (talg_sks A).
  Proof.
    intro H. apply tsp_round_changed in H. destruct H as [H _].
    apply tsp_define_all_len in H. destruct H as [_ H].
    exact (H eq_refl).
  Qed.

  Lemma tsp_rounds_fuel (fuel : nat) :
    forall remaining (A : ta) (s : sub),
    length (talg_sks A) < fuel ->
    rounds fuel remaining A s <> ts_fail ts_out_of_fuel.
  Proof.
    induction fuel as [|f IH]; intros remaining A s Hl; cbn [ts_rounds];
      destruct (Z.leb remaining 0); try discriminate.
    - lia.
    - destruct (round A s) as [|A' s'|cs] eqn:E; try discriminate.
      apply IH. pose proof (tsp_round_len A s A' s' E). lia.
  Qed.

  Lemma tsp_rounds_inv (P : ta -> sub -> Prop) :
    (forall A s A' s', P A s -> round A s = ts_changed A' s' -> P A' s') ->
    forall fuel remaining A s R,
    P A s -> rounds fuel remaining A s = ts_ok R -> P (ts_talg R) (ts_defs R).
  Proof.
    intros Hstep fuel. induction fuel as [|f IH]; intros remaining A s R HP H;
      cbn [ts_rounds] in H; destruct (Z.leb remaining 0).
    - injection H as <-. exact HP.
    - discriminate.
    - injection H as <-. exact HP.
    - destruct (round A s) as [|A' s'|cs] eqn:E.
      + injection H as <-. exact HP.
      + exact (IH _ _ _ _ (Hstep _ _ _ _ HP E) H).
      + discriminate.
  Qed.

  Definition tsp_inv (sks0 : list (tgen * Ty)) (A : ta) (s : sub) : Prop :=
    tsp_good sks0 (talg_sks A, s) /\
    (forall l r, In (l, r) (talg_eqs A) -> forall y, In y (map fst s) ->
       occ y l = false /\ occ y r = false).

  Lemma tsp_inv_step sks0 :
    forall A s A' s', tsp_inv sks0 A s -> round A s = ts_changed A' s' -> tsp_inv sks0 A' s'.
  Proof.
    intros A s A' s' [Hg _] H. apply tsp_round_changed in H.
    destruct H as [Hd [cl Hr]].
    pose proof (tsp_define_all_good _ _ _ _ _ Hg Hd) as Hg'.
    split; [exact Hg'|].
    destruct Hg' as [_ [_ H2]]. cbn [fst snd] in H2.
    intros l r Hin.
    refine (tsp_rewrite_all_prop
              (fun x => forall y, In y (map fst s') -> occ y (fst x) = false /\ occ y (snd x) = false)
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e _ y Hy. cbn [fst snd].
      split; apply tsp_simpl_clean; auto; intros z u Hzu; exact (H2 z u y Hzu Hy).
  Qed.

  Lemma tsp_inv_init (A : ta) : tsp_inv (talg_sks A) A [].
  Proof.
    unfold tsp_inv, tsp_good; cbn [fst snd map In].
    split; [split; [|split]|].
    - intro y. split; [intro H; left; exact H | intros [H|[]]; exact H].
    - intros z [].
    - intros z u y [].
    - intros l r _ y [].
  Qed.

  Lemma tsp_simplify_inv (A : ta) (reduction : Z) R :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      A reduction = ts_ok R ->
    tsp_inv (talg_sks A) (ts_talg R) (ts_defs R).
  Proof.
    unfold talg_simplify. intro H.
    exact (tsp_rounds_inv _ (tsp_inv_step (talg_sks A)) _ _ _ _ _ (tsp_inv_init A) H).
  Qed.

End TsProofs.

(* ------------------------------------------------------------------ *)
(* Orders.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma tsp_pick_seq {X : Type} (es pre : list X) :
  ts_pick (pre ++ es) (seq (length pre) (length es)) = Some es.
Proof.
  revert pre. induction es as [|a es IH]; intro pre; [reflexivity|].
  cbn [length seq ts_pick].
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. cbn [nth_error].
  specialize (IH (pre ++ [a])). rewrite <- app_assoc in IH. cbn [app] in IH.
  rewrite length_app in IH. cbn [length] in IH. rewrite Nat.add_1_r in IH.
  rewrite IH. reflexivity.
Qed.

Lemma tsp_pick_written {X : Type} (es : list X) :
  ts_pick es (seq 0 (length es)) = Some es.
Proof. exact (tsp_pick_seq es []). Qed.

Lemma tsp_pick_cons {X : Type} (es : list X) i o r :
  ts_pick es (i :: o) = Some r ->
  exists x l, r = x :: l /\ nth_error es i = Some x /\ ts_pick es o = Some l.
Proof.
  cbn [ts_pick]. destruct (nth_error es i) eqn:E1; destruct (ts_pick es o) eqn:E2;
    intro H; try discriminate.
  injection H as <-. eauto.
Qed.

Lemma tsp_pick_cons_inv {X : Type} (es : list X) idx x l :
  ts_pick es idx = Some (x :: l) ->
  exists i o, idx = i :: o /\ nth_error es i = Some x /\ ts_pick es o = Some l.
Proof.
  destruct idx as [|i o]; [cbn [ts_pick]; discriminate|].
  intro H. apply tsp_pick_cons in H. destruct H as [x' [l' [Heq [H1 H2]]]].
  injection Heq as -> ->. eauto.
Qed.

Lemma tsp_pick_build {X : Type} (es : list X) i o x l :
  nth_error es i = Some x -> ts_pick es o = Some l -> ts_pick es (i :: o) = Some (x :: l).
Proof. intros H1 H2. cbn [ts_pick]. rewrite H1, H2. reflexivity. Qed.

(* Permuting the positions permutes what is picked. *)
Lemma tsp_pick_perm_in {X : Type} (es : list X) idx idx' :
  Permutation idx idx' -> forall r, ts_pick es idx = Some r ->
  exists r', ts_pick es idx' = Some r' /\ Permutation r r'.
Proof.
  intro HP. induction HP as [|i o o' HP IH|i j o|o1 o2 o3 H1 IH1 H2 IH2]; intros r Hr.
  - exists r. split; [exact Hr | apply Permutation_refl].
  - apply tsp_pick_cons in Hr. destruct Hr as [x [l [-> [Hi Ho]]]].
    destruct (IH l Ho) as [l' [Ho' Hl']].
    exists (x :: l'). split; [apply tsp_pick_build; assumption | apply perm_skip; exact Hl'].
  - apply tsp_pick_cons in Hr. destruct Hr as [x [l [-> [Hi Ho]]]].
    apply tsp_pick_cons in Ho. destruct Ho as [x2 [l2 [-> [Hj Ho]]]].
    exists (x2 :: x :: l2). split.
    + apply tsp_pick_build; [exact Hj|]. apply tsp_pick_build; assumption.
    + apply perm_swap.
  - destruct (IH1 r Hr) as [r2 [Hr2 Hp2]].
    destruct (IH2 r2 Hr2) as [r3 [Hr3 Hp3]].
    exists r3. split; [exact Hr3 | exact (perm_trans Hp2 Hp3)].
Qed.

(* Every permutation of what was picked is picked by permuted positions. *)
Lemma tsp_pick_perm_out {X : Type} (es : list X) r r' :
  Permutation r r' -> forall idx, ts_pick es idx = Some r ->
  exists idx', Permutation idx idx' /\ ts_pick es idx' = Some r'.
Proof.
  intro HP. induction HP as [|x l l' HP IH|x y l|l1 l2 l3 H1 IH1 H2 IH2]; intros idx Hpk.
  - exists idx. split; [apply Permutation_refl | exact Hpk].
  - apply tsp_pick_cons_inv in Hpk. destruct Hpk as [i [o [-> [Hi Ho]]]].
    destruct (IH o Ho) as [o' [Hp' Ho']].
    exists (i :: o'). split; [apply perm_skip; exact Hp' | apply tsp_pick_build; assumption].
  - apply tsp_pick_cons_inv in Hpk. destruct Hpk as [i [o [-> [Hi Ho]]]].
    apply tsp_pick_cons_inv in Ho. destruct Ho as [j [o2 [-> [Hj Ho]]]].
    exists (j :: i :: o2). split.
    + apply perm_swap.
    + apply tsp_pick_build; [exact Hj|]. apply tsp_pick_build; assumption.
  - destruct (IH1 idx Hpk) as [i2 [Hp2 Hk2]].
    destruct (IH2 i2 Hk2) as [i3 [Hp3 Hk3]].
    exists i3. split; [exact (perm_trans Hp2 Hp3) | exact Hk3].
Qed.

Lemma tsp_is_order_perm (n : nat) (order : list nat) :
  ts_is_order n order = true -> Permutation (seq 0 n) order.
Proof.
  unfold ts_is_order. intro H. apply andb_prop in H. destruct H as [Hl Hf].
  apply Nat.eqb_eq in Hl.
  apply NoDup_Permutation_bis.
  - apply seq_NoDup.
  - rewrite length_seq. lia.
  - intros i Hi. rewrite forallb_forall in Hf. specialize (Hf i Hi).
    apply existsb_exists in Hf. destruct Hf as [j [Hj Hij]].
    apply Nat.eqb_eq in Hij. subst j. exact Hj.
Qed.

Lemma tsp_is_order_of_perm (n : nat) (order : list nat) :
  Permutation (seq 0 n) order -> ts_is_order n order = true.
Proof.
  intro Ho. unfold ts_is_order. apply andb_true_intro. split.
  - apply Nat.eqb_eq. rewrite <- (Permutation_length Ho). apply length_seq.
  - apply forallb_forall. intros i Hi. apply existsb_exists. exists i.
    split; [exact (Permutation_in _ Ho Hi) | apply Nat.eqb_refl].
Qed.

(* ------------------------------------------------------------------ *)
(* The statements.                                                    *)
(* ------------------------------------------------------------------ *)

Theorem talg_simplify_never_out_of_fuel_proof :
  Spec.base_talg_simplify.talg_simplify_never_out_of_fuel.
Proof.
  intros V Ty Sym Sk Att Obj Vd Td Sd Ad Kd Od A reduction.
  unfold talg_simplify. apply tsp_rounds_fuel. lia.
Qed.

Theorem talg_simplify_no_rounds_proof :
  Spec.base_talg_simplify.talg_simplify_no_rounds.
Proof.
  intros V Ty Sym Sk Att Obj Vd Td Sd Ad Kd Od A reduction Hr.
  unfold talg_simplify. cbn [ts_rounds].
  assert (E : Z.leb reduction 0 = true) by (apply Z.leb_le; exact Hr).
  rewrite E. reflexivity.
Qed.

Theorem talg_simplify_partition_proof :
  Spec.base_talg_simplify.talg_simplify_partition.
Proof.
  intros V Ty Sym Sk Att Obj Vd Td Sd Ad Kd Od A reduction R y H.
  destruct (tsp_simplify_inv _ _ _ _ _ _ Vd Td Sd Ad Kd Od A reduction R H)
    as [[Hp _] _].
  cbn [fst snd] in Hp. destruct (Hp y) as [Hf Hb]. split.
  - intro Hm. apply tsp_mem_iff in Hm. destruct (Hf Hm) as [H1|H1].
    + left. apply tsp_mem_iff. exact H1.
    + right. apply tsp_lookup_ne_iff. exact H1.
  - intros [H1|H1]; apply tsp_mem_iff, Hb.
    + left. apply tsp_mem_iff in H1. exact H1.
    + right. apply tsp_lookup_ne_iff in H1. exact H1.
Qed.

Theorem talg_simplify_removed_gone_proof :
  Spec.base_talg_simplify.talg_simplify_removed_gone.
Proof.
  intros V Ty Sym Sk Att Obj Vd Td Sd Ad Kd Od A reduction R y H Hl.
  destruct (tsp_simplify_inv _ _ _ _ _ _ Vd Td Sd Ad Kd Od A reduction R H)
    as [[_ [H1 H2]] Heq].
  cbn [fst snd] in H1, H2.
  apply tsp_lookup_ne_iff in Hl.
  split; [|split].
  - destruct (ts_mem Ad Kd y (talg_sks (ts_talg R))) eqn:E; [|reflexivity].
    exfalso. apply tsp_mem_iff in E. exact (H1 y Hl E).
  - intros l r Hin. exact (Heq l r Hin y Hl).
  - intros z t Hv. unfold ts_value in Hv.
    destruct (ts_lookup Ad Kd (ts_defs R) z) eqn:E.
    + injection Hv as <-. apply tsp_lookup_some in E. exact (H2 _ _ y E Hl).
    + destruct (ts_mem Ad Kd z (talg_sks (ts_talg R))) eqn:M; [|discriminate].
      injection Hv as <-. cbn [ts_occurs].
      destruct (ts_gen_eqb Ad Kd z y) eqn:G; [|reflexivity].
      apply tsp_geqb_true in G. subst z.
      apply tsp_mem_iff in M. exfalso. exact (H1 y Hl M).
Qed.

Theorem ts_reorder_perm_proof : Spec.base_talg_simplify.ts_reorder_perm.
Proof.
  intros X order es es' H. unfold ts_reorder in H.
  destruct (ts_is_order (length es) order) eqn:E; [|discriminate].
  apply tsp_is_order_perm in E.
  destruct (tsp_pick_perm_in es _ _ E es (tsp_pick_written es)) as [r [Hr Hp]].
  rewrite H in Hr. injection Hr as ->. exact Hp.
Qed.

Theorem ts_reorder_written_proof : Spec.base_talg_simplify.ts_reorder_written.
Proof.
  intros X es. unfold ts_reorder, ts_written_order.
  rewrite (tsp_is_order_of_perm (length es) _ (Permutation_refl _)).
  apply tsp_pick_written.
Qed.

Theorem ts_reorder_complete_proof : Spec.base_talg_simplify.ts_reorder_complete.
Proof.
  intros X es es' HP.
  destruct (tsp_pick_perm_out es _ _ HP _ (tsp_pick_written es)) as [o [Ho Hk]].
  exists o. unfold ts_reorder.
  rewrite (tsp_is_order_of_perm _ _ Ho). exact Hk.
Qed.
