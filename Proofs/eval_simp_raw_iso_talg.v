(* Helper file for eval-simp-raw-iso: three facts about the simplified
   type algebra, at the level of type-algebra terms.
   (a) names: R keeps only nulls of A; R's definitions, equations and
       values name only kept nulls (given that A's equations name only
       A's nulls).
   (b) equations: every equation (a, b) of A ends, after rewriting with
       the final substitution D = ts_defs R, identical on both sides or
       as an equation of ts_talg R (same orientation).
   (c) definitions: for each y:= d in D, t_sk y and d are provably equal
       from A's equations, in the closure `tprov` below. `tprov` is the
       smallest relation containing A's equations, reflexive on
       variable-free terms, symmetric, transitive, and a congruence for
       typeside symbols. A later proof moves it into P1's theory with
       `tp_lift`: give a relation `prv` (e.g. pres_provable of P1 on
       reprT of the terms) and show the five fields of IsCong for it.
   Nothing here mentions instances; no axioms. *)
From Stdlib Require Import List Bool PeanoNat ZArith Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify.
From CqlCoq Require Import Proofs.base_term Proofs.base_talg_simplify
  Proofs.eval_simp_raw_iso_nv.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* The proofs of base_talg_simplify.v are section lemmas; their type and
   decider arguments are left to unification here. *)
#[local] Arguments tsp_geqb_true {Sk Att} {Att_eq_dec Sk_eq_dec} x y.
#[local] Arguments tsp_geqb_refl {Sk Att} {Att_eq_dec Sk_eq_dec} x.
#[local] Arguments tsp_mem_iff {Ty Sk Att} {Att_eq_dec Sk_eq_dec} y sks.
#[local] Arguments tsp_remove_keys {Ty Sk Att} {Att_eq_dec Sk_eq_dec} y0 y sks.
#[local] Arguments tsp_lookup_some {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y t _.
#[local] Arguments tsp_lookup_ne_iff {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y.
#[local] Arguments tsp_lookup_none {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y _ _.
#[local] Arguments tsp_compose_in {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y r z u _.
#[local] Arguments tsp_simpl_clean {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y t _ _.
#[local] Arguments tsp_define_good {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} sks0 st e b st' _ _.
#[local] Arguments tsp_inv_init {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} A.
#[local] Arguments tsp_inv_step {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} sks0 A s A' s' _ _.
#[local] Arguments tsp_round_changed {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} A s A' s' _.
#[local] Arguments tsp_define_char {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} st e b st' _.
#[local] Arguments tsp_rewrite_all_prop {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} P s eqs kept cl kept' cl' _ _ _ x _.
#[local] Arguments tsp_rewrite_char {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} s e l r _.

Section Tn.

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
  Local Abbreviation good := (tsp_good V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec).
  Local Abbreviation tinv := (tsp_inv V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec).
  Local Abbreviation nv := (Nv V Ty Sym Sk Att Obj).
  Local Abbreviation keys l := (map fst l).

  (* ---------------------------------------------------------------- *)
  (* The nulls named by a term.                                        *)
  (* ---------------------------------------------------------------- *)

  Fixpoint sk_names (t : ttm) : list tgen :=
    match t with
    | t_var _ => []
    | t_sym _ args => flat_map sk_names args
    | t_sk y => [y]
    | t_obj _ _ => []
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  Definition names_in (K : list tgen) (t : ttm) : Prop :=
    forall x, In x (sk_names t) -> In x K.

  Lemma occ_names (y : tgen) (t : ttm) : occ y t = true <-> In y (sk_names t).
  Proof.
    induction t as [x|f args IH|z|o ty] using tsp_ttm_ind.
    - cbn. split; [discriminate | intros []].
    - cbn [ts_occurs sk_names]. rewrite existsb_exists, in_flat_map.
      rewrite Forall_forall in IH.
      split; intros [a [Ha H]]; exists a; split; auto; apply IH; auto.
    - cbn [ts_occurs sk_names]. rewrite tsp_geqb_true. cbn [In]. split.
      + intro H. left. exact H.
      + intros [H|[]]. exact H.
    - cbn. split; [discriminate | intros []].
  Qed.

  Lemma occ_false_names (y : tgen) (t : ttm) : occ y t = false <-> ~ In y (sk_names t).
  Proof.
    rewrite <- occ_names. destruct (occ y t); split; intro H; try discriminate;
      try reflexivity; exfalso; apply H; reflexivity.
  Qed.

  Lemma occ_sub (y : tgen) (f : Sym) (args : list ttm) (a : ttm) :
    occ y (t_sym f args) = false -> In a args -> occ y a = false.
  Proof.
    cbn [ts_occurs]. intros H Ha. destruct (occ y a) eqn:E; [|reflexivity].
    exfalso. assert (existsb (occ y) args = true) by (apply existsb_exists; eauto).
    congruence.
  Qed.

  Lemma names_arg (K : list tgen) (f : Sym) (args : list ttm) (a : ttm) :
    names_in K (t_sym f args) -> In a args -> names_in K a.
  Proof.
    intros H Ha x Hx. apply H. cbn [sk_names]. apply in_flat_map. eauto.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Plain facts about simp, repl, comp.                               *)
  (* ---------------------------------------------------------------- *)

  Lemma simp_nil (t : ttm) : simp [] t = t.
  Proof.
    induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; cbn [ts_simpl]; try reflexivity.
    f_equal. rewrite Forall_forall in IH.
    rewrite (map_ext_in _ (fun a => a)); [apply map_id|]. intros a Ha. apply IH. exact Ha.
  Qed.

  Lemma simp_id (s : sub) (t : ttm) :
    (forall y, In y (keys s) -> occ y t = false) -> simp s t = t.
  Proof.
    induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intro H; cbn [ts_simpl];
      try reflexivity.
    - f_equal. rewrite Forall_forall in IH.
      rewrite (map_ext_in _ (fun a => a)); [apply map_id|]. intros a Ha.
      apply IH; [exact Ha|]. intros y Hy. exact (occ_sub y f args a (H y Hy) Ha).
    - destruct (look s z) eqn:E; [|reflexivity]. exfalso.
      apply tsp_lookup_some in E. apply (in_map fst) in E. cbn [fst] in E.
      specialize (H z E). cbn [ts_occurs] in H. rewrite tsp_geqb_refl in H. discriminate.
  Qed.

  Definition cleanS (s : sub) : Prop :=
    forall z u y, In (z, u) s -> In y (keys s) -> occ y u = false.

  Lemma simp_idem (s : sub) (t : ttm) : cleanS s -> simp s (simp s t) = simp s t.
  Proof.
    intro Hb. apply simp_id. intros y Hy. exact (tsp_simpl_clean s y t (fun z u Hzu => Hb z u y Hzu Hy) Hy).
  Qed.

  Lemma lookup_comp (s : sub) (y : tgen) (r : ttm) (z : tgen) :
    look (comp s y r) z =
      match look s z with
      | Some u => Some (repl y r u)
      | None => if geqb z y then Some r else None
      end.
  Proof.
    unfold ts_compose. induction s as [|[w u] s IH]; cbn [map app ts_lookup fst snd].
    - destruct (geqb z y); reflexivity.
    - destruct (geqb z w); [reflexivity | exact IH].
  Qed.

  Lemma simp_comp_clean (s : sub) (y : tgen) (r u : ttm) :
    (forall k, In k (keys s) -> occ k u = false) -> simp (comp s y r) u = repl y r u.
  Proof.
    induction u as [x|f args IH|z|o ty] using tsp_ttm_ind; intro H;
      cbn [ts_simpl ts_replace]; try reflexivity.
    - f_equal. rewrite map_ext_in with (g := repl y r); [reflexivity|].
      rewrite Forall_forall in IH. intros a Ha. apply IH; [exact Ha|].
      intros k Hk. exact (occ_sub k f args a (H k Hk) Ha).
    - rewrite lookup_comp.
      destruct (look s z) eqn:E.
      + exfalso. apply tsp_lookup_some in E. apply (in_map fst) in E. cbn [fst] in E.
        specialize (H z E). cbn [ts_occurs] in H. rewrite tsp_geqb_refl in H. discriminate.
      + destruct (geqb z y); reflexivity.
  Qed.

  Definition ext (s s' : sub) : Prop := forall t, simp s' (simp s t) = simp s' t.

  Lemma ext_trans s1 s2 s3 : ext s1 s2 -> ext s2 s3 -> ext s1 s3.
  Proof.
    intros H1 H2 t. rewrite <- (H2 (simp s1 t)), (H1 t). exact (H2 t).
  Qed.

  Lemma ext_refl s : cleanS s -> ext s s.
  Proof. intros Hb t. apply simp_idem. exact Hb. Qed.

  Lemma ext_comp (s : sub) (y : tgen) (r : ttm) : cleanS s -> ext s (comp s y r).
  Proof.
    intros Hb t. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind;
      cbn [ts_simpl]; try reflexivity.
    - f_equal. rewrite map_map. apply map_ext_in. rewrite Forall_forall in IH.
      intros a Ha. apply IH. exact Ha.
    - destruct (look s z) eqn:E; [|reflexivity].
      rewrite lookup_comp, E. apply simp_comp_clean.
      intros k Hk. apply tsp_lookup_some in E. exact (Hb z t k E Hk).
  Qed.

  (* Replacing y by r keeps only the nulls of r and the other nulls of t. *)
  Lemma names_replace (y : tgen) (r t : ttm) (x : tgen) :
    In x (sk_names (repl y r t)) ->
    In x (sk_names r) \/ (In x (sk_names t) /\ x <> y).
  Proof.
    induction t as [v|f args IH|z|o ty] using tsp_ttm_ind; cbn [ts_replace sk_names].
    - intros [].
    - rewrite !in_flat_map, Forall_forall in *.
      intros [a [Ha Hx]]. apply in_map_iff in Ha. destruct Ha as [a0 [<- Ha0]].
      destruct (IH a0 Ha0 Hx) as [H|[H Hne]]; [left; exact H|].
      right. split; [|exact Hne]. exists a0. auto.
    - destruct (geqb z y) eqn:E.
      + intro H. left. exact H.
      + intros [<-|[]]. right. split; [left; reflexivity|].
        intro Heq. subst. rewrite tsp_geqb_refl in E. discriminate.
    - intros [].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Each define step in the state; the generic walk over equations.   *)
  (* ---------------------------------------------------------------- *)

  Lemma defall_inv (Q : list (tgen * Ty) * sub -> Prop) (eqs : list (ttm * ttm)) :
    (forall st e b st', Q st -> In e eqs -> def1 st e = (b, st') -> Q st') ->
    forall st b st', Q st -> defall st eqs = (b, st') -> Q st'.
  Proof.
    induction eqs as [|e es IH]; intros Hs st b st' Hq H; cbn [ts_define_all] in H.
    - injection H as _ <-. exact Hq.
    - destruct (def1 st e) as [b1 st1] eqn:E1.
      destruct (defall st1 es) as [b2 st2] eqn:E2.
      injection H as _ <-.
      refine (IH _ st1 b2 st2 _ E2).
      + intros st0 e0 b0 st0' Hq0 Hin0. exact (Hs st0 e0 b0 st0' Hq0 (or_intror Hin0)).
      + exact (Hs st e b1 st1 Hq (or_introl eq_refl) E1).
  Qed.

  (* The define step with the information about which side was the null. *)
  Lemma define_char2 (st : list (tgen * Ty) * sub) (e : ttm * ttm) b st' :
    def1 st e = (b, st') ->
    (b = false /\ st' = st) \/
    (b = true /\ exists y r,
        st' = (rem y (fst st), comp (snd st) y r) /\
        In y (map fst (fst st)) /\ occ y r = false /\
        ((r = simp (snd st) (fst e) /\ simp (snd st) (snd e) = t_sk y) \/
         (r = simp (snd st) (snd e) /\ simp (snd st) (fst e) = t_sk y))).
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
          split; [eapply (proj1 (tsp_mem_iff _ _)); eassumption|];
          split; [assumption|];
          first [left; split; reflexivity | right; split; reflexivity] ].
  Qed.


  (* ---------------------------------------------------------------- *)
  (* Provability from A's equations (the closure of (c)).              *)
  (* ---------------------------------------------------------------- *)

  Record IsCong (E : list (ttm * ttm)) (prv : ttm -> ttm -> Prop) : Prop := mk_cong {
    c_ax : forall a b, In (a, b) E -> prv a b;
    c_refl : forall t, nv t -> prv t t;
    c_sym : forall a b, prv a b -> prv b a;
    c_trans : forall a b c, prv a b -> prv b c -> prv a c;
    c_cong : forall (f : Sym) (args args' : list ttm),
        Forall2 prv args args' -> prv (t_sym f args) (t_sym f args')
  }.

  Definition tprov (E : list (ttm * ttm)) (a b : ttm) : Prop :=
    forall prv, IsCong E prv -> prv a b.

  Lemma tp_lift (E : list (ttm * ttm)) (prv : ttm -> ttm -> Prop) (a b : ttm) :
    tprov E a b -> IsCong E prv -> prv a b.
  Proof. intros H HC. exact (H prv HC). Qed.

  Lemma tp_ax E a b : In (a, b) E -> tprov E a b.
  Proof. intros H prv HC. exact (c_ax E prv HC a b H). Qed.

  Lemma tp_refl E t : nv t -> tprov E t t.
  Proof. intros H prv HC. exact (c_refl E prv HC t H). Qed.

  Lemma tp_sym E a b : tprov E a b -> tprov E b a.
  Proof. intros H prv HC. exact (c_sym E prv HC a b (H prv HC)). Qed.

  Lemma tp_trans E a b c : tprov E a b -> tprov E b c -> tprov E a c.
  Proof. intros H1 H2 prv HC. exact (c_trans E prv HC a b c (H1 prv HC) (H2 prv HC)). Qed.

  Lemma tp_forall2 E prv (HC : IsCong E prv) (g : ttm -> ttm) (args : list ttm) :
    Forall (fun a => tprov E a (g a)) args -> Forall2 prv args (map g args).
  Proof.
    induction args as [|a args IH]; intro H; cbn [map]; [constructor|].
    inversion H as [|x l Hx Hl]; subst.
    constructor; [exact (Hx prv HC) | exact (IH Hl)].
  Qed.

  Lemma nv_sym_inv (f : Sym) (args : list ttm) : nv (t_sym f args) -> Forall nv args.
  Proof. intro H. inversion H. assumption. Qed.

  Lemma tp_simpl E (s : sub) (t : ttm) :
    (forall z u, In (z, u) s -> tprov E (t_sk z) u) -> nv t -> tprov E t (simp s t).
  Proof.
    intro Hs. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intro Hn.
    - inversion Hn.
    - intros prv HC. cbn [ts_simpl]. apply (c_cong E prv HC).
      apply (tp_forall2 E prv HC (simp s)).
      apply nv_sym_inv in Hn. rewrite Forall_forall in IH, Hn |- *.
      intros a Ha. exact (IH a Ha (Hn a Ha)).
    - cbn [ts_simpl]. destruct (look s z) eqn:HE.
      + apply tsp_lookup_some in HE. exact (Hs _ _ HE).
      + apply tp_refl. exact Hn.
    - apply tp_refl. exact Hn.
  Qed.

  Lemma tp_replace E (y : tgen) (r u : ttm) :
    tprov E (t_sk y) r -> nv u -> tprov E u (repl y r u).
  Proof.
    intro Hy. induction u as [x|f args IH|z|o ty] using tsp_ttm_ind; intro Hn.
    - inversion Hn.
    - intros prv HC. cbn [ts_replace]. apply (c_cong E prv HC).
      apply (tp_forall2 E prv HC (repl y r)).
      apply nv_sym_inv in Hn. rewrite Forall_forall in IH, Hn |- *.
      intros a Ha. exact (IH a Ha (Hn a Ha)).
    - cbn [ts_replace]. destruct (geqb z y) eqn:HE.
      + apply tsp_geqb_true in HE. subst. exact Hy.
      + apply tp_refl. exact Hn.
    - apply tp_refl. exact Hn.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Layer 1: after the final substitution, each equation of A is      *)
  (* identical on both sides or an equation of the result.             *)
  (* ---------------------------------------------------------------- *)

  Lemma good_sub (sks0 sks : list (tgen * Ty)) (s : sub) (y : tgen) :
    good sks0 (sks, s) -> In y (keys sks) -> In y (keys sks0).
  Proof.
    intros [Hp _] H. apply Hp. cbn [fst snd]. left. exact H.
  Qed.

  Lemma good_clean (sks0 : list (tgen * Ty)) (st : list (tgen * Ty) * sub) :
    good sks0 st -> cleanS (snd st).
  Proof. intros [_ [_ H]] z u y. exact (H z u y). Qed.

  Lemma l1_ext_step sks0 st e b st' :
    good sks0 st -> def1 st e = (b, st') -> ext (snd st) (snd st').
  Proof.
    intros Hg H. apply tsp_define_char in H.
    destruct H as [[_ ->] | [_ [y [r [-> _]]]]].
    - exact (ext_refl _ (good_clean _ _ Hg)).
    - cbn [snd]. exact (ext_comp _ y r (good_clean _ _ Hg)).
  Qed.

  Definition Q1 (sks0 : list (tgen * Ty)) (s0 : sub) (st : list (tgen * Ty) * sub) : Prop :=
    good sks0 st /\ ext s0 (snd st).

  Lemma l1_defall sks0 s0 (eqs : list (ttm * ttm)) st b st' :
    Q1 sks0 s0 st -> defall st eqs = (b, st') -> Q1 sks0 s0 st'.
  Proof.
    intros Hq H. refine (defall_inv (Q1 sks0 s0) eqs _ st b st' Hq H).
    intros st0 e b0 st0' [Hg He] _ Hd. split.
    - exact (tsp_define_good sks0 st0 e b0 st0' Hg Hd).
    - exact (ext_trans _ _ _ He (l1_ext_step sks0 st0 e b0 st0' Hg Hd)).
  Qed.

  Lemma eqb_iff (t u : ttm) :
    ts_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec t u = true <-> t = u.
  Proof.
    unfold ts_term_eqb, talg_term_eqb.
    apply (term_eqb_correct_proof V Ty Sym Empty_set Empty_set Empty_set
             (talg_gen Sk Att) Obj V_eq_dec Ty_eq_dec Sym_eq_dec empty_set_eq_dec
             empty_set_eq_dec empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
             Obj_eq_dec t u).
  Qed.

  Lemma add_self (e : ttm * ttm) acc : In e (add e acc).
  Proof.
    unfold ts_add. destruct (existsb (ts_eq_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec e) acc) eqn:E.
    - apply existsb_exists in E. destruct E as [x [Hx Hq]].
      unfold ts_eq_eqb in Hq. apply andb_prop in Hq. destruct Hq as [H1 H2].
      apply eqb_iff in H1. apply eqb_iff in H2.
      destruct e as [e1 e2], x as [x1 x2]. cbn [fst snd] in *. subst. exact Hx.
    - apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma add_mono (e x : ttm * ttm) acc : In x acc -> In x (add e acc).
  Proof.
    unfold ts_add. intro H. destruct (existsb _ acc); [exact H|].
    apply in_or_app. left. exact H.
  Qed.

  Lemma rw_drop_char (s : sub) (e : ttm * ttm) :
    rw1 s e = ts_drop -> simp s (fst e) = simp s (snd e).
  Proof.
    unfold ts_rewrite.
    remember (simp s (fst e)) as l0 eqn:El.
    remember (simp s (snd e)) as r0 eqn:Er. clear El Er.
    destruct (ts_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec l0 r0) eqn:E.
    - intros _. apply eqb_iff. exact E.
    - destruct l0; destruct r0; discriminate.
  Qed.

  Lemma rwall_cover (s : sub) (eqs : list (ttm * ttm)) :
    forall kept cl kept' cl', rwall s eqs kept cl = (kept', cl') ->
    (forall x, In x kept -> In x kept') /\
    (forall e, In e eqs ->
       simp s (fst e) = simp s (snd e) \/ In (simp s (fst e), simp s (snd e)) kept').
  Proof.
    induction eqs as [|e es IH]; intros kept cl kept' cl' H; cbn [ts_rewrite_all] in H.
    - injection H as <- <-. split; [auto | intros e []].
    - destruct (rw1 s e) as [|l r|l r] eqn:Er.
      + destruct (IH _ _ _ _ H) as [M C]. split; [exact M|].
        intros e0 [<-|Hin]; [left; exact (rw_drop_char s e Er) | exact (C e0 Hin)].
      + destruct (IH _ _ _ _ H) as [M C]. split.
        * intros x Hx. apply M. apply add_mono. exact Hx.
        * intros e0 [<-|Hin]; [|exact (C e0 Hin)].
          right. destruct (tsp_rewrite_char s e l r (or_introl Er)) as [<- <-].
          apply M. apply add_self.
      + destruct (IH _ _ _ _ H) as [M C]. split.
        * intros x Hx. apply M. apply add_mono. exact Hx.
        * intros e0 [<-|Hin]; [|exact (C e0 Hin)].
          right. destruct (tsp_rewrite_char s e l r (or_intror Er)) as [<- <-].
          apply M. apply add_self.
  Qed.

  Definition Inv1 (A0 : ta) (A : ta) (s : sub) : Prop :=
    tinv (talg_sks A0) A s /\
    (forall a b, In (a, b) (talg_eqs A0) ->
       simp s a = simp s b \/ In (simp s a, simp s b) (talg_eqs A)).

  Lemma l1_step (A0 A A' : ta) (s s' : sub) :
    Inv1 A0 A s -> round A s = ts_changed A' s' -> Inv1 A0 A' s'.
  Proof.
    intros [Hi Hb] H0. pose proof (tsp_round_changed A s A' s' H0) as H.
    destruct H as [Hd [cl Hr]].
    assert (Hq : Q1 (talg_sks A0) s (talg_sks A', s')).
    { refine (l1_defall _ s (talg_eqs A) (talg_sks A, s) true (talg_sks A', s') _ Hd).
      split; [exact (proj1 Hi) | exact (ext_refl _ (good_clean _ _ (proj1 Hi)))]. }
    destruct Hq as [_ Hext]. cbn [snd] in Hext.
    split; [exact (tsp_inv_step (talg_sks A0) A s A' s' Hi H0)|].
    destruct (rwall_cover s' (talg_eqs A) [] [] _ _ Hr) as [_ C].
    intros a b Hab. destruct (Hb a b Hab) as [E|E].
    - left. rewrite <- (Hext a), <- (Hext b), E. reflexivity.
    - destruct (C _ E) as [E2|E2]; cbn [fst snd] in E2.
      + left. rewrite <- (Hext a), <- (Hext b). exact E2.
      + right. rewrite <- (Hext a), <- (Hext b). exact E2.
  Qed.

  Lemma talg_simp_eqs_end (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    forall a b, In (a, b) (talg_eqs A) ->
      simp (ts_defs R) a = simp (ts_defs R) b \/
      In (simp (ts_defs R) a, simp (ts_defs R) b) (talg_eqs (ts_talg R)).
  Proof.
    unfold talg_simplify. intro H.
    refine (proj2 (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv1 A) _ _ _ _ _ _ _ H)).
    - intros A1 s1 A2 s2 Hp Hr. exact (l1_step A A1 A2 s1 s2 Hp Hr).
    - split; [exact (tsp_inv_init A)|]. intros a b Hab. rewrite !simp_nil. right. exact Hab.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The partition of A's nulls into kept and defined.                 *)
  (* ---------------------------------------------------------------- *)

  Lemma tn_inv_end (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    tinv (talg_sks A) (ts_talg R) (ts_defs R).
  Proof.
    intro H. exact (tsp_simplify_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction R H).
  Qed.

  Lemma tn_sks_partition (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    In y (keys (talg_sks A)) <->
      (In y (keys (talg_sks (ts_talg R))) \/ In y (keys (ts_defs R))).
  Proof.
    intro H. destruct (tn_inv_end A reduction R H) as [[Hp _] _]. exact (Hp y).
  Qed.

  Lemma tn_kept_sub (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    In y (keys (talg_sks (ts_talg R))) -> In y (keys (talg_sks A)).
  Proof.
    intros H Hy. apply (tn_sks_partition A reduction R y H). left. exact Hy.
  Qed.

  Lemma tn_defs_keys (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) :
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    In y (keys (ts_defs R)) ->
    In y (keys (talg_sks A)) /\ ~ In y (keys (talg_sks (ts_talg R))).
  Proof.
    intros H Hy. split.
    - apply (tn_sks_partition A reduction R y H). right. exact Hy.
    - destruct (tn_inv_end A reduction R H) as [[_ [Hd _]] _]. cbn [fst snd] in Hd.
      intro Hk. exact (Hd y Hy Hk).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Layer 2: names.                                                   *)
  (* ---------------------------------------------------------------- *)

  Lemma names_simpl (K0 K : list tgen) (s : sub) (t : ttm) :
    (forall z, In z K0 -> In z K \/ In z (keys s)) ->
    (forall z u, In (z, u) s -> names_in K u) ->
    names_in K0 t -> names_in K (simp s t).
  Proof.
    intros Hk Hs. induction t as [v|f args IH|z|o ty] using tsp_ttm_ind; intro Hn.
    - intros x Hx. cbn [ts_simpl sk_names] in Hx. contradiction.
    - intros x Hx. cbn [ts_simpl sk_names] in Hx. apply in_flat_map in Hx.
      destruct Hx as [a [Ha Hx]]. apply in_map_iff in Ha. destruct Ha as [a0 [<- Ha0]].
      rewrite Forall_forall in IH.
      exact (IH a0 Ha0 (names_arg K0 f args a0 Hn Ha0) x Hx).
    - intro x. cbn [ts_simpl]. destruct (look s z) eqn:E; intro Hx.
      + apply tsp_lookup_some in E. exact (Hs _ _ E x Hx).
      + cbn [sk_names] in Hx. destruct Hx as [<-|[]].
        destruct (Hk z (Hn z (or_introl eq_refl))) as [H|H]; [exact H|].
        exfalso. exact (tsp_lookup_none s z E H).
    - intros x Hx. cbn [ts_simpl sk_names] in Hx. contradiction.
  Qed.

  Definition Q2 (sks0 : list (tgen * Ty)) (st : list (tgen * Ty) * sub) : Prop :=
    good sks0 st /\
    forall z u, In (z, u) (snd st) -> names_in (keys (fst st)) u.

  Lemma l2_define sks0 st e b st' :
    names_in (keys sks0) (fst e) -> names_in (keys sks0) (snd e) ->
    Q2 sks0 st -> def1 st e = (b, st') -> Q2 sks0 st'.
  Proof.
    intros H1 H2 [Hg Hs] H.
    split; [exact (tsp_define_good sks0 st e b st' Hg H)|].
    apply define_char2 in H.
    destruct H as [[_ ->]|[_ [y [r [-> [Hy [Hr Hrw]]]]]]]; [exact Hs|].
    assert (Hr' : names_in (keys (fst st)) r).
    { destruct Hrw as [[-> _]|[-> _]].
      - exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg z) Hz) Hs H1).
      - exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg z) Hz) Hs H2). }
    assert (Hny : ~ In y (sk_names r)) by exact (proj1 (occ_false_names y r) Hr).
    cbn [fst snd]. intros z u Hin. apply tsp_compose_in in Hin.
    intros x Hx. apply tsp_remove_keys.
    destruct Hin as [[u0 [Hz ->]]|[-> ->]].
    - destruct (names_replace y r u0 x Hx) as [Hx1|[Hx1 Hne]].
      + split; [exact (Hr' x Hx1)|]. intro Heq. apply Hny. rewrite <- Heq. exact Hx1.
      + split; [exact (Hs _ _ Hz x Hx1)|exact Hne].
    - split; [exact (Hr' x Hx)|]. intro Heq. apply Hny. rewrite <- Heq. exact Hx.
  Qed.

  Lemma l2_defall sks0 eqs st b st' :
    (forall l r, In (l, r) eqs -> names_in (keys sks0) l /\ names_in (keys sks0) r) ->
    Q2 sks0 st -> defall st eqs = (b, st') -> Q2 sks0 st'.
  Proof.
    intros HN Hq H. refine (defall_inv (Q2 sks0) eqs _ st b st' Hq H).
    intros st0 e b0 st0' Hq0 Hin Hd. destruct e as [l r].
    destruct (HN l r Hin) as [H1 H2].
    exact (l2_define sks0 st0 (l, r) b0 st0' H1 H2 Hq0 Hd).
  Qed.

  Definition Inv2 (sks0 : list (tgen * Ty)) (A : ta) (s : sub) : Prop :=
    tinv sks0 A s /\
    (forall l r, In (l, r) (talg_eqs A) ->
       names_in (keys (talg_sks A)) l /\ names_in (keys (talg_sks A)) r) /\
    (forall z u, In (z, u) s -> names_in (keys (talg_sks A)) u).

  Lemma l2_step sks0 (A A' : ta) (s s' : sub) :
    Inv2 sks0 A s -> round A s = ts_changed A' s' -> Inv2 sks0 A' s'.
  Proof.
    intros [Hi [HE Hs]] H0. pose proof (tsp_round_changed A s A' s' H0) as H.
    destruct H as [Hd [cl Hr]].
    assert (HE0 : forall l r, In (l, r) (talg_eqs A) ->
              names_in (keys sks0) l /\ names_in (keys sks0) r).
    { intros l r Hin. destruct (HE l r Hin) as [H1 H2].
      destruct Hi as [[Hg _] _].
      split; intros x Hx; apply (proj2 (Hg x)); left; [exact (H1 x Hx)|exact (H2 x Hx)]. }
    assert (Hq : Q2 sks0 (talg_sks A', s')).
    { refine (l2_defall sks0 (talg_eqs A) (talg_sks A, s) true (talg_sks A', s') HE0 _ Hd).
      split; [exact (proj1 Hi)|]. exact Hs. }
    destruct Hq as [Hg' Hs']. cbn [fst snd] in Hg', Hs'.
    split; [exact (tsp_inv_step sks0 A s A' s' Hi H0)|]. split; [|exact Hs'].
    intros l r Hin.
    refine (tsp_rewrite_all_prop
              (fun x => names_in (keys (talg_sks A')) (fst x) /\
                        names_in (keys (talg_sks A')) (snd x))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e Hin'. destruct e as [l0 r0]. cbn [fst snd].
      destruct (HE0 l0 r0 Hin') as [H1 H2].
      split.
      + exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H1).
      + exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H2).
  Qed.

  Lemma tn_names_end (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    (forall l r, In (l, r) (talg_eqs A) ->
       names_in (keys (talg_sks A)) l /\ names_in (keys (talg_sks A)) r) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    (forall l r, In (l, r) (talg_eqs (ts_talg R)) ->
       names_in (keys (talg_sks (ts_talg R))) l /\ names_in (keys (talg_sks (ts_talg R))) r) /\
    (forall z u, In (z, u) (ts_defs R) -> names_in (keys (talg_sks (ts_talg R))) u).
  Proof.
    intros HN H. unfold talg_simplify in H.
    pose proof (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv2 (talg_sks A)) 
              (fun A1 s1 A2 s2 Hp Hr => l2_step (talg_sks A) A1 A2 s1 s2 Hp Hr)
              (S (length (talg_sks A))) reduction A [] R) as Hall.
    assert (Hi : Inv2 (talg_sks A) A []).
    { split; [exact (tsp_inv_init A)|]. split; [exact HN|]. intros z u []. }
    destruct (Hall Hi H) as [_ Hres]. exact Hres.
  Qed.

  Lemma tn_value_names (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) (t : ttm) :
    (forall l r, In (l, r) (talg_eqs A) ->
       names_in (keys (talg_sks A)) l /\ names_in (keys (talg_sks A)) r) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    ts_value Att_eq_dec Sk_eq_dec R y = Some t ->
    names_in (keys (talg_sks (ts_talg R))) t.
  Proof.
    intros HN H Hv. unfold ts_value in Hv.
    destruct (look (ts_defs R) y) eqn:E.
    - injection Hv as <-. apply tsp_lookup_some in E.
      exact (proj2 (tn_names_end A reduction R HN H) _ _ E).
    - destruct (mem y (talg_sks (ts_talg R))) eqn:Em; [|discriminate].
      injection Hv as <-. apply tsp_mem_iff in Em.
      intros x [<-|[]]. exact Em.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Layer 3: provability of the definitions.                          *)
  (* ---------------------------------------------------------------- *)

  Lemma nv_simpl' (s : sub) (t : ttm) :
    (forall z u, In (z, u) s -> nv u) -> nv t -> nv (simp s t).
  Proof. exact (nv_simpl V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec s t). Qed.

  Lemma nv_repl' (y : tgen) (r t : ttm) : nv r -> nv t -> nv (repl y r t).
  Proof. exact (nv_replace V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec y r t). Qed.

  Definition Q3 (E : list (ttm * ttm)) (sks0 : list (tgen * Ty)) (st : list (tgen * Ty) * sub) : Prop :=
    good sks0 st /\
    forall z u, In (z, u) (snd st) -> nv u /\ tprov E (t_sk z) u.

  Lemma l3_define E sks0 st e b st' :
    nv (fst e) -> nv (snd e) -> tprov E (fst e) (snd e) ->
    Q3 E sks0 st -> def1 st e = (b, st') -> Q3 E sks0 st'.
  Proof.
    intros N1 N2 P12 [Hg Hs] H.
    split; [exact (tsp_define_good sks0 st e b st' Hg H)|].
    assert (Hs1 : forall z u, In (z, u) (snd st) -> tprov E (t_sk z) u)
      by (intros z u Hz; exact (proj2 (Hs z u Hz))).
    assert (Hs2 : forall z u, In (z, u) (snd st) -> nv u)
      by (intros z u Hz; exact (proj1 (Hs z u Hz))).
    apply define_char2 in H.
    destruct H as [[_ ->]|[_ [y [r [-> [Hy [Hr Hrw]]]]]]]; [exact Hs|].
    assert (T1 := tp_simpl E (snd st) (fst e) Hs1 N1).
    assert (T2 := tp_simpl E (snd st) (snd e) Hs1 N2).
    assert (Hyr : nv r /\ tprov E (t_sk y) r).
    { destruct Hrw as [[-> Hy2]|[-> Hy2]].
      - split; [exact (nv_simpl' _ _ Hs2 N1)|].
        rewrite Hy2 in T2.
        exact (tp_trans E _ _ _ (tp_sym E _ _ T2) (tp_trans E _ _ _ (tp_sym E _ _ P12) T1)).
      - split; [exact (nv_simpl' _ _ Hs2 N2)|].
        rewrite Hy2 in T1.
        exact (tp_trans E _ _ _ (tp_sym E _ _ T1) (tp_trans E _ _ _ P12 T2)). }
    cbn [fst snd]. intros z u Hin. apply tsp_compose_in in Hin.
    destruct Hin as [[u0 [Hz ->]]|[-> ->]].
    - destruct (Hs z u0 Hz) as [Nu Pu]. split; [exact (nv_repl' y r u0 (proj1 Hyr) Nu)|].
      exact (tp_trans E _ _ _ Pu (tp_replace E y r u0 (proj2 Hyr) Nu)).
    - exact Hyr.
  Qed.

  Definition EqOK (E : list (ttm * ttm)) (eqs : list (ttm * ttm)) : Prop :=
    forall l r, In (l, r) eqs -> nv l /\ nv r /\ tprov E l r.

  Lemma l3_defall E sks0 eqs st b st' :
    EqOK E eqs -> Q3 E sks0 st -> defall st eqs = (b, st') -> Q3 E sks0 st'.
  Proof.
    intros HN Hq H. refine (defall_inv (Q3 E sks0) eqs _ st b st' Hq H).
    intros st0 e b0 st0' Hq0 Hin Hd. destruct e as [l r].
    destruct (HN l r Hin) as [N1 [N2 P]].
    exact (l3_define E sks0 st0 (l, r) b0 st0' N1 N2 P Hq0 Hd).
  Qed.

  Definition Inv3 (E : list (ttm * ttm)) (sks0 : list (tgen * Ty)) (A : ta) (s : sub) : Prop :=
    tinv sks0 A s /\ EqOK E (talg_eqs A) /\
    (forall z u, In (z, u) s -> nv u /\ tprov E (t_sk z) u).

  Lemma l3_step E sks0 (A A' : ta) (s s' : sub) :
    Inv3 E sks0 A s -> round A s = ts_changed A' s' -> Inv3 E sks0 A' s'.
  Proof.
    intros [Hi [HE Hs]] H0. pose proof (tsp_round_changed A s A' s' H0) as H.
    destruct H as [Hd [cl Hr]].
    assert (Hq : Q3 E sks0 (talg_sks A', s')).
    { refine (l3_defall E sks0 (talg_eqs A) (talg_sks A, s) true (talg_sks A', s') HE _ Hd).
      split; [exact (proj1 Hi)|]. exact Hs. }
    destruct Hq as [Hg' Hs']. cbn [fst snd] in Hg', Hs'.
    split; [exact (tsp_inv_step sks0 A s A' s' Hi H0)|]. split; [|exact Hs'].
    assert (Hs1 : forall z u, In (z, u) s' -> tprov E (t_sk z) u)
      by (intros z u Hz; exact (proj2 (Hs' z u Hz))).
    assert (Hs2 : forall z u, In (z, u) s' -> nv u)
      by (intros z u Hz; exact (proj1 (Hs' z u Hz))).
    intros l r Hin.
    refine (tsp_rewrite_all_prop
              (fun x => nv (fst x) /\ nv (snd x) /\ tprov E (fst x) (snd x))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e Hin'. destruct e as [l0 r0]. cbn [fst snd].
      destruct (HE l0 r0 Hin') as [N1 [N2 P]].
      split; [exact (nv_simpl' _ _ Hs2 N1)|]. split; [exact (nv_simpl' _ _ Hs2 N2)|].
      exact (tp_trans E _ _ _ (tp_sym E _ _ (tp_simpl E s' l0 Hs1 N1))
               (tp_trans E _ _ _ P (tp_simpl E s' r0 Hs1 N2))).
  Qed.

  (* (c): each recorded definition is provable from A's equations. *)
  Lemma tn_defs_prov (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    NvEqs V Ty Sym Sk Att Obj (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    forall y d, In (y, d) (ts_defs R) -> nv d /\ tprov (talg_eqs A) (t_sk y) d.
  Proof.
    intros HN H. unfold talg_simplify in H.
    pose proof (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv3 (talg_eqs A) (talg_sks A))
              (fun A1 s1 A2 s2 Hp Hr => l3_step (talg_eqs A) (talg_sks A) A1 A2 s1 s2 Hp Hr)
              (S (length (talg_sks A))) reduction A [] R) as Hall.
    assert (Hi : Inv3 (talg_eqs A) (talg_sks A) A []).
    { split; [exact (tsp_inv_init A)|]. split.
      - intros l r Hin. destruct (HN l r Hin) as [N1 N2].
        split; [exact N1|]. split; [exact N2|]. exact (tp_ax _ _ _ Hin).
      - intros z u []. }
    destruct (Hall Hi H) as [_ [_ Hres]]. exact Hres.
  Qed.

  Lemma tn_value_prov (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) (t : ttm) :
    NvEqs V Ty Sym Sk Att Obj (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    ts_value Att_eq_dec Sk_eq_dec R y = Some t ->
    tprov (talg_eqs A) (t_sk y) t.
  Proof.
    intros HN H Hv. unfold ts_value in Hv.
    destruct (look (ts_defs R) y) eqn:E.
    - injection Hv as <-. apply tsp_lookup_some in E.
      exact (proj2 (tn_defs_prov A reduction R HN H _ _ E)).
    - destruct (mem y (talg_sks (ts_talg R))) eqn:Em; [|discriminate].
      injection Hv as <-. apply tp_refl. constructor.
  Qed.

  (* Applying the final substitution to a variable-free term is provable. *)
  Lemma tn_simpl_prov (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (t : ttm) :
    NvEqs V Ty Sym Sk Att Obj (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    nv t -> tprov (talg_eqs A) t (simp (ts_defs R) t).
  Proof.
    intros HN H Nt. apply tp_simpl; [|exact Nt].
    intros z u Hz. exact (proj2 (tn_defs_prov A reduction R HN H z u Hz)).
  Qed.

End Tn.
