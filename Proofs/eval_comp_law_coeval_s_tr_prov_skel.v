(* Skeleton of ecl_cv_tr_prov.
   A generic induction on base_decide_sound.provable: a relation Psi on
   ground terms, indexed by sort, that is reflexive on sorted terms,
   symmetric, transitive, closed under foreign keys, holds at the
   (substituted) axioms and trivially at symbol and attribute
   applications, holds at every ground instance of every derivation
   whose left side has a sort.  Nothing here mentions co-eval. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Skel.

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
  Local Abbreviation srt := (Ty + En)%type.
  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.

  Local Abbreviation SO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th).
  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th).
  Local Abbreviation MORPH := (ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th).

  (* Substitutions compose. *)
  Lemma cv_tr_prov_subst_sym (s : V -> tm) f args :
    tm_subst s (t_sym f args) = t_sym f (map (tm_subst s) args).
  Proof. reflexivity. Qed.

  Lemma cv_tr_prov_subst_comp (s1 s2 : V -> tm) (t : tm) :
    tm_subst s1 (tm_subst s2 t) = tm_subst (fun x => tm_subst s1 (s2 x)) t.
  Proof.
    revert t.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj _
              _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF.
      rewrite cv_tr_prov_subst_sym, !cv_tr_prov_subst_sym.
      f_equal. rewrite map_map. apply map_ext_in.
      intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.

  Lemma cv_tr_prov_fk_arg c k u s :
    SO c (t_fk k u) = Some s -> exists s1, SO c u = Some s1.
  Proof.
    intro H. unfold sort_of in H. cbn [kb_sort] in H.
    match type of H with
    | context [match sym_lookup ?a ?b ?c0 ?d ?e ?f ?g ?h ?i ?j ?k0 ?l ?m ?n
                 ?o ?p ?q with _ => _ end] =>
        destruct (sym_lookup a b c0 d e f g h i j k0 l m n o p q)
          as [[[|a1 [|b1 l1]] r]|]
    end; try discriminate.
    destruct (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) c u) as [s1|]
      eqn:E; [|discriminate].
    exists s1. unfold sort_of. exact E.
  Qed.

  Lemma cv_tr_prov_srt_eqb_true (a b : srt) :
    srt_eqb Ty_eq_dec En_eq_dec a b = true -> a = b.
  Proof.
    destruct a as [a|a], b as [b|b]; cbn; try discriminate;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      intro H; try discriminate; subst; reflexivity.
  Qed.

  (* Two foreign-key terms of one sort have arguments of one sort. *)
  Lemma cv_tr_prov_fk_arg_eq c k u u' s :
    SO c (t_fk k u) = Some s -> SO c (t_fk k u') = Some s ->
    exists s1, SO c u = Some s1 /\ SO c u' = Some s1.
  Proof.
    unfold sort_of. cbn [kb_sort]. revert u u'.
    match goal with
    | |- context [match sym_lookup ?a ?b ?c0 ?d ?e ?f ?g ?h ?i ?j ?k0 ?l ?m ?n
                 ?o ?p ?q with _ => _ end] =>
        destruct (sym_lookup a b c0 d e f g h i j k0 l m n o p q)
          as [[[|a1 [|b1 l1]] r]|]
    end; intros u u' H1 H2; try discriminate.
    destruct (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) c u) as [s1|]
      eqn:E1; [|discriminate].
    destruct (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) c u') as [s2|]
      eqn:E2; [|discriminate].
    destruct (srt_eqb Ty_eq_dec En_eq_dec a1 s1) eqn:B1; [|discriminate].
    destruct (srt_eqb Ty_eq_dec En_eq_dec a1 s2) eqn:B2; [|discriminate].
    exists a1.
    pose proof (cv_tr_prov_srt_eqb_true _ _ B1) as X1.
    pose proof (cv_tr_prov_srt_eqb_true _ _ B2) as X2.
    subst. split; reflexivity.
  Qed.

  Section Ind.
    Variable Psi : srt -> tm -> tm -> Prop.
    Hypothesis H_refl : forall t s, SO [] t = Some s -> Psi s t t.
    Hypothesis H_symm : forall s t t', Psi s t t' -> Psi s t' t.
    Hypothesis H_trans : forall s t t' t'', Psi s t t' -> Psi s t' t'' ->
      Psi s t t''.
    Hypothesis H_fk : forall k u u' s s0,
      SO [] (t_fk k u) = Some s -> SO [] (t_fk k u') = Some s ->
      SO [] u = Some s0 -> Psi s0 u u' -> Psi s (t_fk k u) (t_fk k u').
    Hypothesis H_sym : forall f ts us s,
      SO [] (t_sym f ts) = Some s -> SO [] (t_sym f us) = Some s ->
      Psi s (t_sym f ts) (t_sym f us).
    Hypothesis H_att : forall a u u' s,
      SO [] (t_att a u) = Some s -> SO [] (t_att a u') = Some s ->
      Psi s (t_att a u) (t_att a u').
    Hypothesis H_ax : forall c l r s sg,
      In (c, l, r) (kb_eqs th) -> SO c l = Some s -> SO c r = Some s ->
      MORPH [] c sg ->
      Psi s (tm_subst sg l) (tm_subst sg r).

    (* The sort of a term in context c, kept by an instance. *)
    Lemma cv_tr_prov_sort_inst c sg t s :
      MORPH [] c sg -> SO c t = Some s -> SO [] (tm_subst sg t) = Some s.
    Proof.
      intros Hm Hs.
      pose proof (sort_subst V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En_eq_dec th [] c sg Hm t) as E.
      rewrite Hs in E. rewrite E; [reflexivity | discriminate].
    Qed.

    Lemma cv_tr_prov_morph_comp c d sg sg' :
      MORPH c d sg -> MORPH [] c sg' ->
      MORPH [] d (fun x => tm_subst sg' (sg x)).
    Proof.
      intros H1 H2 x s Hx.
      pose proof (H1 x s Hx) as E.
      exact (cv_tr_prov_sort_inst c sg' (sg x) s H2 E).
    Qed.

    Theorem cv_tr_prov_skel : forall c t t',
      PV c t t' -> forall s sg, SO c t = Some s -> MORPH [] c sg ->
      Psi s (tm_subst sg t) (tm_subst sg t').
    Proof.
      intros c t t' H.
      induction H as [c t s0 Hd Hs0 | c t t' Hp IH
                     | c t t' t'' Hp1 IH1 Hp2 IH2
                     | c l r s0 Hin Hd H1 H2 | c f ts us s0 Hd Hargs H1 H2
                     | c a u u' s0 Hp IH H1 H2 | c k u u' s0 Hp IH H1 H2
                     | gamma theta t t' sg0 Hp IH Hd Hm0];
        intros s sg Hs Hm.
      - (* refl *)
        assert (E : s = s0) by congruence. subst s0.
        apply H_refl. exact (cv_tr_prov_sort_inst c sg t s Hm Hs).
      - (* symm *)
        pose proof (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
          Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec En_eq_dec th c t t' Hp) as [_ [s1 [A B]]].
        apply H_symm. apply IH; [|exact Hm]. congruence.
      - (* trans *)
        pose proof (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
          Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec En_eq_dec th c t t' Hp1) as [_ [s1 [A B]]].
        apply H_trans with (t' := tm_subst sg t').
        + apply IH1; assumption.
        + apply IH2; [congruence | exact Hm].
      - (* ax *)
        assert (E : s = s0) by congruence. subst s0.
        eapply H_ax; eassumption.
      - (* sym *)
        assert (E : s = s0) by congruence. subst s0.
        cbn [tm_subst]. apply H_sym.
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H1) as X.
          cbn [tm_subst] in X. exact X.
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H2) as X.
          cbn [tm_subst] in X. exact X.
      - (* att *)
        assert (E : s = s0) by congruence. subst s0.
        cbn [tm_subst]. apply H_att.
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H1) as X.
          cbn [tm_subst] in X. exact X.
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H2) as X.
          cbn [tm_subst] in X. exact X.
      - (* fk *)
        assert (E : s = s0) by congruence. subst s0.
        cbn [tm_subst].
        destruct (cv_tr_prov_fk_arg c k u s H1) as [s1 Eu].
        eapply H_fk with (s0 := s1).
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H1) as X.
          cbn [tm_subst] in X. exact X.
        + pose proof (cv_tr_prov_sort_inst c sg _ s Hm H2) as X.
          cbn [tm_subst] in X. exact X.
        + exact (cv_tr_prov_sort_inst c sg u s1 Hm Eu).
        + exact (IH s1 sg Eu Hm).
      - (* subst *)
        pose proof (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
          Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
          Obj_eq_dec En_eq_dec th theta t t' Hp) as [_ [s1 [A B]]].
        pose proof (sort_subst V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          En_eq_dec th gamma theta sg0 Hm0 t) as E.
        assert (E1 : SO theta t = Some s1) by exact A.
        unfold sort_of in *.
        rewrite E1 in E. rewrite (E ltac:(discriminate)) in Hs.
        assert (E2 : s1 = s) by congruence. subst s1.
        rewrite !cv_tr_prov_subst_comp.
        apply IH; [exact E1 |].
        exact (cv_tr_prov_morph_comp gamma theta sg0 sg Hm0 Hm).
    Qed.
  End Ind.
End Skel.
