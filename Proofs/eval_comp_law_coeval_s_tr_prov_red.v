(* Helpers for ecl_cv_tr_prov.
   cv_tr_prov_reduce: the generic induction of the skeleton specialised
   to a "translation" TR from ground terms of one theory to terms of
   another, read at a parameter u.  If TR keeps entity sorts (tr_sort)
   and sends symbol and attribute applications to an unsorted variable,
   then TR maps provable equalities of entity terms to provable
   equalities, given the two remaining cases: foreign keys (H_fk) and
   ground instances of axioms (H_ax). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.base_decide_sound
  Proofs.eval_comp_law_coeval_s_tr_prov_skel.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Red.
  Variables V Ty Sym Obj : Type.
  Variables En2 Fk2 Att2 G2 K2 : Type.
  Variables En1 Fk1 Att1 G1 K1 : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable G2_eq_dec   : forall x y : G2,   {x = y} + {x <> y}.
  Variable K2_eq_dec   : forall x y : K2,   {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable G1_eq_dec   : forall x y : G1,   {x = y} + {x <> y}.
  Variable K1_eq_dec   : forall x y : K1,   {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.

  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 G2 K2 Obj).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 G1 K1 Obj).
  Variable th2 : kb_theory V Ty En2 Sym Fk2 Att2 G2 K2 Obj.
  Variable th1 : kb_theory V Ty En1 Sym Fk1 Att1 G1 K1 Obj.

  Local Abbreviation SO2 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2).
  Local Abbreviation PV2 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2).
  Local Abbreviation MORPH2 := (ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2).
  Local Abbreviation SO1 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En1_eq_dec th1).
  Local Abbreviation PV1 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En1_eq_dec th1).

  Variable TR : tm2 -> V -> tm1.
  Variable Blk : En2 -> V -> En1 -> Prop.

  Hypothesis tr_sort : forall e2 r u en,
    SO2 [] r = Some (inr e2) -> Blk e2 u en -> SO1 [] (TR r u) = Some (inr en).
  Hypothesis tr_sym : forall f ts u, TR (t_sym f ts) u = t_var u.
  Hypothesis tr_att : forall a x u, TR (t_att a x) u = t_var u.

  Definition cv_tr_prov_Psi (s : (Ty + En2)%type) (t t' : tm2) : Prop :=
    match s with
    | inl _ => True
    | inr e2 => forall u en, Blk e2 u en -> PV1 [] (TR t u) (TR t' u)
    end.

  Hypothesis H_fk : forall k a a' s s0,
    SO2 [] (t_fk k a) = Some s -> SO2 [] (t_fk k a') = Some s ->
    SO2 [] a = Some s0 -> cv_tr_prov_Psi s0 a a' ->
    cv_tr_prov_Psi s (t_fk k a) (t_fk k a').
  Hypothesis H_ax : forall c l r s sg,
    In (c, l, r) (kb_eqs th2) -> sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2 c l
      = Some s ->
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2 c r
      = Some s ->
    MORPH2 [] c sg ->
    cv_tr_prov_Psi s (tm_subst sg l) (tm_subst sg r).

  Lemma cv_tr_prov_var_none1 (x : V) : SO1 [] (t_var x) = None.
  Proof. reflexivity. Qed.

  Lemma cv_tr_prov_subst_id (t : tm2) : tm_subst (fun x => t_var x) t = t.
  Proof.
    revert t.
    refine (term_induction_proof V Ty Sym Fk2 Att2 G2 K2 Obj _
              _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF.
      rewrite Proofs.eval_comp_law_coeval_s_tr_prov_skel.cv_tr_prov_subst_sym.
      f_equal. rewrite <- (map_id args) at 2. apply map_ext_in.
      intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.

  Lemma cv_tr_prov_var_none2 (x : V) : SO2 [] (t_var x) = None.
  Proof. reflexivity. Qed.

  (* A term with a sort in the empty context has no variables. *)
  Lemma cv_tr_prov_subst_ground (sg : V -> tm2) : forall (t : tm2) s,
    SO2 [] t = Some s -> tm_subst sg t = t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 G2 K2 Obj _
              _ _ _ _ _ _ _).
    - intros x s H. rewrite cv_tr_prov_var_none2 in H. discriminate H.
    - intros f args HF s H.
      rewrite Proofs.eval_comp_law_coeval_s_tr_prov_skel.cv_tr_prov_subst_sym.
      f_equal. rewrite <- (map_id args) at 2. apply map_ext_in.
      intros a Ha. rewrite Forall_forall in HF.
      destruct (Proofs.base_decide_sound.ksort_args V Ty En2 Sym Fk2 Att2 G2 K2
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec G2_eq_dec
        K2_eq_dec Obj_eq_dec En2_eq_dec (kb_syms th2) [] _ s H a Ha) as [s' Hs'].
      exact (HF a Ha s' Hs').
    - intros a u IH s H. cbn [tm_subst].
      destruct (Proofs.base_decide_sound.ksort_args V Ty En2 Sym Fk2 Att2 G2 K2
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec G2_eq_dec
        K2_eq_dec Obj_eq_dec En2_eq_dec (kb_syms th2) [] _ s H u
        (or_introl eq_refl)) as [s' Hs'].
      rewrite (IH s' Hs'). reflexivity.
    - intros k u IH s H. cbn [tm_subst].
      destruct (Proofs.base_decide_sound.ksort_args V Ty En2 Sym Fk2 Att2 G2 K2
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec G2_eq_dec
        K2_eq_dec Obj_eq_dec En2_eq_dec (kb_syms th2) [] _ s H u
        (or_introl eq_refl)) as [s' Hs'].
      rewrite (IH s' Hs'). reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.

  Theorem cv_tr_prov_reduce : forall e2 r r' u en,
    SO2 [] r = Some (inr e2) -> PV2 [] r r' -> Blk e2 u en ->
    PV1 [] (TR r u) (TR r' u).
  Proof.
    intros e2 r r' u en Hs Hp Hb.
    assert (HP : cv_tr_prov_Psi (inr e2) r r').
    { pose proof (Proofs.eval_comp_law_coeval_s_tr_prov_skel.cv_tr_prov_skel
        V Ty En2 Sym Fk2 Att2 G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En2_eq_dec th2
        cv_tr_prov_Psi) as SK.
      assert (X : cv_tr_prov_Psi (inr e2)
                    (tm_subst (fun x => t_var x) r)
                    (tm_subst (fun x => t_var x) r')).
      { apply SK with (c := []).
        - (* refl *)
          intros t [ty|e] Ht; cbn; [exact I|].
          intros u0 en0 Hb0.
          eapply pv_refl;
            [apply Proofs.base_decide_sound.ctx_decl_nil
            | exact (tr_sort e t u0 en0 Ht Hb0)].
        - intros [ty|e] t t' H; cbn in *; [exact I|].
          intros u0 en0 Hb0. apply pv_symm. exact (H u0 en0 Hb0).
        - intros [ty|e] t t' t'' H1 H2; cbn in *; [exact I|].
          intros u0 en0 Hb0. eapply pv_trans;
            [exact (H1 u0 en0 Hb0) | exact (H2 u0 en0 Hb0)].
        - exact H_fk.
        - intros f ts us [ty|e] H1 H2; cbn; [exact I|].
          intros u0 en0 Hb0. exfalso.
          pose proof (tr_sort e _ u0 en0 H1 Hb0) as Z.
          rewrite tr_sym, cv_tr_prov_var_none1 in Z. discriminate.
        - intros a x x' [ty|e] H1 H2; cbn; [exact I|].
          intros u0 en0 Hb0. exfalso.
          pose proof (tr_sort e _ u0 en0 H1 Hb0) as Z.
          rewrite tr_att, cv_tr_prov_var_none1 in Z. discriminate.
        - exact H_ax.
        - exact Hp.
        - exact Hs.
        - intros x s0 H0. exact H0. }
      rewrite !cv_tr_prov_subst_id in X. exact X. }
    exact (HP u en Hb).
  Qed.
End Red.

