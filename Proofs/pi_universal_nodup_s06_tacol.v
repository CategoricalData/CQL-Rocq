(* Helpers for pun6t_core_col (pi-universal-nodup).
   Generic facts about col_ts_lift (a typeside term read in a bigger term
   type): it is injective, trans_x / delta_embed / tf_apply leave it as it
   is, it keeps has_type_type and typing; and an equation of talg_col_eqs
   with ground context is kept by it. Nothing admitted. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_typeside_check Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.delta_inst Spec.base_transform
  Spec.base_instance.
From CqlCoq Require Import Proofs.base_term Proofs.talg_nf_sorts.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Lift.
  Context {V Ty Sym Obj : Type}.
  Local Abbreviation tsT := (term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj).

  Lemma tcl_inj {Fk Att Gen Sk : Type} (u : tsT) : forall v : tsT,
    @col_ts_lift V Ty Sym Fk Att Gen Sk Obj u = col_ts_lift v -> u = v.
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => forall v : tsT,
         @col_ts_lift V Ty Sym Fk Att Gen Sk Obj u = col_ts_lift v -> u = v)
      _ _ _ _ _ _ _ u).
    - intros x v H. destruct v as [y|g args|a|k|g|s|o ty]; cbn in H;
        try discriminate H; try destruct a; try destruct k; try destruct g; try destruct s.
      injection H as ->. reflexivity.
    - intros f args IH v H. destruct v as [y|g args'|a|k|g|s|o ty]; cbn in H;
        try discriminate H; try destruct a; try destruct k; try destruct g; try destruct s.
      injection H as -> Hargs. f_equal.
      revert args' Hargs. induction IH as [|u0 us Pu Pus IHus]; intros args' Hargs.
      + destruct args'; [reflexivity|discriminate Hargs].
      + destruct args' as [|v0 vs]; [discriminate Hargs|].
        cbn [map] in Hargs. injection Hargs as H0 H1.
        rewrite (Pu v0 H0), (IHus vs H1). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty v H. destruct v as [y|g args'|a|k|g|s|o' ty']; cbn in H;
        try discriminate H; try destruct a; try destruct k; try destruct g; try destruct s.
      injection H as -> ->. reflexivity.
  Qed.

  Lemma tcl_hty {Fk Att Gen Sk Fk' Att' Gen' Sk' : Type} (u : tsT) :
    has_type_type (@col_ts_lift V Ty Sym Fk Att Gen Sk Obj u)
    = has_type_type (@col_ts_lift V Ty Sym Fk' Att' Gen' Sk' Obj u).
  Proof.
    destruct u as [y|f args|a|k|g|s|o ty]; try destruct a; try destruct k;
      try destruct g; try destruct s; reflexivity.
  Qed.

  Lemma tcl_trans_x {En Fk Att Gen Sk : Type} Fk_eq_dec Gen_eq_dec
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (u : tsT) :
    trans_x Fk_eq_dec Gen_eq_dec T (@col_ts_lift V Ty Sym Fk Att Gen Sk Obj u)
    = ta_ok (col_ts_lift u).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => trans_x Fk_eq_dec Gen_eq_dec T (@col_ts_lift V Ty Sym Fk Att Gen Sk Obj u)
                = ta_ok (col_ts_lift u))
      _ _ _ _ _ _ _ u).
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift]. rewrite tgo_sym.
      assert (G : tgo Fk_eq_dec Gen_eq_dec T (map col_ts_lift args)
                  = ta_ok (map col_ts_lift args)).
      { induction IH as [|u0 us Pu Pus IHus]; [reflexivity|].
        cbn [map tgo]. rewrite Pu, IHus. reflexivity. }
      rewrite G. reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty. reflexivity.
  Qed.
End Lift.

(* delta_embed on a lifted typeside term. *)
Section Embed.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Local Abbreviation emb := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Fixpoint tcl_dgo (ts : list (talg_term V Ty Sym Sk Att2 Obj))
      : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          (list (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj)) :=
    match ts with
    | [] => dl_ok []
    | u :: us =>
        dl_bind (emb u) (fun u' => dl_bind (tcl_dgo us) (fun us' => dl_ok (u' :: us')))
    end.

  Lemma tcl_dgo_sym f args :
    emb (t_sym f args) = dl_bind (tcl_dgo args) (fun args' => dl_ok (t_sym f args')).
  Proof. reflexivity. Qed.

  Lemma tcl_embed (u : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    forall e, emb (col_ts_lift u) = dl_ok e -> e = col_ts_lift u.
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => forall e, emb (col_ts_lift u) = dl_ok e -> e = col_ts_lift u)
      _ _ _ _ _ _ _ u).
    - intros x e H. discriminate H.
    - intros f args IH e H. cbn [col_ts_lift] in H. rewrite tcl_dgo_sym in H.
      assert (G : forall es, tcl_dgo (map col_ts_lift args) = dl_ok es ->
                             es = map col_ts_lift args).
      { clear H. induction IH as [|u0 us Pu Pus IHus]; intros es Hes.
        - cbn in Hes. injection Hes as <-. reflexivity.
        - cbn [map tcl_dgo] in Hes. unfold dl_bind in Hes at 1.
          destruct (emb (col_ts_lift u0)) as [e0|w] eqn:E0; [|discriminate Hes].
          unfold dl_bind in Hes.
          destruct (tcl_dgo (map col_ts_lift us)) as [es0|w] eqn:E1; [|discriminate Hes].
          injection Hes as <-. rewrite (Pu e0 eq_refl), (IHus es0 eq_refl). reflexivity. }
      unfold dl_bind in H.
      destruct (tcl_dgo (map col_ts_lift args)) as [es|w] eqn:E; [|discriminate H].
      injection H as <-. rewrite (G es eq_refl). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty e H. cbn in H. injection H as <-. reflexivity.
  Qed.
End Embed.

(* tf_apply on a lifted typeside term. *)
Section Apply.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Fixpoint tcl_ago (xs : list (term V Ty Sym Fk Att Gen1 Sk1 Obj))
      : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match tf_apply Gen1_eq_dec Sk1_eq_dec T x with
        | inr e => inr e
        | inl y => match tcl_ago xs' with inl ys => inl (y :: ys) | inr e => inr e end
        end
    end.

  Lemma tcl_ago_sym f args :
    tf_apply Gen1_eq_dec Sk1_eq_dec T (t_sym f args)
    = match tcl_ago args with inl ys => inl (t_sym f ys) | inr e => inr e end.
  Proof. reflexivity. Qed.

  Lemma tcl_tf (u : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    tf_apply Gen1_eq_dec Sk1_eq_dec T (col_ts_lift u) = inl (col_ts_lift u).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => tf_apply Gen1_eq_dec Sk1_eq_dec T (col_ts_lift u) = inl (col_ts_lift u))
      _ _ _ _ _ _ _ u).
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift]. rewrite tcl_ago_sym.
      assert (G : tcl_ago (map col_ts_lift args) = inl (map col_ts_lift args)).
      { induction IH as [|u0 us Pu Pus IHus]; [reflexivity|].
        cbn [map tcl_ago]. rewrite Pu, IHus. reflexivity. }
      rewrite G. reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty. reflexivity.
  Qed.
End Apply.

(* Typing of a lifted typeside term, ground context. *)
Section Typing.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.

  Lemma tcl_has_sort (S : base_sig Ty Sym)
      (u : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    td_sig D = S -> td_java_tys D = java_tys ->
    forall ty,
      has_sort obj_test (ts_decls java_tys S) [] no_en_ctx u (s_ty ty) ->
      has_sort obj_test D [] [] (@col_ts_lift V Ty Sym Fk Att Gen Sk Obj u) (s_ty ty).
  Proof.
    intros HS HJ. subst S. rewrite <- HJ.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => forall ty,
         has_sort obj_test (ts_decls (td_java_tys D) (td_sig D)) [] no_en_ctx u (s_ty ty) ->
         has_sort obj_test D [] [] (@col_ts_lift V Ty Sym Fk Att Gen Sk Obj u) (s_ty ty))
      _ _ _ _ _ _ _ u).
    - intros y ty H. inversion H; subst. exfalso. eapply tns_maps_nil. eassumption.
    - intros f args IH ty H. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HM end.
      match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HD end.
      cbn [col_ts_lift]. eapply hs_sym.
      + exact HM.
      + clear H HM HD. revert dom HF.
        induction IH as [|u0 us Pu Pus IHus]; intros dom0 HF0.
        * inversion HF0; subst. constructor.
        * inversion HF0 as [|? dd ? ds Hu Hus]; subst.
          constructor; [exact (Pu dd Hu)|exact (IHus ds Hus)].
      + cbn in HD |- *. exact HD.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty0 ty H. inversion H; subst.
      cbn [col_ts_lift]. eapply hs_obj.
      + eassumption.
      + eassumption.
      + match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HD end.
        cbn in HD |- *. exact HD.
  Qed.
End Typing.

(* An equation of talg_col_eqs with ground context and a type-sorted
   left side: its translation is among the result. *)
Section ColIncl.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation TE := (trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma tcl_col_eqs_incl T (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)) ce k k1 p :
    In ce es -> ceq_ctx ce = [] -> has_type_type (ceq_lhs ce) = Some true ->
    talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
    TE T (ceq_lhs ce) (ceq_rhs ce) = ta_ok k1 ->
    In p k1 -> In p k.
  Proof.
    intros Hin Hc Hh. revert k. induction es as [|c es IH]; intros k H E1 Hp.
    - destruct Hin.
    - cbn [talg_col_eqs] in H. destruct Hin as [<-|Hin].
      + rewrite Hc, Hh, E1 in H.
        destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec T es) as [k2|w]; [|discriminate H].
        injection H as <-. apply in_or_app. left. exact Hp.
      + destruct (ceq_ctx c) as [|c0 cs].
        * destruct (has_type_type (ceq_lhs c)) as [[|]|]; [| |discriminate H].
          -- destruct (TE T (ceq_lhs c) (ceq_rhs c)) as [k0|w]; [|discriminate H].
             destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec T es) as [k2|w] eqn:E2;
               [|discriminate H].
             injection H as <-. apply in_or_app. right. exact (IH Hin k2 eq_refl E1 Hp).
          -- exact (IH Hin k H E1 Hp).
        * exact (IH Hin k H E1 Hp).
  Qed.

  Lemma tcl_talg_of_incl sc C T A ce k1 p :
    In ce (col_eqs C) -> ceq_ctx ce = [] -> has_type_type (ceq_lhs ce) = Some true ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
    TE T (ceq_lhs ce) (ceq_rhs ce) = ta_ok k1 ->
    In p k1 -> In p (talg_eqs A).
  Proof.
    intros Hin Hc Hh H E1 Hp. unfold talg_of in H.
    destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)) as [e1|w] eqn:Ec;
      [|discriminate H].
    destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_schema.sch_eqs sc))
      as [e2|w]; [|discriminate H].
    injection H as <-. cbn [talg_eqs]. apply in_or_app. left.
    exact (tcl_col_eqs_incl T _ ce e1 k1 p Hin Hc Hh Ec E1 Hp).
  Qed.
End ColIncl.

Print Assumptions tcl_inj.
Print Assumptions tcl_trans_x.
Print Assumptions tcl_embed.
Print Assumptions tcl_tf.
Print Assumptions tcl_has_sort.
Print Assumptions tcl_talg_of_incl.
