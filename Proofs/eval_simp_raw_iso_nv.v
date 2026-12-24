(* Helper file for eval-simp-raw-iso: variable-freeness of the simplifier's
   definitions and equations, and eval_reprT on variable-free terms. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify Proofs.base_talg_simplify.
From CqlCoq Require Spec.eval_trans.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section NV.
  Variables V Ty Sym Sk Att Obj : Type.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation sub := (ts_subst V Ty Sym Sk Att Obj).

  (* no variable occurs *)
  Inductive Nv : ttm -> Prop :=
  | nv_sym f args : Forall Nv args -> Nv (t_sym f args)
  | nv_sk y : Nv (t_sk y)
  | nv_obj o ty : Nv (t_obj o ty).

  Lemma nv_args (args : list ttm) (g : ttm -> ttm) :
    Forall (fun a => Nv a -> Nv (g a)) args -> Forall Nv args ->
    Forall Nv (map g args).
  Proof.
    intros H1 H2. rewrite Forall_forall in *. intros x Hx.
    apply in_map_iff in Hx as (a & <- & Ha). apply H1; auto.
  Qed.

  Lemma nv_simpl (s : sub) (t : ttm) :
    (forall z u, In (z, u) s -> Nv u) -> Nv t ->
    Nv (ts_simpl Att_eq_dec Sk_eq_dec s t).
  Proof.
    intros Hs. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intro H.
    - inversion H.
    - cbn [ts_simpl]. constructor. inversion H; subst.
      exact (nv_args args _ IH H1).
    - cbn [ts_simpl]. destruct (ts_lookup Att_eq_dec Sk_eq_dec s z) eqn:E.
      + apply tsp_lookup_some in E. exact (Hs _ _ E).
      + constructor.
    - constructor.
  Qed.

  Lemma nv_replace (y : tgen) (r t : ttm) :
    Nv r -> Nv t -> Nv (ts_replace Att_eq_dec Sk_eq_dec y r t).
  Proof.
    intros Hr. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intro H.
    - inversion H.
    - cbn [ts_replace]. constructor. inversion H; subst.
      exact (nv_args args _ IH H1).
    - cbn [ts_replace]. destruct (ts_gen_eqb Att_eq_dec Sk_eq_dec z y); [exact Hr|constructor].
    - constructor.
  Qed.

  Definition NvEqs (eqs : list (ttm * ttm)) : Prop :=
    forall l r, In (l, r) eqs -> Nv l /\ Nv r.
  Definition NvSub (s : sub) : Prop := forall z u, In (z, u) s -> Nv u.

  Lemma nv_define_all (eqs : list (ttm * ttm)) :
    NvEqs eqs ->
    forall st b st', NvSub (snd st) ->
      ts_define_all Att_eq_dec Sk_eq_dec st eqs = (b, st') -> NvSub (snd st').
  Proof.
    induction eqs as [|e es IH]; intros HE st b st' Hs H; cbn [ts_define_all] in H.
    - injection H as _ <-. exact Hs.
    - destruct (ts_define Att_eq_dec Sk_eq_dec st e) as [b1 st1] eqn:E1.
      destruct (ts_define_all Att_eq_dec Sk_eq_dec st1 es) as [b2 st2] eqn:E2.
      injection H as _ <-.
      assert (Hs1 : NvSub (snd st1)).
      { apply tsp_define_char in E1.
        destruct E1 as [[_ ->] | [_ [y [r [-> [_ [_ Hr]]]]]]]; [exact Hs|].
        destruct e as [l0 r0]. destruct (HE l0 r0 (or_introl eq_refl)) as [Hl Hr0].
        cbn [snd fst] in *.
        assert (Hr' : Nv r) by (destruct Hr as [Hr|Hr]; rewrite Hr; apply nv_simpl; auto).
        intros z u Hin. apply tsp_compose_in in Hin.
        destruct Hin as [(u0 & Hu0 & ->) | (-> & ->)].
        - apply nv_replace; [exact Hr' | exact (Hs _ _ Hu0)].
        - exact Hr'. }
      exact (IH (fun l r Hin => HE l r (or_intror Hin)) _ _ _ Hs1 E2).
  Qed.

  Lemma nv_round (A A' : talg V Ty Sym Sk Att Obj) (s s' : sub)
      V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec :
    NvEqs (talg_eqs A) /\ NvSub s ->
    ts_round V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A s
      = ts_changed A' s' ->
    NvEqs (talg_eqs A') /\ NvSub s'.
  Proof.
    intros [HE Hs] H. apply tsp_round_changed in H.
    destruct H as [Hd [cl Hr]].
    pose proof (nv_define_all _ HE (talg_sks A, s) _ _ Hs Hd) as Hs'. cbn [snd] in Hs'.
    split; [|exact Hs'].
    intros l r Hin.
    refine (tsp_rewrite_all_prop V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec (fun x => Nv (fst x) /\ Nv (snd x))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e Hin'. destruct e as [l0 r0]. destruct (HE l0 r0 Hin') as [H1 H2].
      cbn [fst snd]. split; apply nv_simpl; auto.
  Qed.

  Lemma nv_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
      (A : talg V Ty Sym Sk Att Obj) (reduction : Z) R :
    NvEqs (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      A reduction = ts_ok R ->
    NvSub (ts_defs R).
  Proof.
    intros HE H. unfold talg_simplify in H.
    refine (proj2 (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
       (fun A s => NvEqs (talg_eqs A) /\ NvSub s) _ _ _ _ _ _ (conj HE _) H)).
    - intros A0 s0 A' s' Hp Hr. exact (nv_round _ _ _ _ _ _ _ _ Hp Hr).
    - intros z u [].
  Qed.
End NV.

Section Rp.
  Variables V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation rtm :=
    (term V Ty Sym Fk2 Att2 row (talg_gen Sk Att1) Obj).

  Fixpoint rgo (l : list ttm) : list rtm + ttm :=
    match l with
    | [] => inl []
    | u :: us =>
        match (Spec.eval_trans.eval_reprT u : rtm + ttm) with
        | inr b => inr b
        | inl u' =>
            match rgo us with
            | inr b => inr b
            | inl us' => inl (u' :: us')
            end
        end
    end.

  Lemma reprT_sym f (args : list ttm) :
    (Spec.eval_trans.eval_reprT (t_sym f args) : rtm + ttm) =
    match rgo args with inr b => inr b | inl a => inl (t_sym f a) end.
  Proof. reflexivity. Qed.

  Lemma rgo_inl_nv (args : list ttm) us :
    (forall a us', In a args -> (Spec.eval_trans.eval_reprT a : rtm + ttm) = inl us' -> Nv V Ty Sym Sk Att1 Obj a) ->
    rgo args = inl us -> Forall (Nv V Ty Sym Sk Att1 Obj) args.
  Proof.
    revert us. induction args as [|a args IH]; intros us HI H; cbn [rgo] in H.
    - constructor.
    - destruct (Spec.eval_trans.eval_reprT a : rtm + ttm) as [u'|b] eqn:E1; [|discriminate].
      destruct (rgo args) as [us'|b] eqn:E2; [|discriminate].
      constructor.
      + exact (HI a u' (or_introl eq_refl) E1).
      + exact (IH us' (fun a0 u0 Ha => HI a0 u0 (or_intror Ha)) eq_refl).
  Qed.

  Lemma reprT_inl_nv (t : ttm) u :
    (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u -> Nv V Ty Sym Sk Att1 Obj t.
  Proof.
    revert u. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intros u H.
    - discriminate.
    - rewrite reprT_sym in H.
      destruct (rgo args) as [a|b] eqn:E; [|discriminate].
      constructor. apply rgo_inl_nv with (us := a); [|exact E].
      intros a0 us' Ha E0. rewrite Forall_forall in IH. exact (IH a0 Ha us' E0).
    - constructor.
    - constructor.
  Qed.

  Lemma rgo_nv (args : list ttm) :
    Forall (fun a => Nv V Ty Sym Sk Att1 Obj a ->
              exists u, (Spec.eval_trans.eval_reprT a : rtm + ttm) = inl u) args ->
    Forall (Nv V Ty Sym Sk Att1 Obj) args ->
    exists us, rgo args = inl us.
  Proof.
    induction args as [|a args IH]; intros H1 H2; cbn [rgo].
    - eexists; reflexivity.
    - inversion H1; subst. inversion H2; subst.
      destruct (H3 H5) as [u E]. rewrite E.
      destruct (IH H4 H6) as [us E2]. rewrite E2. eexists; reflexivity.
  Qed.

  Lemma nv_reprT_inl (t : ttm) :
    Nv V Ty Sym Sk Att1 Obj t -> exists u, (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u.
  Proof.
    induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intro H.
    - inversion H.
    - inversion H; subst. destruct (rgo_nv args IH H1) as [us E].
      rewrite reprT_sym, E. eexists; reflexivity.
    - eexists; reflexivity.
    - eexists; reflexivity.
  Qed.
End Rp.

Section EqsNv.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma esm_inl {A B : Type} (f : A -> B + talg_term V Ty Sym Sk Att1 Obj) (l : list A) xs :
    Spec.eval_trans.eval_sum_map f l = inl xs ->
    forall a, In a l -> exists x, f a = inl x.
  Proof.
    revert xs. induction l as [|a l IH]; intros xs H a0 Ha; [destruct Ha|].
    cbn [Spec.eval_trans.eval_sum_map] in H.
    destruct (f a) as [x|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
    destruct Ha as [<-|Ha].
    - exists x. exact E1.
    - exact (IH xs' eq_refl a0 Ha).
  Qed.

  Lemma eqs_nv (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) e :
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o = inl e ->
    NvEqs V Ty Sym Sk Att1 Obj (talg_eqs (Spec.eval_inst.evo_talg o)).
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs. intro H.
    destruct (Spec.eval_trans.eval_sum_map _ _) as [g2|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (talg_eqs _)) as [g3|b] eqn:E2; [|discriminate].
    intros l r Hin.
    destruct (esm_inl _ _ _ E2 (l, r) Hin) as [x Hx]. cbn [fst snd] in Hx.
    destruct (Spec.eval_trans.eval_reprT l : term V Ty Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj + _) as [a|b] eqn:E3; [|discriminate].
    destruct (Spec.eval_trans.eval_reprT r : term V Ty Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj + _) as [b'|b] eqn:E4; [|discriminate].
    split; [exact (reprT_inl_nv _ _ _ _ _ _ _ _ _ _ _ l _ E3) | exact (reprT_inl_nv _ _ _ _ _ _ _ _ _ _ _ r _ E4)].
  Qed.
End EqsNv.
