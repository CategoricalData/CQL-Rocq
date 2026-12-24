(* sd-natural: step_commute of the G3L split.
   Proof of Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_commute. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_mapping Spec.base_schema Spec.base_translate Spec.base_instance Spec.base_transform.
From CqlCoq Require Spec.base_transform_id_comp.
From CqlCoq Require Proofs.sd_nat_lits_g3_iface.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section TermInd.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Lemma term_ind_all (P : tm -> Prop)
    (Hv : forall x, P (t_var x))
    (Hs : forall f args, Forall P args -> P (t_sym f args))
    (Ha : forall a t, P t -> P (t_att a t))
    (Hf : forall k t, P t -> P (t_fk k t))
    (Hg : forall g, P (t_gen g))
    (Hk : forall s, P (t_sk s))
    (Ho : forall o ty, P (t_obj o ty)) : forall t, P t.
  Proof.
    refine (fix IH t := match t with
      | t_var x => Hv x
      | t_sym f args => Hs f args
          ((fix go l : Forall P l := match l with
              | [] => Forall_nil _
              | x :: l' => Forall_cons x (IH x) (go l') end) args)
      | t_att a t => Ha a t (IH t)
      | t_fk k t => Hf k t (IH t)
      | t_gen g => Hg g
      | t_sk s => Hk s
      | t_obj o ty => Ho o ty end).
  Defined.
End TermInd.

Section Commute.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable T : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj.

  Local Notation tf_apply := (tf_apply Gen1_eq_dec Sk1_eq_dec).

  Definition tfa_args (args : list (term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj))
    (TT : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :=
    (fix go (xs : list (term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj)) {struct xs}
       : list (term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
       match xs with
       | [] => inl []
       | x :: xs' =>
           match tf_apply TT x with
           | inr e => inr e
           | inl y => match go xs' with
                      | inl ys => inl (y :: ys) | inr e => inr e end
           end
       end) args.

  Lemma apply_path_tf : forall (p : list Fk2) r lr,
    tf_apply T r = inl lr ->
    tf_apply T (apply_path p r) = inl (apply_path p lr).
  Proof.
    induction p as [|k p IH]; intros r lr H; simpl in *; [exact H|].
    apply IH. simpl. rewrite H. reflexivity.
  Qed.

  (* lifted schema terms: substitution of x by r commutes with tf_apply *)
  Lemma subst_lift_tf : forall x (r : term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj)
      (lr' : term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj),
    tf_apply T r = inl lr' ->
    forall s : sch_term V Ty Sym Fk2 Att2 Obj,
      tf_apply T (term_subst1 V_eq_dec x r (sch_term_lift s))
      = inl (term_subst1 V_eq_dec x lr' (sch_term_lift s)).
  Proof.
    intros x r lr' H s.
    induction s as [y|f args IH|a s IH|k s IH|g|g|o ty] using term_ind_all; simpl.
    - destruct (V_eq_dec x y); [exact H | reflexivity].
    - assert (Hl : tfa_args (map (term_subst1 V_eq_dec x r) (map sch_term_lift args)) T
             = inl (map (term_subst1 V_eq_dec x lr') (map sch_term_lift args))).
      { induction IH as [|s0 ss H0 _ IH2]; [reflexivity|].
        simpl. rewrite H0. rewrite IH2. reflexivity. }
      change (match tfa_args (map (term_subst1 V_eq_dec x r) (map sch_term_lift args)) T with
              | inl ys => inl (t_sym f ys) | inr e => inr e end
        = inl (t_sym f (map (term_subst1 V_eq_dec x lr') (map sch_term_lift args)))).
      rewrite Hl. reflexivity.
    - rewrite IH. reflexivity.
    - rewrite IH. reflexivity.
    - destruct g.
    - destruct g.
    - reflexivity.
  Qed.

  Definition mta_args {Gx Sx : Type} (args : list (term V Ty Sym Fk1 Att1 Gx Sx Obj)) :=
    (fix trans_args (l : list (term V Ty Sym Fk1 Att1 Gx Sx Obj)) {struct l}
       : sum (list (term V Ty Sym Fk2 Att2 Gx Sx Obj)) (trans_error Fk1 Att1) :=
       match l with
       | [] => inl []
       | x :: l' =>
           match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
           | tr_err e => inr e
           | tr_ok r => match trans_args l' with
                        | inr e => inr e
                        | inl rs => inl (r :: rs) end
           end
       end) args.

  Lemma mta_cons : forall {Gx Sx : Type} x (xs : list (term V Ty Sym Fk1 Att1 Gx Sx Obj)),
    mta_args (x :: xs) =
    match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
    | tr_err e => inr e
    | tr_ok r => match mta_args xs with inr e => inr e | inl rs => inl (r :: rs) end
    end.
  Proof. reflexivity. Qed.

  Variable h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj.
  Variables (G : list (Gen1 * En1)) (Ss : list (Sk1 * Ty)).

  Definition tfa1_args (args : list (term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)) :=
    (fix go (xs : list (term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)) {struct xs}
       : list (term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
       match xs with
       | [] => inl []
       | x :: xs' =>
           match tf_apply h x with
           | inr e => inr e
           | inl y => match go xs' with
                      | inl ys => inl (y :: ys) | inr e => inr e end
           end
       end) args.

  Lemma tfa1_cons : forall x xs,
    tfa1_args (x :: xs) =
    match tf_apply h x with
    | inr e => inr e
    | inl y => match tfa1_args xs with inl ys => inl (y :: ys) | inr e => inr e end
    end.
  Proof. reflexivity. Qed.

  Lemma tfa_cons : forall x xs,
    tfa_args (x :: xs) T =
    match tf_apply T x with
    | inr e => inr e
    | inl y => match tfa_args xs T with inl ys => inl (y :: ys) | inr e => inr e end
    end.
  Proof. reflexivity. Qed.

  Hypothesis HG : forall g, has_key G g ->
       exists v u,
         tf_gen_img Gen1_eq_dec h g = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_gen_img Gen1_eq_dec T g = Some u.
  Hypothesis HS : forall k, has_key Ss k ->
       exists v u,
         tf_sk_img Sk1_eq_dec h k = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_sk_img Sk1_eq_dec T k = Some u.

  Local Notation nm := (@Spec.base_transform_id_comp.tm_names_in V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj G Ss).

  Lemma names_sym : forall f args,
    nm (t_sym f args) ->
    Forall (nm) args.
  Proof.
    intros f args H. unfold Spec.base_transform_id_comp.tm_names_in in *.
    simpl in H. induction args as [|x xs IH]; [constructor|].
    simpl in H. destruct H as [H1 H2]. constructor; [exact H1|exact (IH H2)].
  Qed.

  Lemma commute_main : forall a,
    nm a ->
    forall a' l0,
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok a' ->
    tf_apply h a = inl l0 ->
    exists l, tf_apply T a' = inl l /\
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M l0 = tr_ok l.
  Proof.
    intros a. induction a as [x|f args IH|a0 t IH|k t IH|g|s|o ty] using term_ind_all;
      intros Hn a' l0 Hm Ha.
    - simpl in *. injection Hm as <-. injection Ha as <-. eexists; split; reflexivity.
    - apply names_sym in Hn.
      change (match mta_args args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end
              = tr_ok a') in Hm.
      change (match tfa1_args args with inr e => inr e | inl ys => inl (t_sym f ys) end
              = inl l0) in Ha.
      destruct (mta_args args) as [rs|e] eqn:Hr; [|discriminate].
      destruct (tfa1_args args) as [ls|e] eqn:Hl; [|discriminate].
      injection Hm as <-. injection Ha as <-.
      assert (Hgen : forall (args : list (term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)),
        Forall (fun a => nm a ->
          forall a' l0, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok a' ->
            tf_apply h a = inl l0 ->
            exists l, tf_apply T a' = inl l /\
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M l0 = tr_ok l) args ->
        Forall (nm) args ->
        forall rs ls, mta_args args = inl rs -> tfa1_args args = inl ls ->
        exists ys, tfa_args rs T = inl ys /\ mta_args ls = inl ys).
      { clear. intros args0 F1. induction F1 as [|x xs Hx _ IHx]; intros F2 rs ls Hr Hl.
        - simpl in *. injection Hr as <-. injection Hl as <-. exists []. split; reflexivity.
        - inversion F2; subst. 
          rewrite mta_cons in Hr. rewrite tfa1_cons in Hl.
          destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x) as [r|e] eqn:Er; [|discriminate].
          destruct (mta_args xs) as [rs'|e] eqn:Er'; [|discriminate].
          destruct (tf_apply h x) as [y|e] eqn:Ey; [|discriminate].
          destruct (tfa1_args xs) as [ls'|e] eqn:El'; [|discriminate].
          injection Hr as <-. injection Hl as <-.
          destruct (Hx H1 r y eq_refl eq_refl) as [lr [Hlr Hml]].
          destruct (IHx H2 rs' ls' eq_refl eq_refl) as [ys' [Hys Hmy]].
          exists (lr :: ys'). split.
          + rewrite tfa_cons, Hlr, Hys. reflexivity.
          + rewrite mta_cons, Hml, Hmy. reflexivity. }
      destruct (Hgen args IH Hn rs ls Hr Hl) as [ys [Hys Hmy]].
      exists (t_sym f ys). split.
      + change (match tfa_args rs T with inl ys => inl (t_sym f ys) | inr e => inr e end = inl (t_sym f ys)).
        rewrite Hys. reflexivity.
      + change (match mta_args ls with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end = tr_ok (t_sym f ys)).
        rewrite Hmy. reflexivity.
    - (* attribute *)
      simpl in Hm, Ha. 
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t) as [r|e] eqn:Er; [|discriminate].
      destruct (map_att_img Att1_eq_dec M a0) as [img|] eqn:Ei; [|discriminate].
      destruct (tf_apply h t) as [l1|e] eqn:El; [|discriminate].
      injection Hm as <-. injection Ha as <-.
      destruct (IH Hn r l1 eq_refl eq_refl) as [lr [Hlr Hml]].
      exists (term_subst1 V_eq_dec (ai_var img) lr (sch_term_lift (ai_term img))). split.
      + simpl. apply subst_lift_tf; exact Hlr.
      + simpl. rewrite Hml, Ei. reflexivity.
    - (* foreign key *)
      simpl in Hm, Ha.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t) as [r|e] eqn:Er; [|discriminate].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ei; [|discriminate].
      destruct (tf_apply h t) as [l1|e] eqn:El; [|discriminate].
      injection Hm as <-. injection Ha as <-.
      destruct (IH Hn r l1 eq_refl eq_refl) as [lr [Hlr Hml]].
      exists (apply_path path lr). split.
      + apply apply_path_tf; exact Hlr.
      + simpl. rewrite Hml, Ei. reflexivity.
    - (* generator *)
      simpl in Hn, Hm, Ha. injection Hm as <-.
      destruct (HG g Hn) as [v [u [H1 [H2 H3]]]].
      rewrite H1 in Ha. injection Ha as <-.
      exists u. split; [simpl; rewrite H3; reflexivity | exact H2].
    - simpl in Hn, Hm, Ha. injection Hm as <-.
      destruct (HS s Hn) as [v [u [H1 [H2 H3]]]].
      rewrite H1 in Ha. injection Ha as <-.
      exists u. split; [simpl; rewrite H3; reflexivity | exact H2].
    - simpl in *. injection Hm as <-. injection Ha as <-. eexists; split; reflexivity.
  Qed.
End Commute.

Lemma sdnl_g3_step_commute_proof : Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_commute.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M h T G Ss a a' l0 HG HS Hn Hm Ha.
  exact (commute_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M T h G Ss HG HS a Hn a' l0 Hm Ha).
Qed.

Print Assumptions sdnl_g3_step_commute_proof.
