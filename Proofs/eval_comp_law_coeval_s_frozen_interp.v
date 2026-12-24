(* Step ecl_cv_frozen_interp of eval-comp-law.
   Route: the transform h from qb_frozen S b to P with generator images
   a (on every generator of the FROM clause and of the WHERE terms) and
   label-null images t_var; tf_apply h = ecl_cv_subst a wherever it
   succeeds; then prov_eq_transform_cong_proof. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_saturate_correct Spec.base_transform Spec.base_transform_check
  Spec.base_schema Spec.rel_query Spec.prov_eq_transform_cong.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.prov_eq_transform_cong.

Set Warnings "-register-all".

Section CvFI.
  Context {V Ty Sym Fk Att Obj G2 K2 En : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable a : V -> term V Ty Sym Fk Att G2 K2 Obj.
  Variable h : transform V Ty En Sym Fk Att V V G2 K2 Obj.

  Definition cv_frozen_interp_gens (t : term V Ty Sym Fk Att V V Obj) : list V :=
    term_fold (X := list V) (fun _ => []) (fun _ _ => [])
      (fun _ l => concat l) (fun _ x => x) (fun _ x => x)
      (fun g => [g]) (fun _ => []) t.

  Definition cv_frozen_interp_sks (t : term V Ty Sym Fk Att V V Obj) : list V :=
    term_fold (X := list V) (fun _ => []) (fun _ _ => [])
      (fun _ l => concat l) (fun _ x => x) (fun _ x => x)
      (fun _ => []) (fun s => [s]) t.

  Definition cv_frozen_interp_args
      (args : list (term V Ty Sym Fk Att V V Obj))
      : list (term V Ty Sym Fk Att G2 K2 Obj) + tf_missing V V :=
    (fix go (xs : list (term V Ty Sym Fk Att V V Obj)) {struct xs}
       : list (term V Ty Sym Fk Att G2 K2 Obj) + tf_missing V V :=
       match xs with
       | [] => inl []
       | x :: xs' =>
           match tf_apply Vd Vd h x with
           | inr e => inr e
           | inl y =>
               match go xs' with
               | inl ys => inl (y :: ys)
               | inr e => inr e
               end
           end
       end) args.

  Lemma cv_frozen_interp_apply_sym f args :
    tf_apply Vd Vd h (t_sym f args) =
    match cv_frozen_interp_args args with
    | inl ys => inl (t_sym f ys)
    | inr e => inr e
    end.
  Proof. reflexivity. Qed.

  Lemma cv_frozen_interp_subst_sym f args :
    Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a (t_sym f args)
    = t_sym f (map (Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a) args).
  Proof. reflexivity. Qed.

  Lemma cv_frozen_interp_inv :
    (forall g u, tf_gen_img Vd h g = Some u -> u = a g) ->
    (forall s u, tf_sk_img Vd h s = Some u -> u = t_var s) ->
    forall t u, tf_apply Vd Vd h t = inl u ->
      u = Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a t.
  Proof.
    intros Hg Hs t.
    induction t as [x|f args IH|a0 w IH|k w IH|g|s0|o ty]
      using Proofs.prov_eq_transform_cong.term_ind'.
    - intros u H. cbn [tf_apply] in H. injection H as <-. reflexivity.
    - intros u H. rewrite cv_frozen_interp_apply_sym in H.
      destruct (cv_frozen_interp_args args) as [ys|e] eqn:E; [|discriminate].
      injection H as <-. rewrite cv_frozen_interp_subst_sym. f_equal.
      revert ys E. induction IH as [|x xs Hx Hxs IHxs]; intros ys E.
      + cbn [cv_frozen_interp_args] in E. injection E as <-. reflexivity.
      + cbn [cv_frozen_interp_args] in E.
        destruct (tf_apply Vd Vd h x) as [y|e] eqn:Ey; [|discriminate].
        unfold cv_frozen_interp_args in IHxs.
        destruct ((fix go (xs0 : list (term V Ty Sym Fk Att V V Obj)) :
                     list (term V Ty Sym Fk Att G2 K2 Obj) + tf_missing V V :=
                   match xs0 with
                   | [] => inl []
                   | x0 :: xs' =>
                       match tf_apply Vd Vd h x0 with
                       | inr e0 => inr e0
                       | inl y0 => match go xs' with
                                   | inl ys0 => inl (y0 :: ys0)
                                   | inr e0 => inr e0 end
                       end
                   end) xs) as [zs|e] eqn:Ez; [|discriminate].
        injection E as <-. cbn [map].
        rewrite (Hx y eq_refl). f_equal. exact (IHxs zs eq_refl).
    - intros u H. cbn [tf_apply] in H.
      destruct (tf_apply Vd Vd h w) as [b|e] eqn:E; [|discriminate].
      injection H as <-. rewrite (IH b eq_refl). reflexivity.
    - intros u H. cbn [tf_apply] in H.
      destruct (tf_apply Vd Vd h w) as [b|e] eqn:E; [|discriminate].
      injection H as <-. rewrite (IH b eq_refl). reflexivity.
    - intros u H. cbn [tf_apply] in H.
      destruct (tf_gen_img Vd h g) as [v|] eqn:E; [|discriminate].
      injection H as <-. exact (Hg g v E).
    - intros u H. cbn [tf_apply] in H.
      destruct (tf_sk_img Vd h s0) as [v|] eqn:E; [|discriminate].
      injection H as <-. exact (Hs s0 v E).
    - intros u H. cbn [tf_apply] in H. injection H as <-. reflexivity.
  Qed.

  Lemma cv_frozen_interp_total (Lg Ls : list V) :
    (forall g, In g Lg -> tf_gen_img Vd h g = Some (a g)) ->
    (forall s, In s Ls -> tf_sk_img Vd h s = Some (t_var s)) ->
    forall t, incl (cv_frozen_interp_gens t) Lg ->
      incl (cv_frozen_interp_sks t) Ls ->
      tf_apply Vd Vd h t
      = inl (Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a t).
  Proof.
    intros Hg Hs t.
    induction t as [x|f args IH|a0 w IH|k w IH|g|s0|o ty]
      using Proofs.prov_eq_transform_cong.term_ind'.
    - intros _ _. reflexivity.
    - intros H1 H2. rewrite cv_frozen_interp_apply_sym.
      rewrite cv_frozen_interp_subst_sym.
      assert (Hargs : cv_frozen_interp_args args
                      = inl (map (Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a) args)).
      { revert H1 H2.
        induction IH as [|x xs Hx Hxs IHxs]; intros H1 H2.
        - reflexivity.
        - cbn [cv_frozen_interp_args].
          assert (H1x : incl (cv_frozen_interp_gens x) Lg).
          { intros g Hin. apply H1. unfold cv_frozen_interp_gens in *.
            cbn [concat map term_fold]. apply in_or_app. left. exact Hin. }
          assert (H2x : incl (cv_frozen_interp_sks x) Ls).
          { intros g Hin. apply H2. unfold cv_frozen_interp_sks in *.
            cbn [concat map term_fold]. apply in_or_app. left. exact Hin. }
          rewrite (Hx H1x H2x).
          unfold cv_frozen_interp_args in IHxs.
          rewrite (IHxs).
          + cbn [map]. reflexivity.
          + intros g Hin. apply H1. unfold cv_frozen_interp_gens in *.
            cbn [concat map term_fold]. apply in_or_app. right. exact Hin.
          + intros g Hin. apply H2. unfold cv_frozen_interp_sks in *.
            cbn [concat map term_fold]. apply in_or_app. right. exact Hin. }
      rewrite Hargs. reflexivity.
    - intros H1 H2. cbn [tf_apply]. rewrite (IH H1 H2). reflexivity.
    - intros H1 H2. cbn [tf_apply]. rewrite (IH H1 H2). reflexivity.
    - intros H1 H2. cbn [tf_apply]. rewrite (Hg g (H1 g (or_introl eq_refl))).
      reflexivity.
    - intros H1 H2. cbn [tf_apply]. rewrite (Hs s0 (H2 s0 (or_introl eq_refl))).
      reflexivity.
    - intros _ _. reflexivity.
  Qed.

End CvFI.

Lemma cv_frozen_interp_assoc {V X : Type} (Vd : forall x y : V, {x = y} + {x <> y})
    (f : V -> X) (L : list V) (x : V) :
  In x L -> assoc_lookup Vd x (map (fun y => (y, f y)) L) = Some (f x).
Proof.
  induction L as [|y L IH]; [intros []|].
  intros [<-|Hin].
  - cbn [map assoc_lookup]. destruct (Vd y y) as [_|N]; [reflexivity|].
    exfalso. apply N. reflexivity.
  - cbn [map assoc_lookup]. destruct (Vd x y) as [->|_]; [reflexivity|].
    exact (IH Hin).
Qed.

Lemma cv_frozen_interp_assoc_inv {V X : Type} (Vd : forall x y : V, {x = y} + {x <> y})
    (f : V -> X) (L : list V) (x : V) (u : X) :
  assoc_lookup Vd x (map (fun y => (y, f y)) L) = Some u -> u = f x.
Proof.
  induction L as [|y L IH]; [cbn; discriminate|].
  cbn [map assoc_lookup]. destruct (Vd x y) as [->|_].
  - intros H. injection H as <-. reflexivity.
  - exact IH.
Qed.

Lemma cv_frozen_interp_in_gens {V Ty En : Type} (l : list (V * (En + Ty))) g en :
  In (g, en) (qb_gens_of l) -> In (g, inl en) l.
Proof.
  induction l as [|[x [e|t]] l IH]; cbn [qb_gens_of]; [intros []| |].
  - intros [E|H].
    + injection E as <- <-. left. reflexivity.
    + right. exact (IH H).
  - intros H. right. exact (IH H).
Qed.

Theorem ecl_cv_frozen_interp_proof :
  Proofs.eval_comp_law_coeval_iface.ecl_cv_frozen_interp.
Proof.
  unfold Proofs.eval_comp_law_coeval_iface.ecl_cv_frozen_interp.
  intros V Ty En Sym Fk Att G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec S b P a
    Hsch Hsks Hsort Hwhere l r Hp.
  set (Lg := map fst (qb_gens_of (qb_from b))
             ++ flat_map (fun e => cv_frozen_interp_gens (ieq_lhs e)
                                   ++ cv_frozen_interp_gens (ieq_rhs e))
                  (qb_where b)).
  set (Ls := flat_map (fun e => cv_frozen_interp_sks (ieq_lhs e)
                                ++ cv_frozen_interp_sks (ieq_rhs e))
                  (qb_where b)).
  set (h := Build_transform (qb_frozen S b) P
              (map (fun x => (x, a x)) Lg)
              (map (fun x => (x, (t_var x : term V Ty Sym Fk Att G2 K2 Obj))) Ls)).
  assert (Hgi : forall g, In g Lg -> tf_gen_img V_eq_dec h g = Some (a g)).
  { intros g Hg. exact (cv_frozen_interp_assoc V_eq_dec a Lg g Hg). }
  assert (Hsi : forall s, In s Ls -> tf_sk_img V_eq_dec h s = Some (t_var s)).
  { intros s Hs. exact (cv_frozen_interp_assoc V_eq_dec (fun x => t_var x) Ls s Hs). }
  assert (Hvalid : Spec.prov_eq_transform_cong.ptc_valid V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec V_eq_dec V_eq_dec G2_eq_dec K2_eq_dec
            Obj_eq_dec En_eq_dec h).
  { split; [|split].
    - intros g en Hm. destruct Hm as (l1 & l2 & E & _).
      assert (HIn : In (g, en) (qb_gens_of (qb_from b))).
      { cbn [h tf_src inst_gens qb_frozen] in E. rewrite E.
        apply in_or_app. right. left. reflexivity. }
      exists (a g). split.
      + apply Hgi. subst Lg. apply in_or_app. left.
        apply in_map_iff. exists (g, en). split; [reflexivity|exact HIn].
      + exact (Hsort g en (cv_frozen_interp_in_gens _ g en HIn)).
    - intros s ty Hm. destruct Hm as (l1 & l2 & E & _).
      exfalso. cbn [h tf_src inst_sks qb_frozen] in E. rewrite Hsks in E.
      destruct l1; discriminate.
    - intros e He. cbn [h tf_src inst_eqs qb_frozen] in He.
      exists (Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a (ieq_lhs e)),
             (Proofs.eval_comp_law_coeval_iface.ecl_cv_subst a (ieq_rhs e)).
      split.
      + unfold tfc_images, tfc_trans. split.
        * apply (cv_frozen_interp_total V_eq_dec a h Lg Ls Hgi Hsi).
          -- intros g Hg. subst Lg. apply in_or_app. right.
             apply in_flat_map. exists e. split; [exact He|].
             apply in_or_app. left. exact Hg.
          -- intros g Hg. subst Ls. apply in_flat_map. exists e. split; [exact He|].
             apply in_or_app. left. exact Hg.
        * apply (cv_frozen_interp_total V_eq_dec a h Lg Ls Hgi Hsi).
          -- intros g Hg. subst Lg. apply in_or_app. right.
             apply in_flat_map. exists e. split; [exact He|].
             apply in_or_app. right. exact Hg.
          -- intros g Hg. subst Ls. apply in_flat_map. exists e. split; [exact He|].
             apply in_or_app. right. exact Hg.
      + exact (Hwhere e He). }
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En
              Sym Fk Att V V G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec V_eq_dec V_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
              En_eq_dec h (eq_sym Hsch) Hvalid l r Hp)
    as (u & u' & Hu & Hu' & Hpr).
  assert (Hginv : forall g v, tf_gen_img V_eq_dec h g = Some v -> v = a g).
  { intros g v H. exact (cv_frozen_interp_assoc_inv V_eq_dec a Lg g v H). }
  assert (Hsinv : forall s v, tf_sk_img V_eq_dec h s = Some v -> v = t_var s).
  { intros s v H. exact (cv_frozen_interp_assoc_inv V_eq_dec (fun x => t_var x) Ls s v H). }
  rewrite (cv_frozen_interp_inv V_eq_dec a h Hginv Hsinv l u Hu) in Hpr.
  rewrite (cv_frozen_interp_inv V_eq_dec a h Hginv Hsinv r u' Hu') in Hpr.
  exact Hpr.
Qed.

Print Assumptions ecl_cv_frozen_interp_proof.
