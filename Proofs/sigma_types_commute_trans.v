(* Piece sigma-types-commute: translation along M commutes with
   reading (lift to an instance term, then g for v). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping
  Spec.base_collage Spec.base_talg Spec.base_translate
  Proofs.base_term Proofs.sigma_types_iff_base Proofs.sigma_types_commute_glue.
Set Warnings "-register-all".

Section Trans.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable v : V.
  Variable g : Gen.

  Local Abbreviation phi1 q := (subst1 V_eq_dec v (t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) q)).
  Local Abbreviation phi2 q := (subst1 V_eq_dec v (t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) q)).

  Lemma apply_path_cons {G S : Type} k path (r : term V Ty Sym Fk2 Att2 G S Obj) :
    apply_path (k :: path) r = apply_path path (t_fk V Ty Sym Fk2 Att2 G S Obj k r).
  Proof. reflexivity. Qed.

  Lemma phi_apply_path : forall path r,
    phi2 (apply_path path r) = apply_path path (phi2 r).
  Proof.
    induction path as [|k path IH]; intro r; [reflexivity|].
    rewrite !apply_path_cons, IH. reflexivity.
  Qed.

  Variable Hov : forall a img, map_att_img Att1_eq_dec M a = Some img ->
    only_var (ai_var img) (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img)).

  Lemma trans_phi :
    forall p r,
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (Gen := Empty_set) (Sk := Empty_set) p = tr_ok r ->
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (phi1 p) = tr_ok (phi2 r).
  Proof.
    intro p.
    apply (term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
      (fun p => forall r,
        map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
          (Gen := Empty_set) (Sk := Empty_set) p = tr_ok r ->
        map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (phi1 p) = tr_ok (phi2 r))).
    - intros y r H. cbn in H. injection H as <-. cbn [col_sch_lift subst1].
      destruct (V_eq_dec y v); reflexivity.
    - intros f args IH r H. rewrite map_trans_sym in H.
      destruct (mtrs V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [rs|e] eqn:Em;
        [|discriminate]. injection H as <-.
      cbn [col_sch_lift subst1]. rewrite map_trans_sym.
      assert (L : mtrs V_eq_dec Fk1_eq_dec Att1_eq_dec M
                (map (subst1 V_eq_dec v (t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g))
                   (map col_sch_lift args))
              = inl (map (subst1 V_eq_dec v (t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g))
                   (map col_sch_lift rs))).
      { clear f. revert rs Em. induction IH as [|a l Ha _ IHl]; intros rs Em.
        - cbn in Em. injection Em as <-. reflexivity.
        - cbn [mtrs] in Em.
          destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [ra|e] eqn:Ea;
            [|discriminate].
          destruct (mtrs V_eq_dec Fk1_eq_dec Att1_eq_dec M l) as [rl|e] eqn:El;
            [|discriminate]. injection Em as <-.
          cbn [map mtrs]. rewrite (Ha ra eq_refl), (IHl rl eq_refl). reflexivity. }
      rewrite L. reflexivity.
    - intros a arg IH r H. cbn [map_trans_term] in H.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [ra|e] eqn:Ea;
        [|discriminate].
      destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Ei; [|discriminate].
      injection H as <-.
      cbn [col_sch_lift subst1 map_trans_term]. rewrite (IH ra eq_refl), Ei.
      rewrite col_sch_lift_subst, col_sch_lift_sch_term_lift.
      rewrite subst1_term_subst1 by exact (Hov a img Ei). reflexivity.
    - intros k arg IH r H. cbn [map_trans_term] in H.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [ra|e] eqn:Ea;
        [|discriminate].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ek; [|discriminate].
      injection H as <-.
      cbn [col_sch_lift subst1 map_trans_term]. rewrite (IH ra eq_refl), Ek.
      rewrite phi_apply_path. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros o ty r H. cbn in H. injection H as <-. reflexivity.
  Qed.
End Trans.
