(* Step sbc_step_sig_nulls of piece sigma-by-chase:
   Sigma's type algebra's nulls are P's labelled nulls, sn = Some. *)
From Stdlib Require Import List Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_tables.
Set Warnings "-register-all".

Lemma sbn_talg_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  sc C T A :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T.
Proof.
  intro H. unfold talg_of in H.
  destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)); [|discriminate].
  destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs sc)); [|discriminate].
  inversion H; subst. reflexivity.
Qed.

Lemma sbn_fm_nil {A B : Type} (f : A -> list B) (l : list A) :
  (forall p, In p l -> f p = []) -> flat_map f l = [].
Proof.
  induction l as [|a l IH]; simpl; intro H; [reflexivity|].
  rewrite (H a (or_introl eq_refl)). simpl. apply IH.
  intros p Hp. apply H. right. exact Hp.
Qed.

Lemma sbn_nulls {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj) T :
  flat_map (fun p => match fst p with inl s => [(s, snd p)] | inr _ => [] end)
    (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T)
  = first_keys Sk_eq_dec (col_sks C).
Proof.
  unfold talg_gens. rewrite flat_map_app.
  match goal with |- ?a ++ ?b = _ => assert (b = []) end.
  { apply sbn_fm_nil. intros p Hp.
    apply in_flat_map in Hp as [en [_ Hp]].
    apply in_flat_map in Hp as [y [_ Hp]].
    apply in_map_iff in Hp as [q [E _]]. subst p. reflexivity. }
  rewrite H, app_nil_r.
  induction (first_keys Sk_eq_dec (col_sks C)) as [|[s t] l IH]; simpl;
    [reflexivity|]. f_equal. exact IH.
Qed.

Theorem sbc_step_sig_nulls_proof : Proofs.sigma_by_chase_iface.sbc_step_sig_nulls.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o_s d_in d_co d_po d_s fuel_s M I out H.
  unfold sbc_hyps in H. cbv zeta in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hs).
  pose proof (proj1 (sigma_tables_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o_s d_s fuel_s M I out) Hs) as (_ & Hcol & _ & _ & Htalg).
  pose proof (sbn_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ Htalg) as Hsks.
  unfold sbc_vnulls, sbc_sigma_view, sbc_talg_nulls; simpl.
  rewrite Hsks, sbn_nulls, Hcol. simpl.
  split.
  - intros s s' _ _ E. congruence.
  - apply Permutation_refl'.
    apply map_ext. intros a. reflexivity.
Qed.

Print Assumptions sbc_step_sig_nulls_proof.
