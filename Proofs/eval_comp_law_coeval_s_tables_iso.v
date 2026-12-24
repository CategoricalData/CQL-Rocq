(* Step ecl_cv_tables_iso of Proofs/eval_comp_law_coeval_iface.v.
   Generic: two presentations over one schema with maps both ways and
   both round trips have isomorphic tables. Premises MAP_VALID, TF_SORT,
   TF_ROUND are used as hypotheses. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Spec.base_transform Spec.base_transform_check
  Spec.eval_coeval_chain Spec.prov_eq_transform_cong Spec.base_schema_check
  Spec.base_term_type.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup
  Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.base_saturate Proofs.prov_eq_transform_cong.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- keyed lists ---- *)

Lemma cv_tables_iso_nodup {A B : Type} (l : list (A * B)) :
  NoDup (map fst l) -> forall x a b, In (x, a) l -> In (x, b) l -> a = b.
Proof.
  induction l as [|[y c] l IH]; simpl; intros ND x a b Ha Hb;
    [contradiction|].
  inversion ND as [|? ? Hn ND']; subst.
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb].
  - injection Ha as E1 E2. injection Hb as E3 E4. subst. reflexivity.
  - injection Ha as E1 E2. subst. exfalso. apply Hn.
    exact (in_map fst _ _ Hb).
  - injection Hb as E1 E2. subst. exfalso. apply Hn.
    exact (in_map fst _ _ Ha).
  - exact (IH ND' x a b Ha Hb).
Qed.

Section Gen1.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  Lemma cv_tables_iso_en_in x e :
    In x (sat_en En_eq_dec T e) <->
    exists r, In (x, (e, r)) (sat_rows T).
  Proof.
    unfold sat_en. split.
    - intro H. apply in_map_iff in H. destruct H as [[x' r] [E H]].
      simpl in E. subst x'. exists r.
      exact (Proofs.base_saturate.rows_of_in _ _ _ _ _ H).
    - intros [r H]. apply in_map_iff. exists (x, r). split; [reflexivity|].
      exact (Proofs.base_saturate.rows_of_back _ _ _ _ _ H).
  Qed.

  Lemma cv_tables_iso_repr x e r :
    NoDup (map fst (sat_rows T)) -> In (x, (e, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    intros ND H. unfold sat_repr.
    destruct (Proofs.base_saturate.key_lookup_has _ _ Nat.eq_dec x
                (sat_rows T) (e, r) H) as [v E].
    rewrite E.
    pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ E) as I0.
    pose proof (cv_tables_iso_nodup _ ND _ _ _ H I0) as Eq. subst v.
    reflexivity.
  Qed.
End Gen1.
Arguments cv_tables_iso_repr {V Ty En Sym Fk Att Gen Sk Obj} T x e r _ _.

(* ---- foreign key sort ---- *)

Section FkSort.
  Variables V Ty Sym En Fk Att G K Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
  Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att G K Obj.

  Local Notation PET := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P).

  Lemma cv_tables_iso_fk_sort (HS : inst_sch P = S) k u e1 e2 :
    key_lookup Fk_eq_dec k (sch_fks S) = Some (e1, e2) ->
    PET e1 u -> PET e2 (t_fk k u).
  Proof.
    intros Hk Hu. unfold pres_en_term, sort_of in *.
    eapply ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite fk_lk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite HS, Hk. reflexivity.
  Qed.
End FkSort.
Arguments cv_tables_iso_fk_sort {V Ty Sym En Fk Att G K Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec
  K_eq_dec Obj_eq_dec S P HS k u e1 e2 _ _.

(* ---- the main section ---- *)

Section Main.
  Variables V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y}.
  Variable K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y}.
  Variable G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y}.
  Variable K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att G1 K1 Obj.
  Variable P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj.
  Variable T : sat_tables V Ty En Sym Fk Att G1 K1 Obj.
  Variable A : talg V Ty Sym K1 Att Obj.
  Variable T' : sat_tables V Ty En Sym Fk Att G2 K2 Obj.
  Variable A' : talg V Ty Sym K2 Att Obj.
  Variable F : G1 -> term V Ty Sym Fk Att G2 K2 Obj.
  Variable B : G2 -> term V Ty Sym Fk Att G1 K1 Obj.

  Local Notation PR1 := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P).
  Local Notation PR2 := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P').
  Local Notation PET1 := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P).
  Local Notation PET2 := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P').
  Local Notation APF := (Spec.base_transform.tf_apply G1_eq_dec K1_eq_dec
    (Spec.eval_coeval_chain.ccc_transform P P' F)).
  Local Notation APB := (Spec.base_transform.tf_apply G2_eq_dec K2_eq_dec
    (Spec.eval_coeval_chain.ccc_transform P' P B)).

  Hypothesis HS : inst_sch P = S.
  Hypothesis HS' : inst_sch P' = S.
  Hypothesis Hpr1 : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P T.
  Hypothesis Hpr2 : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P' T'.
  Hypothesis Hcong_B : forall t t', PR2 t t' ->
    exists u u', APB t = inl u /\ APB t' = inl u' /\ PR1 u u'.
  Hypothesis Hcong_F : forall t t', PR1 t t' ->
    exists u u', APF t = inl u /\ APF t' = inl u' /\ PR2 u u'.
  Hypothesis Hsort_F : forall en t, PET1 en t ->
    exists u, APF t = inl u /\ PET2 en u.
  Hypothesis Hround_F : forall en t, PET1 en t ->
    exists u v, APF t = inl u /\ APB u = inl v /\ PR1 t v.
  Hypothesis Hround_B : forall en t, PET2 en t ->
    exists u v, APB t = inl u /\ APF u = inl v /\ PR2 t v.
  Hypothesis Hsort_B : forall en t, PET2 en t ->
    exists u, APB t = inl u /\ PET1 en u.

  Definition cv_tables_iso_f (e : En) (x : nat) : nat :=
    match sat_repr T x with
    | Some r =>
        match APF r with
        | inl u =>
            match sat_nf Fk_eq_dec G2_eq_dec T' u with
            | Some y => y
            | None => 0
            end
        | inr _ => 0
        end
    | None => 0
    end.

  Lemma cv_tables_iso_sym1 t u : PR1 t u -> PR1 u t.
  Proof. unfold pres_provable. intro H. eapply pv_symm. exact H. Qed.
  Lemma cv_tables_iso_trans1 t u w : PR1 t u -> PR1 u w -> PR1 t w.
  Proof. unfold pres_provable. intros H1 H2. eapply pv_trans; eassumption. Qed.
  Lemma cv_tables_iso_sym2 t u : PR2 t u -> PR2 u t.
  Proof. unfold pres_provable. intro H. eapply pv_symm. exact H. Qed.
  Lemma cv_tables_iso_trans2 t u w : PR2 t u -> PR2 u w -> PR2 t w.
  Proof. unfold pres_provable. intros H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma cv_tables_iso_fimg x e r :
    In (x, (e, r)) (sat_rows T) ->
    exists u y r1, APF r = inl u /\ PET2 e u /\
      sat_nf Fk_eq_dec G2_eq_dec T' u = Some y /\
      In (y, (e, r1)) (sat_rows T') /\ PR2 u r1 /\
      cv_tables_iso_f e x = y.
  Proof.
    intro Hrow.
    destruct Hpr1 as [N1 [R1 [C1 [E1 [K1' G1']]]]].
    destruct Hpr2 as [N2 [R2 [C2 [E2 [K2' G2']]]]].
    pose proof (R1 _ _ _ Hrow) as Hp.
    destruct (Hsort_F _ _ Hp) as [u [Hu Hpu]].
    destruct (C2 _ _ Hpu) as [y [r1 [Hnf [Hin Hpv]]]].
    exists u, y, r1. repeat split; try assumption.
    unfold cv_tables_iso_f.
    rewrite (cv_tables_iso_repr T x e r N1 Hrow).
    rewrite Hu, Hnf. reflexivity.
  Qed.

  Lemma cv_tables_iso_main :
    exists f : En -> nat -> nat,
      ecl_iso_rows Fk_eq_dec S
        (ecl_tables_view En_eq_dec Fk_eq_dec Att_eq_dec K1_eq_dec T A)
        (ecl_tables_view En_eq_dec Fk_eq_dec Att_eq_dec K2_eq_dec T' A')
        f.
  Proof.
    exists cv_tables_iso_f.
    pose proof Hpr1 as Hpr1c. pose proof Hpr2 as Hpr2c.
    destruct Hpr1c as [N1 [R1 [C1 [E1 [K1' G1']]]]].
    destruct Hpr2c as [N2 [R2 [C2 [E2 [K2' G2']]]]].
    unfold ecl_iso_rows, ecl_tables_view. cbn [vw_rows vw_fk].
    refine (conj _ (conj _ (conj _ _))).
    - (* rows to rows *)
      intros e x _ Hx.
      apply cv_tables_iso_en_in in Hx. destruct Hx as [r Hr].
      destruct (cv_tables_iso_fimg _ _ _ Hr) as [u [y [r1 [_ [_ [_ [Hin [_ Hf]]]]]]]].
      rewrite Hf. apply cv_tables_iso_en_in. exists r1. exact Hin.
    - (* one to one *)
      intros e x x' _ Hx Hx' Hf.
      apply cv_tables_iso_en_in in Hx. destruct Hx as [r Hr].
      apply cv_tables_iso_en_in in Hx'. destruct Hx' as [r' Hr'].
      destruct (cv_tables_iso_fimg _ _ _ Hr) as [u [y [r1 [Hu [Hpu [Hnf [Hin [Hpv Hfy]]]]]]]].
      destruct (cv_tables_iso_fimg _ _ _ Hr') as [u' [y' [r1' [Hu' [Hpu' [Hnf' [Hin' [Hpv' Hfy']]]]]]]].
      assert (Eyy : y = y') by (rewrite <- Hfy, <- Hfy'; exact Hf).
      rewrite <- Eyy in Hin'.
      pose proof (cv_tables_iso_nodup _ N2 _ _ _ Hin Hin') as Er.
      injection Er as Er. subst r1'.
      assert (Puu : PR2 u u')
        by (eapply cv_tables_iso_trans2; [exact Hpv|];
            apply cv_tables_iso_sym2; exact Hpv').
      destruct (Hcong_B _ _ Puu) as [v [v' [Hv [Hv' Pvv]]]].
      destruct (Hround_F _ _ (R1 _ _ _ Hr)) as [u0 [v0 [Hu0 [Hv0 Pr]]]].
      destruct (Hround_F _ _ (R1 _ _ _ Hr')) as [u0' [v0' [Hu0' [Hv0' Pr']]]].
      rewrite Hu in Hu0. injection Hu0 as <-.
      rewrite Hv in Hv0. injection Hv0 as <-.
      rewrite Hu' in Hu0'. injection Hu0' as <-.
      rewrite Hv' in Hv0'. injection Hv0' as <-.
      assert (Prr : PR1 r r').
      { eapply cv_tables_iso_trans1; [exact Pr|].
        eapply cv_tables_iso_trans1; [exact Pvv|].
        apply cv_tables_iso_sym1. exact Pr'. }
      exact (E1 _ _ _ _ _ _ Hr Hr' Prr).
    - (* onto *)
      intros e s _ Hs.
      apply cv_tables_iso_en_in in Hs. destruct Hs as [r' Hr'].
      pose proof (R2 _ _ _ Hr') as Hp'.
      destruct (Hsort_B _ _ Hp') as [v [Hv Hpv]].
      destruct (C1 _ _ Hpv) as [x [rx [Hnf [Hin Hpvr]]]].
      destruct (Hround_B _ _ Hp') as [u0 [v0 [Hu0 [Hv0 Pr']]]].
      rewrite Hv in Hu0. injection Hu0 as <-.
      destruct (Hcong_F _ _ Hpvr) as [w [w' [Hw [Hw' Pww]]]].
      rewrite Hv0 in Hw. injection Hw as <-.
      destruct (cv_tables_iso_fimg _ _ _ Hin) as [u [y [r1 [Hu [Hpu [Hnf2 [Hin2 [Hpv2 Hfy]]]]]]]].
      rewrite Hw' in Hu. injection Hu as <-.
      assert (Prr : PR2 r1 r').
      { eapply cv_tables_iso_trans2; [apply cv_tables_iso_sym2; exact Hpv2|].
        eapply cv_tables_iso_trans2; [apply cv_tables_iso_sym2; exact Pww|].
        apply cv_tables_iso_sym2. exact Pr'. }
      pose proof (E2 _ _ _ _ _ _ Hin2 Hr' Prr) as Eys. subst s.
      exists x. split; [|exact Hfy].
      apply cv_tables_iso_en_in. exists rx. exact Hin.
    - (* foreign keys *)
      intros k e e' x Hk _ Hx.
      apply cv_tables_iso_en_in in Hx. destruct Hx as [rx Hrx].
      pose proof (cv_tables_iso_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec S P HS k rx e e' Hk (R1 _ _ _ Hrx)) as Hfk1.
      destruct (K1' _ _ _ _ _ Hrx Hfk1) as [z [rz [Hz [Hinz Hpz]]]].
      destruct (cv_tables_iso_fimg _ _ _ Hrx) as [u [y [r1 [Hu [Hpu [Hnf [Hin [Hpv Hfy]]]]]]]].
      assert (Hfk2 : PET2 e' (t_fk k r1)).
      { exact (cv_tables_iso_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec S P' HS' k r1 e e' Hk (R2 _ _ _ Hin)). }
      assert (Hfku : PET2 e' (t_fk k u)).
      { exact (cv_tables_iso_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec S P' HS' k u e e' Hk Hpu). }
      destruct (K2' _ _ _ _ _ Hin Hfk2) as [y2 [r2 [Hy2 [Hin2 Hp2]]]].
      destruct (cv_tables_iso_fimg _ _ _ Hinz) as [u3 [y3 [r3 [Hu3 [Hpu3 [Hnf3 [Hin3 [Hpv3 Hfy3]]]]]]]].
      destruct (Hcong_F _ _ Hpz) as [w [w' [Hw [Hw' Pww]]]].
      cbn [Spec.base_transform.tf_apply] in Hw.
      rewrite Hu in Hw. injection Hw as <-.
      rewrite Hu3 in Hw'. injection Hw' as <-.
      assert (Pfk : PR2 (t_fk k u) (t_fk k r1)).
      { unfold pres_provable. eapply pv_fk.
        - exact Hpv.
        - exact Hfku.
        - exact Hfk2. }
      assert (Prr : PR2 r3 r2).
      { eapply cv_tables_iso_trans2; [apply cv_tables_iso_sym2; exact Hpv3|].
        eapply cv_tables_iso_trans2; [apply cv_tables_iso_sym2; exact Pww|].
        eapply cv_tables_iso_trans2; [exact Pfk|exact Hp2]. }
      pose proof (E2 _ _ _ _ _ _ Hin3 Hin2 Prr) as Ey.
      exists z. refine (conj Hz (conj _ _)).
      + apply cv_tables_iso_en_in. exists rz. exact Hinz.
      + rewrite Hfy3, Hfy, Ey. exact Hy2.
  Qed.

End Main.

Theorem ecl_cv_tables_iso_proof : ecl_cv_tables_iso.
Proof.
  unfold ecl_cv_tables_iso.
  intros Hmv Hts Htr Cls V Ty En Sym Fk Att G1 K1 G2 K2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec
    G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec java_tys obj_test S P P' T A T' A'
    F B HS HS' Hwf Hsk Hsk' Hpr1 Hpr2 HmF HmB HrtF HrtB.
  assert (Hsch : inst_sch P = inst_sch P') by (rewrite HS, HS'; reflexivity).
  assert (Hsch' : inst_sch P' = inst_sch P) by (rewrite HS, HS'; reflexivity).
  pose proof (Hmv V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec
    Obj_eq_dec En_eq_dec P P' F Hsk HmF) as HvF.
  pose proof (Hmv V Ty En Sym Fk Att G2 K2 G1 K1 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec
    Obj_eq_dec En_eq_dec P' P B Hsk' HmB) as HvB.
  eapply (cv_tables_iso_main V Ty En Sym Fk Att G1 K1 G2 K2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec
    G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec S P P' T A T' A' F B HS HS'
    Hpr1 Hpr2).
  - (* Hcong_B *)
    intros t t' Hp.
    exact (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof
      V Ty En Sym Fk Att G2 K2 G1 K1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec (Spec.eval_coeval_chain.ccc_transform P' P B) Hsch' HvB t t' Hp).
  - (* Hcong_F *)
    intros t t' Hp.
    exact (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof
      V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
      En_eq_dec (Spec.eval_coeval_chain.ccc_transform P P' F) Hsch HvF t t' Hp).
  - (* Hsort_F *)
    exact (Hts V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec
      Obj_eq_dec En_eq_dec P P' F Hsch Hsk (proj1 HmF)).
  - (* Hround_F *)
    exact (Htr Hts V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec
      Obj_eq_dec En_eq_dec P P' F B Hsch Hsk Hsk' HmF HmB HrtF).
  - (* Hround_B *)
    exact (Htr Hts V Ty En Sym Fk Att G2 K2 G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec
      Obj_eq_dec En_eq_dec P' P B F Hsch' Hsk' Hsk HmB HmF HrtB).
  - (* Hsort_B *)
    exact (Hts V Ty En Sym Fk Att G2 K2 G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec
      Obj_eq_dec En_eq_dec P' P B Hsch' Hsk' (proj1 HmB)).
Qed.

Print Assumptions ecl_cv_tables_iso_proof.
