(* Helper file for piece eval-inst-valid.
   Part (a) of eval_rows_transforms: every row of a block with a
   non-empty FROM clause gives a valid transform from the block's frozen
   instance to I. Nothing here is assumed. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_collage Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_inst_valid.
From CqlCoq Require Spec.pi_universal Spec.pi_inst Spec.eval_query_check
  Spec.base_transform_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_functor Proofs.base_term_type
  Proofs.pi_values_complete Proofs.eval_query_check Proofs.base_saturate_correct
  Proofs.sort_with_check_agree.
From CqlCoq Require Import Proofs.eval_comp_law_loop Proofs.eval_inst_valid_rows
  Proofs.eval_inst_valid_where.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

Lemma evp_combine_find {A B C : Type} (gs : list (A * C)) :
  forall (xs : list B) g en, length xs = length gs -> In (g, en) gs ->
  exists x, In ((g, en), x) (combine gs xs).
Proof.
  induction gs as [|p gs IH]; intros [|x xs] g en Hl Hin; cbn in Hl, Hin;
    try discriminate; try contradiction.
  destruct Hin as [<-|Hin].
  - exists x. left. reflexivity.
  - injection Hl as Hl. destruct (IH xs g en Hl Hin) as [y Hy].
    exists y. right. exact Hy.
Qed.

Lemma evp_combine_fst {A B C : Type} (gs : list (A * C)) :
  forall (xs : list B) g en x, In ((g, en), x) (combine gs xs) ->
  In (g, x) (combine (map fst gs) xs).
Proof.
  induction gs as [|p gs IH]; intros [|y xs] g en x Hin; cbn in Hin |- *;
    try contradiction.
  destruct Hin as [E|Hin].
  - injection E as -> ->. left. reflexivity.
  - right. exact (IH _ _ _ _ Hin).
Qed.

Lemma evp_assoc_some {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  In k (map fst l) -> exists v, assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [contradiction|].
  destruct (dec k k') as [_|Hne]; [exists v'; reflexivity|].
  destruct H as [->|H]; [congruence|exact (IH H)].
Qed.

Lemma evp_maps_in {K X : Type} (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma evp_sat_en_row {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x :
  In x (sat_en En_eq_dec T en) -> exists u, In (x, (en, u)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. rewrite map_map. intro H.
  apply in_map_iff in H as ([y [en' u]] & Hy & Hin). cbn in Hy. subst y.
  apply filter_In in Hin as [Hin He]. cbn in He.
  destruct (En_eq_dec en' en) as [->|]; [|discriminate He].
  exists u. exact Hin.
Qed.

Lemma evp_sat_repr {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en u :
  NoDup (map fst (sat_rows T)) -> In (x, (en, u)) (sat_rows T) ->
  sat_repr T x = Some u.
Proof.
  intros Hnd Hin. unfold sat_repr.
  rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ Hnd Hin). reflexivity.
Qed.

Section Last.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Lemma evp_passes_last : forall plan (t : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
      xs done,
    plan <> [] ->
    @ecl_passes V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec T q b t plan xs done ->
    @ecl_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q b
      (ecl_ext t (map fst plan) xs)
      (rev (map fst plan) ++ done) = E.ev_ok true.
  Proof.
    induction plan as [|[v en] plan IH]; intros t xs done Hne Hp; [congruence|].
    destruct xs as [|x xs]; cbn in Hp; [contradiction|].
    destruct Hp as (_ & Hw & Hp).
    destruct plan as [|p plan'].
    - destruct xs; cbn in Hp; [|contradiction]. cbn. exact Hw.
    - cbn [map ecl_ext rev].
      rewrite <- app_assoc. cbn [app].
      apply (IH _ _ _ ltac:(discriminate) Hp).
  Qed.

End Last.

Lemma evp_mem_in {V : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (x : V) (l : list V) :
  In x l -> existsb (fun y => if V_eq_dec x y then true else false) l = true.
Proof.
  intro H. apply existsb_exists. exists x. split; [exact H|].
  destruct (V_eq_dec x x); [reflexivity|congruence].
Qed.

Lemma evr_part_a {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  qb_from b <> [] ->
  forall r, In r rs ->
  exists h, evv_row_tf V_eq_dec (q_src Q) b I T r = Some h
    /\ evv_tf_valid src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec En1_eq_dec h.
Proof.
  intros Hsc Hb Hl Hne r Hr.
  destruct Hsc as (Hsch & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & H6 & H7 & _
                   & Hchk & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & Hen & _).
  destruct (evr_block_rows V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o e b vs rs
              Hev Hb Hl) as (_ & Hloop).
  pose proof (Hsk e b Hb) as Hsk'.
  pose proof (Hfd e b Hb) as Hfd'.
  rewrite (evr_from_ent _ Hsk'), evr_ent_plan_keys in Hfd'.
  assert (Hne' : qb_gens_of (qb_from b) <> []).
  { intro E0. apply Hne. rewrite (evr_from_ent _ Hsk'), E0. reflexivity. }
  apply (proj1 (evr_row_shape V_eq_dec En1_eq_dec T q b e rs Hsk' Hloop r)) in Hr.
  destruct Hr as (xs & Hp & ->).
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv false Q (or_introl Hchk)))).
  destruct (Hsorted e b Hb) as (_ & _ & Hws).
  remember (qb_gens_of (qb_from b)) as gens eqn:Egens.
  pose proof (evr_passes_len V_eq_dec En1_eq_dec T q b _ _ _ _ Hp) as Hlen.
  assert (Hlen' : length xs = length (map fst gens)).
  { rewrite length_map. exact Hlen. }
  set (cells := evr_cells (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1)
                  (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) (map fst gens) xs).
  assert (KF : forall g en, In (g, en) gens ->
            exists x u, assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)).
  { intros g en Hin.
    destruct (evp_combine_find gens xs g en Hlen Hin) as [x Hc].
    pose proof (evr_passes_sat V_eq_dec En1_eq_dec T q b _ _ _ _ Hp g en x Hc) as Hx.
    destruct (evp_sat_en_row En1_eq_dec T en x Hx) as [u Hrow].
    exists x, u. split; [|split].
    - exact (evr_cells_lookup V_eq_dec (map fst gens) xs g x Hfd' Hlen'
               (evp_combine_fst gens xs g en x Hc)).
    - exact (evp_sat_repr T x en u Hnd Hrow).
    - exact Hrow. }
  destruct (evr_imgs_some V_eq_dec T (E.mk_eval_row e cells) gens) as [l Hl'].
  { intros x en Hin. destruct (KF x en Hin) as (n & t & Hc & Hr & _).
    exists n, t. split; [exact Hc | exact Hr]. }
  assert (KG : forall g en, In (g, en) gens ->
            exists x u, assoc_lookup V_eq_dec g l = Some u
              /\ assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)).
  { intros g en Hin. destruct (KF g en Hin) as (x & u & Hc & Hr & Hrow).
    destruct (evp_assoc_some V_eq_dec g l) as [v Hv].
    { rewrite (evr_imgs_keys V_eq_dec T _ gens l Hl').
      exact (in_map fst _ _ Hin). }
    destruct (evr_imgs_in V_eq_dec T _ gens l Hl' g v (evr_assoc_in V_eq_dec g l v Hv))
      as (n & Hc' & Hr').
    cbn [E.er_cells] in Hc'. rewrite Hc in Hc'. injection Hc' as <-.
    rewrite Hr in Hr'. injection Hr' as <-.
    exists x, u. repeat split; assumption. }
  set (h := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I l []).
  assert (Hgv : forall g en, maps_to gens g en ->
            exists u, Spec.base_transform.tf_gen_img V_eq_dec h g = Some u
              /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   (Spec.base_saturate_correct.col_theory
                      (Spec.base_collage.inst_collage I)) [] u = Some (inr en)).
  { intros g en Hm. destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & Hv & _ & _ & Hrow).
    exists u. split; [exact Hv | exact (Hen _ _ _ Hrow)]. }
  exists h. split.
  { rewrite evr_row_tf_eq, <- Egens, Hl'. reflexivity. }
  split; [|split].
  - intros g en Hm. cbn in Hm. rewrite <- Egens in Hm. exact (Hgv g en Hm).
  - intros s ty Hm. cbn in Hm. rewrite Hsk' in Hm.
    destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm).
  - intros w Hw. cbn in Hw.
    destruct (Hws w Hw) as (s & Hsl & Hsr).
    unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Tl.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Tr.
    set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                 src_java_tys (q_src Q) b) in Tl, Tr.
    set (done := rev (map fst gens)).
    assert (Htr : forall t s', has_sort obj_test D1 [] [] t s' ->
              exists u, E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                          V_eq_dec T (E.mk_eval_row e cells) done t
                        = E.ev_ok (Some u)
                /\ Spec.base_transform.tf_apply V_eq_dec V_eq_dec h t = inl u).
    { intros t s' Ht.
      refine (evw_trans (Fk2:=Fk2) (Att2:=Att2) obj_test V_eq_dec D1 T
                (E.mk_eval_row e cells) done h Hsk' _ t s' Ht).
      intros g en Hm. cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & Hv & Hc & Hr & _).
      exists u. split; [|exact Hv].
      cbn [E.ev_trans1]. unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr.
      rewrite (evp_mem_in V_eq_dec g done).
      2:{ subst done. apply -> in_rev. exact (in_map fst _ _ (evp_maps_in _ _ _ Hm)). }
      cbn [E.er_cells]. rewrite Hc. cbn [E.ev_bind E.ev_of_option].
      rewrite Hr. reflexivity. }
    destruct (Htr _ _ Tl) as (ul & Etl & Eal).
    destruct (Htr _ _ Tr) as (ur & Etr & Ear).
    pose proof (evp_passes_last V_eq_dec En1_eq_dec T q b gens (E.mk_eval_row e [])
                  xs [] Hne' Hp) as Hwh.
    rewrite evr_ext_cells in Hwh. cbn [E.er_en E.er_cells] in Hwh.
    rewrite !app_nil_r in Hwh. unfold ecl_where in Hwh.
    assert (Hq : q [] ul ur = Spec.base_decide.d_equal).
    { refine (evw_where_all V_eq_dec T q (E.mk_eval_row e cells) done (qb_where b)
                Hwh _ w ul ur Hw Etl Etr).
      intros w' Hw'. destruct (Hws w' Hw') as (s2 & Hsl2 & Hsr2).
      unfold Spec.eval_query_check.q_frozen_type in Hsl2, Hsr2.
      destruct (Htr _ _ (proj1 (Proofs.base_term_type.term_type_correct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl2)) as (u1 & E1 & _).
      destruct (Htr _ _ (proj1 (Proofs.base_term_type.term_type_correct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr2)) as (u2 & E2 & _).
      exists u1, u2. split; assumption. }
    exists ul, ur. split.
    + unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
      split; assumption.
    + refine (evw_eq_ok src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec I D1 h q _ _ _ eq_refl Hsk' _ H6 H7
                (ieq_lhs w) (ieq_rhs w) s ul ur Tl Tr Eal Ear Hq).
      all: try (cbn; rewrite Hsch; reflexivity).
      intros g en Hm. cbn in Hm. rewrite <- Egens in Hm. exact (Hgv g en Hm).
Qed.
