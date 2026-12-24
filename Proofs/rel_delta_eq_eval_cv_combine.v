(* Step rdec_step_combine of Proofs/rel_delta_eq_eval_cv_iface.v: generic
   iso from a view v1 to the answer's tables, from a generator map g.
   Adapted from Section C3 of Proofs/eval_id_law_c3.v. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Import Proofs.eval_id_law_c3.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup
  Proofs.eval_coeval_chain_pres.
From CqlCoq Require Spec.eval_id_law Spec.pi_universal Spec.declare_monotone
  Proofs.declare_monotone Proofs.pu_eq_with_trans Proofs.base_saturate
  Proofs.eval_coeval_id_presents_two Spec.pu_eq_with_trans.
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

Lemma rdec_step_combine_proof : Proofs.rel_delta_eq_eval_cv_iface.rdec_step_combine.
Proof.
  unfold rdec_step_combine.
  intros V Ty Sym En Fk Att G K Obj R W Cls V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec java_tys obj_test
    S P CT SV v1 up g HC HS Hfk_en Hatt_en Hrows Hgu Hgens Hinj
    Honto Hfk Hatt.
  set (PPR := pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P) in *.
  set (PET := pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P) in *.
  set (PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec
    Obj_eq_dec En_eq_dec P SV) in *.
  subst S.
  assert (Hgsort : forall gg e, In (gg, e) (inst_gens P) -> PET e (t_gen gg)).
  { intros gg e H. unfold PET, pres_en_term, sort_of. apply ks_gen_iff.
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite gen_lk.
    destruct (Proofs.eval_coeval_id_presents_two.idp_key_some G_eq_dec gg e
      (inst_gens P) H) as [e0 E].
    pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ E) as I0.
    rewrite (Hgu gg e0 e I0 H) in E.
    change (col_gens (inst_collage P)) with (inst_gens P).
    rewrite E. reflexivity. }
  assert (Hfksort : forall k u e1 e2,
    key_lookup Fk_eq_dec k (sch_fks (inst_sch P)) = Some (e1, e2) ->
    PET e1 u -> PET e2 (t_fk k u)).
  { intros k u e1 e2 Hk Hu. unfold PET, pres_en_term, sort_of in *.
    eapply ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite fk_lk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite Hk. reflexivity. }
  assert (Hattsort : forall a u e1 ty,
    key_lookup Att_eq_dec a (sch_atts (inst_sch P)) = Some (e1, ty) ->
    PET e1 u -> sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec (col_theory (inst_collage P)) [] (t_att a u) = Some (inl ty)).
  { intros a u e1 ty Hk Hu. unfold PET, pres_en_term, sort_of in *.
    eapply ks_att_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite att_lk.
    change (col_atts (inst_collage P)) with (sch_atts (inst_sch P)).
    rewrite Hk. reflexivity. }
  assert (Hsym : forall a b, PPR a b -> PPR b a).
  { intros a b. apply pv_symm. }
  assert (Htrans : forall a b c, PPR a b -> PPR b c -> PPR a c).
  { intros a b c. apply pv_trans. }
  assert (Hlift : forall a b, PPR a b -> PEQ a b).
  { intros a b H. unfold PEQ, Spec.pi_universal.pu_eq_with.
    pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof as D.
    unfold Spec.declare_monotone.declare_monotone_th_with_provable in D.
    eapply D with (js1 := []) (ts1 := []).
    - intros p Hp. unfold Spec.declare_monotone.dm_declared,
        Spec.pi_universal.pu_term_values in Hp. cbn in Hp. destruct Hp.
    - exact H. }
  destruct HC as [ND [Hrep [Hnf [Huniq [Hfkc Hgc]]]]].
  (* the row of a generator *)
  pose (f := fun (e : En) (x : R) =>
    match g e x with
    | Some gg => match sat_gen Fk_eq_dec G_eq_dec CT gg with Some y => y | None => 0 end
    | None => 0 end).
  assert (Hfrow : forall e l x gg, In e (sch_ens (inst_sch P)) ->
    Spec.eval_id_law.eil_rows v1 e = Some l -> In x l -> g e x = Some gg ->
    exists r, In (f e x, (e, r)) (sat_rows CT) /\ PPR (t_gen gg) r).
  { intros e l x gg He Hl Hx Hgx.
    destruct (Hgens e l x He Hl Hx) as [gg' [Hgx' Hin]].
    rewrite Hgx in Hgx'. injection Hgx' as <-.
    destruct (Hgc gg e (Hgsort gg e Hin)) as [y [r [Hy [Hr Hp]]]].
    exists r. unfold f. rewrite Hgx, Hy. auto. }
  exists f. split; [|split].
  - intros e He.
    destruct (Hrows e He) as [l [Hl NDl]].
    exists l, (sat_en En_eq_dec CT e).
    split; [exact Hl|]. split; [reflexivity|].
    assert (Hi : forall x y, In x l -> In y l -> f e x = f e y -> x = y).
    { intros x y Hx Hy E.
      destruct (Hgens e l x He Hl Hx) as [gx [Hgx Hix]].
      destruct (Hgens e l y He Hl Hy) as [gy [Hgy Hiy]].
      destruct (Hfrow e l x gx He Hl Hx Hgx) as [r [Hr Hpr]].
      destruct (Hfrow e l y gy He Hl Hy Hgy) as [r' [Hr' Hpr']].
      rewrite E in Hr.
      assert (Er : (e, r) = (e, r')) by exact (c3_fst_unique _ _ _ _ ND Hr Hr').
      injection Er as <-.
      apply (Hinj e l x y gx gy He Hl Hx Hy Hgx Hgy).
      exact (Htrans _ _ _ Hpr (Hsym _ _ Hpr')). }
    split; [|exact Hi].
    apply NoDup_Permutation.
    + apply c3_nodup_map_on; [exact NDl|exact Hi].
    + apply c3_sat_en_nodup. exact ND.
    + intro y. split.
      * intro H. apply in_map_iff in H as [x [<- Hx]].
        destruct (Hgens e l x He Hl Hx) as [gx [Hgx _]].
        destruct (Hfrow e l x gx He Hl Hx Hgx) as [r [Hr _]].
        exact (c3_in_sat_en _ _ _ _ _ Hr).
      * intro H. destruct (c3_sat_en_in _ _ _ _ H) as [r Hr].
        destruct (Honto e r He (Hrep y e r Hr)) as [l' [r0 [gg [Hl' [Hr0 [Hg0 Hpg]]]]]].
        rewrite Hl in Hl'. injection Hl' as <-.
        destruct (Hfrow e l r0 gg He Hl Hr0 Hg0) as [r2 [Hr2 Hp2]].
        apply in_map_iff. exists r0. split; [|exact Hr0].
        symmetry. exact (Huniq y (f e r0) e e r r2 Hr Hr2 (Htrans _ _ _ Hpg Hp2)).
  - intros k e e' x l1 Hk Hl1 Hx.
    pose proof (Hfk_en k e e' (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk))
      as [He He'].
    destruct (Hgens e l1 x He Hl1 Hx) as [gg [Hgg Hin]].
    destruct (Hfk k e e' l1 x gg Hk Hl1 Hx Hgg) as [r' [l' [gg' [Hf1 [Hl' [Hr' [Hg' Hpp]]]]]]].
    exists r'. split; [exact Hf1|].
    cbn.
    destruct (Hfrow e l1 x gg He Hl1 Hx Hgg) as [r [Hr Hpr]].
    pose proof (Hrep (f e x) e r Hr) as Hrs.
    pose proof (Hgsort gg e Hin) as Hgs.
    assert (Hs1 : PET e' (t_fk k r)) by exact (Hfksort k r e e' Hk Hrs).
    destruct (Hfkc (f e x) e e' r k Hr Hs1) as [y [rr [Hy [Hrr Hprr]]]].
    rewrite Hy. f_equal.
    destruct (Hgens e' l' r' He' Hl' Hr') as [gg2 [Hgg2 Hin2]].
    rewrite Hg' in Hgg2. injection Hgg2 as <-.
    destruct (Hfrow e' l' r' gg' He' Hl' Hr' Hg') as [r2 [Hr2 Hp2]].
    apply (Huniq y (f e' r') e' e' rr r2 Hrr Hr2).
    pose proof (Hgsort gg' e' Hin2) as Hgs'.
    assert (Hs2 : PET e' (t_fk k (t_gen gg))) by exact (Hfksort k _ e e' Hk Hgs).
    apply (Htrans _ (t_fk k r)); [exact (Hsym _ _ Hprr)|].
    (* t_fk k r ~ t_fk k gg ~ gg' ~ r2 *)
    apply (Htrans _ (t_fk k (t_gen gg))).
    { eapply pv_fk; [exact (Hsym _ _ Hpr)|exact Hs1|exact Hs2]. }
    exact (Htrans _ _ _ Hpp Hp2).
  - intros a e ty x l1 Ha Hl1 Hx.
    pose proof (Hatt_en a e ty (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Ha)) as He.
    destruct (Hgens e l1 x He Hl1 Hx) as [gg [Hgg Hin]].
    destruct (Hatt a e ty l1 x gg Ha Hl1 Hx Hgg) as [w [Hw Hpeq]].
    destruct (Hfrow e l1 x gg He Hl1 Hx Hgg) as [r [Hr Hpr]].
    pose proof (Hrep (f e x) e r Hr) as Hrs.
    pose proof (Hgsort gg e Hin) as Hgs.
    exists w, (t_att a r). split; [exact Hw|]. split.
    + cbn. unfold sat_repr. rewrite (c3_kl_first Nat.eq_dec _ _ _ ND Hr). reflexivity.
    + assert (H1 : PPR (t_att a r) (t_att a (t_gen gg))).
      { eapply pv_att; [exact (Hsym _ _ Hpr)|exact (Hattsort a r e ty Ha Hrs)
          |exact (Hattsort a _ e ty Ha Hgs)]. }
      pose proof (Hlift _ _ H1) as H2.
      refine (Proofs.pu_eq_with_trans.pu_eq_with_trans_in_proof _ _ _ _ _ _ _ _ _ _
        java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P SV SV
        [t_att a r; up w] (t_att a r) (t_att a (t_gen gg)) (up w) _ H2 Hpeq).
      intros p Hp. unfold Spec.declare_monotone.dm_declared,
        Spec.pi_universal.pu_term_values in *.
      apply in_app_or in Hp. apply in_or_app.
      destruct Hp as [Hp|Hp]; [left; exact Hp|right].
      apply filter_In in Hp. destruct Hp as [Hp Ha']. apply filter_In.
      split; [|exact Ha'].
      apply in_flat_map in Hp. destruct Hp as (t & Ht & Hpt).
      apply in_flat_map. exists t. split; [|exact Hpt].
      cbn in Ht. destruct Ht as [<-|[<-|[<-|[]]]].
      * left. reflexivity.
      * cbn in Hpt. destruct Hpt.
      * right. left. reflexivity.
Qed.

Print Assumptions rdec_step_combine_proof.
