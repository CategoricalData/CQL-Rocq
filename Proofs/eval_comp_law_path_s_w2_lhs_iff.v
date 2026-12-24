(* Step ecl_w2_lhs_iff of eval-comp-law. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law Spec.base_term_type.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_path_s_w2_lhs_iff_fk Proofs.eval_comp_law_s_where_q_sat
  Proofs.base_saturate_correct Proofs.base_saturate Proofs.eval_inst_valid_fks
  Proofs.eval_types Proofs.eval_functor
  Proofs.eval_comp_law_s_fk_commute_gen.
Import CqlCoq.Proofs.eval_comp_law_iface.
Import CqlCoq.Proofs.eval_comp_law_path_iface.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma ecl_w2l_ev_mem {V : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (g : V) (l : list V) : In g l -> ev_mem V V_eq_dec g l = true.
Proof.
  unfold ev_mem. intro H. apply existsb_exists. exists g. split; [exact H|].
  destruct (V_eq_dec g g) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
Qed.

Lemma ecl_w2l_assoc_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) l -> exists v', assoc_lookup dec k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [contradiction|].
  destruct (dec k k') as [e|n]; [eauto|].
  destruct H as [H|H]; [inversion H; congruence|exact (IH H)].
Qed.

(* cells of a fitted row *)
Lemma ecl_w2l_cells {V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (from : list (V * (En1 + Ty))) (xs : list nat) :
  Forall2 (fun (p : V * (En1 + Ty)) (x : nat) =>
             exists en, snd p = inl en /\ In x (sat_en En1_eq_dec T en)) from xs ->
  forall g, In g (map fst from) ->
    exists n en, In n (sat_en En1_eq_dec T en) /\
      assoc_lookup V_eq_dec g
        (rev (combine (map fst from)
           (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))
      = Some (inl n).
Proof.
  intros HF g Hg.
  assert (Hall : forall g' c, In (g', c) (combine (map fst from)
           (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)) ->
           exists n en, c = inl n /\ In n (sat_en En1_eq_dec T en)).
  { clear Hg g. induction HF as [|p x from' xs' Hp HF IH]; intros g' c Hc;
      [destruct Hc|].
    cbn in Hc. destruct Hc as [Hc|Hc].
    - inversion Hc; subst. destruct Hp as (en & _ & Hin). eauto.
    - exact (IH g' c Hc). }
  assert (Hex : exists c, In (g, c) (combine (map fst from)
           (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs))).
  { clear Hall. revert xs HF Hg. induction from as [|p from IH]; intros xs HF Hg;
      [destruct Hg|].
    inversion HF as [|p' x from' xs' Hp HF' Heq1 Heq2]; subst.
    cbn in Hg. destruct Hg as [Hg|Hg].
    - subst. exists (inl x). cbn. left. reflexivity.
    - destruct (IH _ HF' Hg) as [c Hc]. exists c. cbn. right. exact Hc. }
  destruct Hex as [c Hc].
  destruct (Hall _ _ Hc) as (n0 & en0 & _ & _).
  assert (Hr : In (g, c) (rev (combine (map fst from)
           (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs))))
    by (rewrite <- in_rev; exact Hc).
  destruct (ecl_w2l_assoc_has V_eq_dec _ _ _ Hr) as [v Hv].
  pose proof (Proofs.eval_inst_valid_fks.evf_assoc_in V_eq_dec _ _ _ Hv) as Hin.
  rewrite <- in_rev in Hin.
  destruct (Hall _ _ Hin) as (n & en & -> & Hn).
  exists n, en. split; [exact Hn|]. rewrite Hv. reflexivity.
Qed.

Section W2Path.
Context {V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
        (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
        (En_eq_dec : forall x y : En, {x = y} + {x <> y})
        (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
        (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
        (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
        (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
        (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
Context (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
        (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
        (A : talg V Ty Sym Sk Att Obj)
        (r : eval_row V Ty En3 Sym Fk Att Gen Sk Obj).

Local Abbreviation PP := (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I).
Local Abbreviation PE := (Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I).

Lemma ecl_w2l_path (done : list V)
    (SP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T)
    (FK : forall x e t k y, In (x, (e, t)) (sat_rows T) ->
            sat_fk Fk_eq_dec T k x = Some y ->
            exists e2, key_lookup Fk_eq_dec k (sch_fks (inst_sch I)) = Some (e, e2))
    (Hcell : forall g, In g done -> exists n e rep,
        assoc_lookup V_eq_dec g (er_cells r) = Some (inl n) /\
        In (n, (e, rep)) (sat_rows T)) :
  forall p : term V Ty Sym Fk Att V V Obj,
    Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g done) p ->
    forall n,
      ev_trans2 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk_eq_dec
        Att_eq_dec Sk_eq_dec T A r p = ev_ok (inl n) ->
      exists l e rep,
        ev_trans1 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec T r done p
          = ev_ok (Some l) /\
        In (n, (e, rep)) (sat_rows T) /\ PE e l /\ PP l rep.
Proof.
  destruct SP as (Hnd & Hty & _ & _ & Hfk & _).
  intro p. induction p as [x|f args|a arg IH|k arg IH|g|s|o ty];
    intros Hp n H2; cbn in Hp; try contradiction.
  - (* fk *)
    cbn [ev_trans2] in H2.
    apply Proofs.eval_types.ev_bind_inv in H2 as [c [Hc H2]]. cbn beta in H2.
    destruct c as [n0|u]; [|discriminate H2].
    apply Proofs.eval_types.ev_bind_inv in H2 as [m [Hm H2]]. cbn beta in H2.
    injection H2 as <-.
    apply Proofs.eval_functor.ev_of_option_ok in Hm.
    destruct (IH Hp n0 Hc) as (l0 & e0 & rep0 & H1 & Hrow0 & Hty0 & Hpp0).
    destruct (FK _ _ _ _ _ Hrow0 Hm) as [e2 Hk].
    assert (Htl : PE e2 (t_fk k l0)).
    { exact (Proofs.base_saturate_correct.TYF_fk V Ty En Sym Fk Att Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En_eq_dec I e0 e2 k l0 Hty0 Hk). }
    assert (Htr : PE e0 rep0) by exact (Hty _ _ _ Hrow0).
    assert (Htr2 : PE e2 (t_fk k rep0)).
    { exact (Proofs.base_saturate_correct.TYF_fk V Ty En Sym Fk Att Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En_eq_dec I e0 e2 k rep0 Htr Hk). }
    destruct (Hfk _ _ _ _ _ Hrow0 Htr2) as (y & r' & Hy & Hrow' & Hpp').
    rewrite Hm in Hy. injection Hy as <-.
    exists (t_fk k l0), e2, r'. refine (conj _ (conj Hrow' (conj Htl _))).
    + cbn [ev_trans1]. rewrite H1. reflexivity.
    + unfold Spec.base_saturate_correct.pres_provable.
      apply Spec.base_decide_sound.pv_trans with (t' := t_fk k rep0).
      * eapply Spec.base_decide_sound.pv_fk; [exact Hpp0| exact Htl | exact Htr2].
      * exact Hpp'.
  - (* gen *)
    cbn [ev_trans2] in H2. unfold ev_cell in H2.
    apply Proofs.eval_functor.ev_of_option_ok in H2.
    destruct (Hcell g Hp) as (n0 & e & rep & Hc & Hrow).
    rewrite Hc in H2. injection H2 as <-.
    exists rep, e, rep.
    assert (Hrep : sat_repr T n0 = Some rep).
    { unfold sat_repr.
      destruct (Proofs.base_saturate.key_lookup_has _ _ Nat.eq_dec _ _ _ Hrow)
        as [v Hv].
      pose proof (Proofs.base_saturate.key_lookup_in _ _ Nat.eq_dec _ _ _ Hv) as Hin.
      rewrite Hv. rewrite (Proofs.base_saturate_correct.nodup_fun _ _ _ _ Hnd Hin Hrow).
      reflexivity. }
    refine (conj _ (conj Hrow (conj (Hty _ _ _ Hrow) _))).
    + cbn [ev_trans1]. rewrite (ecl_w2l_ev_mem V_eq_dec _ _ Hp).
      unfold ev_cell_row, ev_cell. rewrite Hc. cbn [ev_of_option ev_bind].
      unfold ev_repr. rewrite Hrep. reflexivity.
    + eapply Spec.base_decide_sound.pv_refl.
      * intros x s Hx. contradiction.
      * exact (Hty _ _ _ Hrow).
Qed.

Lemma ecl_w2l_iff (done : list V)
    (SP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T)
    (FK : forall x e t k y, In (x, (e, t)) (sat_rows T) ->
            sat_fk Fk_eq_dec T k x = Some y ->
            exists e2, key_lookup Fk_eq_dec k (sch_fks (inst_sch I)) = Some (e, e2))
    (Hcell : forall g, In g done -> exists n e rep,
        assoc_lookup V_eq_dec g (er_cells r) = Some (inl n) /\
        In (n, (e, rep)) (sat_rows T))
    (x x' : term V Ty Sym Fk Att V V Obj) (n n' : nat) :
    Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g done) x ->
    Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g done) x' ->
    ev_trans2 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk_eq_dec
      Att_eq_dec Sk_eq_dec T A r x = ev_ok (inl n) ->
    ev_trans2 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk_eq_dec
      Att_eq_dec Sk_eq_dec T A r x' = ev_ok (inl n') ->
    ((exists l r',
        ev_trans1 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec T r done x
          = ev_ok (Some l) /\
        ev_trans1 V Ty Sym En Fk Att En3 Fk3 Att3 Gen Sk Obj V_eq_dec T r done x'
          = ev_ok (Some r') /\
        PP l r') <-> n = n').
Proof.
  intros Hp Hp' H2 H2'.
  destruct (ecl_w2l_path done SP FK Hcell x Hp n H2)
    as (l & e & rep & H1 & Hrow & Hty & Hpp).
  destruct (ecl_w2l_path done SP FK Hcell x' Hp' n' H2')
    as (l' & e' & rep' & H1' & Hrow' & Hty' & Hpp').
  assert (Hsy : forall t u, PP t u -> PP u t).
  { intros t u H. unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact H. }
  assert (Htr : forall t u w, PP t u -> PP u w -> PP t w).
  { intros t u w H1x H2x. unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans; eassumption. }
  split.
  - intros (l0 & r0 & E1 & E2 & Hprov).
    rewrite H1 in E1. injection E1 as <-.
    rewrite H1' in E2. injection E2 as <-.
    destruct SP as (_ & _ & _ & Huniq & _).
    exact (Huniq n n' e e' rep rep' Hrow Hrow'
      (Htr _ _ _ (Hsy _ _ Hpp) (Htr _ _ _ Hprov Hpp'))).
  - intros <-.
    destruct SP as (Hnd & _).
    pose proof (Proofs.base_saturate_correct.nodup_fun _ _ _ _ Hnd Hrow Hrow') as Heq.
    injection Heq as <- <-.
    exists l, l'. refine (conj H1 (conj H1' _)).
    exact (Htr _ _ _ Hpp (Hsy _ _ Hpp')).
Qed.

End W2Path.

Theorem ecl_w2_lhs_iff_proof : ecl_w2_lhs_iff.
Proof.
  unfold ecl_w2_lhs_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hctx e b b2 ps r Hblk x x' n n' Hp Hp' H2 H2'.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinst & _).
  unfold ecl_pth_blk in Hblk.
  destruct Hblk as (_ & _ & _ & _ & Hfits & _).
  pose proof (Proofs.eval_comp_law_s_where_q_sat.ecl_where_q_sat_presents
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A Hinst) as SP.
  destruct Hinst as (_ & _ & Hsat & _).
  unfold saturate_inst in Hsat.
  pose proof (Proofs.eval_comp_law_path_s_w2_lhs_iff_fk.ecl_sat_fk_src
    En1_eq_dec Fk1_eq_dec Gen_eq_dec d fuel _ _ T Hsat) as SRC.
  assert (FK : forall x0 e0 t0 k y0, In (x0, (e0, t0)) (sat_rows T) ->
            sat_fk Fk1_eq_dec T k x0 = Some y0 ->
            exists e2, key_lookup Fk1_eq_dec k (sch_fks (inst_sch I)) = Some (e0, e2)).
  { intros x0 e0 t0 k y0 Hrow Hfk. unfold sat_fk in Hfk.
    destruct (key_lookup Nat.eq_dec x0 (sat_fks T)) as [m|] eqn:Hm;
      [|discriminate Hfk].
    apply Proofs.base_saturate.key_lookup_in in Hm.
    apply Proofs.base_saturate.key_lookup_in in Hfk.
    destruct (SRC x0 m Hm) as (e' & t' & Hrow' & Hall).
    destruct (Hall k y0 Hfk) as [e2 Hk].
    destruct SP as (Hnd & _).
    pose proof (Proofs.base_saturate_correct.nodup_fun _ _ _ _ Hnd Hrow' Hrow) as Heq.
    injection Heq as <- <-. exists e2. exact Hk. }
  unfold ecl_fits in Hfits.
  destruct Hfits as (xs & HF & Hr).
  assert (Hcell : forall g, In g (rev (map fst (qb_from b))) -> exists n0 e0 rep,
            assoc_lookup V_eq_dec g (er_cells r) = Some (inl n0) /\
            In (n0, (e0, rep)) (sat_rows T)).
  { intros g Hg. rewrite <- in_rev in Hg.
    destruct (ecl_w2l_cells V_eq_dec En1_eq_dec T _ xs HF g Hg)
      as (n0 & en & Hn & Has).
    unfold sat_en in Hn. apply in_map_iff in Hn.
    destruct Hn as ([n1 rep] & Hn1 & Hin). cbn in Hn1. subst n1.
    exists n0, en, rep. split.
    - rewrite Hr. cbn [er_cells]. exact Has.
    - exact (Proofs.base_saturate.rows_of_in En1_eq_dec _ _ _ _ Hin). }
  assert (Hp1 := Hp). assert (Hp1' := Hp').
  eapply (ecl_w2l_iff V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I T A r (rev (map fst (qb_from b)))
    SP FK Hcell x x' n n').
  - revert Hp1. apply Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path_mono.
    intros g Hg. rewrite <- in_rev. exact Hg.
  - revert Hp1'. apply Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path_mono.
    intros g Hg. rewrite <- in_rev. exact Hg.
  - exact H2.
  - exact H2'.
Qed.

Print Assumptions ecl_w2_lhs_iff_proof.
