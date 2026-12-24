(* Step ecl_o12_o1_fks. Route: the read-back check of
   ecl_read (ecl_fk_entry) says every foreign-key target of an o1 row is
   one of o1's rows; its entity is b, and every evo_ens entry for b is the
   same ev_block run. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_s_rows_o
  Proofs.eval_inst_valid_fks.
From CqlCoq Require Proofs.eval_types.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Lemma o1fks_kl_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' x] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma o1fks_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  intro H. rewrite o1fks_kl_assoc in H. exact (evf_assoc_in dec l k v H).
Qed.

Lemma o1fks_kl_ex {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l -> exists v', Spec.base_saturate.key_lookup dec k l = Some v'.
Proof.
  induction l as [|[k' x] l IH]; intro H; [destruct H|].
  cbn [Spec.base_saturate.key_lookup]. destruct (dec k k') as [->|Hne].
  - eexists. reflexivity.
  - destruct H as [H|H].
    + injection H as H1 _. congruence.
    + exact (IH H).
Qed.

Lemma o1fks_lookup_combine {R X : Type} (dec : forall x y : R, {x = y} + {x <> y})
    (P : R -> X -> Prop) rows xs :
  Forall2 P rows xs -> forall r, In r rows ->
  exists x, Spec.base_saturate.key_lookup dec r (combine rows xs) = Some x /\ P r x.
Proof.
  intro HF. induction HF as [|r0 x0 rows' xs' Hp HF IH]; intros r Hr; [destruct Hr|].
  cbn [combine Spec.base_saturate.key_lookup].
  destruct (dec r r0) as [->|Hne].
  - exists x0. split; [reflexivity | exact Hp].
  - destruct Hr as [->|Hr]; [congruence|]. exact (IH r Hr).
Qed.

Lemma o1fks_traverse {A B Ee : Type} (f : A -> B + Ee) (l : list A) bs :
  ecl_traverse f l = inl bs -> forall a, In a l -> exists b, f a = inl b.
Proof.
  revert bs. induction l as [|a0 l IH]; intros bs H a Ha; [destruct Ha|].
  cbn [ecl_traverse] in H.
  destruct (f a0) as [b0|e] eqn:Ef; [|discriminate H].
  destruct (ecl_traverse f l) as [bs'|e] eqn:Er; [|discriminate H].
  destruct Ha as [<-|Ha].
  - exists b0. exact Ef.
  - exact (IH bs' eq_refl a Ha).
Qed.

Section Idx.
  Context {V Ty Sym Fk1 Att1 En2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation IDX := (ecl_index V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation NUM := (ecl_number V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma o1fks_idx_spec (r : row) (l : list row) :
    forall s j, IDX r l s = Some j -> s <= j /\ nth_error l (j - s) = Some r.
  Proof.
    induction l as [|x l IH]; intros s j H; [discriminate H|].
    cbn [ecl_index] in H. destruct (ecl_row_eq_dec _ _ _ _ _ _ _ _ _ r x) as [->|Hne].
    - injection H as <-. split; [lia|]. replace (s - s) with 0 by lia. reflexivity.
    - destruct (IH _ _ H) as [H1 H2]. split; [lia|].
      replace (j - s) with (S (j - S s)) by lia. exact H2.
  Qed.

  Lemma o1fks_idx_in (r : row) (l : list row) s j :
    IDX r l s = Some j -> In r l.
  Proof.
    intro H. destruct (o1fks_idx_spec _ _ _ _ H) as [_ H2].
    exact (nth_error_In _ _ H2).
  Qed.

  Lemma o1fks_idx_some (r : row) (l : list row) :
    In r l -> forall s, exists j, IDX r l s = Some j.
  Proof.
    induction l as [|x l IH]; intros Hin s; [destruct Hin|].
    cbn [ecl_index]. destruct (ecl_row_eq_dec _ _ _ _ _ _ _ _ _ r x) as [->|Hne].
    - eexists. reflexivity.
    - destruct Hin as [->|Hin]; [congruence|]. exact (IH Hin (S s)).
  Qed.

  Lemma o1fks_number_in (l : list row) :
    forall pre (r : row) j, IDX r (pre ++ l) 0 = Some j -> length pre <= j ->
    In (j, r) (NUM (pre ++ l) l (length pre)).
  Proof.
    induction l as [|x l IH]; intros pre r j H Hj.
    - exfalso. destruct (o1fks_idx_spec _ _ _ _ H) as [_ H2].
      assert (Hn : nth_error (pre ++ []) (j - 0) <> None)
        by (rewrite H2; discriminate).
      apply nth_error_Some in Hn. rewrite app_nil_r, Nat.sub_0_r in Hn. lia.
    - cbn [ecl_number].
      destruct (Nat.eq_dec j (length pre)) as [Ej|Ene].
      + subst j.
        destruct (o1fks_idx_spec _ _ _ _ H) as [_ H2].
        rewrite Nat.sub_0_r, nth_error_app2 in H2; [|lia].
        rewrite Nat.sub_diag in H2. cbn in H2. injection H2 as <-.
        rewrite H. rewrite Nat.eqb_refl. left. reflexivity.
      + assert (Hp : (pre ++ [x]) ++ l = pre ++ x :: l)
          by (rewrite <- app_assoc; reflexivity).
        assert (Hrec : In (j, r) (NUM (pre ++ x :: l) l (S (length pre)))).
        { pose proof (IH (pre ++ [x]) r j) as IH'. rewrite Hp in IH'.
          rewrite length_app in IH'. cbn [length] in IH'.
          replace (length pre + 1) with (S (length pre)) in IH' by lia.
          apply IH'; [exact H | lia]. }
        destruct (IDX x (pre ++ x :: l) 0) as [j0|].
        * destruct (Nat.eqb (length pre) j0); [right; exact Hrec | exact Hrec].
        * exact Hrec.
  Qed.

  Lemma o1fks_numbered_in (all : list row) (r : row) :
    In r all -> exists j, In (j, r) (NUM all all 0).
  Proof.
    intro Hin. destruct (o1fks_idx_some _ _ Hin 0) as [j Hj].
    exists j. exact (o1fks_number_in all [] r j Hj (Nat.le_0_l _)).
  Qed.
End Idx.

(* Entries of a finished ev_ens for one entity agree. *)
Lemma o1fks_ens_det {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) ens :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  forall e p1 p2, In (e, p1) ens -> In (e, p2) ens -> p1 = p2.
Proof.
  intros H e p1 p2 H1 H2. unfold E.ev_ens in H.
  destruct (ecl_map_in _ _ _ H _ H1) as [a1 [_ F1]].
  destruct (ecl_map_in _ _ _ H _ H2) as [a2 [_ F2]].
  pose proof (ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q a1 _ F1) as E1.
  pose proof (ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q a2 _ F2) as E2.
  cbn in E1, E2. subst a1 a2. rewrite F1 in F2. injection F2 as <-. reflexivity.
Qed.

(* Rows of an entry of a finished ev_ens are rows of its entity. *)
Lemma o1fks_ens_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) ens :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  forall e pl rs r, In (e, (pl, rs)) ens -> In r rs -> er_en r = e.
Proof.
  intros H e pl rs r Hin Hr. unfold E.ev_ens in H.
  destruct (ecl_map_in _ _ _ H _ Hin) as [a [_ F]]. cbn beta in F.
  pose proof (ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q a _
    (eq_ind_r (fun F0 => F0) F eq_refl)) as Ea.
  cbn in Ea. subst a.
  apply ecl_bind_inv in F as [b [_ F]]. cbn beta in F.
  apply ecl_bind_inv in F as [pr [Hpr F]]. cbn beta in F.
  injection F as Epr. subst pr.
  unfold E.ev_block in Hpr.
  destruct (E.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b) as [[x ty]|];
    [discriminate Hpr|].
  apply ecl_bind_inv in Hpr as [rs0 [Hloop Hpr]]. cbn beta in Hpr.
  injection Hpr as _ Hrs. subst rs0. cbn in Hr.
  refine (Proofs.eval_types.ev_loop_en V_eq_dec En1_eq_dec T q b e _ _ _ _ Hloop _ r Hr).
  intros t [<-|[]]. reflexivity.
Qed.

(* The entity of the row eval_fk computes. *)
Lemma o1fks_fk_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj) (k : Fk2)
    (r z : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) a b :
  E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r = E.ev_ok z ->
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (a, b) ->
  er_en z = b.
Proof.
  intros H Hk. unfold E.eval_fk in H.
  match type of H with
  | context [match ?x with inr _ => _ | inl _ => _ end] =>
      destruct x as [t|m] eqn:Eqt; [|discriminate H]
  end.
  rewrite Hk in H. cbn [E.ev_of_option E.ev_bind snd] in H.
  apply ecl_bind_inv in H as [b2 [_ H]]. cbn beta in H.
  apply ecl_bind_inv in H as [cells [_ H]]. cbn beta in H.
  injection H as <-. reflexivity.
Qed.

Theorem ecl_o12_o1_fks_proof : ecl_o12_o1_fks.
Proof.
  unfold ecl_o12_o1_fks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros Hsrc Hnm HQ1 HQ2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans
    Hrun Hrun1 Hread Hrun2 k a b r Hk Ha Hr.
  unfold E.eval_inst in Hrun1.
  apply ecl_bind_inv in Hrun1 as [ens [Hens H1]]. cbv zeta beta in H1.
  apply ecl_bind_inv in H1 as [fks [Hfks H2]]. cbn beta in H2.
  apply ecl_bind_inv in H2 as [atts [Hatts H3]]. cbn beta in H3.
  injection H3 as Eo1.
  assert (Hevo_ens : evo_ens o1 = ens) by (rewrite <- Eo1; reflexivity).
  assert (Hevo_fks : evo_fks o1
    = combine (concat (map (fun p => snd (snd p)) ens)) fks)
    by (rewrite <- Eo1; reflexivity).
  unfold ecl_out_view in Hr. cbn [vw_rows] in Hr. rewrite Hevo_ens in Hr.
  destruct (key_lookup En2_eq_dec a ens) as [[pl rs]|] eqn:Ep; [|destruct Hr].
  cbn [snd] in Hr.
  pose proof (o1fks_kl_in _ _ _ _ Ep) as Hin_ap.
  assert (Hrows : In r (concat (map (fun p => snd (snd p)) ens))).
  { apply in_concat. exists rs. split; [|exact Hr].
    apply in_map_iff. exists (a, (pl, rs)). split; [reflexivity | exact Hin_ap]. }
  pose proof (o1fks_ens_en V_eq_dec En1_eq_dec En2_eq_dec T q Q1 ens Hens
    a pl rs r Hin_ap Hr) as Hena.
  pose proof (ecl_map_forall2 _ _ _ Hfks) as HF2.
  destruct (o1fks_lookup_combine (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) _ _ _ HF2
    r Hrows) as [lr [Hlr HPr]].
  pose proof (o1fks_kl_in _ _ _ _ Hk) as Hk_in.
  rewrite o1fks_kl_assoc in Hk.
  assert (Hkin : In k (map fst (filter (fun p => if En2_eq_dec (fst (snd p)) (er_en r)
                    then true else false) (sch_fks (q_dst Q1))))).
  { apply in_map_iff. exists (k, (a, b)). split; [reflexivity|].
    apply filter_In. split; [exact Hk_in|].
    cbn [fst snd]. rewrite Hena.
    destruct (En2_eq_dec a a) as [_|n]; [reflexivity | exfalso; apply n; reflexivity]. }
  destruct (evf_map_key Fk2_eq_dec
    (fun k0 => E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A k0 r)
    _ _ HPr k Hkin) as [z [Hz Hal]].
  pose proof (o1fks_fk_en V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Sk_eq_dec Q1 T A k r z a b Hz Hk) as Hzen.
  assert (Hlr' : key_lookup (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) r (evo_fks o1)
    = Some lr) by (rewrite Hevo_fks; exact Hlr).
  exists z. split; [|split; [|exact Hz]].
  - unfold ecl_out_view. cbn [vw_fk]. rewrite Hlr'.
    rewrite o1fks_kl_assoc. exact Hal.
  - (* z is a row of o1, by the read-back check *)
    unfold ecl_read in Hread.
    match type of Hread with
    | context [match ?x with inr _ => _ | inl _ => _ end] =>
        destruct x as [T0|e0] eqn:Etab; [|discriminate Hread]
    end.
    unfold ecl_tables in Etab.
    match type of Etab with
    | context [match ?x with inr _ => _ | inl _ => _ end] =>
        destruct x as [fks'|e0] eqn:Efk; [|discriminate Etab]
    end.
    unfold ecl_fks in Efk.
    assert (HrIn : In r (ecl_rows o1)).
    { unfold ecl_rows. rewrite Hevo_ens. exact Hrows. }
    destruct (o1fks_numbered_in V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (ecl_rows o1) r HrIn)
      as [j Hj].
    destruct (o1fks_traverse _ _ _ Efk (j, r) Hj) as [bb Hbb]. cbn beta in Hbb.
    cbn [snd] in Hbb. rewrite Hlr' in Hbb.
    match type of Hbb with
    | context [match ?x with inr _ => _ | inl _ => _ end] =>
        destruct x as [l1|e1] eqn:Etr; [|discriminate Hbb]
    end.
    destruct (o1fks_traverse _ _ _ Etr (k, z) (evf_assoc_in _ _ _ _ Hal))
      as [b0 Hfe].
    unfold ecl_fk_entry in Hfe. cbn [fst snd] in Hfe.
    match type of Hfe with
    | context [match ?x with Some _ => _ | None => _ end] =>
        destruct x as [j'|] eqn:Eid; [|discriminate Hfe]
    end.
    unfold ecl_row_id in Eid.
    pose proof (o1fks_idx_in V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ Eid) as Hzin.
    unfold ecl_rows in Hzin. rewrite Hevo_ens in Hzin.
    apply in_concat in Hzin as [rsz [Hrsz Hzr]].
    apply in_map_iff in Hrsz as [[e' [pl' rs'']] [Eq Hin']].
    cbn [snd] in Eq. subst rsz.
    pose proof (o1fks_ens_en V_eq_dec En1_eq_dec En2_eq_dec T q Q1 ens Hens
      e' pl' rs'' z Hin' Hzr) as Hen'.
    rewrite Hzen in Hen'. subst e'.
    unfold ecl_out_view. cbn [vw_rows]. rewrite Hevo_ens.
    destruct (o1fks_kl_ex En2_eq_dec b ens _ Hin') as [pp Hpp].
    rewrite Hpp.
    pose proof (o1fks_ens_det V_eq_dec En1_eq_dec En2_eq_dec T q Q1 ens Hens
      b pp (pl', rs'') (o1fks_kl_in _ _ _ _ Hpp) Hin') as Epp.
    subst pp. exact Hzr.
Qed.

Print Assumptions ecl_o12_o1_fks_proof.
