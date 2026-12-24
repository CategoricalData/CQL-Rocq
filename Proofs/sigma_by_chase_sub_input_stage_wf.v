(* Helper for sub-step sbc2_input_stage (piece sigma-by-chase):
   the one schema C is well formed, the placed and declared instance Q is
   well formed, and the shape clauses of sbc2_shape hold for Q with the
   identity transform. Everything is stated under the facts that sbc_hyps
   gives (unpacked in the main file). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate
  Spec.base_instance Spec.base_mapping_check Spec.rel_sigma_eds
  Spec.base_transform Spec.sigma_by_chase.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_sub_sig_inst_check
  Proofs.sigma_by_chase_sub_input_stage_tr
  Proofs.sigma_by_chase_sub_input_stage_kb.
From CqlCoq Require Spec.base_instance_check Spec.base_schema_check
  Spec.base_collage Spec.base_transform_id_comp Proofs.base_transform_id_comp
  Proofs.sort_with_check_agree Spec.sigma_pointwise Spec.base_saturate_correct.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---- list facts ---- *)

Lemma sbiw_all_inl {A B E : Type} (f : A -> (B + E)%type) l bs :
  sbc_all f l = inl bs ->
  (forall b, In b bs -> exists a, In a l /\ f a = inl b) /\
  (forall a, In a l -> exists b, In b bs /\ f a = inl b).
Proof.
  revert bs; induction l as [|a l IH]; intros bs H; cbn in H.
  - injection H as <-. split; intros ? [].
  - destruct (f a) as [b|e] eqn:Ef; [|discriminate].
    destruct (sbc_all f l) as [bs'|e] eqn:El; [|discriminate].
    injection H as <-. destruct (IH bs' eq_refl) as [H1 H2]. split.
    + intros b' [<-|Hb].
      * exists a. split; [left; reflexivity|exact Ef].
      * destruct (H1 _ Hb) as (a' & Ha' & E').
        exists a'. split; [right; exact Ha'|exact E'].
    + intros a' [<-|Ha].
      * exists b. split; [left; reflexivity|exact Ef].
      * destruct (H2 _ Ha) as (b' & Hb & E').
        exists b'. split; [right; exact Hb|exact E'].
Qed.

Lemma sbiw_dedup_in {A : Type} (eqb : A -> A -> bool) l y :
  In y (dedup_by eqb l) -> In y l.
Proof.
  induction l as [|a l IH]; cbn; [tauto|].
  intros [<-|H]; [left; reflexivity|].
  apply filter_In in H. right. exact (IH (proj1 H)).
Qed.

Lemma sbiw_mt {K X : Type} (dec : EqDec K) (l : list (K * X)) k v :
  keys_agree l -> In (k, v) l -> maps_to l k v.
Proof.
  intros Hk H. exact (proj2 (maps_to_iff_in_proof K X dec l k v Hk) H).
Qed.

Lemma sbiw_lookup {K X : Type} (dec : EqDec K) (l : list (K * X)) k v :
  keys_agree l -> In (k, v) l -> sbc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hk H; cbn; [destruct H|].
  destruct (dec k k') as [<-|Hne].
  - f_equal. apply (Hk k); [left; reflexivity|exact H].
  - destruct H as [E|H]; [injection E as -> ->; congruence|].
    apply IH; [|exact H].
    intros a b c H1 H2. exact (Hk a b c (or_intror H1) (or_intror H2)).
Qed.

Lemma sbiw_ka_map {K X X' : Type} (fx : X -> X') (l : list (K * X)) :
  keys_agree l -> keys_agree (map (fun p => (fst p, fx (snd p))) l).
Proof.
  intros Hk k v1 v2 H1 H2.
  apply in_map_iff in H1. destruct H1 as ([k1 a1] & E1 & I1).
  apply in_map_iff in H2. destruct H2 as ([k2 a2] & E2 & I2).
  cbn in E1, E2. injection E1 as <- <-. injection E2 as E2 <-. subst k2.
  rewrite (Hk _ _ _ I1 I2). reflexivity.
Qed.

(* ---- the main section ---- *)

Section W.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj).
  Variable x : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj.
  Hypothesis HSwf : Spec.base_schema_check.sch_wf java_tys obj_test (map_src M).
  Hypothesis HTwf : Spec.base_schema_check.sch_wf java_tys obj_test (map_dst M).
  Hypothesis Hwf : map_wf java_tys obj_test x M.
  Hypothesis Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Hypothesis HC : sbc_schema En1_eq_dec M = inl C.

  Definition sbiw_ens : list (En1 + En2) :=
    map (@inl En1 En2) (sch_ens (map_src M)) ++ map (@inr En1 En2) (sch_ens (map_dst M)).

  Definition sbiw_fks links : list (sbc_fk En1 Fk1 Fk2 * ((En1 + En2) * (En1 + En2))) :=
    map (fun p => (@sbcf_src En1 Fk1 Fk2 (fst p),
                   (@inl En1 En2 (fst (snd p)), @inl En1 En2 (snd (snd p)))))
        (sch_fks (map_src M))
    ++ map (fun p => (@sbcf_dst En1 Fk1 Fk2 (fst p),
                   (@inr En1 En2 (fst (snd p)), @inr En1 En2 (snd (snd p)))))
        (sch_fks (map_dst M))
    ++ links.

  Definition sbiw_atts : list ((Att1 + Att2) * ((En1 + En2) * Ty)) :=
    map (fun p => (@inl Att1 Att2 (fst p), (@inl En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_src M))
    ++ map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_dst M)).

  Definition sbiw_eqs :=
    map (fun q => Build_sch_eq (sch_eq_var q) (@inl En1 En2 (sch_eq_en q))
                     (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_lhs q))
                     (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_rhs q)))
        (sch_eqs (map_src M))
    ++ map (fun q => Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
                     (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_lhs q))
                     (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_rhs q)))
        (sch_eqs (map_dst M)).

  Lemma sbiw_C : exists links,
    sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)) = inl links /\
    C = Build_schema (sch_ts (map_dst M)) sbiw_ens (sbiw_fks links) sbiw_atts sbiw_eqs.
  Proof.
    pose proof HC as H. unfold sbc_schema in H. cbv zeta in H. revert H.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|e] eqn:E; intro H; [|discriminate].
    exists links. split; [reflexivity|]. injection H as H. symmetry. exact H.
  Qed.

  Lemma sbiw_img_ens e e2 : map_en_img En1_eq_dec M e = Some e2 ->
    In e2 (sch_ens (map_dst M)).
  Proof.
    intro H. apply (lk_some En1_eq_dec) in H. apply maps_to_in in H.
    destruct Hwf as (_ & _ & _ & W4 & _). exact (proj1 (W4 _ _ H)).
  Qed.

  Lemma sbiw_fk_cases links k v :
    sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)) = inl links ->
    In (k, v) (sbiw_fks links) ->
    (exists k0 e1 e2, k = sbcf_src k0 /\ v = (inl e1, inl e2) /\
        In (k0, (e1, e2)) (sch_fks (map_src M))) \/
    (exists k0 e1 e2, k = sbcf_dst k0 /\ v = (inr e1, inr e2) /\
        In (k0, (e1, e2)) (sch_fks (map_dst M))) \/
    (exists e e2, k = sbcf_link e /\ v = (inl e, inr e2) /\
        In e (sch_ens (map_src M)) /\ map_en_img En1_eq_dec M e = Some e2).
  Proof.
    intros Hl H. unfold sbiw_fks in H. apply in_app_iff in H. destruct H as [H|H].
    - left. apply in_map_iff in H. destruct H as ([k0 [e1 e2]] & E & H).
      cbn in E. injection E as <- <-.
      exists k0, e1, e2. split; [reflexivity|split; [reflexivity|exact H]].
    - apply in_app_iff in H. destruct H as [H|H].
      + right; left. apply in_map_iff in H. destruct H as ([k0 [e1 e2]] & E & H).
        cbn in E. injection E as <- <-.
        exists k0, e1, e2. split; [reflexivity|split; [reflexivity|exact H]].
      + right; right. destruct (proj1 (sbiw_all_inl _ _ _ Hl) _ H) as (e & He & Ef).
        unfold sbc_link_entry in Ef.
        destruct (map_en_img En1_eq_dec M e) as [e2|] eqn:Ei; [|discriminate].
        injection Ef as <- <-.
        exists e, e2. split; [reflexivity|split; [reflexivity|split; [exact He|exact Ei]]].
  Qed.

  Lemma sbiw_att_cases a v :
    In (a, v) sbiw_atts ->
    (exists a0 e ty, a = inl a0 /\ v = (inl e, ty) /\
        In (a0, (e, ty)) (sch_atts (map_src M))) \/
    (exists a0 e ty, a = inr a0 /\ v = (inr e, ty) /\
        In (a0, (e, ty)) (sch_atts (map_dst M))).
  Proof.
    intro H. unfold sbiw_atts in H. apply in_app_iff in H. destruct H as [H|H].
    - left. apply in_map_iff in H. destruct H as ([a0 [e ty]] & E & H).
      cbn in E. injection E as <- <-.
      exists a0, e, ty. split; [reflexivity|split; [reflexivity|exact H]].
    - right. apply in_map_iff in H. destruct H as ([a0 [e ty]] & E & H).
      cbn in E. injection E as <- <-.
      exists a0, e, ty. split; [reflexivity|split; [reflexivity|exact H]].
  Qed.

  Lemma sbiw_fks_ka links :
    sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)) = inl links ->
    keys_agree (sbiw_fks links).
  Proof.
    intros Hl k v1 v2 H1 H2.
    destruct HSwf as (_ & SK & _). destruct HTwf as (_ & TK & _).
    destruct (sbiw_fk_cases _ _ _ Hl H1)
      as [(k0 & a1 & b1 & -> & -> & I1)|[(k0 & a1 & b1 & -> & -> & I1)
         |(e & e2 & -> & -> & I1 & F1)]];
    destruct (sbiw_fk_cases _ _ _ Hl H2)
      as [(k1 & a2 & b2 & E & -> & I2)|[(k1 & a2 & b2 & E & -> & I2)
         |(e' & e2' & E & -> & I2 & F2)]];
    try discriminate E; injection E as <-.
    - pose proof (SK _ _ _ I1 I2) as Q. injection Q as <- <-. reflexivity.
    - pose proof (TK _ _ _ I1 I2) as Q. injection Q as <- <-. reflexivity.
    - rewrite F1 in F2. injection F2 as <-. reflexivity.
  Qed.

  Lemma sbiw_atts_ka : keys_agree sbiw_atts.
  Proof.
    intros k v1 v2 H1 H2.
    destruct HSwf as (_ & _ & SK & _). destruct HTwf as (_ & _ & TK & _).
    destruct (sbiw_att_cases _ _ H1)
      as [(k0 & a1 & b1 & -> & -> & I1)|(k0 & a1 & b1 & -> & -> & I1)];
    destruct (sbiw_att_cases _ _ H2)
      as [(k1 & a2 & b2 & E & -> & I2)|(k1 & a2 & b2 & E & -> & I2)];
    try discriminate E; injection E as <-.
    - pose proof (SK _ _ _ I1 I2) as Q. injection Q as <- <-. reflexivity.
    - pose proof (TK _ _ _ I1 I2) as Q. injection Q as <- <-. reflexivity.
  Qed.

  (* ---- facts about C ---- *)

  Lemma sbiw_C_ts : sch_ts C = sch_ts (map_dst M).
  Proof. destruct sbiw_C as (links & _ & ->). reflexivity. Qed.

  Lemma sbiw_C_ens_src e : In e (sch_ens (map_src M)) -> In (inl e) (sch_ens C).
  Proof.
    intro H. destruct sbiw_C as (links & _ & ->). cbn [sch_ens]. unfold sbiw_ens.
    apply in_or_app. left. apply in_map. exact H.
  Qed.

  Lemma sbiw_C_ens_dst e : In e (sch_ens (map_dst M)) -> In (inr e) (sch_ens C).
  Proof.
    intro H. destruct sbiw_C as (links & _ & ->). cbn [sch_ens]. unfold sbiw_ens.
    apply in_or_app. right. apply in_map. exact H.
  Qed.

  Lemma sbiw_C_ka_fks : keys_agree (sch_fks C).
  Proof. destruct sbiw_C as (links & Hl & ->). exact (sbiw_fks_ka _ Hl). Qed.

  Lemma sbiw_C_ka_atts : keys_agree (sch_atts C).
  Proof. destruct sbiw_C as (links & Hl & ->). exact sbiw_atts_ka. Qed.

  Lemma sbiw_C_att_src a e ty : maps_to (sch_atts (map_src M)) a (e, ty) ->
    maps_to (sch_atts C) (inl a) (inl e, ty).
  Proof.
    intro H. apply maps_to_in in H.
    apply (sbiw_mt (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)); [exact sbiw_C_ka_atts|].
    destruct sbiw_C as (links & _ & ->). cbn [sch_atts]. unfold sbiw_atts.
    apply in_or_app. left. apply in_map_iff. exists (a, (e, ty)).
    split; [reflexivity|exact H].
  Qed.

  Lemma sbiw_C_att_dst a e ty : maps_to (sch_atts (map_dst M)) a (e, ty) ->
    maps_to (sch_atts C) (inr a) (inr e, ty).
  Proof.
    intro H. apply maps_to_in in H.
    apply (sbiw_mt (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)); [exact sbiw_C_ka_atts|].
    destruct sbiw_C as (links & _ & ->). cbn [sch_atts]. unfold sbiw_atts.
    apply in_or_app. right. apply in_map_iff. exists (a, (e, ty)).
    split; [reflexivity|exact H].
  Qed.

  Lemma sbiw_C_fk_src k e1 e2 : maps_to (sch_fks (map_src M)) k (e1, e2) ->
    maps_to (sch_fks C) (sbcf_src k) (inl e1, inl e2).
  Proof.
    intro H. apply maps_to_in in H.
    apply (sbiw_mt (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec));
      [exact sbiw_C_ka_fks|].
    destruct sbiw_C as (links & _ & ->). cbn [sch_fks]. unfold sbiw_fks.
    apply in_or_app. left. apply in_map_iff. exists (k, (e1, e2)).
    split; [reflexivity|exact H].
  Qed.

  Lemma sbiw_C_fk_dst k e1 e2 : maps_to (sch_fks (map_dst M)) k (e1, e2) ->
    maps_to (sch_fks C) (sbcf_dst k) (inr e1, inr e2).
  Proof.
    intro H. apply maps_to_in in H.
    apply (sbiw_mt (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec));
      [exact sbiw_C_ka_fks|].
    destruct sbiw_C as (links & _ & ->). cbn [sch_fks]. unfold sbiw_fks.
    apply in_or_app. right. apply in_or_app. left. apply in_map_iff.
    exists (k, (e1, e2)). split; [reflexivity|exact H].
  Qed.

  Lemma sbiw_C_link e e2 : In e (sch_ens (map_src M)) ->
    map_en_img En1_eq_dec M e = Some e2 ->
    maps_to (sch_fks C) (sbcf_link e) (inl e, inr e2).
  Proof.
    intros He Ei.
    apply (sbiw_mt (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec));
      [exact sbiw_C_ka_fks|].
    destruct sbiw_C as (links & Hl & ->). cbn [sch_fks]. unfold sbiw_fks.
    apply in_or_app. right. apply in_or_app. right.
    destruct (proj2 (sbiw_all_inl _ _ _ Hl) _ He) as (b & Hb & Eb).
    unfold sbc_link_entry in Eb. rewrite Ei in Eb. injection Eb as <-. exact Hb.
  Qed.

  (* ---- transport into the one schema ---- *)

  Lemma sbiw_tr_sch_src (ct : list (V * Ty)) (ce : list (V * En1))
      (t : term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj) s :
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys (map_src M)) ct ce t s ->
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys C) ct
      (map (fun p => (fst p, inl (snd p))) ce)
      (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) t) (sbit_sort (@inl En1 En2) s).
  Proof.
    apply (sbit_sort_tr obj_test _ _ inl sbcf_src inl).
    - intros f d H. cbn [td_sig Spec.base_schema_check.sch_decls] in *.
      rewrite sbiw_C_ts, <- Hts. exact H.
    - intros ty c H. exact H.
    - intros ty H. cbn [td_sig Spec.base_schema_check.sch_decls] in *.
      rewrite sbiw_C_ts, <- Hts. exact H.
    - intros e H. exact (sbiw_C_ens_src e H).
    - intros a e ty H. exact (sbiw_C_att_src a e ty H).
    - intros k e1 e2 H. exact (sbiw_C_fk_src k e1 e2 H).
    - intros g e H. apply maps_to_in in H. destruct H.
    - intros g e H. apply maps_to_in in H. destruct H.
  Qed.

  Lemma sbiw_tr_sch_dst (ct : list (V * Ty)) (ce : list (V * En2))
      (t : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj) s :
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys (map_dst M)) ct ce t s ->
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys C) ct
      (map (fun p => (fst p, inr (snd p))) ce)
      (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) t)
      (sbit_sort (@inr En1 En2) s).
  Proof.
    apply (sbit_sort_tr obj_test _ _ inr sbcf_dst inr).
    - intros f d H. cbn [td_sig Spec.base_schema_check.sch_decls] in *.
      rewrite sbiw_C_ts. exact H.
    - intros ty c H. exact H.
    - intros ty H. cbn [td_sig Spec.base_schema_check.sch_decls] in *.
      rewrite sbiw_C_ts. exact H.
    - intros e H. exact (sbiw_C_ens_dst e H).
    - intros a e ty H. exact (sbiw_C_att_dst a e ty H).
    - intros k e1 e2 H. exact (sbiw_C_fk_dst k e1 e2 H).
    - intros g e H. apply maps_to_in in H. destruct H.
    - intros g e H. apply maps_to_in in H. destruct H.
  Qed.

  Lemma sbiw_sch_wf : Spec.base_schema_check.sch_wf java_tys obj_test C.
  Proof.
    pose proof sbiw_C_ka_fks as Kf. pose proof sbiw_C_ka_atts as Ka.
    pose proof sbiw_tr_sch_src as Trs. pose proof sbiw_tr_sch_dst as Trd.
    destruct sbiw_C as (links & Hl & HCe).
    pose proof HSwf as (Sts & SK1 & SK2 & Sa & Sf & Se).
    pose proof HTwf as (Tts & TK1 & TK2 & Ta & Tf & Te).
    unfold Spec.base_schema_check.sch_wf.
    rewrite HCe in Kf, Ka, Trs, Trd |- *. cbn [sch_ts sch_ens sch_fks sch_atts sch_eqs] in *.
    refine (conj Tts (conj Kf (conj Ka (conj _ (conj _ _))))).
    - intros a en ty H.
      destruct (sbiw_att_cases _ _ H)
        as [(a0 & e & ty' & _ & E & I1)|(a0 & e & ty' & _ & E & I1)];
        injection E as -> ->; unfold sbiw_ens.
      + destruct (Sa _ _ _ I1) as [H1 H2]. split.
        * rewrite <- Hts. exact H1.
        * apply in_or_app. left. apply in_map. exact H2.
      + destruct (Ta _ _ _ I1) as [H1 H2]. split.
        * exact H1.
        * apply in_or_app. right. apply in_map. exact H2.
    - intros k en1 en2 H. unfold sbiw_ens.
      destruct (sbiw_fk_cases _ _ _ Hl H)
        as [(k0 & a1 & b1 & _ & E & I1)|[(k0 & a1 & b1 & _ & E & I1)
           |(e & e2 & _ & E & I1 & F1)]];
        injection E as -> ->.
      + destruct (Sf _ _ _ I1) as [H1 H2].
        split; apply in_or_app; left; apply in_map; assumption.
      + destruct (Tf _ _ _ I1) as [H1 H2].
        split; apply in_or_app; right; apply in_map; assumption.
      + split.
        * apply in_or_app. right. apply in_map. exact (sbiw_img_ens _ _ F1).
        * apply in_or_app. left. apply in_map. exact I1.
    - intros q H. unfold sbiw_eqs in H. apply in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (q0 & <- & Hq).
        destruct (Se q0 Hq) as (Hen & s & Hs1 & Hs2).
        unfold Spec.base_schema_check.sch_eq_wf,
          Spec.base_schema_check.sch_has_sort in *.
        cbn [sch_eq_en sch_eq_lhs sch_eq_rhs sch_eq_var
             Spec.base_schema_check.eq_ctxt Spec.base_schema_check.eq_ctxe] in *.
        split; [unfold sbiw_ens; apply in_or_app; left; apply in_map; exact Hen|].
        exists (sbit_sort inl s). split.
        * exact (Trs _ _ _ _ Hs1).
        * exact (Trs _ _ _ _ Hs2).
      + apply in_map_iff in H. destruct H as (q0 & <- & Hq).
        destruct (Te q0 Hq) as (Hen & s & Hs1 & Hs2).
        unfold Spec.base_schema_check.sch_eq_wf,
          Spec.base_schema_check.sch_has_sort in *.
        cbn [sch_eq_en sch_eq_lhs sch_eq_rhs sch_eq_var
             Spec.base_schema_check.eq_ctxt Spec.base_schema_check.eq_ctxe] in *.
        split; [unfold sbiw_ens; apply in_or_app; right; apply in_map; exact Hen|].
        exists (sbit_sort inr s). split.
        * exact (Trd _ _ _ _ Hs1).
        * exact (Trd _ _ _ _ Hs2).
  Qed.


  (* ---- the placed, declared instance Q ---- *)

  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable P : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj).
  Hypothesis HIsrc : inst_sch I = map_src M.
  Hypothesis Hiwf : Spec.base_instance_check.inst_wf java_tys obj_test I.
  Hypothesis HPwf : Spec.base_instance_check.inst_wf java_tys obj_test P.
  Hypothesis HJ : inst_sch P = map_dst M.
  Hypothesis Hsk : inst_sks P = inst_sks I.
  Hypothesis HG : Forall2
    (fun (p : Gen * En1) (p' : Gen * En2) =>
       fst p' = fst p /\ map_en_img En1_eq_dec M (snd p) = Some (snd p'))
    (inst_gens I) (inst_gens P).
  Hypothesis HE : Forall2
    (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
         (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_ok (ieq_rhs q'))
    (inst_eqs I) (inst_eqs P).
  Hypothesis Heds : sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0.

  Local Abbreviation Q := (sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))).

  Definition sbiw_litf (p : Obj * Ty) : Prop :=
    exists c, maps_to java_tys (snd p) c /\ obj_test c (fst p) = obj_ok /\
      In (snd p) (sig_sorts (ts_sig (sch_ts (map_dst M)))).

  Lemma sbiw_ewh_sub (s : En1) L
      (e : ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj) :
    In e (match L with
          | [] => []
          | c => [Build_ed [(x, s_en (inl s))] [] [] c false]
          end) -> ed_ewh e = L.
  Proof. destruct L; cbn; [intros []|intros [<-|[]]; reflexivity]. Qed.

  Lemma sbiw_lits p :
    In p (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) ->
    sbiw_litf p.
  Proof.
    intro H. unfold sbc_rule_lits, sbc_rules in H.
    apply in_flat_map in H. destruct H as (e & He & Hp).
    apply in_flat_map in He. destruct He as (s & _ & He).
    match type of He with
    | In e (match ?L0 with [] => _ | _ :: _ => _ end) =>
        destruct L0 as [|a0 l0] eqn:EL; [destruct He|]
    end.
    destruct He as [<-|[]]. cbn [ed_ewh] in Hp. rewrite <- EL in Hp. clear EL.
    apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
    apply in_flat_map in Hq. destruct Hq as (e' & He' & Hq).
    apply filter_In in He'. destruct He' as [He' _].
    pose proof Heds as Hd. unfold sbc_eds in Hd. revert Hd.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M)))) as [e1|er] eqn:E1;
      [|intro Hd; discriminate Hd].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M)))) as [e2|er] eqn:E2;
      intro Hd; [|discriminate Hd].
    injection Hd as Hd. rewrite <- Hd in He'. apply in_app_iff in He'.
    destruct He' as [He'|He'].
    - destruct (proj1 (sbiw_all_inl _ _ _ E1) _ He') as ([k [s1 s2]] & _ & Ef).
      unfold sbc_fk_ed in Ef. cbv zeta in Ef. cbn [fst snd] in Ef.
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|]; [|discriminate Ef].
      injection Ef as <-. unfold sbc_ed in Hq. cbn [ed_ewh] in Hq.
      destruct Hq as [<-|[]]. cbn [fst snd] in Hp.
      rewrite sbit_objs_path in Hp. cbn in Hp. destruct Hp.
    - destruct (proj1 (sbiw_all_inl _ _ _ E2) _ He') as ([a [s1 ty]] & _ & Ef).
      unfold sbc_att_ed in Ef. cbv zeta in Ef. cbn [fst snd] in Ef.
      destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate Ef].
      injection Ef as <-. unfold sbc_ed in Hq. cbn [ed_ewh] in Hq.
      destruct Hq as [<-|[]]. cbn [fst snd] in Hp.
      apply in_app_iff in Hp. destruct Hp as [Hp|Hp]; [cbn in Hp; destruct Hp|].
      destruct (sbit_objs_subst V_eq_dec _ _ _ _ Hp) as [Hp'|Hp'];
        [cbn in Hp'; destruct Hp'|].
      unfold sbc_lift_dst in Hp'. rewrite sbit_objs_map in Hp'.
      apply (lk_some Att1_eq_dec) in Ei. apply maps_to_in in Ei.
      destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
      destruct (W6 _ _ Ei) as (en & ty' & _ & _ & Hs).
      unfold att_img_has_sort in Hs.
      destruct (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ _ _ Hs p Hp')
        as (c & H1 & H2 & H3).
      exists c. split; [exact H1|split; [exact H2|exact H3]].
  Qed.

  Lemma sbiw_lit_sort {En' Fk' Att' Gen' Sk' : Type}
      (D : term_decls Ty En' Sym Fk' Att' Gen' Sk' Cls)
      (ct : list (V * Ty)) (ce : list (V * En')) o ty :
    td_java_tys D = java_tys -> td_sig D = ts_sig (sch_ts (map_dst M)) ->
    sbiw_litf (o, ty) ->
    has_sort obj_test D ct ce (@t_obj V Ty Sym Fk' Att' Gen' Sk' Obj o ty) (s_ty ty).
  Proof.
    intros Ej Es (c & Hm & Ho & Hin). eapply hs_obj with (c := c).
    - rewrite Ej. exact Hm.
    - exact Ho.
    - cbn [sort_declared]. unfold sig_has_sort. rewrite Es. exact Hin.
  Qed.

  Lemma sbiw_I_en g e : In (g, e) (inst_gens I) -> In e (sch_ens (map_src M)).
  Proof.
    intro H. destruct Hiwf as (_ & _ & G3 & _). rewrite <- HIsrc. exact (G3 _ _ H).
  Qed.

  Lemma sbiw_I_sk_ty s ty : In (s, ty) (inst_sks I) ->
    sig_has_sort (ts_sig (sch_ts (map_dst M))) ty.
  Proof.
    intro H. destruct Hiwf as (_ & _ & _ & S4 & _). rewrite <- Hts, <- HIsrc.
    exact (S4 _ _ H).
  Qed.

  Lemma sbiw_G g e : In (g, e) (inst_gens I) ->
    exists e2, map_en_img En1_eq_dec M e = Some e2 /\ In (g, e2) (inst_gens P).
  Proof.
    intro H. destruct (fa2_l _ _ _ HG _ H) as ([g1 e2] & I1 & Ef & F1).
    cbn in Ef, F1. subst g1. exists e2. split; [exact F1|exact I1].
  Qed.

  Lemma sbiw_Q_gen g e : In (g, e) (inst_gens I) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q (t_gen g) (s_en (inl e)).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort. apply hs_gen.
    - cbn [td_gens Spec.base_instance_check.ic_decls inst_gens sbc_declare sbc_place].
      apply (sbit_maps_v inl). exact (sbiw_mt Gen_eq_dec _ _ _ (proj1 Hiwf) H).
    - cbn [sort_declared td_ens Spec.base_instance_check.ic_decls inst_sch
           sbc_declare sbc_place].
      exact (sbiw_C_ens_src _ (sbiw_I_en _ _ H)).
  Qed.

  Lemma sbiw_Q_sk s ty : In (s, ty) (inst_sks I) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q (t_sk s) (s_ty ty).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort. apply hs_sk.
    - cbn [td_sks Spec.base_instance_check.ic_decls inst_sks sbc_declare sbc_place].
      exact (sbiw_mt Sk_eq_dec _ _ _ (proj1 (proj2 Hiwf)) H).
    - cbn [sort_declared td_sig Spec.base_instance_check.ic_decls inst_sch
           sbc_declare sbc_place].
      rewrite sbiw_C_ts. exact (sbiw_I_sk_ty _ _ H).
  Qed.

  Lemma sbiw_Q_link g e e2 : In (g, e) (inst_gens I) ->
    map_en_img En1_eq_dec M e = Some e2 ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q
      (t_fk (sbcf_link e) (t_gen g)) (s_en (inr e2)).
  Proof.
    intros H F. unfold Spec.base_instance_check.ic_has_sort.
    eapply hs_fk with (en1 := inl e).
    - cbn [td_fks Spec.base_instance_check.ic_decls inst_sch sbc_declare sbc_place].
      exact (sbiw_C_link _ _ (sbiw_I_en _ _ H) F).
    - exact (sbiw_Q_gen _ _ H).
    - cbn [sort_declared td_ens Spec.base_instance_check.ic_decls inst_sch
           sbc_declare sbc_place].
      exact (sbiw_C_ens_dst _ (sbiw_img_ens _ _ F)).
  Qed.

  Lemma sbiw_P_gen g e2 : In (g, e2) (inst_gens P) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test P (t_gen g) (s_en e2).
  Proof.
    intro H. destruct HPwf as (K1 & _ & G3 & _).
    unfold Spec.base_instance_check.ic_has_sort. apply hs_gen.
    - exact (sbiw_mt Gen_eq_dec _ _ _ K1 H).
    - exact (G3 _ _ H).
  Qed.

  Lemma sbiw_P_sk s ty : In (s, ty) (inst_sks I) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test P (t_sk s) (s_ty ty).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort. apply hs_sk.
    - cbn [td_sks Spec.base_instance_check.ic_decls]. rewrite Hsk.
      exact (sbiw_mt Sk_eq_dec _ _ _ (proj1 (proj2 Hiwf)) H).
    - cbn [sort_declared td_sig Spec.base_instance_check.ic_decls]. rewrite HJ.
      exact (sbiw_I_sk_ty _ _ H).
  Qed.

  Lemma sbiw_P_obj o ty : sbiw_litf (o, ty) ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test P (t_obj o ty) (s_ty ty).
  Proof.
    intro Hf. unfold Spec.base_instance_check.ic_has_sort.
    apply (sbiw_lit_sort _ [] [] o ty); [reflexivity| |exact Hf].
    cbn [td_sig Spec.base_instance_check.ic_decls]. rewrite HJ. reflexivity.
  Qed.

  Lemma sbiw_tr_inst (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) s :
    Spec.base_instance_check.ic_has_sort java_tys obj_test I t s ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q
      (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) t) (sbit_sort (@inl En1 En2) s).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort in *.
    refine (sbit_sort_tr obj_test _ _ inl sbcf_src inl _ _ _ _ _ _ _ _ [] [] t s H).
    - intros f d H'. cbn [td_sig Spec.base_instance_check.ic_decls inst_sch
        sbc_declare sbc_place] in *.
      rewrite sbiw_C_ts. rewrite HIsrc, Hts in H'. exact H'.
    - intros ty c H'. exact H'.
    - intros ty H'. cbn [td_sig Spec.base_instance_check.ic_decls inst_sch
        sbc_declare sbc_place] in *.
      rewrite sbiw_C_ts. rewrite HIsrc, Hts in H'. exact H'.
    - intros e H'. cbn [td_ens Spec.base_instance_check.ic_decls inst_sch
        sbc_declare sbc_place] in *.
      rewrite HIsrc in H'. exact (sbiw_C_ens_src e H').
    - intros a e ty H'. cbn [td_atts Spec.base_instance_check.ic_decls inst_sch
        sbc_declare sbc_place] in *.
      rewrite HIsrc in H'. exact (sbiw_C_att_src a e ty H').
    - intros k e1 e2 H'. cbn [td_fks Spec.base_instance_check.ic_decls inst_sch
        sbc_declare sbc_place] in *.
      rewrite HIsrc in H'. exact (sbiw_C_fk_src k e1 e2 H').
    - intros g e H'. cbn [td_gens Spec.base_instance_check.ic_decls inst_gens
        sbc_declare sbc_place] in *.
      exact (sbit_maps_v inl _ _ _ H').
    - intros k ty H'. exact H'.
  Qed.

  Lemma sbiw_inst_wf : Spec.base_instance_check.inst_wf java_tys obj_test Q.
  Proof.
    pose proof Hiwf as (K1 & K2 & _ & _ & E5).
    unfold Spec.base_instance_check.inst_wf.
    refine (conj _ (conj K2 (conj _ (conj _ _)))).
    - cbn [inst_gens sbc_declare sbc_place]. exact (sbiw_ka_map inl _ K1).
    - intros g en H. cbn [inst_gens inst_sch sbc_declare sbc_place] in *.
      apply in_map_iff in H. destruct H as ([g0 e] & E & H). cbn in E.
      injection E as <- <-. exact (sbiw_C_ens_src _ (sbiw_I_en _ _ H)).
    - intros k ty H. cbn [inst_sks inst_sch sbc_declare sbc_place] in *.
      rewrite sbiw_C_ts. exact (sbiw_I_sk_ty _ _ H).
    - intros q H. cbn [inst_eqs sbc_declare sbc_place] in H.
      apply in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (q0 & <- & Hq).
        destruct (E5 q0 Hq) as (s & Hs1 & Hs2).
        unfold Spec.base_instance_check.ic_eq_wf. cbn [ieq_lhs ieq_rhs].
        exists (sbit_sort inl s).
        split; [exact (sbiw_tr_inst _ _ Hs1)|exact (sbiw_tr_inst _ _ Hs2)].
      + apply in_map_iff in H. destruct H as ([o ty] & <- & Hp).
        pose proof (sbiw_lits _ Hp) as Hf.
        unfold Spec.base_instance_check.ic_eq_wf, Spec.base_instance_check.ic_has_sort.
        cbn [ieq_lhs ieq_rhs fst snd].
        exists (s_ty ty).
        assert (Hs : td_sig (Spec.base_instance_check.ic_decls java_tys Q)
                     = ts_sig (sch_ts (map_dst M))).
        { cbn [td_sig Spec.base_instance_check.ic_decls inst_sch sbc_declare sbc_place].
          rewrite sbiw_C_ts. reflexivity. }
        split; exact (sbiw_lit_sort (Spec.base_instance_check.ic_decls java_tys Q) [] [] o ty eq_refl Hs Hf).
  Qed.

  (* ---- the identity transform on Q ---- *)

  Lemma sbiw_tf_gen g e : In (g, e) (inst_gens I) ->
    tf_gen_img Gen_eq_dec (Spec.base_transform_id_comp.tf_id Q) g = Some (t_gen g).
  Proof.
    intro H.
    destruct (Proofs.base_transform_id_comp.tf_id_images_proof _ _ _ _ _ _ _ _ _
                Gen_eq_dec Sk_eq_dec Q) as (_ & _ & Hg & _).
    apply Hg. exists (inl e). cbn [inst_gens sbc_declare sbc_place].
    apply in_map_iff. exists (g, e). split; [reflexivity|exact H].
  Qed.

  Lemma sbiw_tf_sk s ty : In (s, ty) (inst_sks I) ->
    tf_sk_img Sk_eq_dec (Spec.base_transform_id_comp.tf_id Q) s = Some (t_sk s).
  Proof.
    intro H.
    destruct (Proofs.base_transform_id_comp.tf_id_images_proof _ _ _ _ _ _ _ _ _
                Gen_eq_dec Sk_eq_dec Q) as (_ & _ & _ & _ & Hs & _).
    apply Hs. exists ty. exact H.
  Qed.

  Lemma sbiw_ch_simg s ty : In (s, ty) (inst_sks I) ->
    sbc2_ch_simg Sk_eq_dec (Spec.base_transform_id_comp.tf_id Q) s = Some (t_sk s).
  Proof.
    intro H. unfold sbc2_ch_simg, sbc_ch_sn. rewrite (sbiw_tf_sk _ _ H). reflexivity.
  Qed.

  Lemma sbiw_shape :
    sbc2_shape java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec M I P C
      (fun g => Some (t_gen g)) (fun s => Some (t_sk s))
      Q (Spec.base_transform_id_comp.tf_id Q).
  Proof.
    pose proof Hiwf as (K1 & K2 & _ & _ & E5).
    pose proof HPwf as (_ & _ & _ & _ & E5P).
    unfold sbc2_shape. cbv zeta.
    split; [reflexivity|].
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    - (* the generators of I *)
      intros g e H. destruct (sbiw_G _ _ H) as (e2 & F & H2).
      exists (t_gen g). split; [exact (sbiw_tf_gen _ _ H)|]. split.
      + unfold Spec.base_saturate_correct.pres_en_term.
        eapply eq_trans; [eapply sbik_sort0;
          [exact (sbiw_Q_gen _ _ H)|intros q Hq; cbn in Hq; destruct Hq]|reflexivity].
      + exists (t_gen g). split; [reflexivity|].
        unfold sbc2_litp. eapply sbik_litp_refl with (L := []);
          [constructor|exact (sbiw_P_gen _ _ H2)|intros q Hq; cbn in Hq; destruct Hq].
    - (* the labelled nulls of I *)
      intros s ty H. exists s.
      split; [unfold sbc_ch_sn; rewrite (sbiw_tf_sk _ _ H); reflexivity|].
      split; [exact H|].
      exists (t_sk s). split; [reflexivity|].
      unfold sbc2_litp. eapply sbik_litp_refl with (L := []);
        [constructor|exact (sbiw_P_sk _ _ H)|intros q Hq; cbn in Hq; destruct Hq].
    - (* the equations of I *)
      intros q H. destruct (E5 q H) as (s & Hs1 & Hs2).
      assert (Hgi : forall g e, maps_to (td_gens (Spec.base_instance_check.ic_decls java_tys I)) g e ->
                (fun g => tf_gen_img Gen_eq_dec (Spec.base_transform_id_comp.tf_id Q) g) g
                = Some (t_gen g)).
      { intros g e Hm. apply maps_to_in in Hm. exact (sbiw_tf_gen _ _ Hm). }
      assert (Hsi : forall s ty, maps_to (td_sks (Spec.base_instance_check.ic_decls java_tys I)) s ty ->
                sbc2_ch_simg Sk_eq_dec (Spec.base_transform_id_comp.tf_id Q) s
                = Some (t_sk s)).
      { intros s0 ty Hm. apply maps_to_in in Hm. exact (sbiw_ch_simg _ _ Hm). }
      exists (sbc_lift_src (En1 := En1) (Fk2 := Fk2) (Att2 := Att2) (ieq_lhs q)),
             (sbc_lift_src (En1 := En1) (Fk2 := Fk2) (Att2 := Att2) (ieq_rhs q)).
      split; [|split].
      + unfold sbc2_theta_src.
        exact (sbit_gsub obj_test _ sbcf_src inl _ _ Hgi Hsi [] [] _ _ Hs1).
      + unfold sbc2_theta_src.
        exact (sbit_gsub obj_test _ sbcf_src inl _ _ Hgi Hsi [] [] _ _ Hs2).
      + unfold sbc2_litp.
        eapply sbik_litp_ax with
          (q := Build_inst_eq (sbc_lift_src (En1 := En1) (Fk2 := Fk2) (Att2 := Att2) (ieq_lhs q))
                              (sbc_lift_src (En1 := En1) (Fk2 := Fk2) (Att2 := Att2) (ieq_rhs q))).
        * cbn [inst_eqs sbc_declare sbc_place]. apply in_or_app. left.
          apply in_map_iff. exists q. split; [reflexivity|exact H].
        * exact (sbiw_tr_inst _ _ Hs1).
        * exact (sbiw_tr_inst _ _ Hs2).
    - (* the generators of Q *)
      intros g' ep H. cbn [inst_gens sbc_declare sbc_place] in H.
      apply in_map_iff in H. destruct H as ([g e] & E & H). cbn in E.
      injection E as <- <-.
      destruct (sbiw_G _ _ H) as (e2 & F & H2).
      exists (t_gen g), e2. split; [reflexivity|]. split; [exact F|]. split.
      + unfold Spec.base_saturate_correct.pres_en_term.
        eapply eq_trans; [eapply sbik_sort0;
          [exact (sbiw_P_gen _ _ H2)|intros q Hq; cbn in Hq; destruct Hq]|reflexivity].
      + exists (t_fk (sbcf_link e) (t_gen g)). split.
        * unfold sbc2_theta, sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
          unfold sbc2_ch_gimg.
          rewrite (sbiw_lookup Gen_eq_dec _ _ _ K1 H), (sbiw_tf_gen _ _ H).
          reflexivity.
        * unfold sbc2_litp. eapply sbik_litp_refl with (L := []);
            [constructor|exact (sbiw_Q_link _ _ _ H F)
            |intros q Hq; cbn in Hq; destruct Hq].
    - (* the labelled nulls of Q *)
      intros s ty H. exists (t_sk s). split; [reflexivity|]. split.
      + eapply eq_trans; [eapply sbik_sort0;
          [exact (sbiw_P_sk _ _ H)|intros q Hq; cbn in Hq; destruct Hq]|reflexivity].
      + exists (t_sk s). split.
        * unfold sbc2_theta, sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
          exact (sbiw_ch_simg _ _ H).
        * unfold sbc2_litp. eapply sbik_litp_refl with (L := []);
            [constructor|exact (sbiw_Q_sk _ _ H)|intros q Hq; cbn in Hq; destruct Hq].
    - (* the equations of Q *)
      intros q H. cbn [inst_eqs sbc_declare sbc_place] in H.
      apply in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (q0 & <- & Hq). cbn [ieq_lhs ieq_rhs].
        destruct (fa2_l _ _ _ HE _ Hq) as (q' & Hq' & El & Er).
        exists (ieq_lhs q'), (ieq_rhs q').
        split; [exact (sbit_back V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ El)|].
        split; [exact (sbit_back V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ Er)|].
        destruct (E5P q' Hq') as (s & Hs1 & Hs2).
        unfold sbc2_litp. eapply sbik_litp_ax; [exact Hq'|exact Hs1|exact Hs2].
      + apply in_map_iff in H. destruct H as ([o ty] & <- & Hp).
        cbn [ieq_lhs ieq_rhs fst snd].
        pose proof (sbiw_lits _ Hp) as Hf.
        exists (t_obj o ty), (t_obj o ty).
        split; [reflexivity|split; [reflexivity|]].
        unfold sbc2_litp. eapply sbik_litp_refl with (L := [(o, ty)]).
        * constructor; [|constructor].
          unfold Spec.sigma_pointwise.lit_ok. cbn [fst snd].
          apply (sbiw_lit_sort _ [] [] o ty); [reflexivity| |exact Hf].
          cbn [td_sig Spec.base_schema_check.sch_decls]. rewrite HJ. reflexivity.
        * exact (sbiw_P_obj o ty Hf).
        * intros q Hq. cbn in Hq. destruct Hq as [<-|[]].
          apply in_or_app. right. left. reflexivity.
    - (* the source of t lists I's generators and nulls *)
      rewrite (proj1 (Proofs.base_transform_id_comp.tf_id_images_proof _ _ _ _ _ _ _ _ _
                        Gen_eq_dec Sk_eq_dec Q)).
      split; reflexivity.
    - (* the null keys of t are I's nulls *)
      intros s u Hs.
      destruct (in_dec Sk_eq_dec s (map fst (inst_sks I))) as [Hin|Hn]; [exact Hin|].
      exfalso.
      destruct (Proofs.base_transform_id_comp.tf_id_images_proof _ _ _ _ _ _ _ _ _
                  Gen_eq_dec Sk_eq_dec Q) as (_ & _ & _ & _ & _ & Hnone).
      rewrite (Hnone s) in Hs; [discriminate Hs|].
      intros (ty & Hk). apply Hn. apply in_map_iff. exists (s, ty).
      split; [reflexivity|exact Hk].
  Qed.

  (* the declared literals are equations of Q (heads-up (a)) *)
  Lemma sbiw_declared o ty :
    In (o, ty) (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) ->
    In (Build_inst_eq (t_obj o ty) (t_obj o ty)) (inst_eqs Q).
  Proof.
    intro H. cbn [inst_eqs sbc_declare]. apply in_or_app. right.
    apply in_map_iff. exists (o, ty). split; [reflexivity|exact H].
  Qed.

End W.
