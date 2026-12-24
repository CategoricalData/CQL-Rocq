(* Generic helpers for Proofs.sigma_by_chase_sub4_theta_hom_inst (row
   sigma-by-chase): lists, single
   substitution, occurrence of a variable, sorts along paths and in
   substitutions, and congruence of lit_provable under paths and under
   one-variable contexts. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_decide_free Spec.base_decide_cong
  Spec.base_translate Spec.base_instance_check Spec.base_mapping_check.
From CqlCoq Require Proofs.sigma_by_chase_iface4 Proofs.lit_bridge
  Proofs.lit_bridge_b3 Proofs.sigma_by_chase_sub4_theta_hom
  Proofs.sigma_by_chase_sub4_theta_hom_cong
  Proofs.sigma_by_chase_sub_read_r2 Proofs.base_schema_check
  Proofs.base_instance_check Proofs.base_mapping_check
  Proofs.sigma_tables Proofs.sigma_pres.
Set Warnings "-register-all,-notation-for-abbreviation".

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---------------- lists ---------------- *)

Lemma hi_f2_in_r {A B : Type} (R : A -> B -> Prop) l1 l2 b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intro H. induction H as [|a b' l1 l2 Hab _ IH]; [intros []|].
  intros [<-|Hin].
  - exists a. split; [left; reflexivity|exact Hab].
  - destruct (IH Hin) as (a' & Ha' & HR). exists a'.
    split; [right; exact Ha'|exact HR].
Qed.

Lemma hi_f2_in_l {A B : Type} (R : A -> B -> Prop) l1 l2 a :
  Forall2 R l1 l2 -> In a l1 -> exists b, R a b.
Proof.
  intro H. induction H as [|a' b l1 l2 Hab _ IH]; [intros []|].
  intros [<-|Hin]; [exists b; exact Hab|exact (IH Hin)].
Qed.

Lemma hi_map_F {A B : Type} (f g : A -> B) l :
  Forall (fun a => f a = g a) l -> map f l = map g l.
Proof.
  intro H. induction H as [|a l Ha _ IH]; [reflexivity|].
  cbn [map]. rewrite Ha, IH. reflexivity.
Qed.

Lemma hi_f2_map {A B C : Type} (R : B -> C -> Prop) (f : A -> B) (g : A -> C) l :
  Forall (fun a => R (f a) (g a)) l -> Forall2 R (map f l) (map g l).
Proof.
  intro H. induction H as [|a l Ha _ IH]; [constructor|].
  cbn [map]. constructor; [exact Ha|exact IH].
Qed.

Lemma hi_maps_in {K X : Type} (l : list (K * X)) k v :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma hi_maps_lookup {K X : Type} (d : EqDec K) (l : list (K * X)) k v :
  maps_to l k v -> sbc_lookup d k l = Some v.
Proof.
  intros (l1 & l2 & -> & Hno). induction l1 as [|[k' v'] l1 IH]; cbn.
  - destruct (d k k) as [_|n]; [reflexivity|congruence].
  - destruct (d k k') as [->|_].
    + exfalso. exact (Hno v' (or_introl eq_refl)).
    + apply IH. intros w Hw. exact (Hno w (or_intror Hw)).
Qed.

Lemma hi_assoc_in {K X : Type} (d : EqDec K) k (l : list (K * X)) v :
  assoc_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [<-|_].
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

(* ---------------- occurrence of a variable ---------------- *)

Fixpoint hi_occ {V Ty Sym Fk Att Gen Sk Obj : Type} (Vd : EqDec V) (v : V)
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : bool :=
  match t with
  | t_var y => if Vd v y then true else false
  | t_sym _ args => existsb (hi_occ Vd v) args
  | t_att _ u => hi_occ Vd v u
  | t_fk _ u => hi_occ Vd v u
  | _ => false
  end.

(* Every variable of t is v. *)
Fixpoint hi_vok {V Ty Sym Fk Att Gen Sk Obj : Type} (Vd : EqDec V) (v : V)
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : bool :=
  match t with
  | t_var y => if Vd y v then true else false
  | t_sym _ args => forallb (hi_vok Vd v) args
  | t_att _ u => hi_vok Vd v u
  | t_fk _ u => hi_vok Vd v u
  | _ => true
  end.

Section Occ.
  Context {V Ty Sym Fk Att Fk' Att' Gen Sk Obj : Type}.
  Variable Vd : EqDec V.

  Lemma hi_occ_lift v (t : sch_term V Ty Sym Fk Att Obj) :
    hi_occ Vd v (Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk) t)
    = hi_occ Vd v t.
  Proof.
    induction t as [y|f args IHa|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [Spec.base_translate.sch_term_lift hi_occ].
      induction IHa as [|a l Ha _ IH']; [reflexivity|].
      cbn [map existsb]. rewrite Ha, IH'. reflexivity.
    - exact IH.
    - exact IH.
    - destruct g.
    - destruct s.
    - reflexivity.
  Qed.

  Lemma hi_vok_lift v (t : sch_term V Ty Sym Fk Att Obj) :
    hi_vok Vd v (Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk) t)
    = hi_vok Vd v t.
  Proof.
    induction t as [y|f args IHa|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [Spec.base_translate.sch_term_lift hi_vok].
      induction IHa as [|a l Ha _ IH']; [reflexivity|].
      cbn [map forallb]. rewrite Ha, IH'. reflexivity.
    - exact IH.
    - exact IH.
    - destruct g.
    - destruct s.
    - reflexivity.
  Qed.

  Lemma hi_occ_map v (fk : Fk -> Fk') (att : Att -> Att')
      (t : term V Ty Sym Fk Att Gen Sk Obj) :
    hi_occ Vd v (sbc_term_map fk att t) = hi_occ Vd v t.
  Proof.
    induction t as [y|f args IHa|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; try reflexivity.
    - cbn [sbc_term_map hi_occ].
      induction IHa as [|a l Ha _ IH']; [reflexivity|].
      cbn [map existsb]. rewrite Ha, IH'. reflexivity.
    - exact IH.
    - exact IH.
  Qed.

  Lemma hi_vok_map v (fk : Fk -> Fk') (att : Att -> Att')
      (t : term V Ty Sym Fk Att Gen Sk Obj) :
    hi_vok Vd v (sbc_term_map fk att t) = hi_vok Vd v t.
  Proof.
    induction t as [y|f args IHa|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; try reflexivity.
    - cbn [sbc_term_map hi_vok].
      induction IHa as [|a l Ha _ IH']; [reflexivity|].
      cbn [map forallb]. rewrite Ha, IH'. reflexivity.
    - exact IH.
    - exact IH.
  Qed.

  (* Lifting commutes with substitution. *)
  Lemma hi_sub_lift v (u t : sch_term V Ty Sym Fk Att Obj) :
    Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk)
      (Spec.base_translate.term_subst1 Vd v u t)
    = Spec.base_translate.term_subst1 Vd v
        (Spec.base_translate.sch_term_lift u) (Spec.base_translate.sch_term_lift t).
  Proof.
    induction t as [y|f args IHa|a w IH|k w IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - cbn [Spec.base_translate.term_subst1 Spec.base_translate.sch_term_lift].
      destruct (Vd v y); reflexivity.
    - cbn [Spec.base_translate.term_subst1 Spec.base_translate.sch_term_lift].
      f_equal. rewrite !map_map. apply hi_map_F. exact IHa.
    - cbn [Spec.base_translate.term_subst1 Spec.base_translate.sch_term_lift].
      rewrite IH. reflexivity.
    - cbn [Spec.base_translate.term_subst1 Spec.base_translate.sch_term_lift].
      rewrite IH. reflexivity.
    - destruct g.
    - destruct s.
    - reflexivity.
  Qed.

  (* Two substitutions swap when v is the only variable of t. *)
  Lemma hi_sub_swap x v (w u t : term V Ty Sym Fk Att Gen Sk Obj) :
    hi_vok Vd v t = true ->
    Spec.base_translate.term_subst1 Vd x w (Spec.base_translate.term_subst1 Vd v u t)
    = Spec.base_translate.term_subst1 Vd v
        (Spec.base_translate.term_subst1 Vd x w u) t.
  Proof.
    induction t as [y|f args IHa|a r IH|k r IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intro H.
    - cbn [hi_vok] in H. destruct (Vd y v) as [<-|]; [|discriminate].
      cbn [Spec.base_translate.term_subst1].
      destruct (Vd y y) as [_|n]; [reflexivity|congruence].
    - cbn [hi_vok] in H. rewrite forallb_forall in H.
      cbn [Spec.base_translate.term_subst1]. f_equal. rewrite map_map.
      apply hi_map_F. rewrite Forall_forall in IHa |- *.
      intros a Ha. exact (IHa a Ha (H a Ha)).
    - cbn [Spec.base_translate.term_subst1]. rewrite (IH H). reflexivity.
    - cbn [Spec.base_translate.term_subst1]. rewrite (IH H). reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (* Without an occurrence of v, substituting for v changes nothing. *)
  Lemma hi_sub_nocc v (w : term V Ty Sym Fk Att Gen Sk Obj) t :
    hi_occ Vd v t = false -> Spec.base_translate.term_subst1 Vd v w t = t.
  Proof.
    induction t as [y|f args IHa|a r IH|k r IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intro H; try reflexivity.
    - cbn [hi_occ] in H. cbn [Spec.base_translate.term_subst1].
      destruct (Vd v y); [discriminate|reflexivity].
    - cbn [hi_occ] in H. cbn [Spec.base_translate.term_subst1]. f_equal.
      rewrite <- (map_id args) at 2. apply hi_map_F.
      rewrite Forall_forall in IHa |- *. intros a Ha. apply IHa; [exact Ha|].
      destruct (hi_occ Vd v a) eqn:E; [|reflexivity].
      rewrite <- H. symmetry. apply existsb_exists. exists a. split; assumption.
    - cbn [Spec.base_translate.term_subst1]. rewrite (IH H). reflexivity.
    - cbn [Spec.base_translate.term_subst1]. rewrite (IH H). reflexivity.
  Qed.
End Occ.

(* A term typed with no variable of a type and only v of an entity has
   only the variable v. *)
Lemma hi_vok_hs {V Ty En Sym Fk Att Gen Sk Obj Cls : Type} (Vd : EqDec V)
    obj_test (D : term_decls Ty En Sym Fk Att Gen Sk Cls) v e
    (t : term V Ty Sym Fk Att Gen Sk Obj) s :
  has_sort obj_test D [] [(v, e)] t s -> hi_vok Vd v t = true.
Proof.
  revert s.
  induction t as [y|f args IHa|a r IH|k r IH|g|sk|o ty]
    using Proofs.lit_bridge_b3.lb3_term_ind; intros s0 H; try reflexivity.
  - inversion H as [y' ty Hm _ _ E1 E2|y' en Hm _ _ E1 E2|?|?|?|?|?|?].
    + destruct (hi_maps_in _ _ _ Hm).
    + destruct (hi_maps_in _ _ _ Hm) as [Heq|[]]. injection Heq as <- _.
      cbn [hi_vok]. destruct (Vd v v) as [_|n]; [reflexivity|congruence].
  - inversion H as [?|?|?|f' args' dom cod Hm HF Hd E1 E2|?|?|?|?].
    cbn [hi_vok]. apply forallb_forall. intros a Ha.
    destruct (hi_f2_in_l _ _ _ a HF Ha) as (d & Hd').
    rewrite Forall_forall in IHa. exact (IHa a Ha _ Hd').
  - inversion H as [?|?|?|?|a' r' en ty Hm Hr Hd E1 E2|?|?|?].
    exact (IH _ Hr).
  - inversion H as [?|?|?|?|?|k' r' en1 en2 Hm Hr Hd E1 E2|?|?].
    exact (IH _ Hr).
Qed.

(* ---------------- sorts (kb_sort) ---------------- *)

Section KS.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (Vd : EqDec V) (Tyd : EqDec Ty) (Symd : EqDec Sym) (Fkd : EqDec Fk)
    (Attd : EqDec Att) (Gend : EqDec Gen) (Skd : EqDec Sk) (Objd : EqDec Obj)
    (End : EqDec En).

  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd
    Gend Skd Objd End).
  Local Abbreviation TCfk := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_fk
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation TCatt := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_att
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation TCsym := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_sym
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma hi_KS_path syms c (ks : list Fk) (w : term V Ty Sym Fk Att Gen Sk Obj) s :
    KS syms c (Spec.base_translate.apply_path ks w) = Some s ->
    exists s', KS syms c w = Some s'.
  Proof.
    revert w s. induction ks as [|k ks IH]; intros w s H; [exists s; exact H|].
    change (Spec.base_translate.apply_path (k :: ks) w) with
      (Spec.base_translate.apply_path ks (t_fk k w)) in H.
    destruct (IH _ _ H) as (s1 & H1). exact (TCfk _ _ _ _ _ H1).
  Qed.

  Lemma hi_KS_subst syms c v (w t : term V Ty Sym Fk Att Gen Sk Obj) s :
    KS syms c (Spec.base_translate.term_subst1 Vd v w t) = Some s ->
    hi_occ Vd v t = true -> exists s', KS syms c w = Some s'.
  Proof.
    revert s.
    induction t as [y|f args IHa|a r IH|k r IH|g|sk|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s H Ho;
      cbn [hi_occ] in Ho; try discriminate.
    - cbn [Spec.base_translate.term_subst1] in H.
      destruct (Vd v y); [exists s; exact H|discriminate].
    - cbn [Spec.base_translate.term_subst1] in H.
      apply existsb_exists in Ho. destruct Ho as (a & Ha & Hoa).
      pose proof (TCsym _ _ _ _ _ H) as HF. rewrite Forall_forall in HF, IHa.
      destruct (HF _ (in_map (Spec.base_translate.term_subst1 Vd v w) _ _ Ha))
        as (s1 & Hs1).
      exact (IHa a Ha s1 Hs1 Hoa).
    - cbn [Spec.base_translate.term_subst1] in H.
      destruct (TCatt _ _ _ _ _ H) as (s1 & Hs1). exact (IH s1 Hs1 Ho).
    - cbn [Spec.base_translate.term_subst1] in H.
      destruct (TCfk _ _ _ _ _ H) as (s1 & Hs1). exact (IH s1 Hs1 Ho).
  Qed.
End KS.

(* ---------------- lit_provable: paths and one-variable contexts ---------------- *)

Section Lit.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (Vd : EqDec V) (Tyd : EqDec Ty) (Symd : EqDec Sym) (Fkd : EqDec Fk)
    (Attd : EqDec Att) (Gend : EqDec Gen) (Skd : EqDec Sk) (Objd : EqDec Obj)
    (End : EqDec En).
  Variable th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Variable lok : Obj * Ty -> Prop.
  Variable c : Spec.base_decide.dp_ctx V Ty En.
  Hypothesis Hcd : Spec.base_decide_sound.ctx_declared th c.

  Local Abbreviation LP := (Spec.sigma_pointwise.lit_provable Vd Tyd Symd Fkd
    Attd Gend Skd Objd End th lok c).
  Local Abbreviation LS := (Spec.sigma_pointwise.lit_sort Vd Tyd Symd Fkd
    Attd Gend Skd Objd End th lok c).
  Local Abbreviation TCfk := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_fk
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation TCatt := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_att
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation TCsym := (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_sym
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation REFL := (Proofs.lit_bridge_b3.lit_provable_refl_proof
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c).
  Local Abbreviation CFK := (Proofs.lit_bridge_b3.lit_provable_cong_fk_proof
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c).
  Local Abbreviation CATT := (Proofs.lit_bridge_b3.lit_provable_cong_att_proof
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c).
  Local Abbreviation CSYM := (Proofs.lit_bridge_b3.lit_provable_cong_sym_proof
    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c).

  Lemma hi_LS_fk k (u : term V Ty Sym Fk Att Gen Sk Obj) s :
    LS (t_fk k u) s -> exists s', LS u s'.
  Proof.
    intros (L & HL & Hs). unfold Spec.base_decide_sound.sort_of in Hs.
    destruct (TCfk _ _ _ _ _ Hs) as (s1 & H1).
    exists s1, L. split; [exact HL|exact H1].
  Qed.

  Lemma hi_LS_att a (u : term V Ty Sym Fk Att Gen Sk Obj) s :
    LS (t_att a u) s -> exists s', LS u s'.
  Proof.
    intros (L & HL & Hs). unfold Spec.base_decide_sound.sort_of in Hs.
    destruct (TCatt _ _ _ _ _ Hs) as (s1 & H1).
    exists s1, L. split; [exact HL|exact H1].
  Qed.

  Lemma hi_LS_path ks (w : term V Ty Sym Fk Att Gen Sk Obj) s :
    LS (Spec.base_translate.apply_path ks w) s -> exists s', LS w s'.
  Proof.
    intros (L & HL & Hs). unfold Spec.base_decide_sound.sort_of in Hs.
    destruct (hi_KS_path Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ _ Hs)
      as (s1 & H1).
    exists s1, L. split; [exact HL|exact H1].
  Qed.

  Lemma hi_LP_path ks : forall (u v : term V Ty Sym Fk Att Gen Sk Obj) s,
    LP u v -> LS (Spec.base_translate.apply_path ks u) s ->
    LP (Spec.base_translate.apply_path ks u) (Spec.base_translate.apply_path ks v).
  Proof.
    induction ks as [|k ks IH]; intros u v s H HS; [exact H|].
    change (Spec.base_translate.apply_path (k :: ks) u) with
      (Spec.base_translate.apply_path ks (t_fk k u)) in HS |- *.
    change (Spec.base_translate.apply_path (k :: ks) v) with
      (Spec.base_translate.apply_path ks (t_fk k v)).
    apply (IH _ _ s); [|exact HS].
    destruct (hi_LS_path ks (t_fk k u) s HS) as (s1 & Hs1).
    exact (CFK k u v s1 H Hs1).
  Qed.

  (* Congruence under a context t with one hole variable v. *)
  Lemma hi_ctx_cong v (b b' t : term V Ty Sym Fk Att Gen Sk Obj) s :
    (hi_occ Vd v t = true -> LP b b') ->
    LS (Spec.base_translate.term_subst1 Vd v b t) s ->
    LP (Spec.base_translate.term_subst1 Vd v b t)
       (Spec.base_translate.term_subst1 Vd v b' t).
  Proof.
    revert s.
    induction t as [y|f args IHa|a r IH|k r IH|g|sk|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Ho HS;
      cbn [hi_occ Spec.base_translate.term_subst1] in Ho, HS |- *;
      try exact (REFL _ s Hcd HS).
    - destruct (Vd v y); [exact (Ho eq_refl)|exact (REFL _ s Hcd HS)].
    - apply (CSYM f _ _ s Hcd); [|exact HS].
      apply hi_f2_map. rewrite Forall_forall in IHa |- *. intros a Ha.
      destruct HS as (L & HL & Hs). unfold Spec.base_decide_sound.sort_of in Hs.
      pose proof (TCsym _ _ _ _ _ Hs) as HF. rewrite Forall_forall in HF.
      destruct (HF _ (in_map (Spec.base_translate.term_subst1 Vd v b) _ _ Ha))
        as (s1 & Hs1).
      apply (IHa a Ha s1).
      + intro Hoa. apply Ho. apply existsb_exists. exists a. split; assumption.
      + exists L. split; [exact HL|exact Hs1].
    - apply (CATT a _ _ s); [|exact HS].
      destruct (hi_LS_att _ _ _ HS) as (s1 & Hs1). exact (IH s1 Ho Hs1).
    - apply (CFK k _ _ s); [|exact HS].
      destruct (hi_LS_fk _ _ _ HS) as (s1 & Hs1). exact (IH s1 Ho Hs1).
  Qed.
End Lit.

(* ---------------- sbc2_gsub after a renaming ---------------- *)

Section GS.
  Context {V Ty Sym FkA AttA Fk Att Gen Sk G S Obj : Type}.
  Variables (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
            (si : Sk -> option (term V Ty Sym Fk Att G S Obj))
            (fk : FkA -> Fk) (att : AttA -> Att).

  Lemma hi_gs_sym f (args : list (term V Ty Sym FkA AttA Gen Sk Obj)) ls :
    Forall2 (fun q l => sbc2_gsub gi si (sbc_term_map fk att q) = Some l) args ls ->
    sbc2_gsub gi si (sbc_term_map fk att (t_sym f args)) = Some (t_sym f ls).
  Proof.
    intro H. cbn [sbc_term_map sbc2_gsub].
    change (option_map (t_sym f)
      (Proofs.sigma_by_chase_sub4_theta_hom.ti_go gi si
         (map (sbc_term_map fk att) args)) = Some (t_sym f ls)).
    enough (E : Proofs.sigma_by_chase_sub4_theta_hom.ti_go gi si
                  (map (sbc_term_map fk att) args) = Some ls)
      by (rewrite E; reflexivity).
    induction H as [|q l qs ls Hq _ IH]; [reflexivity|].
    cbn [map].
    change (match sbc2_gsub gi si (sbc_term_map fk att q),
                  Proofs.sigma_by_chase_sub4_theta_hom.ti_go gi si
                    (map (sbc_term_map fk att) qs) with
            | Some a', Some r => Some (a' :: r) | _, _ => None end
            = Some (l :: ls)).
    rewrite Hq, IH. reflexivity.
  Qed.

  Lemma hi_gs_subst (Vd : EqDec V) v (w : term V Ty Sym FkA AttA Gen Sk Obj) pw
      (T : term V Ty Sym FkA AttA Empty_set Empty_set Obj) :
    (hi_occ Vd v T = true -> sbc2_gsub gi si (sbc_term_map fk att w) = Some pw) ->
    sbc2_gsub gi si (sbc_term_map fk att
      (Spec.base_translate.term_subst1 Vd v w (Spec.base_translate.sch_term_lift T)))
    = Some (Spec.base_translate.term_subst1 Vd v pw
              (Spec.base_translate.sch_term_lift (sbc_term_map fk att T))).
  Proof.
    induction T as [y|f args IHa|a r IH|k r IH|g|sk|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intro Hw.
    - cbn [hi_occ] in Hw.
      cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1 sbc_term_map].
      destruct (Vd v y); [exact (Hw eq_refl)|reflexivity].
    - cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
      rewrite map_map.
      rewrite (hi_gs_sym f _ (map (fun a => Spec.base_translate.term_subst1 Vd v pw
                 (Spec.base_translate.sch_term_lift (sbc_term_map fk att a))) args)).
      + cbn [sbc_term_map Spec.base_translate.sch_term_lift
             Spec.base_translate.term_subst1].
        rewrite !map_map. reflexivity.
      + apply hi_f2_map. rewrite Forall_forall in IHa |- *. intros a Ha.
        apply IHa; [exact Ha|]. intro Hoa. apply Hw. cbn [hi_occ].
        apply existsb_exists. exists a. split; assumption.
    - cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1
           sbc_term_map sbc2_gsub].
      rewrite (IH Hw). reflexivity.
    - cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1
           sbc_term_map sbc2_gsub].
      rewrite (IH Hw). reflexivity.
    - destruct g.
    - destruct sk.
    - reflexivity.
  Qed.
End GS.

(* ---------------- more lists ---------------- *)

Lemma hi_F_some {A X : Type} (F : A -> option X) l :
  Forall (fun a => exists x, F a = Some x) l ->
  exists xs, Forall2 (fun a x => F a = Some x) l xs.
Proof.
  intro H. induction H as [|a l (xa & Ha) _ (xs & IH)]; [exists []; constructor|].
  exists (xa :: xs). constructor; assumption.
Qed.

Lemma hi_f2_split {A B X Y : Type} (F : A -> option X) (G : B -> option Y)
    (R : Y -> X -> Prop) l1 l2 :
  Forall2 (fun a b => exists x y, F a = Some x /\ G b = Some y /\ R y x) l1 l2 ->
  exists xs ys, Forall2 (fun a x => F a = Some x) l1 xs /\
    Forall2 (fun b y => G b = Some y) l2 ys /\ Forall2 R ys xs.
Proof.
  intro H. induction H as [|a b l1 l2 (xa & yb & Ha & Hb & Hr) _ (xs & ys & H1 & H2 & H3)].
  - exists [], []. split; [constructor|split; constructor].
  - exists (xa :: xs), (yb :: ys).
    split; [constructor; assumption|split; constructor; assumption].
Qed.

Lemma hi_f2_combine {A B D : Type} (P : A -> Prop) (H : A -> D -> Prop)
    (R : A -> B -> Prop) (S : B -> Prop) (T : A -> B -> Prop) l ds bs :
  (forall a b d, P a -> H a d -> R a b -> S b -> T a b) ->
  Forall P l -> Forall2 H l ds -> Forall2 R l bs -> Forall S bs -> Forall2 T l bs.
Proof.
  intros Hi HP HH HR. revert ds HP HH.
  induction HR as [|a b l bs Hab _ IH]; intros ds HP HH HS; [constructor|].
  inversion HP as [|? ? Pa Pl]; subst.
  inversion HH as [|? d ? ds' Hd Hds]; subst.
  inversion HS as [|? ? Sb Sbs]; subst.
  constructor; [exact (Hi a b d Pa Hd Hab Sb)|exact (IH ds' Pl Hds Sbs)].
Qed.

(* ---------------- map_trans_term on a function symbol ---------------- *)

Lemma hi_mt_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Vd : EqDec V) (Fk1d : EqDec Fk1) (Att1d : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) f
    (args : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) u' :
  Spec.base_translate.map_trans_term Vd Fk1d Att1d M (t_sym f args) =
    Spec.base_translate.tr_ok u' ->
  exists rs, u' = t_sym f rs /\
    Forall2 (fun a r => Spec.base_translate.map_trans_term Vd Fk1d Att1d M a =
                        Spec.base_translate.tr_ok r) args rs.
Proof.
  revert u'. induction args as [|a args IH]; intros u' H.
  - cbn in H. injection H as <-. exists []. split; [reflexivity|constructor].
  - cbn [Spec.base_translate.map_trans_term] in H, IH.
    destruct (Spec.base_translate.map_trans_term Vd Fk1d Att1d M a) as [r|e] eqn:Ea;
      [|discriminate].
    match type of IH with
    | forall _, match ?F with inl _ => _ | inr _ => _ end = _ -> _ =>
        destruct F as [rs|e] eqn:Ef
    end; cbv iota in H; [|discriminate].
    injection H as <-.
    destruct (IH (t_sym f rs) eq_refl) as (rs' & Hrs & HF).
    injection Hrs as <-.
    exists (r :: rs). split; [reflexivity|]. constructor; assumption.
Qed.

(* ---------------- the chase's schema and rules ---------------- *)

Section Rules.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1).

  Lemma hi_C_src (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj) k e0 e1 :
    sbc_schema En1_eq_dec M = inl C ->
    In (k, (e0, e1)) (sch_fks (map_src M)) ->
    In (sbcf_src k, (@inl En1 En2 e0, @inl En1 En2 e1)) (sch_fks C).
  Proof.
    unfold sbc_schema. intros HC Hin.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err]; [|discriminate].
    injection HC as <-. cbn [sch_fks]. apply in_or_app. left.
    apply in_map_iff. exists (k, (e0, e1)). split; [reflexivity|exact Hin].
  Qed.

  Lemma hi_att_rule (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
      a e0 ty :
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    keys_agree (sch_atts (map_src M)) ->
    In (a, (e0, ty)) (sch_atts (map_src M)) -> In e0 (sch_ens (map_src M)) ->
    exists i, map_att_img Att1_eq_dec M a = Some i /\
      exists r0, In r0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) /\
        sbc_ed_en r0 = Some e0 /\
        In (t_att (@inl Att1 Att2 a) (t_var x),
            Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
              (t_fk (@sbcf_link En1 Fk1 Fk2 e0) (t_var x))
              (sbc_lift_dst (ai_term i))) (ed_ewh r0).
  Proof.
    intros Heds HK Hin He0.
    destruct (Proofs.sigma_by_chase_sub_read_r2.rr_dedup_in Att1_eq_dec _ _ _ Hin)
      as (v' & Hd).
    pose proof (HK a _ _ Hin
      (Proofs.sigma_by_chase_sub_read_r2.rr_dedup_sub Att1_eq_dec _ _ Hd)) as Hv.
    subst v'.
    unfold sbc_eds in Heds.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-.
    destruct (Proofs.sigma_by_chase_sub_read_r2.rr_all_in _ _ _ E2 _ Hd)
      as (ed0 & Hed0 & Hin0).
    unfold sbc_att_ed in Hed0. cbn [fst snd] in Hed0.
    destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Hat; [|discriminate].
    injection Hed0 as <-.
    exists i. split; [reflexivity|].
    apply (Proofs.sigma_by_chase_sub_read_r2.rr_rules_in En1_eq_dec x _ _ (sbc_ed x e0
      (t_att (@inl Att1 Att2 a) (t_var x))
      (Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
         (t_fk (@sbcf_link En1 Fk1 Fk2 e0) (t_var x)) (sbc_lift_dst (ai_term i)))) e0).
    - apply in_or_app. right. exact Hin0.
    - exact He0.
    - reflexivity.
    - left. reflexivity.
  Qed.
End Rules.
