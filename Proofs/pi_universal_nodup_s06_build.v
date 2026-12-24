(* Part (b) of pun_step_onto_HB:
   pun6_HB_build. T_g is built by finite choice over the generator and
   null lists of D = Delta_M(y t) (b6_choose, no axiom): at (s, x') the
   image of f at (s, x), at inr (x', att) the image of f at inr (x, att),
   x the J row of g.(repr x') from pun_yon_row (u = t_gen g). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_s06_parts Proofs.pi_universal_nodup_yon1
  Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_natural
  Proofs.pi_fk_path_comp_reduce Proofs.pi_parts_by_prep Proofs.delta_null_types
  Proofs.delta_ynames_distinct Proofs.delta_inst_valid Proofs.delta_functor
  Proofs.sigma_pointwise Proofs.base_term_type
  Spec.pi_universal Spec.pi_universal_nodup Spec.pi_inst Spec.base_term
  Spec.base_transform Spec.base_term_type Spec.delta_inst Spec.base_talg.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Local Abbreviation t_gen := Spec.base_term.t_gen.

(* maps_to on a cons. *)
Lemma b6_maps_cons {K X : Type} (k0 : K) (v0 : X) (l : list (K * X)) k v :
  Spec.base_term_type.maps_to ((k0, v0) :: l) k v ->
  (k = k0 /\ v = v0) \/ (k <> k0 /\ Spec.base_term_type.maps_to l k v).
Proof.
  intros (l1 & l2 & E & Hn).
  destruct l1 as [|p l1].
  - left. cbn in E. injection E as -> ->. split; reflexivity.
  - right. cbn in E. injection E as Ep E. subst p. split.
    + intro Ek. subst k. apply (Hn v0). left. reflexivity.
    + exists l1, l2. split; [exact E|].
      intros w Hw. apply (Hn w). right. exact Hw.
Qed.

Lemma b6_maps_head {K X : Type} (k0 : K) (v0 : X) (l : list (K * X)) :
  Spec.base_term_type.maps_to ((k0, v0) :: l) k0 v0.
Proof.
  exists [], l. split; [reflexivity|]. intros w Hw. destruct Hw.
Qed.

Lemma b6_maps_tail {K X : Type} (k0 : K) (v0 : X) (l : list (K * X)) k v :
  k <> k0 -> Spec.base_term_type.maps_to l k v ->
  Spec.base_term_type.maps_to ((k0, v0) :: l) k v.
Proof.
  intros Nk (l1 & l2 & E & Hn).
  exists ((k0, v0) :: l1), l2. split; [cbn; rewrite E; reflexivity|].
  intros w [Ew|Hw].
  - injection Ew as Ek _. exact (Nk (eq_sym Ek)).
  - exact (Hn w Hw).
Qed.

(* Finite choice along a key list, without axioms. *)
Lemma b6_choose {K E X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * E)) :
  forall (Q : K -> E -> X -> Prop),
  (forall k e, Spec.base_term_type.maps_to l k e -> exists x, Q k e x) ->
  exists L : list (K * X),
    forall k e, Spec.base_term_type.maps_to l k e ->
      exists x, Q k e x /\ Spec.base_term_type.assoc_lookup dec k L = Some x.
Proof.
  induction l as [|[k0 e0] l IH]; intros Q H.
  - exists []. intros k e (l1 & l2 & E0 & _).
    destruct l1; discriminate E0.
  - destruct (H k0 e0 (b6_maps_head k0 e0 l)) as (x0 & Hx0).
    destruct (IH (fun k e x => k <> k0 -> Q k e x)) as (L & HL).
    { intros k e Hm. destruct (dec k k0) as [Ek|Nk].
      - exists x0. intro Nk. exfalso. exact (Nk Ek).
      - destruct (H k e (b6_maps_tail k0 e0 l k e Nk Hm)) as (x & Hx).
        exists x. intros _. exact Hx. }
    exists ((k0, x0) :: L). intros k e Hm.
    destruct (b6_maps_cons k0 e0 l k e Hm) as [(-> & ->)|(Nk & Hm')].
    + exists x0. split; [exact Hx0|]. cbn.
      destruct (dec k0 k0) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
    + destruct (HL k e Hm') as (x & Hx & Hlk).
      exists x. split; [exact (Hx Nk)|]. cbn.
      destruct (dec k k0) as [Ek|_]; [exfalso; exact (Nk Ek)|exact Hlk].
Qed.

Lemma pun6_HB_build_proof : Proofs.pi_universal_nodup_s06_parts.pun6_HB_build.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P
    Henum Hset Hnd1 Hnd2 HsJ Hf Hg HP.
  pose proof Hset as Hset'.
  destruct Hset' as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (HenP & HinP & Hrt & YA & HDI).
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HinP)
    as (t0 & _ & Ht0 & Hprep).
  destruct (Proofs.delta_null_types.delta_null_types_proof _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprep)
    as (_ & _ & _ & HDsk & _).
  pose proof (Proofs.delta_ynames_distinct.dyd_repr_nodup _ _ _ _ _ _ _ _ _ Hrt) as HYnd.
  pose proof HsJ as HsJ'.
  destruct HsJ' as (JSch & JWf & JDr & JSat & JTa & JDl).
  destruct (Proofs.delta_null_types.delta_null_types_gen_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ JTa JDl)
    as (_ & HJsk & _).
  pose proof Hf as Hf'.
  destruct Hf' as (_ & _ & Hfg & Hfs & _).
  assert (Hpath : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                    (t_gen g) t) by (constructor; exact Hg).

  (* The common part: a row x' of y(t) at en2 has a J row x at en2. *)
  assert (Hrow : forall x' en2,
    In x' (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) en2) ->
    exists w u' x rx,
      In (x', (en2, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
      /\ Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u'
      /\ In (x, (en2, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx
      /\ In x (Spec.base_saturate.sat_en En2_eq_dec JT en2)).
  { intros x' en2 Hx.
    destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx) as (w & Hw).
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ HYnd Hw) as Hrep.
    destruct (Proofs.pi_universal_nodup_yon1.pun_yon_row_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ (t_gen g) t P x' en2 w Hset HsJ Hpath HP Hw)
      as (u' & x & rx & Hgr & _ & HrowJ & HrepJ & Heq).
    exists w, u', x, rx.
    split; [exact Hw|]. split; [exact Hrep|]. split; [exact Hgr|].
    split; [exact HrowJ|]. split; [exact HrepJ|]. split; [exact Heq|].
    apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)). exists rx. exact HrowJ. }

  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ HDI) as [EYg _].
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ JDl) as [EJg _].
  (* Pointwise images for generators. *)
  assert (Hgp : forall k en,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) k en ->
    exists u2, forall s x', k = (s, x') ->
    exists e w u' x rx,
      In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
      /\ Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u'
      /\ In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx
      /\ Spec.base_term_type.maps_to
           (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) (s, x) en
      /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f (s, x)
           = Some u2).
  { intros [s x'] en Hm.
    pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm) as Hin.
    rewrite EYg in Hin.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (s, x') en HDI) Hin)
      as [Hsrc [en2 [x0 [Hen2 [Hx Er]]]]].
    injection Er as Es Ex. subst en x0.
    destruct (Hrow x' en2 Hx) as (w & u' & x & rx & Hw & Hrep & Hgr & HrowJ & HrepJ & Heq & HxJ).
    assert (HinJ : In ((s, x), s)
                     (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ))).
    { rewrite EJg.
      apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (s, x) s JDl)).
      split; [exact Hsrc|]. exists en2, x. split; [exact Hen2|]. split; [exact HxJ|reflexivity]. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
                (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ _ HinJ) as (en' & Hm').
    assert (Een : en' = s).
    { pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm') as Hin'.
      rewrite EJg in Hin'.
      destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (s, x) en' JDl) Hin')
        as [_ [en3 [x3 [_ [_ Er']]]]].
      injection Er' as E1 _. exact (eq_sym E1). }
    subst en'.
    destruct (Hfg _ _ Hm') as (u2 & Hu2 & _).
    exists u2. intros s0 x0 E0. injection E0 as <- <-.
    exists en2, w, u', x, rx.
    split; [exact Hw|]. split; [exact Hrep|]. split; [exact Hgr|].
    split; [exact HrowJ|]. split; [exact HrepJ|]. split; [exact Heq|].
    split; [exact Hm'|exact Hu2]. }

  (* Pointwise images for labelled nulls. *)
  assert (Hsp : forall k ty,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) k ty ->
    exists u2, forall x' att, k = inr (x', att) ->
    exists e w u' x rx,
      In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
      /\ Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u'
      /\ In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx
      /\ Spec.base_term_type.maps_to
           (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inr (x, att)) ty
      /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
           f (inr (x, att)) = Some u2).
  { intros k ty Hm.
    pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm) as Hin.
    destruct (HDsk k ty Hin) as (en2 & x' & att & Ek & Hden & Hx & Hatt).
    subst k.
    destruct (Hrow x' en2 Hx) as (w & u' & x & rx & Hw & Hrep & Hgr & HrowJ & HrepJ & Heq & HxJ).
    destruct (HJsk en2 x att ty Hden HxJ Hatt) as (HmJ & _).
    destruct (Hfs _ _ HmJ) as (u2 & Hu2 & _).
    exists u2. intros x0 att0 E0. injection E0 as <- <-.
    exists en2, w, u', x, rx.
    split; [exact Hw|]. split; [exact Hrep|]. split; [exact Hgr|].
    split; [exact HrowJ|]. split; [exact HrepJ|]. split; [exact Heq|].
    split; [exact HmJ|exact Hu2]. }

  destruct (b6_choose (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ Hgp) as (Lg & HLg).
  destruct (b6_choose (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) _ _ Hsp) as (Ls & HLs).
  exists {| Spec.base_transform.tf_src := Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P);
            Spec.base_transform.tf_dst := IP;
            Spec.base_transform.tf_gens := Lg;
            Spec.base_transform.tf_sks := Ls |}.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros s x' en Hm.
    destruct (HLg _ _ Hm) as (u2 & HQ & Hlk).
    destruct (HQ s x' eq_refl) as (e & w & u' & x & rx & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    exists e, w, u', x, rx, u2.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split; [exact H8|].
    exact Hlk.
  - intros x' att ty Hm.
    destruct (HLs _ _ Hm) as (u2 & HQ & Hlk).
    destruct (HQ x' att eq_refl) as (e & w & u' & x & rx & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    exists e, w, u', x, rx, u2.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split; [exact H8|].
    exact Hlk.
Qed.

Print Assumptions pun6_HB_build_proof.
