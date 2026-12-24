(* sd-natural: proof of step_pres_keys of the G3L split.
   Statement: Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_pres_keys (not
   edited here).  Route: sigma_pres_ok_iff_proof (Proofs/sigma_pres.v)
   turns sigma_pres M I = sp_ok J into Forall2 facts; list facts follow
   by induction, and maps_to goes through Forall2_app_inv_r.  No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term_type Spec.sigma_pres Proofs.sigma_pres
  Proofs.sd_nat_lits_g3_iface.

(* Forall2 gives an element of the right list an partner on the left. *)
Lemma pk_in_r {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) :
  Forall2 R l l' -> forall y, In y l' -> exists x, In x l /\ R x y.
Proof.
  intro H. induction H as [|x y0 l1 l2 Hxy H IH]; intros z Hz.
  - contradiction.
  - destruct Hz as [Hz | Hz].
    + subst z. exists x. split; [left; reflexivity | exact Hxy].
    + destruct (IH z Hz) as [w [Hw Hr]]. exists w. split; [right; exact Hw | exact Hr].
Qed.

(*... and the other way round. *)
Lemma pk_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) :
  Forall2 R l l' -> forall x, In x l -> exists y, In y l' /\ R x y.
Proof.
  intro H. induction H as [|x0 y l1 l2 Hxy H IH]; intros z Hz.
  - contradiction.
  - destruct Hz as [Hz | Hz].
    + subst z. exists y. split; [left; reflexivity | exact Hxy].
    + destruct (IH z Hz) as [w [Hw Hr]]. exists w. split; [right; exact Hw | exact Hr].
Qed.

(* maps_to on the right gives a first entry on the left, with the same
   key and a related value (no_key of the prefix is carried over). *)
Lemma pk_maps_back {K X Y : Type} (R : K * X -> K * Y -> Prop) :
  forall (l : list (K * X)) (l' : list (K * Y)), Forall2 R l l' ->
  (forall x y, R x y -> fst y = fst x) ->
  forall k y, Spec.base_term_type.maps_to l' k y ->
    exists v, Spec.base_term_type.maps_to l k v /\ R (k, v) (k, y).
Proof.
  intros l l' H Hk k y [l1' [l2' [Hl' Hnk]]].
  rewrite Hl' in H.
  apply Forall2_app_inv_r in H as (la & lb & Ha & Hb & Hl).
  inversion Hb as [| x0 z lb1 l2'' Hxz Hrest]; subst.
  destruct x0 as [k0 v].
  assert (Hk0 : k0 = k).
  { pose proof (Hk _ _ Hxz) as E. cbn in E. symmetry. exact E. }
  subst k0.
  exists v. split.
  - exists la, lb1. split; [reflexivity |].
    intros w Hin.
    destruct (pk_in_l _ _ _ Ha (k, w) Hin) as [[k' w'] [Hin' HR]].
    pose proof (Hk _ _ HR) as E. cbn in E. subst k'.
    apply (Hnk w'). exact Hin'.
  - exact Hxz.
Qed.

Lemma sdnl_g3_step_pres_keys_proof :
  Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_pres_keys.
Proof.
  unfold Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_pres_keys.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec M I J H.
  pose proof (Proofs.sigma_pres.sigma_pres_ok_iff_proof) as Hiff.
  unfold Spec.sigma_pres.sigma_pres_ok_iff in Hiff.
  specialize (Hiff V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J).
  destruct (proj1 Hiff H) as [_ [Hks [Hg He]]].
  assert (F1 : forall g, Spec.base_term_type.has_key (Spec.base_instance.inst_gens J) g ->
                         Spec.base_term_type.has_key (Spec.base_instance.inst_gens I) g).
  { intros g [v Hv].
    destruct (pk_in_r _ _ _ Hg (g, v) Hv) as [[g0 e] [Hin HR]].
    cbn in HR. destruct HR as [Hg0 _]. cbn in Hg0. subst g0.
    exists e. exact Hin. }
  assert (F2 : forall g, Spec.base_term_type.has_key (Spec.base_instance.inst_gens I) g ->
                         Spec.base_term_type.has_key (Spec.base_instance.inst_gens J) g).
  { intros g [e He0].
    destruct (pk_in_l _ _ _ Hg (g, e) He0) as [[g0 en] [Hin HR]].
    cbn in HR. destruct HR as [Hg0 _]. cbn in Hg0. subst g0.
    exists en. exact Hin. }
  assert (F3 : forall (g : Gen) (en : En2),
            Spec.base_term_type.maps_to (Spec.base_instance.inst_gens J) g en ->
            exists e : En1, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) g e /\
                            Spec.base_mapping.map_en_img En1_eq_dec M e = Some en).
  { intros g en Hm.
    destruct (pk_maps_back _ _ _ Hg (fun x y HR => proj1 HR) g en Hm)
      as [e [He' HR]].
    cbn in HR. destruct HR as [_ Hmap]. cbn in Hmap.
    exists e. split; [exact He' | exact Hmap]. }
  assert (F4 : forall q', In q' (Spec.base_instance.inst_eqs J) ->
            exists q, In q (Spec.base_instance.inst_eqs I) /\
              Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
                (Spec.base_instance.ieq_lhs q) = Spec.base_translate.tr_ok (Spec.base_instance.ieq_lhs q') /\
              Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
                (Spec.base_instance.ieq_rhs q) = Spec.base_translate.tr_ok (Spec.base_instance.ieq_rhs q')).
  { intros q' Hq'.
    destruct (pk_in_r _ _ _ He q' Hq') as [q [Hq HR]].
    exists q. split; [exact Hq | exact HR]. }
  exact (conj Hks (conj F1 (conj F2 (conj F3 F4)))).
Qed.

Print Assumptions sdnl_g3_step_pres_keys_proof.
