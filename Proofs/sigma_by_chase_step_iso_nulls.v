(* sbc_step_iso_nulls: two views presenting one P have a null correspondence. *)
From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.sigma_by_chase.
From CqlCoq Require Import Proofs.sigma_by_chase_iface.

Lemma sbcn_first_keys_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (p : K * X) :
  In p (first_keys dec l) -> In (fst p) (map fst l).
Proof.
  induction l as [|[k v] l IH]; simpl; [tauto|].
  intros [H|H].
  - subst; simpl; auto.
  - apply filter_In in H as [H _]. right. apply IH; auto.
Qed.

Theorem sbc_step_iso_nulls_proof : Proofs.sigma_by_chase_iface.sbc_step_iso_nulls.
Proof.
  intros V Ty Sym En Fk Att Gen Sk Obj N1 N2 A1 A2 Sk_eq_dec N1_eq_dec P v1 v2 sn1 sn2
    [Inj1 Perm1] [Inj2 Perm2].
  set (sks := map fst (inst_sks P)) in *.
  set (L := first_keys Sk_eq_dec (inst_sks P)) in *.
  set (g := fun n : N1 =>
    match find (fun s => match sn1 s with
                         | Some m' => if N1_eq_dec m' n then true else false
                         | None => false end) sks with
    | Some s => sn2 s | None => None end).
  assert (G : forall s n, In s sks -> sn1 s = Some n -> g n = sn2 s).
  { intros s n Hs Hn. unfold g.
    destruct (find _ sks) as [s'|] eqn:Hf.
    - apply find_some in Hf as [Hs' Hp].
      destruct (sn1 s') as [m'|] eqn:E; [|discriminate].
      destruct (N1_eq_dec m' n); [|discriminate]. subst m'.
      assert (s' = s) by (apply Inj1; auto; congruence). subst; auto.
    - exfalso. apply find_none with (x:=s) in Hf; auto.
      rewrite Hn in Hf. destruct (N1_eq_dec n n); [discriminate|congruence]. }
  assert (LinS : forall p, In p L -> In (fst p) sks).
  { intros p Hp. eapply sbcn_first_keys_in; eauto. }
  (* every null of v1 comes from a key of L *)
  assert (Hnull : forall a, In a (map fst (sv_nulls v1)) ->
            exists p, In p L /\ sn1 (fst p) = Some a).
  { intros a Ha. apply in_map_iff in Ha as [[a' ty] [E Hin]]. simpl in E; subst a'.
    assert (In (Some a, ty) (map (fun p => (Some (fst p), snd p)) (sv_nulls v1)))
      by (apply in_map_iff; exists (a, ty); auto).
    apply Permutation_sym in Perm1.
    apply (Permutation_in _ Perm1) in H.
    apply in_map_iff in H as [p [E2 Hp]]. injection E2 as E2 _.
    exists p; auto. }
  (* every key of L has a Some null *)
  assert (HsomeL : forall p, In p L -> exists m, sn1 (fst p) = Some m).
  { intros p Hp.
    assert (In (sn1 (fst p), snd p) (map (fun p => (Some (fst p), snd p)) (sv_nulls v1))).
    { apply (Permutation_in _ Perm1). apply in_map_iff. exists p; auto. }
    apply in_map_iff in H as [q [E _]]. injection E as E _. exists (fst q); auto. }
  exists g. split; [|split].
  - intros a b Ha Hb Hab.
    destruct (Hnull a Ha) as [p [Hp Ea]]. destruct (Hnull b Hb) as [q [Hq Eb]].
    pose proof (G _ _ (LinS _ Hp) Ea) as Ga.
    pose proof (G _ _ (LinS _ Hq) Eb) as Gb.
    assert (sn2 (fst p) = sn2 (fst q)) by congruence.
    assert (fst p = fst q) by (apply Inj2; auto using LinS).
    rewrite H0 in Ea. congruence.
  - set (h := fun (p : option N1 * Ty) =>
        ((match fst p with Some n => g n | None => None end), snd p)).
    assert (E1 : map h (map (fun p => (sn1 (fst p), snd p)) L)
                 = map (fun p => (sn2 (fst p), snd p)) L).
    { rewrite map_map. apply map_ext_in. intros p Hp. unfold h; simpl.
      destruct (HsomeL p Hp) as [m Hm]. rewrite Hm.
      rewrite (G _ _ (LinS _ Hp) Hm). reflexivity. }
    apply Permutation_map with (f := h) in Perm1.
    rewrite E1 in Perm1.
    rewrite map_map in Perm1.
    eapply Permutation_trans; [|exact Perm2].
    apply Permutation_sym in Perm1.
    exact Perm1.
  - intros s m Hs Hm. apply G; auto.
Qed.

Print Assumptions sbc_step_iso_nulls_proof.
