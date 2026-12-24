(* Proof of the step sbc_step_sig_rows: Sigma's rows present
   P:= sgt_out_pres out with gr = sat_gen. Route: sigma_sat_presents_proof
   gives sat_presents; sbc_vrows is read off its clauses. *)
From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.sigma_sat_presents.
From CqlCoq Require Import Proofs.sigma_sat_presents Proofs.sigma_by_chase_iface.

Section Lemmas.
Context {En Fk Gen : Type}.

Lemma ssr_nodup_filter {X : Type} (f : nat * X -> bool) (l : list (nat * X)) :
  NoDup (map fst l) -> NoDup (map fst (filter f l)).
Proof.
  induction l as [|[k v] l IH]; simpl; intro H; [constructor|].
  inversion H; subst.
  destruct (f (k, v)); simpl.
  - constructor; [|apply IH; assumption].
    intro Hin. apply H2. apply in_map_iff in Hin as [[k' v'] [E Hin]].
    simpl in E. subst. apply filter_In in Hin as [Hin _].
    apply in_map_iff. exists (k, v'). auto.
  - apply IH; assumption.
Qed.

Lemma ssr_key_lookup {X : Type} (l : list (nat * X)) k v :
  NoDup (map fst l) -> In (k, v) l ->
  Spec.base_saturate.key_lookup Nat.eq_dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros H Hin; [contradiction|].
  inversion H; subst. unfold Spec.base_saturate.key_lookup in *. simpl.
  destruct (Nat.eq_dec k k') as [E|NE].
  - subst. destruct Hin as [Hin|Hin].
    + inversion Hin; subst. reflexivity.
    + exfalso. apply H2. apply in_map_iff. exists (k', v). auto.
  - destruct Hin as [Hin|Hin].
    + inversion Hin; subst. contradiction.
    + apply IH; assumption.
Qed.
End Lemmas.

Theorem sbc_step_sig_rows_proof : sbc_step_sig_rows.
Proof.
  unfold sbc_step_sig_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o_s d_in d_co d_po d_s fuel_s M I out Hh.
  unfold sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_ & _ & _ & Hd & _ & _ & _ & _ & _ & _ & _ & Hs).
  pose proof (sigma_sat_presents_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o_s d_s fuel_s M I out Hd Hs) as Hp.
  set (T := sgt_out_tables out) in *.
  set (P := sgt_out_pres out) in *.
  destruct Hp as (Hnd & Hrep & Hnf & Hinj & _ & _).
  assert (Hev : forall t, sbc_ev (sbc_sigma_view En2_eq_dec Fk2_eq_dec out)
            (sbc_sig_gr Fk2_eq_dec Gen_eq_dec out) t
            = Spec.base_saturate_correct.sat_nf Fk2_eq_dec Gen_eq_dec T t).
  { induction t; simpl; try reflexivity.
    rewrite IHt. reflexivity. }
  assert (Hen : forall e y, In y (sat_en En2_eq_dec T e) <->
            exists r, In (y, (e, r)) (sat_rows T)).
  { intros e y. unfold sat_en, rows_of. rewrite map_map. simpl.
    rewrite in_map_iff. split.
    - intros [[k [e' r]] [E Hin]]. simpl in E. subst.
      apply filter_In in Hin as [Hin Hb]. simpl in Hb.
      destruct (En2_eq_dec e' e); [subst; eauto | discriminate].
    - intros [r Hin]. exists (y, (e, r)). split; [reflexivity|].
      apply filter_In. split; [exact Hin|]. simpl.
      destruct (En2_eq_dec e e); [reflexivity | contradiction]. }
  unfold sbc_vrows.
  exists (fun y => match Spec.base_saturate.key_lookup Nat.eq_dec y (sat_rows T) with
                   | Some (_, t) => Some t | None => None end).
  simpl.
  refine (conj _ (conj _ (conj _ _))).
  - intro e. unfold sat_en, rows_of. rewrite map_map. simpl.
    pose proof (ssr_nodup_filter (fun r => if En2_eq_dec (fst (snd r)) e then true else false)
                  (sat_rows T) Hnd) as H.
    exact H.
  - intros e t Ht. rewrite Hev.
    destruct (Hnf e t Ht) as (y & r & H1 & H2 & H3).
    exists y. split; [exact H1|]. apply Hen. eauto.
  - intros e y Hy. apply Hen in Hy as [r Hin].
    exists r. split.
    + rewrite (ssr_key_lookup (sat_rows T) y (e, r) Hnd Hin). reflexivity.
    + pose proof (Hrep y e r Hin) as Hr. split; [exact Hr|].
      rewrite Hev. destruct (Hnf e r Hr) as (y' & r' & H1 & H2 & H3).
      rewrite H1. f_equal. symmetry. eapply Hinj; [exact Hin | exact H2 | ].
      exact H3.
  - intros e t u Ht Hu. rewrite !Hev.
    destruct (Hnf e t Ht) as (y & r & H1 & H2 & H3).
    destruct (Hnf e u Hu) as (y' & r' & H1' & H2' & H3').
    rewrite H1, H1'. split.
    + intro E. inversion E; subst.
      assert (r = r').
      { pose proof (ssr_key_lookup (sat_rows T) y' (e, r) Hnd H2) as K1.
        pose proof (ssr_key_lookup (sat_rows T) y' (e, r') Hnd H2') as K2.
        rewrite K1 in K2. inversion K2. reflexivity. }
      subst r'. unfold Spec.base_saturate_correct.pres_provable in *.
      eapply Spec.base_decide_sound.pv_trans; [exact H3 | apply Spec.base_decide_sound.pv_symm; exact H3'].
    + intro Hp. f_equal. eapply Hinj; [exact H2 | exact H2' | ].
      unfold Spec.base_saturate_correct.pres_provable in *.
      eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact H3 |].
      eapply Spec.base_decide_sound.pv_trans; [exact Hp | exact H3'].
Qed.

Print Assumptions sbc_step_sig_rows_proof.
