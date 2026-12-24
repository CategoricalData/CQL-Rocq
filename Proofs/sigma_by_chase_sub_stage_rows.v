(* Proof of the sub-step sbc2_stage_rows: at a finished
   stage, with the four reading clauses, the chase's view presents P's
   rows. Route as for sbc_step_sig_rows: J's tables present J's
   presentation (sat_presents); R1 gives every entity term of P a theta
   image, R2 reads every row back, R3 transfers provable equality; the
   view's reading of a P-term equals the tables' reading of its theta
   image (sbc2_ev_theta). *)
From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase.
From CqlCoq Require Import Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_step_sig_rows.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sbc2_ev_theta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (G_eq_dec : forall x y : G, {x = y} + {x <> y})
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj)
    (p : term V Ty Sym Fk2 Att2 Gen Sk Obj)
    (q : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
  sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
  sbc_ev (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
    (sbc_ch_gr (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) G_eq_dec
       Gen_eq_dec I J t) p
  = Spec.base_saturate_correct.sat_nf
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) G_eq_dec
      (chi_tables J) q.
Proof.
  revert q. induction p; intros q H; unfold sbc2_theta in H;
    cbn [sbc_lift_dst sbc_term_map sbc2_gsub] in H.
  - inversion H; subst. reflexivity.
  - match type of H with option_map _ ?X = _ => destruct X end;
      cbn in H; inversion H; subst; reflexivity.
  - destruct (sbc2_gsub _ _ (sbc_term_map _ _ p)) as [a0|]; cbn in H;
      inversion H; subst; reflexivity.
  - destruct (sbc2_gsub _ _ (sbc_term_map _ _ p)) as [a0|] eqn:E; cbn in H;
      [|discriminate].
    inversion H; subst. cbn [sbc_ev Spec.base_saturate_correct.sat_nf].
    assert (Hr : sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some a0)
      by (unfold sbc2_theta; cbn [sbc_lift_dst]; exact E).
    rewrite (IHp a0 Hr). reflexivity.
  - cbn [sbc_ev]. cbn [Spec.base_saturate_correct.sat_nf] in *.
    unfold sbc2_ch_gimg in H. unfold sbc_ch_gr.
    destruct (sbc_lookup Gen_eq_dec g (inst_gens I));
      destruct (tf_gen_img Gen_eq_dec t g); try discriminate.
    inversion H; subst. reflexivity.
  - unfold sbc2_ch_simg in H. destruct (sbc_ch_sn Sk_eq_dec t s);
      inversion H; subst; reflexivity.
  - inversion H; subst. reflexivity.
Qed.

Theorem sbc2_stage_rows_proof : Proofs.sigma_by_chase_iface2.sbc2_stage_rows.
Proof.
  unfold sbc2_stage_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t.
  intros Hok Hreads.
  destruct Hok as [Hpre _].
  unfold sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as (_ & _ & _ & _ & Hsat & _).
  unfold sbc2_saturated in Hsat.
  destruct Hsat as (_ & _ & Hp & _ & _ & _).
  unfold Spec.base_saturate_correct.sat_presents in Hp.
  set (T := chi_tables J) in *.
  destruct Hp as (Hnd & Hrep & Hnf & Hinj & _ & _).
  unfold sbc2_reads in Hreads. cbv zeta in Hreads.
  destruct Hreads as (R1 & R2 & R3 & _).
  unfold sbc2_r1 in R1. unfold sbc2_r2 in R2. unfold sbc2_r3 in R3.
  assert (Hev : forall p q,
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
    sbc_ev (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
      (sbc_ch_gr (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) G_eq_dec Gen_eq_dec I J t) p
    = Spec.base_saturate_correct.sat_nf (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) G_eq_dec T q)
    by (intros p q H; exact (sbc2_ev_theta En1_eq_dec Fk1_eq_dec En2_eq_dec
          Fk2_eq_dec Gen_eq_dec Sk_eq_dec G_eq_dec I J t p q H)).
  assert (Hen : forall e y, In y (sat_en (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) T (inr e)) <->
            exists r, In (y, (inr e, r)) (sat_rows T)).
  { intros e y. unfold sat_en, rows_of. rewrite map_map. simpl.
    rewrite in_map_iff. split.
    - intros [[k [e' r]] [E Hin]]. simpl in E. subst.
      apply filter_In in Hin as [Hin Hb]. simpl in Hb.
      destruct (sbc_sum_eq_dec En1_eq_dec En2_eq_dec e' (inr e)); [subst; eauto | discriminate].
    - intros [r Hin]. exists (y, (inr e, r)). split; [reflexivity|].
      apply filter_In. split; [exact Hin|]. cbn [fst snd].
      destruct (sbc_sum_eq_dec En1_eq_dec En2_eq_dec (inr e) (inr e)) as [_|N];
        [reflexivity | exfalso; apply N; reflexivity]. }
  unfold sbc_vrows.
  exists (fun y => match Spec.base_saturate.key_lookup Nat.eq_dec y (sat_rows T) with
                   | Some (_, r) => sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb r
                   | None => None end).
  cbn [sv_rows sbc_chase_view].
  refine (conj _ (conj _ (conj _ _))).
  - intro e. unfold sat_en, rows_of. rewrite map_map. simpl.
    exact (ssr_nodup_filter (fun r => if sbc_sum_eq_dec En1_eq_dec En2_eq_dec (fst (snd r)) (inr e) then true else false)
                  (sat_rows T) Hnd).
  - intros e p Hpe.
    destruct (R1 e p Hpe) as (q & Hq & Hqe).
    rewrite (Hev p q Hq).
    destruct (Hnf _ q Hqe) as (y & r & H1 & H2 & H3).
    exists y. split; [exact H1|]. apply Hen. eauto.
  - intros e y Hy. apply Hen in Hy as [r Hin].
    pose proof (Hrep y _ r Hin) as Hr.
    destruct (R2 e r Hr) as (p & q' & Hbe & Hpe & Hth & Hpv).
    exists p. rewrite (ssr_key_lookup (sat_rows T) y (inr e, r) Hnd Hin).
    cbn [snd]. split; [exact Hbe|]. split; [exact Hpe|].
    rewrite (Hev p q' Hth).
    destruct (R1 e p Hpe) as (q'' & Hq'' & Hq''e).
    rewrite Hth in Hq''. injection Hq'' as E. rewrite <- E in Hq''e.
    destruct (Hnf _ q' Hq''e) as (y' & r' & H1 & H2 & H3).
    rewrite H1. f_equal. eapply Hinj; [exact H2 | exact Hin |].
    unfold Spec.base_saturate_correct.pres_provable in *.
    eapply Spec.base_decide_sound.pv_trans;
      [apply Spec.base_decide_sound.pv_symm; exact H3 |].
    apply Spec.base_decide_sound.pv_symm. exact Hpv.
  - intros e p u Hp Hu.
    destruct (R1 e p Hp) as (q & Hq & Hqe).
    destruct (R1 e u Hu) as (q' & Hq' & Hq'e).
    rewrite (Hev p q Hq), (Hev u q' Hq').
    destruct (Hnf _ q Hqe) as (y & r & H1 & H2 & H3).
    destruct (Hnf _ q' Hq'e) as (y' & r' & H1' & H2' & H3').
    rewrite H1, H1'.
    rewrite <- (R3 e p u q q' Hp Hu Hq Hq').
    unfold Spec.base_saturate_correct.pres_provable in *.
    split.
    + intro E. inversion E; subst.
      assert (r = r').
      { pose proof (ssr_key_lookup (sat_rows T) y' (inr e, r) Hnd H2) as K1.
        pose proof (ssr_key_lookup (sat_rows T) y' (inr e, r') Hnd H2') as K2.
        rewrite K1 in K2. inversion K2. reflexivity. }
      subst r'.
      eapply Spec.base_decide_sound.pv_trans; [exact H3 | apply Spec.base_decide_sound.pv_symm; exact H3'].
    + intro Hpv. f_equal. eapply Hinj; [exact H2 | exact H2' | ].
      eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact H3 |].
      eapply Spec.base_decide_sound.pv_trans; [exact Hpv | exact H3'].
Qed.

Print Assumptions sbc2_stage_rows_proof.
