(* sd-natural: proof of
   Proofs.sd_nat_lits_g3k_iface.sdnl_g3_step_eq_K.

   Route.
   1. pu_eq_with I [] a b is provable in with_lits (I's collage) L1,
      L1 = accepted literals of a, b (lit_bridge_dec_collage_provable).
   2. p_main of Proofs/sigma_pointwise_types_pres.v (the with-literals
      transport of provable equality along M) gives a' = b' in
      with_lits (J's collage) L2, L2 = L' ++ col_objs(I's collage) ++ L1,
      where L' = sdnl_M_lits M ++ accepted literals of a', b'.  Its
      schema-equation hypothesis comes from map_respects_lits: each
      translated S-equation is provable with the literals of its two
      translated sides declared, and those are S-equation literals or
      attribute-image literals (objs_tr), so lie in sdnl_M_lits M.
   3. Every value of L2 is declared in J's collage already or lies in
      L' (typeside equations are J's too; S-equation literals are in
      sdnl_M_lits; an instance equation's literals survive translation,
      hs_tr_incl; L1 lies in the literals of a', b', trans_objs_incl),
      so lk_down and pv_lkM bring the proof down to with_lits (J) L',
      which is pu_eq_with J (sdnl_M_lits M) a' b' (lit_bridge again).
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_pointwise
  Spec.base_instance_check Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.sigma_pres
  Proofs.sigma_pointwise_types_lpa Proofs.sigma_pointwise_types_pres
  Proofs.sd_nat_lits_g3k_eq_aux.
From CqlCoq Require Spec.sd_natural Spec.map_respects_lits Spec.lit_bridge
  Proofs.lit_bridge Proofs.sigma_pointwise_types_onto
  Proofs.sd_nat_lits_g3_lits_incl Proofs.sd_nat_lits_wk
  Proofs.sd_nat_lits_g3k_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma g3k_f2_partner {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) x :
  Forall2 R l l' -> In x l -> exists y, In y l' /\ R x y.
Proof.
  intros H. induction H as [|a b l l' Hab _ IH]; intros Hx.
  - contradiction.
  - destruct Hx as [<-|Hx].
    + exists b. split; [left; reflexivity | exact Hab].
    + destruct (IH Hx) as [y [Hy Hr]]. exists y. split; [right; exact Hy | exact Hr].
Qed.

Lemma sdnl_g3_step_eq_K_proof : Proofs.sd_nat_lits_g3k_iface.sdnl_g3_step_eq_K.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    M I J a b a' b' Hm Hresp Hon Hsp Hpe Ha Hb.
  destruct Hm as (Hws & _ & Hts & Hwf).
  destruct Hon as (Hsch & Hiwf).
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I J) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  unfold pu_eq_with, pu_th_with in Hpe |- *.
  rewrite app_nil_l in Hpe.
  set (L1 := pu_term_values java_tys obj_test Tyd
               (sig_sorts (col_sig (inst_collage I))) [a; b]) in *.
  set (L1' := pu_term_values java_tys obj_test Tyd
               (sig_sorts (col_sig (inst_collage J))) [a'; b']) in *.
  set (K := Proofs.sd_nat_lits_wk.sdnl_M_lits M) in *.
  set (L' := K ++ L1') in *.
  set (L2 := L' ++ col_objs (inst_collage I) ++ L1).
  pose proof Hpe as Hpe0.
  apply (proj1 (Proofs.lit_bridge.lit_bridge_dec_collage_provable_proof
                  V Ty En1 Sym Fk1 Att1 Gen Sk Obj Vd Tyd Symd F1d A1d Gd Skd Od E1d
                  I L1 [] a b)) in Hpe.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_dec_collage_provable_proof
                  V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd F2d A2d Gd Skd Od E2d
                  J L' [] a' b')).
  (* the literals of a, b are among those of a', b' *)
  assert (Hsorts : sig_sorts (col_sig (inst_collage I))
                   = sig_sorts (col_sig (inst_collage J))).
  { unfold inst_collage. cbn [col_sig]. rewrite Hsch, HJ.
    cbn [col_sig sch_collage]. rewrite Hts. reflexivity. }
  assert (HL1 : incl L1 L1').
  { destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                Vd Tyd Symd F1d A1d Gd Skd Od E1d _ _ _ _ Hpe0)
      as [_ [s [Hsa Hsb]]].
    unfold sort_of in Hsa, Hsb.
    assert (HS : Proofs.sd_nat_lits_g3_lits_incl.SymOK
                   (kb_syms (col_theory (pi_dec_collage I L1))))
      by exact (Proofs.sd_nat_lits_g3_lits_incl.symok_of_collage _).
    intros p Hp. unfold L1, pu_term_values in Hp. unfold L1', pu_term_values.
    rewrite <- Hsorts.
    apply filter_In in Hp as [Hin Hacc]. apply filter_In. split; [|exact Hacc].
    cbn [flat_map] in Hin |- *. rewrite app_nil_r in *.
    apply in_app_or in Hin. apply in_or_app. destruct Hin as [Hin|Hin]; [left|right].
    - refine (Proofs.sd_nat_lits_g3_lits_incl.trans_objs_incl M _ HS a _ a' Ha p Hin).
      rewrite Hsa. discriminate.
    - refine (Proofs.sd_nat_lits_g3_lits_incl.trans_objs_incl M _ HS b _ b' Hb p Hin).
      rewrite Hsb. discriminate. }
  set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  assert (HK1 : forall p, In p AO -> In p L2).
  { intros p Hp. unfold L2, L', K, Proofs.sd_nat_lits_wk.sdnl_M_lits.
    apply in_or_app. left. apply in_or_app. left. apply in_or_app. left. exact Hp. }
  assert (HK2 : forall e p, In e (sch_eqs (map_src M)) ->
            In p (term_objs (sch_eq_lhs e) ++ term_objs (sch_eq_rhs e)) -> In p L').
  { intros e p He Hp. unfold L', K, Proofs.sd_nat_lits_wk.sdnl_M_lits.
    apply in_or_app. left. apply in_or_app. right.
    apply in_flat_map. exists e. split; assumption. }
  assert (HL : forall p, In p (col_objs (inst_collage I)) \/ In p L1 -> In p L2).
  { intros p [Hp|Hp]; unfold L2; apply in_or_app; right; apply in_or_app;
      [left|right]; exact Hp. }
  assert (HA : forall a0 img p, In (a0, img) (map_atts M) ->
            In p (term_objs (ai_term img)) -> In p L2).
  { intros a0 img p H1 H2. apply HK1. unfold AO. apply in_flat_map.
    exists (a0, img). split; assumption. }
  assert (HLr : forall e, In e (sch_eqs (map_src M)) ->
    exists en2 l2 r2, map_en_img E1d M (sch_eq_en e) = Some en2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_lhs e) = tr_ok l2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_rhs e) = tr_ok r2
      /\ provable Vd Tyd Symd F2d A2d Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec Od E2d
           (with_lits (sch_theory (map_dst M)) L2) [(sch_eq_var e, inr en2)] l2 r2).
  { intros e He.
    unfold Spec.map_respects_lits.map_respects_lits, map_respects_eqs in Hresp.
    destruct (Hresp e He) as [en2 [l2 [r2 [H1 [H2 [H3 H4]]]]]].
    unfold Spec.map_respects_lits.col_eq_lits, Spec.map_respects_lits.col_th_lits,
      eq_ctx2 in H4.
    unfold trans_sch in H2, H3.
    apply (proj1 (Proofs.lit_bridge.lit_bridge_declare_provable_proof
             _ _ _ _ _ _ _ _ _ Vd Tyd Symd F2d A2d
             Spec.base_mapping_eqs.empty_set_eq_dec
             Spec.base_mapping_eqs.empty_set_eq_dec Od E2d _ _ _ _ _)) in H4.
    exists en2, l2, r2. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    refine (pv_litsM _ _ L2 _ _ _ _ H4).
    intros p Hp. apply filter_In in Hp as [Hp _].
    cbn [flat_map] in Hp. rewrite app_nil_r in Hp.
    assert (Hp' : In p (term_objs (sch_eq_lhs e) ++ term_objs (sch_eq_rhs e))
                  \/ In p AO).
    { apply in_app_or in Hp. destruct Hp as [Hp|Hp].
      - destruct (Proofs.sigma_pointwise_types_onto.objs_tr M _ _ p H2 Hp)
          as [Hq|[a0 [img [Hai Hq]]]].
        + left. apply in_or_app. left. exact Hq.
        + right. unfold AO. apply in_flat_map. exists (a0, img). split; assumption.
      - destruct (Proofs.sigma_pointwise_types_onto.objs_tr M _ _ p H3 Hp)
          as [Hq|[a0 [img [Hai Hq]]]].
        + left. apply in_or_app. right. exact Hq.
        + right. unfold AO. apply in_flat_map. exists (a0, img). split; assumption. }
    destruct Hp' as [Hp'|Hp']; [|exact (HK1 p Hp')].
    unfold L2. apply in_or_app. left. exact (HK2 e p He Hp'). }
  pose proof (p_main (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := E1d) (Fk1d := F1d)
             (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
             (Skd := Skd) (Objd := Od)
             (java_tys := java_tys) (obj_test := obj_test) (fk_var := fk_var)
             (M := M) (I := I) (J := J) (Hwf := Hwf) (Hts := Hts) (Hsch := Hsch)
             (HJ := HJ) (Hsk := Hsk) (Hg := Hg) (Heqs := Heqs)
             (L1 := L1) (L2 := L2) (HL := HL) (HA := HA) (HLr := HLr)
             [] a b Hpe [] a' b' eq_refl Ha Hb) as Hmain.
  (* come down from L2 to L' *)
  assert (Hdown : forall p, In p L2 -> In p (col_objs (inst_collage J)) \/ In p L').
  { intros p Hp. unfold L2 in Hp. apply in_app_or in Hp.
    destruct Hp as [Hp|Hp]; [right; exact Hp|].
    apply in_app_or in Hp. destruct Hp as [Hp|Hp]; [|right; apply in_or_app; right;
      exact (HL1 p Hp)].
    unfold col_objs in Hp. apply in_flat_map in Hp. destruct Hp as [e [He Hp]].
    cbn [inst_collage col_eqs sch_collage] in He.
    rewrite !in_app_iff in He. destruct He as [[He|He]|He];
      apply in_map_iff in He; destruct He as [q [<- Hq]].
    - right. cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Hp.
      rewrite !objs_sch_lift in Hp. rewrite Hsch in Hq. exact (HK2 q p Hq Hp).
    - left. unfold col_objs. apply in_flat_map. exists (ts_eq_to_col q).
      split.
      2:{ cbn [ts_eq_to_col ceq_lhs ceq_rhs] in Hp |- *.
          unfold ts_eq_to_col in Hp |- *. cbn [ceq_lhs ceq_rhs] in Hp |- *.
          rewrite ?objs_ts_lift in Hp. rewrite ?objs_ts_lift. exact Hp. }
      cbn [inst_collage col_eqs sch_collage].
      apply in_or_app. left. apply in_or_app. right. apply in_map.
      rewrite HJ, <- Hts, <- Hsch. exact Hq.
    - left. destruct (g3k_f2_partner _ _ _ q Heqs Hq) as [q' [Hq' [Hl Hr]]].
      destruct Hiwf as (_ & _ & _ & _ & Hiq).
      destruct (Hiq q Hq) as [s [Hsl Hsr]].
      unfold col_objs. apply in_flat_map. exists (inst_eq_to_col q').
      split.
      + cbn [inst_collage col_eqs sch_collage].
        apply in_or_app. right. apply in_map. exact Hq'.
      + cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Hp |- *.
        apply in_app_or in Hp. apply in_or_app. destruct Hp as [Hp|Hp]; [left|right].
        * exact (hs_tr_incl (Vd := Vd) (Fk1d := F1d) (Att1d := A1d)
                   obj_test _ M _ _ _ _ Hsl _ Hl p Hp).
        * exact (hs_tr_incl (Vd := Vd) (Fk1d := F1d) (Att1d := A1d)
                   obj_test _ M _ _ _ _ Hsr _ Hr p Hp). }
  exact (pv_lkM (col_to_kb (inst_collage J)) L2 L' [] a' b'
           (lk_down (inst_collage J) L2 L' Hdown) Hmain).
Qed.

Print Assumptions sdnl_g3_step_eq_K_proof.

(* The whole unit natural with literals, now closed. *)
Lemma sdnl_unit_natural_lits_K_proof : Spec.sd_natural_lits.sd_unit_natural_lits.
Proof.
  exact (Proofs.sd_nat_lits_g3k_iface.sdnl_unit_from_step_eq_K
           sdnl_g3_step_eq_K_proof).
Qed.

Print Assumptions sdnl_unit_natural_lits_K_proof.
