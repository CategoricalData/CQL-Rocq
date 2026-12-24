(* Step ecl_s_inj: ecl_f is one to one on the rows of o (conjunct 2 of
   ecl_iso_rows), from the layer premises. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_query_check.
Import Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

Lemma inj_map_eq_in {A B : Type} (f g : A -> B) (l : list A) :
  map f l = map g l -> forall x, In x l -> f x = g x.
Proof.
  induction l as [|a l IH]; simpl; intros H x Hx; [contradiction|].
  injection H as H1 H2. destruct Hx as [<-|Hx]; [exact H1|exact (IH H2 x Hx)].
Qed.

Lemma inj_gens_in {V En Ty : Type} (l : list (V * (En + Ty))) v e' :
  In (v, inl e') l -> In (v, e') (qb_gens_of l).
Proof.
  induction l as [|[x [a|b]] l IH]; simpl; intros H; [contradiction| | ].
  - destruct H as [H|H]; [injection H as <- <-; left; reflexivity|right; exact (IH H)].
  - destruct H as [H|H]; [discriminate H|exact (IH H)].
Qed.

Theorem ecl_s_inj_proof : ecl_s_inj.
Proof.
  unfold ecl_s_inj.
  intros Ho Ho1 Hread Hdecl Hsplit Hw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd  Hevo12.
  intros e r s He Hr Hs Heq.
  pose proof (Ho V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12) as Hro.
  pose proof (Ho1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12) as Hro1.
  pose proof (Hread V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12) as Hrd4.
  destruct Hrd4 as [_ [Hrd2 [Hrd3 Hrd4]]].
  pose proof (Hdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12 e He) as Hd.
  destruct Hd as [b [b2 [ps [w1 [w2 [Hb [Hb2 [Hps [Hq1 [Hq2 [Hfrom Hwhere]]]]]]]]]]].
  pose proof (Hsplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12 e b b2 ps Hb Hb2 Hps Hfrom) as Hsp.
  destruct Hsp as [HspA [HspB HspC]].
  pose proof (Hw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12 e b b2 ps w1 w2 Hb Hb2 Hps Hq1 Hq2 Hfrom Hwhere) as Hw1e.
  destruct (Hro e He) as [b' [Hb' Hiff]].
  rewrite Hb in Hb'. injection Hb' as <-.
  destruct (proj1 (Hiff r) Hr) as [Hfr Hor].
  destruct (proj1 (Hiff s) Hs) as [Hfs Hos].
  assert (Hcase : qb_from b = [] \/ qb_from b <> [])
    by (destruct (qb_from b); [left; reflexivity|right; discriminate]).
  destruct Hcase as [Hnil|Efrom].
  - (* empty FROM *)
    destruct Hfr as [xs [F1 F2]]. destruct Hfs as [ys [G1 G2]].
    rewrite Hnil in F1, G1, F2, G2.
    assert (Hxs : xs = []) by (inversion F1; reflexivity).
    assert (Hys : ys = []) by (inversion G1; reflexivity).
    rewrite F2, G2, Hxs, Hys. reflexivity.
  - (* equal images, cell by cell *)
    unfold ecl_f in Heq. rewrite Hb2, Hps in Heq.
    injection Heq as Hmap.
    apply (f_equal (@rev _)) in Hmap. rewrite !rev_involutive in Hmap.
    assert (Hcells : forall v e', In (v, inl e') (qb_from b2) ->
              (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r)
              = (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' s)).
    { intros v e' Hin.
      pose proof (inj_map_eq_in _ _ _ Hmap (v, inl e') Hin) as Hc.
      simpl in Hc. injection Hc as Hc.
      (* membership of sub rows in the rows of o1 *)
      assert (He' : In e' (sch_ens (q_dst Q1))).
      { pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls
          java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
          En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2
          (or_introl (proj1 (proj2 (proj2 (proj2 (proj2 HQ2ok)))))) ) as HB.
        destruct HB as [_ [HB _]].
        destruct (HB e b2 Hb2) as [HB1 _].
        rewrite <- HQ. exact (HB1 v e' (inj_gens_in _ _ _ Hin)). }
      assert (Hmem : forall t, ecl_fits En1_eq_dec T (qb_from b) e t ->
                (qb_from b = [] \/ ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
                        (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
                        (qb_from b) (qb_where b) t) ->
                In (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' t)
                   (ecl_rows o1)).
      { intros t Hft Hot.
        destruct (HspA t Hft v e' Hin) as [b1 [Hb1 Hfit1]].
        destruct (Hro1 e' He') as [b1' [Hb1' Hiff1]].
        rewrite Hb1 in Hb1'. injection Hb1' as <-.
        apply Hrd2 with (e' := e').
        apply (proj2 (Hiff1 _)). split; [exact Hfit1|].
        right.
        destruct Hot as [Hnil|Hot]; [exfalso; exact (Efrom Hnil)|].
        pose proof (Hw1e t Hft) as Hiffw.
        apply (proj1 Hiffw) with (v := v) (e' := e') (b1 := b1); [|exact Hin|exact Hb1].
        intros eq0 Hin0. apply Hot. rewrite Hwhere. apply in_or_app. left. exact Hin0. }
      (* from here: both sub rows are rows of o1 *)
      assert (Hmr := Hmem r Hfr). assert (Hms := Hmem s Hfs).
      destruct Hor as [Hn|Hor]; [exfalso; exact (Efrom Hn)|].
      destruct Hos as [Hn|Hos]; [exfalso; exact (Efrom Hn)|].
      destruct (Hrd3 _ (Hmr (or_intror Hor))) as [jr Hjr].
      destruct (Hrd3 _ (Hms (or_intror Hos))) as [js Hjs].
      rewrite Hjr, Hjs in Hc. subst js.
      apply (Hrd4 _ _ (Hmr (or_intror Hor)) (Hms (or_intror Hos))).
      rewrite Hjr, Hjs. reflexivity. }
    apply (HspB r s Hfr Hfs) in Hcells.
    exact Hcells.
Qed.

Print Assumptions ecl_s_inj_proof.
