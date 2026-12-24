(* Step ecl_pth_side_value of Proofs/eval_comp_law_path_iface.v.
   Parts: _shape (a Q2 entity term is a path over a generator),
   _t2 (intoX / trans2 along the path), _apply and _hk (qc_compose /
   qc_apply carry a FROM variable along the path), _ren (the renaming
   into the composite block). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_transform.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_query_comp_core
  Proofs.eval_comp_law_s_fk_commute_gen Proofs.eval_comp_law_s_maps
  Proofs.eval_comp_law_s_read Proofs.eval_comp_law_s_decl
  Proofs.eval_comp_law_s_split Proofs.eval_comp_law_s_block
  Proofs.eval_comp_law_s_where_q1 Proofs.eval_comp_law_s_where_q2.
From CqlCoq Require Proofs.base_term_type Proofs.eval_comp_law_s_where_q_terms
  Proofs.eval_comp_law_s_where_q_w2 Proofs.eval_comp_law_path_s_fkc_fits
  Proofs.eval_comp_law_o12_s_t2 Proofs.eval_comp_law_o12_s_o1_fks.
From CqlCoq Require Import Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_s_w2_rhs
  Proofs.eval_comp_law_path_s_pth_side_value_shape
  Proofs.eval_comp_law_path_s_pth_side_value_t2
  Proofs.eval_comp_law_path_s_pth_side_value_apply
  Proofs.eval_comp_law_path_s_pth_side_value_hk
  Proofs.eval_comp_law_path_s_pth_side_value_ren.
Import CqlCoq.Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

(* The start of a chain is an entity when its end is. *)
Lemma ecl_pth_side_value_chain_in {Fk En : Type} (fks : list (Fk * (En * En)))
    (ens : list En) (ks : list Fk) :
  forall e0 en, ecl_pth_side_value_chain fks ens ks e0 en -> In en ens -> In e0 ens.
Proof.
  induction ks as [|k ks IH]; intros e0 en Hc Hen; cbn in Hc.
  - subst e0. exact Hen.
  - destruct Hc as (e1 & _ & He1 & Hc). exact (IH e0 e1 Hc He1).
Qed.

(* The source entity of a path is its end. *)
Lemma ecl_pth_side_value_src_en {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) ks e0 en :
  ecl_pth_side_value_chain (sch_fks (q_dst Q1)) (sch_ens (q_dst Q1)) ks e0 en ->
  Spec.eval_query_comp.qc_src_en V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    Fk2_eq_dec Q1 ks en = inl en.
Proof.
  destruct ks as [|k ks]; intros Hc; [reflexivity|].
  destruct Hc as (e1 & Hk & _ & _).
  unfold Spec.eval_query_comp.qc_src_en.
  rewrite (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hk). reflexivity.
Qed.

Theorem ecl_pth_side_value_proof : ecl_pth_side_value.
Proof.
  intros Lo Sread Sdecl Ssplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk t en b1 Hty Hb1.
  destruct C as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  destruct Bk as (Hb & Hb2 & Hps & Hfrom & Hfit & Hsub).
  pose proof (Lo V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho.
  pose proof (Sread V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as (_ & Hrd2 & Hrd3 & _).
  pose proof H3 as (_ & _ & _ & _ & _ & Hsks1 & Hnd1).
  pose proof H4 as (_ & _ & _ & _ & _ & Hsks2 & Hnd2).
  (* (a) the shape of t *)
  assert (Hs := Hty). unfold Spec.eval_query_comp.qc_q2_type in Hs.
  apply (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                  obj_test _ [] [] V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec V_eq_dec V_eq_dec t (Spec.base_term_type.s_en en))) in Hs.
  destruct (ecl_pth_side_value_shape obj_test _ t en Hs) as (ks & g & e0 & -> & Hg & Hch & Hen).
  clear Hs.
  cbn [Spec.base_term_type.td_gens Spec.base_term_type.td_fks Spec.base_term_type.td_ens] in Hg, Hch, Hen.
  rewrite H1 in Hch, Hen.
  assert (Hgb2 : In (g, inl e0) (qb_from b2)).
  { apply (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_dedup_in V_eq_dec _ []).
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in.
    exact (Proofs.base_term_type.maps_to_in _ _ _ Hg). }
  clear Hg.
  pose proof (ecl_pth_side_value_chain_in _ _ ks e0 en Hch Hen) as He0.
  destruct (Ho e0 He0) as (bg & Hbg & _).
  destruct (Ho en Hen) as (b1' & Hb1' & Hiff1).
  rewrite Hb1 in Hb1'. injection Hb1' as <-.
  (* the row R of o1 named by g in ecl_f e r *)
  pose proof (Hsub g e0 Hgb2) as HR.
  set (R := ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) g e0 r) in HR.
  destruct (Hrd3 R (Hrd2 e0 R HR)) as (j0 & Hj0).
  set (rf := (ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r).
  assert (Hcell : Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells rf) = Some (inl j0)).
  { subst rf. unfold ecl_f. rewrite Hb2, Hps. cbv zeta. cbn [er_cells].
    apply Proofs.eval_comp_law_s_split.ecs_lookup_rev.
    - rewrite map_map. exact (Hnd2 e b2 Hb2).
    - apply in_map_iff. exists (g, inl e0). split; [|exact Hgb2].
      cbn [fst snd]. fold R. rewrite Hj0. reflexivity. }
  (* (b) intoX and trans2 along ks *)
  destruct (ecl_pth_side_value_t2_chain (Fk3 := Fk3) (Att3 := Att3) V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A o1 T2 A2 H15
              (fun k a b0 Y Hk Ha HY => Proofs.eval_comp_law_o12_s_o1_fks.ecl_o12_o1_fks_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 k a b0 Y Hk Ha HY)
              (proj2 (Proofs.eval_comp_law_o12_s_t2.ecl_o12_t2_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16))
              ks e0 en R j0 rf g Hch HR Hj0 Hcell) as (X & j & HX & HXin & HXj & HXt).
  exists (w2_wrap ks (t_gen R)), X, j.
  split.
  { apply w2_trans1_wrap.
    assert (Hmem : Spec.eval_inst.ev_mem V V_eq_dec g (rev (map fst (qb_from b2))) = true).
    { unfold ev_mem. apply existsb_exists. exists g. split.
      - rewrite <- in_rev. exact (in_map fst _ _ Hgb2).
      - destruct (V_eq_dec g g) as [_|Cn]; [reflexivity|contradiction Cn; reflexivity]. }
    cbn [ev_trans1]. rewrite Hmem.
    unfold ev_cell_row, ev_cell. rewrite Hcell. cbn [ev_of_option ev_bind].
    unfold ev_repr.
    rewrite (w2_read_repr V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 T2 A2 R j0 H15 Hj0).
    reflexivity. }
  split; [exact HX|]. split; [exact HXin|]. split; [exact HXj|]. split; [exact HXt|].
  (* (c) qc_trans for each FROM variable u of b1 *)
  intros u Hu.
  apply in_map_iff in Hu as ([u' s] & Eu & Hu). cbn in Eu. subst u'.
  destruct s as [en_u|ty].
  2:{ exfalso.
      pose proof (proj2 (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_sks_in _ u ty) Hu) as Hk.
      rewrite (Hsks1 en b1 Hb1) in Hk. exact Hk. }
  destruct (proj1 (Hiff1 X) HXin) as (HfitX & _).
  destruct (Proofs.eval_comp_law_s_where_q2.wq_cells V_eq_dec En1_eq_dec T (qb_from b1) en X
              (Hnd1 en b1 Hb1) HfitX u en_u Hu) as (n & Hn & _).
  assert (Hwc : ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
                  Att1_eq_dec Sk_eq_dec T A X (t_gen u : term V Ty Sym Fk1 Att1 V V Obj)
                = ev_ok (inl n)).
  { cbn [ev_trans2]. unfold ev_cell. rewrite Hn. reflexivity. }
  pose proof (ecl_pth_side_value_hk java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec d_of1 qfuel
                fk_dv1 Q1 H3) as HK.
  destruct (ecl_pth_side_value_compose (En3 := En3) (Fk3 := Fk3) (Att3 := Att3) (Cls := Cls)
              V_eq_dec En2_eq_dec Fk2_eq_dec Q1 HK ks e0 en Hch (ex_intro _ bg Hbg))
    as (ts & Hts).
  assert (Hw : Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (ecl_pth_side_value_gp En2_eq_dec Q1 en)
                (t_gen u : term V Ty Sym Fk1 Att1 V V Obj)).
  { cbn. exists b1. split; [exact Hb1|].
    apply in_map_iff. exists (u, en_u). split; [reflexivity|].
    apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in. exact Hu. }
  destruct (ecl_pth_side_value_transport V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Sk_eq_dec Q1 T A HK ks e0 en R X ts Hch HX Hts _ _ Hw Hwc)
    as (w' & Ew' & Hw'p & Hw'c).
  (* the structure of the composite block *)
  destruct (Proofs.eval_comp_law_path_s_fkc_fits.fkcfi_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
              En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
              En3_eq_dec Q1 Q2 e b2 ps
              (fun e' b' H => conj (Hnd1 e' b' H) (Hsks1 e' b' H)) Hb2 Hps
              (Hnd2 e b2 Hb2) (Hsks2 e b2 Hb2)) as (Hpsnd & HKv & _).
  pose (QT := Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u (w2_wrap ks (t_gen g : term V Ty Sym Fk2 Att2 V V Obj))).
  assert (EQ : exists f, QT = Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls false f w'
     /\ forall u0 w0, Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
            (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) g u0 = Some w0 -> f u0 = inl w0).
  { eexists. split.
    - subst QT. unfold Spec.eval_query_comp.qc_trans.
      rewrite w2_path_wrap.
      unfold Spec.eval_query_comp.qc_q2_block. rewrite Hb2.
      rewrite Hty. rewrite Hts.
      rewrite (ecl_pth_side_value_src_en (En3 := En3) (Fk3 := Fk3) (Att3 := Att3) (Cls := Cls)
                 Fk2_eq_dec Q1 ks e0 en Hch).
      unfold Spec.eval_query_comp.qc_q1_block. rewrite Hb1.
      rewrite (w2_get0_wrap V_eq_dec ks g).
      rewrite (Proofs.eval_comp_law_s_split.ecs_lookup_in V_eq_dec u (inl en_u) _
                 (Hnd1 en b1 Hb1) Hu).
      rewrite Ew'. cbv beta iota zeta. reflexivity.
    - intros u0 w0 Hw0. cbv beta. rewrite Hw0. reflexivity. }
  destruct EQ as (f & EQ & Hf).
  assert (Hp' : Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g0 => In g0 (map fst (qb_gens_of (qb_from bg)))) w').
  { apply (Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path_mono (ecl_pth_side_value_gp En2_eq_dec Q1 e0)); [|exact Hw'p].
    intros g0 (bb & Hbb & Hin). rewrite Hbg in Hbb. injection Hbb as <-. exact Hin. }
  rewrite Hfrom in Hfit.
  destruct (ecl_pth_side_value_ren (Fk3 := Fk3) (Att3 := Att3) (Cls := Cls)
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sk_eq_dec T A Q1 nm ps e r
              g e0 bg Hpsnd (Proofs.eval_comp_law_s_split.ecs_names_nodup V Ty En1 nm ps H2)
              Hfit Hbg (Hnd1 e0 bg Hbg) (fun u0 s0 => HKv g e0 bg Hgb2 Hbg u0 s0)
              f Hf w' (inl n) Hp' Hw'c) as (x & Ex & Hx & Hxc).
  exists x, n. split; [exact (eq_trans EQ Ex)|].
  split; [rewrite Hfrom; exact Hx|].
  split; [exact Hxc|exact Hn].
Qed.

Print Assumptions ecl_pth_side_value_proof.
