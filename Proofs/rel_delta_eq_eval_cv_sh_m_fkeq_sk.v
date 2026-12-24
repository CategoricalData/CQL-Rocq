(* mfk_yon -> mfk_sk_core (piece rel-delta-eq-eval).
   Unpack k's clause of toCoQuery F (cq_fk, cq_fk_sk): the null (x', a)
   of y(t2) goes to the null (nf (k. repr x'), a) of y(t), numbered m.
   Both sides read JA's value of a at the walked row; the rows agree by
   the shifted walk and mfk_yon. Nothing assumed. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_transform Spec.pi_repr.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-register-all".
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.


From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_iface.
From CqlCoq Require Import Proofs.pi_coquery Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_lib.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_m_genval Proofs.rel_delta_eq_eval_cv_gens.
#[local] Arguments Spec.pi_coquery.ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments Spec.pi_coquery.ce_ytab {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments Spec.pi_coquery.ce_yalg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments Spec.pi_coquery.ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

Theorem mfk_sk_core_of_yon : mfk_yon -> mfk_sk_core.
Proof.
  intros Y.
  unfold mfk_sk_core.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  cbv zeta.
  intros HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl.
  intros t j k t2 Tf v0 u j' rho rho' a b Ht Hj Hk HTf Hu Hj' Hv Hw.
  (* the query's fk clauses *)
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (mfl_coquery_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HQ)
    as [cs [fks [Hcs [Hfks [Hqf Hqd]]]]].
  unfold Spec.rel_query.q_fk_transform in HTf. rewrite Hqd in HTf.
  destruct (Spec.base_term_type.assoc_lookup Fk2_eq_dec k
              (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst F)))
    as [[e1 e2]|] eqn:HL; [|discriminate HTf].
  rewrite (mfl_fks_from _ _ _ _ _ _ Hk) in HL. injection HL as <- <-.
  cbv beta iota in HTf.
  destruct (Spec.rel_query.q_block_of En2_eq_dec Q t2) as [b2|]; [|discriminate HTf].
  destruct (Spec.rel_query.q_block_of En2_eq_dec Q t) as [b1|]; [|discriminate HTf].
  destruct (Spec.rel_query.q_fk_of Fk2_eq_dec Q k) as [c|] eqn:HC; [|discriminate HTf].
  injection HTf as <-.
  unfold Spec.rel_query.q_fk_of in HC. rewrite Hqf in HC.
  apply assoc_lookup_in in HC.
  destruct (cq_map_in _ _ _ _ Hfks HC) as [[k0 [e1 e2]] [Hin Hfk]].
  unfold Spec.pi_coquery.cq_fk in Hfk. cbv beta iota in Hfk.
  apply bind_inv in Hfk as [c1 [Hc1 Hfk]]. cbv beta in Hfk.
  apply bind_inv in Hfk as [c2 [Hc2 Hfk]]. cbv beta in Hfk.
  apply bind_inv in Hfk as [gens [Hgens Hfk]]. cbv beta in Hfk.
  apply bind_inv in Hfk as [sks [Hsks Hfk]].
  injection Hfk as -> <-.
  apply mfl_first_go_lookup in Hin. cbn [fst snd] in Hin.
  rewrite (mfl_fks_from _ _ _ _ _ _ Hk) in Hin. injection Hin as <- <-.
  apply mfl_opt in Hc1. apply mfl_opt in Hc2.
  (* the image u of v0 *)
  unfold Spec.base_transform.tf_sk_img in Hu. cbn [Spec.base_transform.tf_sks
    Spec.rel_query.qk_sks] in Hu.
  apply assoc_lookup_in in Hu.
  destruct (cq_map_in _ _ _ _ Hsks Hu) as [[n [p ty]] [Hnp Hg]].
  apply bind_inv in Hg as [u0 [Hfs Hg]]. injection Hg as Hv0 <-.
  cbn [fst snd] in Hv0, Hfs.
  (* the left value: p is the null (x', a0) *)
  cbn [rsh_ev] in Hv.
  lazymatch type of Hv with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [av|] eqn:G1; [|discriminate Hv]
  end.
  injection Hv as <-.
  unfold rsh_kv in G1. cbv beta iota in G1. unfold rsh_cs in G1. rewrite Hcs in G1.
  cbv beta iota in G1. rewrite Hc2 in G1. cbv beta iota in G1.
  lazymatch type of G1 with
  | (match ?X with Some _ => _ | None => _ end) = _ =>
      destruct X as [[e0|[x1 a0]]|] eqn:Hn1l; [destruct e0| |discriminate G1]
  end.
  destruct (mfl_rsh_null _ _ _ _ _ _ Hn1l) as [i [ty1 [Ei [_ Ni]]]].
  rewrite <- Hv0 in Ei. apply Hn2 in Ei. subst i.
  destruct (mfl_numbered_nth _ _ _ _ Hnp) as [_ Np].
  rewrite Ni in Np. injection Np as <- _.
  destruct (sat_repr _ x1) as [rep|] eqn:Hrep; [|discriminate G1].
  destruct (rsh_walk Fk2_eq_dec JT j' rep) as [xr|] eqn:Hxr; [|discriminate G1].
  (* the image: the null (x2, a0) of y(t), numbered m *)
  unfold Spec.pi_coquery.cq_fk_sk in Hfs.
  apply bind_inv in Hfs as [a1 [Ha1 Hfs]]. apply mfl_of_delta in Ha1.
  cbn [Spec.delta_inst.delta_reprT] in Ha1.
  unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Ha1.
  rewrite Hrep in Ha1. injection Ha1 as <-.
  apply bind_inv in Hfs as [y1 [Hy1 Hfs]]. apply mfl_of_delta in Hy1.
  cbn [Spec.pi_coquery.cq_shift Spec.delta_inst.delta_intoY] in Hy1.
  unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Hy1.
  destruct (talg_nf Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec _
              (Spec.pi_coquery.cq_shift V Ty Sym Fk2 Att2 Obj k rep)) as [x2|] eqn:Hx2;
    [|discriminate Hy1].
  unfold talg_att_value in Hy1.
  lazymatch type of Hy1 with
  | (match (if ?B then _ else _) with _ => _ end) = _ => destruct B; [|discriminate Hy1]
  end.
  injection Hy1 as <-.
  cbn [Spec.pi_coquery.cq_sk_rename] in Hfs.
  apply bind_inv in Hfs as [m [Hm Hfs]]. apply mfl_opt in Hm.
  injection Hfs as <-.
  (* the right value *)
  unfold Spec.eval_coeval_pres.ce_copy in Hw.
  cbn [Spec.eval_coeval_pres.ce_term_map rsh_ev] in Hw.
  lazymatch type of Hw with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [bv|] eqn:G2; [|discriminate Hw]
  end.
  injection Hw as <-.
  unfold rsh_kv in G2. cbv beta iota in G2. unfold rsh_cs in G2. rewrite Hcs in G2.
  cbv beta iota in G2. rewrite Hc1 in G2. cbv beta iota in G2.
  lazymatch type of G2 with
  | (match ?X with Some _ => _ | None => _ end) = _ =>
      destruct X as [[e0|[x3 a3]]|] eqn:Hn3l; [destruct e0| |discriminate G2]
  end.
  destruct (mfl_rsh_null _ _ _ _ _ _ Hn3l) as [i [ty3 [Ei [_ Ni3]]]].
  apply Hn2 in Ei. subst i.
  destruct (mfl_index_null _ _ _ _ _ Hm) as [ty4 [_ Nm]].
  rewrite Ni3 in Nm. injection Nm as -> -> _.
  destruct (sat_repr _ x2) as [p1|] eqn:Hp1r; [|discriminate G2].
  destruct (rsh_walk Fk2_eq_dec JT j p1) as [yr|] eqn:Hyr; [|discriminate G2].
  (* the walks agree *)
  destruct (mfl_ent_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcs Hc1)
    as [qY1 Hp1].
  destruct (Proofs.rel_delta_eq_eval_cv_gens.rdg_prep_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp1)
    as [Hrt _].
  rewrite <- (mfl_shift_walk_all Fk2_eq_dec JT k j j' Hj' rep) in Hxr.
  pose proof (Y V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En2_eq_dec _ IJ dJ fuelJ JT dY fuelY _ t j _ p1 x2 xr yr
    HwfT HIS HIwf HJ HJT HdY Ht Hj Hrt Hx2 Hp1r Hxr Hyr) as E.
  subst yr. rewrite G1 in G2. injection G2 as E. exact E.
Qed.

Print Assumptions mfk_sk_core_of_yon.
