(* mfk_yon -> mfk_gen_core (piece rel-delta-eq-eval).
   Unpack k's clause of toCoQuery F (cq_fk, cq_fk_gen), identify the rows
   rsh_gv finds by their numbers, shift the walk, and apply mfk_yon.
   Nothing assumed. *)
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

Theorem mfk_gen_core_of_yon : mfk_yon -> mfk_gen_core.
Proof.
  intros Y.
  unfold mfk_gen_core.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  cbv zeta.
  intros HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl.
  intros t j k t2 Tf v0 u rhs j' rho rho' x y Ht Hj Hk HTf Hu Hrhs Hj' Hv Hw.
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
  unfold Spec.base_transform.tf_gen_img in Hu. cbn [Spec.base_transform.tf_gens
    Spec.rel_query.qk_gens] in Hu.
  apply assoc_lookup_in in Hu.
  destruct (cq_map_in _ _ _ _ Hgens Hu) as [[n [r en]] [Hnr Hg]].
  apply bind_inv in Hg as [u0 [Hfg Hg]]. injection Hg as Hv0 <-.
  cbn [fst snd] in Hv0, Hfg.
  unfold Spec.pi_coquery.cq_fk_gen in Hfg.
  apply bind_inv in Hfg as [rep [Hrep Hfg]]. apply mfl_opt in Hrep.
  apply bind_inv in Hfg as [b [Hb Hfg]].
  apply bind_inv in Hfg as [x2 [Hx2 Hfg]]. apply mfl_opt in Hx2.
  apply bind_inv in Hfg as [n2 [Hn2r Hfg]]. apply mfl_opt in Hn2r.
  injection Hfg as <-.
  cbn in Hrhs. injection Hrhs as <-.
  (* the entities and their preps *)
  destruct (mfl_ent_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcs Hc1)
    as [qY1 Hp1].
  destruct (mfl_ent_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcs Hc2)
    as [qY2 Hp2].
  (* the left value *)
  cbn [rsh_ev] in Hv.
  lazymatch type of Hv with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [xv|] eqn:G1; [|discriminate Hv]
  end.
  injection Hv as <-.
  unfold rsh_gv in G1. cbv beta iota in G1. rewrite Hp2 in G1. cbv beta iota in G1.
  lazymatch type of G1 with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [[[e x1] en1]|] eqn:Hf1; [|discriminate G1]
  end.
  apply find_some in Hf1 as [_ Hf1]. cbv beta in Hf1. cbn [fst] in Hf1.
  destruct (Spec.pi_coquery.cq_row_number En1 En1_eq_dec _ (e, x1)) as [m1|] eqn:Hm1;
    [|discriminate Hf1].
  destruct (V_eq_dec (gen_name m1) v0) as [E1|]; [|discriminate Hf1].
  rewrite <- Hv0 in E1. apply Hn1 in E1. subst m1.
  destruct (Proofs.rel_delta_eq_eval_cv_sh_m_genval.mg_idx_nth En1_eq_dec _ _ _ _ Hm1)
    as [en1' [N1 _]].
  destruct (mfl_numbered_nth _ _ _ _ Hnr) as [_ N2].
  rewrite N1 in N2. injection N2 as <- _. cbn [snd fst] in Hrep, Hn2r.
  rewrite Hrep in G1.
  destruct (rsh_walk Fk2_eq_dec JT j' rep) as [xr|] eqn:Hxr; [|discriminate G1].
  injection G1 as <-.
  (* the right value *)
  cbn [rsh_ev] in Hw.
  lazymatch type of Hw with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [yv|] eqn:G2; [|discriminate Hw]
  end.
  injection Hw as <-.
  unfold rsh_gv in G2. cbv beta iota in G2. rewrite Hp1 in G2. cbv beta iota in G2.
  lazymatch type of G2 with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [[[e' x3] en3]|] eqn:Hf2; [|discriminate G2]
  end.
  apply find_some in Hf2 as [_ Hf2]. cbv beta in Hf2. cbn [fst] in Hf2.
  destruct (Spec.pi_coquery.cq_row_number En1 En1_eq_dec _ (e', x3)) as [m3|] eqn:Hm3;
    [|discriminate Hf2].
  destruct (V_eq_dec (gen_name m3) (gen_name n2)) as [E3|]; [|discriminate Hf2].
  apply Hn1 in E3. subst m3.
  pose proof (Proofs.rel_delta_eq_eval_cv_sh_m_genval.mg_row_unique En1_eq_dec _ _ _ _ Hm3 Hn2r)
    as E4. injection E4 as -> ->.
  destruct (sat_repr _ x2) as [p1|] eqn:Hp1r; [|discriminate G2].
  destruct (rsh_walk Fk2_eq_dec JT j p1) as [yr|] eqn:Hyr; [|discriminate G2].
  injection G2 as <-.
  (* the walks agree *)
  rewrite <- (mfl_shift_walk Fk2_eq_dec JT k j j' Hj' rep b Hb) in Hxr.
  destruct (Proofs.rel_delta_eq_eval_cv_gens.rdg_prep_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp1)
    as [Hrt _].
  f_equal.
  exact (Y V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En2_eq_dec _ IJ dJ fuelJ JT dY fuelY _ t j b p1 x2 xr yr
    HwfT HIS HIwf HJ HJT HdY Ht Hj Hrt Hx2 Hp1r Hxr Hyr).
Qed.

Print Assumptions mfk_gen_core_of_yon.
