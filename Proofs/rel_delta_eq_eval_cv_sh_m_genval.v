(* Proof of rdec_sh_m_genval (Proofs/rel_delta_eq_eval_cv_sh_iface.v): the
   model's reading rsh_gv of g0's generator (rdec_gv e, snd r, F e) is the
   delta row r. Route: r = (e, x) by delta_inst_rows_proof; the row number
   of (e, x0) among dlo_rows picks out (e, x0) again (cq_index_row finds
   the entry at that position, gen_name one to one); x0 = 0 and its
   representative is t_gen tt (saturate_first, in
   Proofs/rel_delta_eq_eval_cv_sh_m_genval_sat.v); the walk along t_gen
   stops at j. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.pi_repr Proofs.delta_inst_valid Proofs.eval_coeval
  Proofs.base_saturate Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_gens
  Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_genval_sat.

Set Warnings "-register-all".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section Pos.
Context {En1 : Type}.
Variable D : forall x y : En1, {x = y} + {x <> y}.

Lemma mg_idx_nth (l : list (Spec.delta_inst.delta_row En1 * En1))
    (r : Spec.delta_inst.delta_row En1) :
  forall n m, Spec.pi_coquery.cq_index_row En1 D r l n = Some m ->
  exists en, nth_error l (m - n) = Some (r, en) /\ n <= m.
Proof.
  induction l as [| [r' en'] l IH]; intros n m H.
  - discriminate H.
  - cbn [Spec.pi_coquery.cq_index_row] in H.
    destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [E | NE].
    + injection H as <-. subst r'. exists en'. split; [|lia].
      replace (n - n) with 0 by lia. reflexivity.
    + destruct (IH _ _ H) as [en [H1 H2]]. exists en. split; [|lia].
      replace (m - n) with (S (m - S n)) by lia. exact H1.
Qed.

Lemma mg_row_unique (l : list (Spec.delta_inst.delta_row En1 * En1))
    (r1 r2 : Spec.delta_inst.delta_row En1) m :
  Spec.pi_coquery.cq_row_number En1 D l r1 = Some m ->
  Spec.pi_coquery.cq_row_number En1 D l r2 = Some m ->
  r1 = r2.
Proof.
  unfold Spec.pi_coquery.cq_row_number. intros H1 H2.
  destruct (mg_idx_nth _ _ _ _ H1) as [e1 [N1 _]].
  destruct (mg_idx_nth _ _ _ _ H2) as [e2 [N2 _]].
  rewrite N1 in N2. injection N2 as E _. exact E.
Qed.
End Pos.

Theorem rdec_sh_m_genval_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_genval.
Proof.
  unfold rdec_sh_m_genval. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT Hts Hnd Hmwf Hresp HIS HwfI Hsat HsatJ HTA Hgn Hsn Hdis Hdy
    Hcq Hcv Hdd dl Hdl e l r gg He Hl Hr Hg.
  cbn [Spec.rel_delta_eq_eval.rde_delta_view Spec.eval_id_law.eil_rows] in Hl.
  injection Hl as <-.
  apply nodup_In in Hr.
  apply in_map_iff in Hr as [[r' e'] [Hr1 Hr2]].
  apply filter_In in Hr2 as [Hr2 Hr3]. cbn in Hr1, Hr3. subst r'.
  destruct (En1_eq_dec e' e) as [-> | ]; [| discriminate].
  pose proof (proj1 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec F JT JA dl
    r e Hdl) Hr2) as [_ [t [x [Hent [Hx Hrx]]]]].
  subst r. clear Hr2 Hr3.
  revert Hg. unfold rdec_g0, rdec_gv.
  destruct (Spec.base_mapping.map_en_img En1_eq_dec F e) as [t0|] eqn:Himg;
    [| intro Hg; discriminate Hg].
  destruct (Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t0)
    as [[[[YT YA] DO] qY]|w] eqn:Hp; [| intro Hg; discriminate Hg].
  destruct (talg_nf Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec YT (t_gen tt))
    as [x0|] eqn:Hnf; [| intro Hg; discriminate Hg].
  destruct (Spec.pi_coquery.cq_row_number En1 En1_eq_dec
              (Spec.delta_inst.dlo_rows DO) (e, x0)) as [n|] eqn:Hrn;
    [| intro Hg; discriminate Hg].
  cbn [option_map snd]. intro Hg. injection Hg as <-.
  (* the first row of y(t0) *)
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t0 YT YA DO qY Hp)
    as [Hrt _].
  unfold Spec.pi_repr.repr_tables in Hrt.
  destruct (in_dec En2_eq_dec t0
              (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst F)))
    as [_|_]; [| discriminate Hrt].
  destruct (saturate_inst En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec dY fuelY
              (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst F) tt t0))
    as [T0|w] eqn:Hs; [| discriminate Hrt].
  injection Hrt as <-.
  unfold saturate_inst in Hs.
  destruct (saturate_first En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
              (inst_sch (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst F) tt t0))
              dY fuelY
              (inst_collage (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst F) tt t0))
              T0 tt t0 [] eq_refl Hs) as [[a Ra] [c Nc]].
  assert (Hx0 : x0 = 0).
  { revert Hnf. cbn [talg_nf]. unfold sat_gen, sat_row_of.
    rewrite Nc. cbn [nfs_lookup].
    rewrite (ent_term_eqb_refl Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
               (t_gen tt) I).
    intro H. injection H as <-. reflexivity. }
  subst x0.
  assert (Hrep : sat_repr T0 0 = Some (t_gen tt)).
  { unfold sat_repr. rewrite Ra. cbn. reflexivity. }
  unfold rsh_gv. rewrite Hp.
  destruct (find _ (Spec.delta_inst.dlo_rows DO)) as [[[e1 x1] en1]|] eqn:Ef.
  - apply find_some in Ef as [_ Hf].
    cbv beta in Hf; cbn [fst] in Hf.
    destruct (Spec.pi_coquery.cq_row_number En1 En1_eq_dec
                (Spec.delta_inst.dlo_rows DO) (e1, x1)) as [n'|] eqn:Hn';
      [| discriminate Hf].
    destruct (V_eq_dec (gen_name n') (gen_name n)) as [Hv|]; [| discriminate Hf].
    pose proof (Hgn _ _ Hv) as ->.
    pose proof (mg_row_unique En1_eq_dec _ _ _ _ Hn' Hrn) as E.
    cbn in E. injection E as -> ->.
    unfold rsh_gv in *. cbn [fst snd] in *.
    rewrite Hrep. cbn. reflexivity.
  - exfalso.
    pose proof (mg_idx_nth En1_eq_dec _ _ _ _ Hrn) as Hn0.
    unfold Spec.pi_coquery.cq_row_number in Hrn.
    destruct (mg_idx_nth En1_eq_dec _ _ _ _ Hrn) as [en2 [Hnth _]].
    apply nth_error_In in Hnth.
    pose proof (find_none _ _ Ef (((e, 0), en2)) Hnth) as Hfn.
    cbn in Hfn. unfold Spec.pi_coquery.cq_row_number in Hfn.
    unfold Spec.pi_coquery.cq_row_number in Hrn.
    rewrite Hrn in Hfn. destruct (V_eq_dec (gen_name n) (gen_name n)) as [_|N];
      [discriminate Hfn | apply N; reflexivity].
Qed.

Print Assumptions rdec_sh_m_genval_proof.

