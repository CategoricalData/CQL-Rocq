(* Step ecl_oe_fk_cell of eval-comp-law.
   One foreign key step of the view: eval_fk writes, at the FROM variable v
   of the target block, ev_trans2 of the image of v under k's transform;
   that image is a typed entity term of the frozen block of the source, so
   ev_trans2 on it agrees with ecl_oe_val. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.base_transform Spec.eval_query_check
  Spec.base_transform_check Spec.base_transform_shape.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_comp_law_path_iface Proofs.eval_comp_law_o12_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Proofs.eval_query_check Proofs.eval_inst_valid_fks
  Proofs.eval_inst_valid_parta Proofs.base_term_type
  Proofs.sort_with_check_agree Proofs.eval_comp_law_o12_s_o1_fks
  Proofs.eval_comp_law_path_s_pth_row_canon Proofs.eval_comp_law_s_block
  Proofs.eval_comp_law_s_where_q1 Proofs.eval_comp_law_s_rows_o1.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Lemma oe_fk_cell_l_rows_o1 : ecl_l_rows_o1.
Proof.
  exact (Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
           Proofs.eval_comp_law_s_block.ecl_s_block_proof
           Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof).
Qed.

Lemma oe_fk_cell_gens_fst {V En Ty : Type} (l : list (V * (En + Ty))) g en :
  In (g, en) (qb_gens_of l) -> In g (map fst l).
Proof.
  induction l as [|[x [e|t]] l IH]; cbn; [intros []|..].
  - intros [H|H]; [injection H as <- _; left; reflexivity|right; exact (IH H)].
  - intros H; right; exact (IH H).
Qed.

Lemma oe_fk_cell_lookup {K C : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (P : K -> (K * C) -> Prop) (keys : list K) (cells : list (K * C)) :
  Forall2 P keys cells -> (forall v c, P v c -> fst c = v) -> NoDup keys ->
  forall v, In v keys ->
    exists c, P v (v, c) /\ assoc_lookup dec v (rev cells) = Some c.
Proof.
  intros HF Hfst Hnd v Hv.
  assert (Hmap : map fst cells = keys).
  { clear Hv. revert Hnd.
    induction HF as [|x y l1 l2 Hxy HF IH]; intro Hnd; [reflexivity|].
    cbn [map]. rewrite (Hfst _ _ Hxy). f_equal. apply IH.
    inversion Hnd; assumption. }
  destruct (Proofs.eval_comp_law_path_iface.ecl_pth_f2_in_l _ _ _ v HF Hv)
    as [[v' c] [Hin HP]].
  pose proof (Hfst _ _ HP) as E. cbn in E. subst v'.
  exists c. split; [exact HP|].
  apply Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_assoc.
  - rewrite map_rev, Hmap. apply NoDup_rev. exact Hnd.
  - rewrite <- in_rev. exact Hin.
Qed.

Section Term.
Context {V Ty Sym En Fk Att En2 Gen Sk Obj Cls En3 Fk3 Att3 : Type}.
Context (obj_test : Cls -> Obj -> obj_verdict)
        (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
        (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
        (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
        (D : term_decls Ty En Sym Fk Att V V Cls)
        (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
        (A : talg V Ty Sym Sk Att Obj)
        (r : eval_row V Ty En2 Sym Fk Att Gen Sk Obj).

Hypothesis Hcells : forall g en, maps_to (td_gens D) g en ->
  exists n, assoc_lookup V_eq_dec g (er_cells r) = Some (inl n).

Lemma oe_fk_cell_term :
  forall (t : term V Ty Sym Fk Att V V Obj) s0, has_sort obj_test D [] [] t s0 ->
  forall en, s0 = s_en en -> forall c,
  E.ev_trans2 V Ty Sym En Fk Att En2 Fk3 Att3 Gen Sk Obj V_eq_dec Fk_eq_dec
      Att_eq_dec Sk_eq_dec T A r t = E.ev_ok c ->
  exists n, c = inl n /\ ecl_oe_val (En2 := En2) V_eq_dec Fk_eq_dec T r t = Some n.
Proof.
  intros t s0 H.
  induction H as [x ty Hm|x en0 Hm|o ty c0 Hm Ho Hd|f args dom cod Hm HF2 Hd
    |a arg en0 ty Hm Ha IH Hd|k arg en1 en2 Hm Ha IH Hd|g en0 Hm Hd|sk ty Hm Hd];
    intros en Een c Hc; try discriminate Een.
  - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm).
  - cbn [E.ev_trans2] in Hc.
    apply ecl_bind_inv in Hc as [c1 [H1 H2]].
    destruct (IH en1 eq_refl c1 H1) as (n & -> & Hv).
    cbn iota beta in H2.
    apply ecl_bind_inv in H2 as [m [H3 H4]].
    cbn beta in H4. injection H4 as <-.
    destruct (sat_fk Fk_eq_dec T k n) as [m'|] eqn:Es; [|discriminate H3].
    exists m'. split.
    + cbn in H3. injection H3 as <-. reflexivity.
    + unfold ecl_oe_val in Hv |- *. cbn [term_fold]. rewrite Hv. exact Es.
  - destruct (Hcells g en0 Hm) as (n & Hc1).
    cbn [E.ev_trans2] in Hc. unfold E.ev_cell in Hc. rewrite Hc1 in Hc.
    cbn in Hc. injection Hc as <-.
    exists n. split; [reflexivity|].
    unfold ecl_oe_val. cbn [term_fold]. rewrite Hc1. reflexivity.
Qed.
End Term.

Theorem ecl_oe_fk_cell_proof : ecl_oe_fk_cell.
Proof.
  unfold ecl_oe_fk_cell.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx.
  intros k a b' x r0 z0 bb v en' img Hk Ha Hr Hfk Hbb Hgen Hcar.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                    & H12 & H13 & H14 & H15 & H16).
  assert (Hrows := oe_fk_cell_l_rows_o1).
  destruct (Proofs.eval_comp_law_o12_s_o1_fks.ecl_o12_o1_fks_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel
    fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 k a b' r0 Hk Ha Hr)
    as (z & Hz & Hzin & Hev).
  rewrite Hfk in Hz. injection Hz as <-. clear Hzin.
  pose proof Hk as Hk'.
  rewrite Proofs.eval_comp_law_o12_s_o1_fks.o1fks_kl_assoc in Hk'.
  pose proof H3 as H3'.
  unfold ecl_query_ok in H3'.
  destruct H3' as (_ & _ & _ & _ & Hchk & _ & Hndq).
  (* the transform *)
  unfold E.eval_fk in Hev.
  destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k) as [t|m] eqn:Et;
    [|discriminate Hev].
  pose proof Et as Et0. unfold q_fk_transform in Et0.
  rewrite Hk', Hbb in Et0.
  destruct (q_block_of En2_eq_dec Q1 a) as [b1|] eqn:Eb1; [|discriminate Et0].
  destruct (q_fk_of Fk2_eq_dec Q1 k) as [c|] eqn:Ec; [|discriminate Et0].
  injection Et0 as Et0.
  assert (Hst : Spec.base_transform.tf_src t = qb_frozen (q_src Q1) bb) by (rewrite <- Et0; reflexivity).
  assert (Hdt : Spec.base_transform.tf_dst t = qb_frozen (q_src Q1) b1) by (rewrite <- Et0; reflexivity).
  (* the image of v *)
  destruct (proj2 (proj2 (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym
              Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test
              V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk))
              k (ex_intro _ c (Proofs.eval_inst_valid_fks.evf_assoc_in _ _ _ _ Ec))
              a b' Hk')
    as (t' & Et' & Hgt & _ & _).
  rewrite Et in Et'. injection Et' as <-.
  assert (Hgin : In (v, en') (inst_gens (Spec.base_transform.tf_src t))) by (rewrite Hst; exact Hgen).
  destruct (Hgt v en' Hgin) as (u0 & Hu0 & Hty).
  (* the carried image *)
  assert (Himg : img = u0).
  { unfold Spec.eval_query_check.q_carry in Hcar. cbn [Spec.eval_query_check.q_path] in Hcar.
    cbn [Spec.eval_query_check.q_compose] in Hcar.
    rewrite Hk', Eb1 in Hcar. rewrite Et in Hcar.
    cbn in Hcar.
    unfold Spec.base_transform.tf_gen_img in Hcar. rewrite Hu0 in Hcar.
    injection Hcar as <-. reflexivity. }
  subst img.
  (* the run *)
  rewrite Hk' in Hev. cbn beta in Hev.
  apply ecl_bind_inv in Hev as [ends [Hends Hev]]. cbn beta in Hev.
  cbn in Hends. injection Hends as <-.
  apply ecl_bind_inv in Hev as [b2 [Hb2 Hev]]. cbn beta in Hev.
  cbn [snd] in Hb2.
  rewrite Hbb in Hb2. cbn in Hb2. injection Hb2 as <-.
  apply ecl_bind_inv in Hev as [cells [Hmap Hev]]. cbn beta in Hev.
  injection Hev as Hz0.
  pose proof (ecl_map_forall2 _ _ _ Hmap) as HF2.
  assert (Hndbb : NoDup (map fst (qb_from bb))) by exact (Hndq b' bb Hbb).
  assert (Hvin : In v (map fst (qb_from bb))).
  { exact (oe_fk_cell_gens_fst _ _ _ Hgen). }
  pose proof (oe_fk_cell_lookup V_eq_dec _ _ _ HF2) as HL.
  destruct (HL ltac:(intros v0 c0 HP; cbv beta in HP;
      apply ecl_bind_inv in HP as [u [_ HP]]; cbn beta in HP;
      apply ecl_bind_inv in HP as [c2 [_ HP]]; cbn beta in HP;
      injection HP as <-; reflexivity) Hndbb v Hvin)
    as (c1 & HP & Hlk).
  cbv beta in HP.
  apply ecl_bind_inv in HP as [u1 [Hu1 HP]]. cbn beta in HP.
  apply ecl_bind_inv in HP as [c2 [Htr HP]]. cbn beta in HP.
  injection HP as <-.
  assert (Hmem : E.ev_mem V V_eq_dec v (map fst (inst_gens (Spec.base_transform.tf_src t))) = true).
  { unfold E.ev_mem. apply Proofs.eval_inst_valid_parta.evp_mem_in.
    apply in_map_iff. exists (v, en'). split; [reflexivity|exact Hgin]. }
  rewrite Hmem in Hu1. cbn iota in Hu1. rewrite Hu0 in Hu1.
  cbn in Hu1. injection Hu1 as <-.
  (* typing of the image *)
  unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
    Spec.base_transform_shape.tsh_type, Spec.base_transform_shape.tsh_decls in Hty.
  rewrite Hdt in Hty.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hty) as HS.
  (* r0 is a canonical row of its block *)
  pose proof (Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_proof
    Hrows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12
    (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8
      (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15
      H16)))))))))))))))
    a b1 r0 Eb1 Hr) as Hcanon.
  assert (Hndb1 : NoDup (map fst (qb_from b1))) by exact (Hndq a b1 Eb1).
  assert (Hcl : forall g en0, maps_to (td_gens
      (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls java_tys
         (q_src Q1) b1)) g en0 ->
      exists n, assoc_lookup V_eq_dec g (er_cells r0) = Some (inl n)).
  { intros g en0 Hm. cbn in Hm.
    pose proof (Proofs.eval_inst_valid_parta.evp_maps_in _ _ _ Hm) as Hin.
    pose proof (oe_fk_cell_gens_fst _ _ _ Hin) as Hg.
    exists (ecl_cell_at V_eq_dec (er_cells r0) g).
    rewrite Hcanon at 1. cbn [er_cells].
    apply Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_assoc.
    - rewrite map_rev, map_map. simpl. rewrite map_id.
      apply NoDup_rev. exact Hndb1.
    - rewrite <- in_rev. apply in_map_iff. exists g. split; [reflexivity|exact Hg]. }
  destruct (oe_fk_cell_term (En2 := En2) (Fk3 := Fk2) (Att3 := Att2) obj_test
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
    (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls java_tys
       (q_src Q1) b1)
    T A r0 Hcl u0 _ HS en' eq_refl c2 Htr) as (n & -> & Hval).
  exists n. split; [exact Hval|].
  rewrite <- Hz0. cbn [er_cells]. rewrite Hlk. reflexivity.
Qed.

Print Assumptions ecl_oe_fk_cell_proof.
