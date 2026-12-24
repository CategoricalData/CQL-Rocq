(* ecl_s_reflect: a fitting composite tuple whose sub-rows are rows of o1
   is a row of o when ecl_f sends it into o12's rows. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_query_check Proofs.base_saturate.
Import Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

(* A term cannot be sorted in a frozen block with no FROM over the empty
   typeside and no attributes. *)
Lemma ecl_reflect_term_untyped
    {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    (Hsorts : Spec.base_sig.sig_sorts (Spec.base_term_type.td_sig D) = [])
    (Hsyms : Spec.base_sig.sig_syms (Spec.base_term_type.td_sig D) = [])
    (Hatts : Spec.base_term_type.td_atts D = [])
    (Hgens : Spec.base_term_type.td_gens D = [])
    (Hsks : Spec.base_term_type.td_sks D = [])
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : Spec.base_term_type.sort Ty En)
  :
  Spec.base_term_type.term_type obj_test D [] [] V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec t
  <> Spec.base_term_type.type_ok s.
Proof.
  revert s. induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intro s; cbn.
  - intro H; discriminate H.
  - unfold Spec.base_sig.sig_lookup. rewrite Hsyms. cbn. intro H; discriminate H.
  - rewrite Hatts. cbn. intro H; discriminate H.
  - destruct (Spec.base_term_type.term_type obj_test D [] [] V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec arg) as [s0|w r0].
    + exfalso. exact (IH s0 eq_refl).
    + intro H; discriminate H.
  - rewrite Hgens. cbn. intro H; discriminate H.
  - rewrite Hsks. cbn. intro H; discriminate H.
  - destruct (Spec.base_term_type.assoc_lookup Ty_eq_dec ty (Spec.base_term_type.td_java_tys D)) as [c|];
      [|intro H; discriminate H].
    destruct (obj_test c o); try (intro H; discriminate H).
    unfold Spec.base_term_type.check_declared.
    rewrite Hsorts. cbn. intro H; discriminate H.
Qed.

(* A block with no FROM variable has no WHERE equation (query accepted,
   source over the empty typeside without attributes). *)
Lemma ecl_reflect_empty_where
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                      (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of qfuel fk_dv Q ->
  ecl_empty_ts (q_src Q) ->
  forall e b, q_block_of En2_eq_dec Q e = Some b -> qb_from b = [] ->
  qb_where b = [].
Proof.
  intros Hq [Hts Hatts] e b Hb Hf.
  destruct (qb_where b) as [|w ws] eqn:Hw; [reflexivity|exfalso].
  destruct Hq as (_ & _ & _ & _ & Hchk & _).
  pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec d_of qfuel fk_dv false Q (or_introl Hchk)) as [_ [Hsorted _]].
  destruct (Hsorted e b Hb) as (_ & _ & Hwh).
  destruct (Hwh w) as [s [Hl _]]; [rewrite Hw; left; reflexivity|].
  unfold Spec.eval_query_check.q_frozen_type in Hl.
  refine (ecl_reflect_term_untyped obj_test _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl).
  - unfold Spec.eval_query_check.q_frozen_decls. cbn. rewrite Hts. reflexivity.
  - unfold Spec.eval_query_check.q_frozen_decls. cbn. rewrite Hts. reflexivity.
  - unfold Spec.eval_query_check.q_frozen_decls. cbn. exact Hatts.
  - unfold Spec.eval_query_check.q_frozen_decls. cbn. rewrite Hf. reflexivity.
  - unfold Spec.eval_query_check.q_frozen_decls. cbn. rewrite Hf. reflexivity.
Qed.

(* Rows of an output lie at entities of the target schema. *)
Lemma ecl_reflect_ens
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
  forall e p, In (e, p) (evo_ens o) -> In e (sch_ens (q_dst Q)).
Proof.
  intro H. unfold eval_inst in H.
  apply Proofs.eval_comp_law_loop.ecl_bind_inv in H as [ens [Hens H]]. cbn beta in H.
  apply Proofs.eval_comp_law_loop.ecl_bind_inv in H as [fks [_ H]]. cbn beta in H.
  apply Proofs.eval_comp_law_loop.ecl_bind_inv in H as [atts [_ H]]. cbn beta in H.
  injection H as <-. cbn.
  intros e p Hp. unfold ev_ens in Hens.
  destruct (Proofs.eval_comp_law_loop.ecl_map_in _ _ _ Hens (e, p) Hp) as [e0 [He0 Hf]].
  cbn beta in Hf.
  apply Proofs.eval_comp_law_loop.ecl_bind_inv in Hf as [b [_ Hf]]. cbn beta in Hf.
  apply Proofs.eval_comp_law_loop.ecl_bind_inv in Hf as [pr [_ Hf]]. cbn beta in Hf.
  injection Hf as <- _. exact He0.
Qed.

Lemma ecl_reflect_view_ens
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj,  {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
  forall e r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
  In e (sch_ens (q_dst Q)).
Proof.
  intros H e r Hr. cbn in Hr.
  destruct (key_lookup En2_eq_dec e (evo_ens o)) as [p|] eqn:Hk; [|contradiction].
  exact (ecl_reflect_ens V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o H e p
    (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk)).
Qed.

Theorem ecl_s_reflect_proof : ecl_s_reflect.
Proof.
  unfold ecl_s_reflect.
  intros Hro Hro1 Hro12 Hread Hdecl Hsplit Hw1 Hw2
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16.
  intros e r b b2 ps Hb Hb2 Hps Hfit Hsub Hin.
  specialize (Hro V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hro; specialize (Hro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Hro1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hro1; specialize (Hro1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Hro12 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hro12; specialize (Hro12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Hdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hdecl; specialize (Hdecl H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Hw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hw1; specialize (Hw1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Hw2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12);
    cbv zeta in Hw2; specialize (Hw2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  clear Hread Hsplit.
  (* the entity *)
  assert (He : In e (sch_ens (q_dst Q2))).
  { exact (ecl_reflect_view_ens V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec Q2 T2 A2 _ o12
      H16 e _ Hin). }
  destruct (Hdecl e He) as (b0 & b20 & ps0 & w1 & w2 & Hb0 & Hb20 & Hps0 & Hq1
    & Hq2 & Hfrom & Hwhere).
  rewrite Hb in Hb0. injection Hb0 as <-.
  rewrite Hb2 in Hb20. injection Hb20 as <-.
  rewrite Hps in Hps0. injection Hps0 as <-.
  destruct (Hro e He) as (b1' & Hb1' & Hiff). rewrite Hb in Hb1'.
  injection Hb1' as <-.
  apply (proj2 (Hiff r)). split; [exact Hfit|].
  assert (Hcase : qb_from b = [] \/ qb_from b <> [])
    by (destruct (qb_from b); [left; reflexivity | right; discriminate]).
  destruct Hcase as [Hc|Hc]; [left; exact Hc|right].
  (* w1 *)
  assert (Hw1' : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
    V_eq_dec T (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
    (qb_from b) w1 r).
  { refine (proj2 (Hw1 e b b2 ps w1 w2 Hb Hb2 Hps Hq1 Hq2 Hfrom Hwhere r Hfit) _).
    intros v e' b1 Hv Hb1.
    pose proof (Hsub v e' Hv) as Hsr.
    assert (He' : In e' (sch_ens (q_dst Q1))).
    { exact (ecl_reflect_view_ens V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        Q1 T A q o1 H14 e' _ Hsr). }
    destruct (Hro1 e' He') as (b1' & Hb1' & Hiff1). rewrite Hb1 in Hb1'.
    injection Hb1' as <-.
    destruct (proj1 (Hiff1 _) Hsr) as [_ [Hnil|Hh]]; [|exact Hh].
    intros eq Heq.
    rewrite (ecl_reflect_empty_where java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 H3 H6 e' b1 Hb1 Hnil) in Heq.
    contradiction. }
  (* w2 *)
  assert (Hw2' : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
    V_eq_dec T (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
    (qb_from b) w2 r).
  { refine (proj2 (Hw2 e b b2 ps w1 w2 Hb Hb2 Hps Hq1 Hq2 Hfrom Hwhere r Hfit Hsub) _).
    destruct (Hro12 e He) as (b2' & Hb2' & Hiff2). rewrite Hb2 in Hb2'.
    injection Hb2' as <-.
    destruct (proj1 (Hiff2 _) Hin) as [_ [Hnil|Hh]]; [|exact Hh].
    intros eq Heq.
    rewrite (ecl_reflect_empty_where java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 H4 ltac:(rewrite H1; exact H7) e b2 Hb2 Hnil) in Heq.
    contradiction. }
  rewrite Hwhere. intros eq Heq.
  apply in_app_iff in Heq as [Hq|Hq]; [apply Hw1'; exact Hq|].
  apply in_app_iff in Hq as [Hq|Hq]; [apply Hw1'; exact Hq|apply Hw2'; exact Hq].
Qed.

Print Assumptions ecl_s_reflect_proof.
